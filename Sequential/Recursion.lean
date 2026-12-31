import Sequential.Attach
import Sequential.Expansion
import Sequential.Rows

/-!
Run the recurrence from one ordinary peel. Each use removes a public bit
while adding at most n factors to the carried product. The coefficients
of the remaining public polynomial and of the carried product use the
same two lists throughout.
-/

set_option autoImplicit false

namespace PolyPIR
open Polynomial Finset
variable {n : ℕ} {J : Finset (Fin n)}

lemma Ready.step (hj : Ready J) {f : Expr n} (hf : Peels n f)
    (s : ℕ) (H : Query n → Poly) (hH : Carries s H)
    (hs : s + n + J.card*n ≤ depth n) (c : ℕ) :
    Answers (fun a q => bits J a * f a q * (H q).coeff c) := by
  induction hf with
  | incoming I =>
    exact hH.answer (by omega) c (fun p => bits J p.1 * I p)
  | rest t g l hl =>
    exact hj.attach t l s H hH (by omega) g c
  | zero =>
    simp only [mul_zero, zero_mul]
    exact .zero
  | add _ _ h₁ h₂ =>
    simp only [mul_add, add_mul]
    exact h₁.add h₂

/-- It suffices to peel a public bit against each monomial in y. -/
lemma peel (t : Small n) (i : Fin n) (g : Addr n → Bit) :
    Peels n (fun a q => a i * val a t * g q.1) := by
  refine cube_induction (fun g => Peels n (fun a q => a i * val a t * g q.1))
    ?_ ?_ (peel_monomial t i) g
  · simp only [mul_zero]
    exact .zero
  · intro f g hf hg
    simp only [mul_add]
    exact .add hf hg

lemma ready (J : Finset (Fin n)) : Ready J := by
  induction J using Finset.induction_on with
  | empty => exact ready_empty n
  | @insert i J hi ih =>
    intro s H hH hs t g c
    rw [card_insert_of_notMem hi, Nat.succ_mul] at hs
    apply (ih.step (peel t i g) s H hH (by omega) c).congr
    intro a q
    simp only [bits, prod_insert hi]
    ring

/-- Start with a constant product H and the zeroth power of the public
polynomial. This leaves room for every public bit. -/
lemma separated (f g : Addr n → Bit) :
    Answers (fun a (q : Query n) => f a * g q.1) := by
  refine cube_induction (fun f => Answers (fun a (q : Query n) => f a * g q.1))
    ?_ ?_ ?_ f
  · simp only [zero_mul]
    exact .zero
  · intro f f' hf hf'
    simp only [add_mul]
    exact hf.add hf'
  · intro J
    have hc : J.card ≤ n := by simpa using J.card_le_univ
    have hs : 0 + J.card*n ≤ depth n := by
      rw [zero_add]
      exact Nat.mul_le_mul_right _ hc
    apply (ready J 0 _ (carry_one n) hs (0,0) g 0).congr
    intro a q
    simp [bits, val]

/-- Every truth table can be read with the same two lists of weights. -/
theorem retrieval (n : ℕ) (f : Addr n → Bit) :
    Answers (fun a (q : Query n) => f (a + q.1)) := by
  classical
  let δ (x y : Addr n) : Bit := if x = y then 1 else 0
  apply (Answers.sum univ
    (fun x a (q : Query n) => f (a + x) * δ x q.1)
    (fun x _ => separated (fun a => f (a + x)) (δ x))).congr
  intro a q
  simp [δ]

end PolyPIR
