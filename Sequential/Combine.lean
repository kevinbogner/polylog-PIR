import Sequential.Digit

/-!
Addition of responses uses the same lists of client weights. An arbitrary
linear reading of H can be expanded against its coefficients. In particular
the choice of linear reading may depend on the whole first share y.
-/

set_option autoImplicit false

namespace PolyPIR
open Polynomial Finset

variable {n : ℕ}

lemma Answers.zero : Answers (fun (_ : Addr n) _ => 0) :=
  ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => by simp⟩

lemma Answers.add {f g : Expr n} (hf : Answers f) (hg : Answers g) :
    Answers (fun a q => f a q + g a q) := by
  obtain ⟨F, G, h⟩ := hf
  obtain ⟨F', G', h'⟩ := hg
  refine ⟨fun q j => F q j + F' q j, fun q j => G q j + G' q j, fun a q => ?_⟩
  simp only [h, h', mul_add, sum_add_distrib]
  exact add_add_add_comm _ _ _ _

lemma Answers.sum {ι : Type} (s : Finset ι) (f : ι → Expr n)
    (h : ∀ i ∈ s, Answers (f i)) : Answers (fun a q => ∑ i ∈ s, f i a q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (Answers.zero (n := n))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma Answers.congr {f g : Expr n} (hf : Answers f) (h : ∀ a q, f a q = g a q) :
    Answers g := (funext fun a => funext (h a) : f = g) ▸ hf

lemma Answers.old (t : Small n) (F : Query n → Bit) :
    Answers (fun a q => val a t * F q) := by
  refine ⟨fun q j => if t = j then F q else 0, fun _ _ => 0, fun a q => ?_⟩
  simp [mul_ite]

lemma reading (P : Poly) (d : ℕ) (h : P.natDegree ≤ d) (φ : Poly →ₗ[Bit] Bit) :
    φ P = ∑ j ∈ range (d+1), P.coeff j * φ (X^j) := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le h)]
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

/-- The remaining raw public multipliers. -/
noncomputable def bits (J : Finset (Fin n)) (a : Addr n) : Bit := ∏ j ∈ J, a j

/-- After reserving n slots for every remaining public bit, all products of
at most the unused number of slots admit the same two lists of answers. -/
def Ready (J : Finset (Fin n)) : Prop :=
  ∀ (s : ℕ) (H : Query n → Poly), Carries s H → s + J.card*n ≤ depth n →
    ∀ (t : Small n) (g : Addr n → Bit) (c : ℕ),
      Answers (fun a q => bits J a * (val a t * g q.1) * (H q).coeff c)

lemma ready_empty (n : ℕ) : Ready (∅ : Finset (Fin n)) := by
  intro _ H _ _ t g c
  apply (Answers.old t (fun q => g q.1 * (H q).coeff c)).congr
  intro a q
  simp [bits, mul_assoc]

/-- Every linear reading of a bounded-degree product is a sum of coefficient
readings. Dependence on the first share is absorbed into the function g. -/
lemma all_readings (J : Finset (Fin n)) (l : List (Pick n)) (t : Small n)
    (H : Query n → Poly) (d : ℕ) (hd : ∀ q, (H q).natDegree ≤ d)
    (h : ∀ (g : Addr n → Bit) (c : ℕ),
        Answers (fun a q => bits J a * (val a t * g q.1 * pads q l) * (H q).coeff c))
    (g : Addr n → Bit) (φ : Addr n → Poly →ₗ[Bit] Bit) :
    Answers (fun a q => bits J a * (val a t * g q.1 * pads q l) * φ q.1 (H q)) := by
  apply (Answers.sum (range (d+1))
    (fun j a q => bits J a * (val a t * (g q.1 * φ q.1 (X^j)) * pads q l) *
        (H q).coeff j)
    (fun j _ => h (fun y => g y * φ y (X^j)) j)).congr
  intro a q
  rw [reading _ _ (hd q), mul_sum]
  exact sum_congr rfl fun j _ => by ring

end PolyPIR
