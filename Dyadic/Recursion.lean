import Dyadic.Rounds
import Dyadic.Attach
import Dyadic.Group
import Dyadic.Schedule

/-!
Run the grouped reduction with one budget for the public factors and
another for the length of the carried product. The reduction depth
bounds a branch of the computation. There is only one pair of queries.
-/

set_option autoImplicit false

namespace PolyPIR.Fast
open Polynomial Finset

variable {n : ℕ}

private lemma handle_terms {p w r : ℕ} {f : Expr n}
    (h : Terms n p w (2*n) f)
    (ih : ∀ l : List (Factor n), l.length ≤ p → cost l ≤ w → Ready l r)
    (s : ℕ) (H : Query n → Poly) (hH : Carries s H)
    (hs : s + 2*n*(r+1) ≤ depth n) (c : ℕ) :
    Answers (fun a q => f a q * (H q).coeff c) := by
  induction h with
  | zero =>
    simp only [zero_mul]
    exact .zero
  | add _ _ h₁ h₂ =>
    simp only [add_mul]
    exact h₁.add h₂
  | term l g b hl hw hb =>
    rw [Nat.mul_succ] at hs
    apply ((ih l hl hw).attach b s H hH (by omega) g c).congr
    intro a q
    simp only [mul_assoc]

lemma ready (hn : 2 ≤ n) (r : ℕ) (l : List (Factor n))
    (hl : l.length ≤ n) (hw : Fits n r (cost l)) : Ready l r := by
  induction r generalizing l with
  | zero =>
    apply Terminal.ready
    by_contra ht
    have := cost_pos ht
    simp only [Fits, pow_zero, mul_one] at hw
    omega
  | succ r ih =>
    rcases plan hn l with ht | ⟨g, ⟨P⟩⟩
    · exact ht.ready _
    intro s H hH hs f c
    obtain ⟨I, hI⟩ := grouped P hl f
    have hrest := handle_terms hI
      (fun l' hl' hw' => ih l' (hl'.trans hl) (hw.step hw')) s H hH hs c
    apply (hrest.add (hH.answer (by omega) c I)).congr
    intro a q
    rw [add_mul, add_assoc, CharTwo.add_self_eq_zero, add_zero]

private lemma factors (hn : 2 ≤ n) (S : Finset (Fin n)) :
    ∃ l : List (Factor n), l.length ≤ n ∧ ∀ a, piece l a = ∏ j ∈ S, a j := by
  have hc : 1 ≤ cap n :=
    (show 1 ≤ 4*n by omega).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos (gap n)))
  have hb : n ≤ n*cap n := Nat.le_mul_of_pos_right _ hc
  let t (j : Fin n) : Factor n :=
    (⟨1, Nat.lt_succ_of_le hc⟩, ⟨j.val, by omega⟩)
  have he (a : Addr n) (j : Fin n) : val a (t j) = a j := by
    simp only [val, t, pow_one, poly_coeff]
  refine ⟨S.toList.map t, ?_, fun a => ?_⟩
  · simpa using S.card_le_univ
  · simp only [piece, List.map_map, Function.comp_def, he, Finset.prod_map_toList]

lemma separated (hn : 2 ≤ n) (f g : Addr n → Bit) :
    Answers (fun a (q : Query n) => f a * g q.1) := by
  refine cube_induction (fun h => Answers (fun a (q : Query n) => h a * g q.1))
    ?_ ?_ ?_ f
  · simp only [zero_mul]
    exact .zero
  · intro u v hu hv
    simp only [add_mul]
    exact hu.add hv
  · intro S
    obtain ⟨l, hl, he⟩ := factors hn S
    have hw := (cost_bound l).trans (Nat.mul_le_mul_left _ hl)
    apply (ready hn (rounds n) l hl (Fits.start hw) 0 _ (carry_one n)
      (by simp [depth]) g 0).congr
    intro a q
    simp [he]

/-- Every truth table can be read with the same two lists of weights. -/
theorem retrieval (n : ℕ) (hn : 2 ≤ n) (f : Addr n → Bit) :
    Answers (fun a (q : Query n) => f (a + q.1)) := by
  classical
  let δ (x y : Addr n) : Bit := if x = y then 1 else 0
  apply (Answers.sum univ
    (fun x a (q : Query n) => f (a + x) * δ x q.1)
    (fun x _ => separated hn (fun a => f (a + x)) (δ x))).congr
  intro a q
  simp [δ]

end PolyPIR.Fast
