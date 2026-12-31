import Dyadic.Setup
import Sequential.Digit

/-!
A carried product is evaluated at one polynomial in the hidden address.
Each new section increases the degree of the outer polynomial by at most
one. Coefficient extraction then needs just a single common list of keys.
-/

set_option autoImplicit false

namespace PolyPIR.Fast
noncomputable section

open Polynomial Finset

variable {n s : ℕ} {H : Query n → Poly}

lemma carry_one (n : ℕ) : Carries 0 (fun _ : Query n => 1) := by
  refine ⟨fun _ => ?_, fun _ => 1, fun _ => ?_, fun _ _ => ?_⟩ <;> simp

private lemma list_degree {m : ℕ} (f : Fin (m+1) → Bit) :
    (∑ j : Fin (m+1), C (f j) * X^j.val).natDegree ≤ m := by
  refine natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact Nat.le_of_lt_succ j.isLt

private lemma sec_hidden (y : Addr n) (t : Slot n) : sec y t (column y) = 0 := by
  have hb : (block y t).natDegree ≤ n := list_degree _
  have hp : (poly y).natDegree ≤ n := by simpa using poly_bound y 1
  have hbp : (poly y * block y t).natDegree ≤ 2*n := by
    rw [two_mul]
    exact natDegree_mul_le_of_le hp hb
  have hb' := as_sum_range_C_mul_X_pow' (block y t) (Nat.lt_succ_of_le hb)
  have hbp' := as_sum_range_C_mul_X_pow' (poly y * block y t) (Nat.lt_succ_of_le hbp)
  rw [sum_range] at hb' hbp'
  simp only [sec, column]
  rw [← hbp', ← hb', mul_comm (poly y), CharTwo.add_self_eq_zero]

private lemma sec_inc (a : Addr n) (q : Query n) (r : Fin n) (t : Slot n) :
    sec q.1 t (full (inc a q) r) = sec q.1 t (q.2 r).val := by
  have hadd (u v : Row n) : sec q.1 t (u + v) = sec q.1 t u + sec q.1 t v := by
    simp only [sec, Pi.add_apply, map_add, add_mul, sum_add_distrib]
    ac_rfl
  change sec q.1 t ((q.2 r).val + a r • (column q.1 + column 0) +
    a r • column 0) = _
  rw [smul_add, add_assoc, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hbit : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
  rcases hbit (a r) with h | h
  · rw [h, zero_smul, add_zero]
  · rw [h, one_smul, hadd, sec_hidden, add_zero]

private def outerSec (t : Slot n) (w : Row n) : Polynomial Poly :=
  C (∑ j : Fin (2*n+1), C (w (.inr (t, .inr j))) * X^j.val) +
    C (∑ j : Fin (n+1), C (w (.inr (t, .inl j))) * X^j.val) * X

private lemma sec_degree (y : Addr n) (t : Slot n) (w : Row n) :
    (sec y t w).natDegree ≤ 2*n := by
  unfold sec
  apply natDegree_add_le_of_degree_le (list_degree _)
  conv_rhs => rw [two_mul]
  exact natDegree_mul_le_of_le (list_degree _) (by simpa using poly_bound y 1)

lemma Carries.extend (h : Carries s H) (r : Fin n) (t : Slot n) :
    Carries (s+1) (fun q => H q * sec q.1 t (q.2 r).val) := by
  obtain ⟨hH, D, hD, hev⟩ := h
  refine ⟨fun q => ?_, fun p => D p * outerSec t (full p r), fun p => ?_, fun a q => ?_⟩
  · rw [Nat.mul_succ]
    exact natDegree_mul_le_of_le (hH q) (sec_degree _ _ _)
  · apply natDegree_mul_le_of_le (hD p)
    apply natDegree_add_le_of_degree_le
    · rw [natDegree_C]
      exact Nat.zero_le _
    · exact (natDegree_C_mul_le _ _).trans_eq natDegree_X
  · dsimp only [outerSec]
    rw [eval_mul, hev, eval_add, eval_C, eval_mul, eval_C, eval_X, ← sec_inc a q r t]
    rfl

private lemma mul_coeff_keys (A P : Poly) {m : ℕ} (h : P.natDegree < m) (c : ℕ) :
    (A * P).coeff c = ∑ b : Fin m, P.coeff b.val * (A * X ^ b.val).coeff c := by
  conv_lhs =>
    rw [mul_comm, as_sum_range_C_mul_X_pow' P h, sum_range, sum_mul, finsetSum_coeff]
  apply sum_congr rfl
  intro b _
  rw [mul_assoc, coeff_C_mul, mul_comm (X ^ b.val)]

private lemma eval_coeff_keys (D : Polynomial Poly) (P : Poly) {k m : ℕ}
    (hD : D.natDegree < k) (hP : ∀ i : Fin k, (P ^ i.val).natDegree < m)
    (c : ℕ) (u : Bit) :
    u * (D.eval P).coeff c = ∑ r : Fin k × Fin m, (P ^ r.1.val).coeff r.2.val *
        (u * (D.coeff r.1.val * X ^ r.2.val).coeff c) := by
  rw [eval_eq_sum_range' hD, sum_range, finsetSum_coeff, mul_sum, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro e _
  rw [mul_coeff_keys _ _ (hP e), mul_sum]
  apply sum_congr rfl
  intro b _
  rw [mul_left_comm]

lemma Carries.answer (h : Carries s H) (hs : s ≤ depth n) (c : ℕ)
    (I : Query n → Bit) :
    Answers (fun a q => I (inc a q) * (H q).coeff c) := by
  obtain ⟨_, D, hD, hev⟩ := h
  refine ⟨fun _ _ => 0, fun p r => I p * ((D p).coeff r.1.val * X ^ r.2.val).coeff c,
    fun a q => ?_⟩
  simp only [mul_zero, sum_const_zero, zero_add, ← hev a q, val]
  refine eval_coeff_keys _ _ (Nat.lt_succ_of_le ((hD _).trans hs)) ?_ c _
  exact fun e => Nat.lt_succ_of_le ((poly_bound q.1 e.val).trans
    (Nat.mul_le_mul_left n (Nat.le_of_lt_succ e.isLt)))

end
end PolyPIR.Fast
