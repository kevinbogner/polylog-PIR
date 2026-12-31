import Dyadic.Setup
import Sequential.Digit

/-!
The section of a block vanishes at its own column. Summing the shifted
blocks reassembles a power of the address polynomial. A geometric sum
then separates the original pad coordinates by the radix.
-/

set_option autoImplicit false

namespace PolyPIR.Fast
noncomputable section

open Polynomial Finset

variable {n : ℕ}

namespace Anchor

private lemma sec_add (y : Addr n) (t : Slot n) (u v : Row n) :
    sec y t (u + v) = sec y t u + sec y t v := by
  simp only [sec, Pi.add_apply, map_add, add_mul, sum_add_distrib]
  rw [add_add_add_comm]

private lemma sec_zero (y : Addr n) (t : Slot n) : sec y t 0 = 0 := by
  simp [sec]

private lemma reconstruct (p : Poly) (m : ℕ) (hp : p.natDegree ≤ m) :
    (∑ j : Fin (m+1), C (p.coeff j.val) * X^j.val) = p := by
  simpa only [sum_range] using (p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)).symm

private lemma sec_column (y z : Addr n) (t : Slot n) :
    sec y t (column z) = block z t * (poly z + poly y) := by
  have hb : (block z t).natDegree ≤ n := by
    refine natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]
    exact Nat.le_of_lt_succ j.isLt
  have hu : (poly z * block z t).natDegree ≤ 2*n := by
    have hz : (poly z).natDegree ≤ n := by simpa using poly_bound z 1
    rw [two_mul]
    exact natDegree_mul_le_of_le hz hb
  simp only [sec, column]
  rw [reconstruct _ _ hu, reconstruct _ _ hb, mul_add, mul_comm (poly z)]

private lemma anchor_geom (p q : Poly) (k : ℕ) :
    (∑ e : Fin (radix k), q^(radix k - 1 - e.val) * (p^e.val * (p + q))) = (p + q)^radix k := by
  calc
    _ = (∑ e ∈ range (radix k), p^e * q^(radix k - 1 - e)) * (p + q) := by
      rw [sum_mul, sum_range]
      refine sum_congr rfl fun e _ => ?_
      rw [← mul_assoc, mul_comm (q ^ _)]
    _ = p ^ radix k + q ^ radix k := by
      simpa only [CharTwo.sub_eq_add] using geom_sum₂_mul p q (radix k)
    _ = _ := (add_pow_char_pow p q 2 ((2*k*depth k).log2 + 1)).symm

private lemma block_sum (z : Addr n) (e : Fin (radix n)) :
    (∑ h : Fin (radix n+1), X^((n+1)*h.val) * block z (e,h)) = poly z ^ e.val := by
  have hd : (poly z ^ e.val).natDegree < (radix n + 1) * (n + 1) := by
    apply lt_of_le_of_lt (poly_bound z e.val)
    apply lt_of_le_of_lt (Nat.mul_le_mul_left n e.isLt.le)
    rw [Nat.mul_comm (radix n+1), Nat.succ_mul, Nat.mul_succ]
    omega
  have he := (poly z ^ e.val).as_sum_range_C_mul_X_pow' hd
  rw [sum_range, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type] at he
  refine Eq.trans ?_ he.symm
  refine sum_congr rfl fun h _ => ?_
  unfold block
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  change _ = C ((poly z ^ e.val).coeff (j.val + (n+1)*h.val)) * X^(j.val + (n+1)*h.val)
  rw [Nat.add_comm j.val, pow_add]
  ac_rfl

private def anchorWeight (y : Addr n) (t : Slot n) : Poly :=
  poly y ^ (radix n - 1 - t.1.val) * X^((n+1)*t.2.val)

private def anchorCoeff (y : Addr n) (i : Fin n) (c : ℕ) (t : Slot n) : Poly →ₗ[Bit] Bit :=
  (lcoeff Bit (i.val * radix n + c)).comp (LinearMap.mulLeft Bit (anchorWeight y t))

private lemma column_sum (y z : Addr n) :
    (∑ t : Slot n, anchorWeight y t * sec y t (column z)) =
      (poly z + poly y)^radix n := by
  rw [Fintype.sum_prod_type, ← anchor_geom (poly z) (poly y) n]
  refine sum_congr rfl fun e _ => ?_
  simp only [anchorWeight, sec_column, mul_assoc]
  rw [← mul_sum, ← block_sum z e, sum_mul]
  simp only [mul_assoc]

private lemma column_coeff (y z : Addr n) (i : Fin n) (c : ℕ) (H : Poly)
    (hd : H.natDegree < radix n) (hc : c < radix n) :
    (∑ t : Slot n, anchorCoeff y i c t (H * sec y t (column z))) =
      H.coeff c * (z i + y i) := by
  simp only [anchorCoeff, LinearMap.comp_apply, LinearMap.mulLeft_apply, lcoeff_apply]
  rw [← finsetSum_coeff]
  simp_rw [mul_left_comm (anchorWeight y _) H]
  rw [← mul_sum, column_sum]
  have h := take_digit H (poly z + poly y) (2*n*depth n) i.val c hd hc
  rw [coeff_add, poly_coeff, poly_coeff] at h
  exact h

private lemma pad_coeff (y : Addr n) (i : Fin n) (c : ℕ) (H : Poly)
    (hd : H.natDegree < radix n) (hc : c < radix n)
    (w : Row n) (hw : w ∈ padSpace n) :
    (∑ t : Slot n, anchorCoeff y i c t (H * sec y t w)) =
      H.coeff c * w (.inl (some i)) := by
  unfold padSpace at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨z, rfl⟩ := hw
    simp only [sec_add, mul_add, map_add, sum_add_distrib, column_coeff y _ i c H hd hc,
      Pi.add_apply, column, coord, Pi.zero_apply, zero_add]
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, mul_zero, add_zero]
  | zero => simp [sec_zero]
  | add u v _ _ hu hv =>
    simp only [sec_add, mul_add, map_add, sum_add_distrib, hu, hv, Pi.add_apply]
  | smul a u _ hu =>
    have hbit : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
    rcases hbit a with rfl | rfl
    · simp [sec_zero]
    · simpa using hu

end Anchor

/-- The projections work for every polynomial H below the radix, so H
need not be independent of w. -/
lemma anchor (y : Addr n) (i : Fin n) (c : ℕ) :
    ∃ φ : Slot n → Poly →ₗ[Bit] Bit, ∀ H : Poly, H.natDegree < radix n → ∀ w : Pad n,
      H.coeff c * w.val (.inl (some i)) = ∑ t, φ t (H * sec y t w.val) := by
  by_cases hc : c < radix n
  · exact ⟨Anchor.anchorCoeff y i c, fun H hd w =>
      (Anchor.pad_coeff y i c H hd hc w.val w.property).symm⟩
  · refine ⟨fun _ => 0, fun H hd w => ?_⟩
    simp [coeff_eq_zero_of_natDegree_lt (hd.trans_le (le_of_not_gt hc))]

end
end PolyPIR.Fast
