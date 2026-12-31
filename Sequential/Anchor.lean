import Sequential.Digit

/-!
Recover an original pad bit through a section at a prescribed address.
A geometric sum combines the sections into a single Frobenius power.
Taking one coefficient then works for an arbitrary polynomial H of
degree below the radix, even if H uses the same pad.
-/

set_option autoImplicit false

namespace PolyPIR
noncomputable section

open Polynomial Finset

variable {n : ℕ}

namespace Anchor

private lemma anchor_geom (p q : Poly) (k : ℕ) :
    (∑ e : Fin (radix k), q^(radix k - 1 - e.val) * (p^e.val * (p + q))) = (p + q)^radix k := by
  calc
    _ = (∑ e ∈ range (radix k), p^e * q^(radix k - 1 - e)) * (p + q) := by
      rw [sum_mul, sum_range]
      refine sum_congr rfl fun e _ => ?_
      rw [← mul_assoc, mul_comm (q ^ _)]
    _ = p ^ radix k + q ^ radix k := by
      simpa only [CharTwo.sub_eq_add] using geom_sum₂_mul p q (radix k)
    _ = _ := (add_pow_char_pow p q 2 ((k * depth k).log2 + 1)).symm

private lemma anchor_terms (p t : Poly) (b e : ℕ)
    (hp : (p ^ e).natDegree < b) :
    (∑ l : Fin b, X ^ l.val * (C ((p^e).coeff l.val) * t)) = p^e * t := by
  have he := (p ^ e).as_sum_range_C_mul_X_pow' hp
  rw [sum_range] at he
  conv_rhs => rw [he, sum_mul]
  refine sum_congr rfl fun l _ => ?_
  rw [← mul_assoc, mul_comm (X ^ _)]

private def anchorWeight (y : Addr n) (t : Slot n) : Poly :=
  poly y ^ (radix n - 1 - t.1.val) * X^t.2.val

private def anchorCoeff (y : Addr n) (i : Fin n) (c : ℕ) (t : Slot n) : Poly →ₗ[Bit] Bit :=
  (lcoeff Bit (i.val * radix n + c)).comp (LinearMap.mulLeft Bit (anchorWeight y t))

private lemma sec_add (y : Addr n) (t : Slot n) (u v : Row n) :
    sec y t (u + v) = sec y t u + sec y t v := by
  simp only [sec, poly, Pi.add_apply, map_add, add_mul, sum_add_distrib]
  rw [add_add_add_comm]

private lemma sec_zero (y : Addr n) (t : Slot n) : sec y t 0 = 0 := by
  simp [sec, poly]

private lemma sec_column (y z : Addr n) (t : Slot n) :
    sec y t (column z) =
      C ((poly z ^ t.1.val).coeff t.2.val) * (poly z + poly y) := by
  simp only [sec, column, coord, mul_one, mul_add]
  congr 1
  unfold poly
  simp only [map_mul, mul_sum, mul_assoc]

private lemma column_sum (y z : Addr n) :
    (∑ t : Slot n, anchorWeight y t * sec y t (column z)) =
      (poly z + poly y)^radix n := by
  rw [Fintype.sum_prod_type, ← anchor_geom (poly z) (poly y) n]
  refine sum_congr rfl fun e _ => ?_
  have hdeg : (poly z ^ e.val).natDegree < n * radix n + 1 :=
    Nat.lt_succ_of_le ((poly_bound z e.val).trans (Nat.mul_le_mul_left n e.isLt.le))
  simp only [anchorWeight, sec_column, mul_assoc]
  rw [← mul_sum, anchor_terms _ _ _ _ hdeg]

private lemma column_coeff (y z : Addr n) (i : Fin n) (c : ℕ) (H : Poly)
    (hd : H.natDegree < radix n) (hc : c < radix n) :
    (∑ t : Slot n, anchorCoeff y i c t (H * sec y t (column z))) =
      H.coeff c * (z i + y i) := by
  simp only [anchorCoeff, LinearMap.comp_apply, LinearMap.mulLeft_apply, lcoeff_apply]
  rw [← finsetSum_coeff]
  simp_rw [mul_left_comm (anchorWeight y _) H]
  rw [← mul_sum, column_sum]
  have h := take_digit H (poly z + poly y) (n * depth n) i.val c hd hc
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
end PolyPIR
