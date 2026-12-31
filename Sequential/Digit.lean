import Sequential.Setup

/-!
Binary coefficients are fixed by Frobenius. Raising a polynomial to the
next power of two therefore spaces its coefficients far enough apart to
read products with coefficients of a second polynomial of lower degree.
-/

set_option autoImplicit false

namespace PolyPIR

open Polynomial Finset

variable {n : ℕ}

lemma poly_bound (z : Addr n) (e : ℕ) : (poly z ^ e).natDegree ≤ n * e := by
  have h : (poly z).natDegree ≤ n := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]
    exact i.isLt.le
  rw [natDegree_pow, mul_comm]
  exact Nat.mul_le_mul_right _ h

lemma poly_coeff (z : Addr n) (i : Fin n) : (poly z).coeff i.val = z i := by
  simp [poly, Fin.val_inj]

lemma dy_large (x : ℕ) : x < dy x := by
  by_cases hx : x = 0
  · subst x
    decide
  · exact (Nat.log2_lt hx).mp (Nat.lt_succ_self _)

lemma dy_small (x : ℕ) (h : 0 < x) : dy x ≤ 2 * x := by
  unfold dy
  rw [pow_succ]
  have hlog := Nat.log2_self_le h.ne'
  omega

lemma dy_expand (f : Poly) (x : ℕ) : f ^ dy x = expand Bit (dy x) f := by
  unfold dy
  rw [← map_iterateFrobenius_expand 2 f (x.log2 + 1)]
  ext i
  rw [coeff_map]
  have hbit : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
  rcases hbit ((expand Bit (2^(x.log2 + 1)) f).coeff i) with h | h <;> simp [h]

private lemma digit_unique {p i j a : ℕ} (hi : i < p) (hj : j < p)
    (hf : j ≤ a * p + i) (hd : p ∣ a * p + i - j) : j = i := by
  have hm := Nat.mod_eq_zero_of_dvd hd
  have he : a * p + i = (a * p + i - j) + j := by omega
  have hh := congrArg (fun u : ℕ => u % p) he
  simpa only [Nat.add_mod, Nat.mod_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt hi,
    Nat.mod_eq_of_lt hj, hm, zero_add] using hh.symm

lemma take_digit (H f : Poly) (x i j : ℕ) (hd : H.natDegree < dy x) (hj : j < dy x) :
    (H * f ^ dy x).coeff (i * dy x + j) = H.coeff j * f.coeff i := by
  have hp : 0 < dy x := Nat.zero_lt_of_lt hj
  conv_lhs =>
    rw [dy_expand, Polynomial.as_sum_range_C_mul_X_pow' _ hd, sum_range, sum_mul,
      finsetSum_coeff]
  rw [sum_eq_single (⟨j, hj⟩ : Fin (dy x))]
  · rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul, coeff_expand_mul hp]
  · intro k _ hkj
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_expand hp]
    split_ifs with hk hv
    · exact (hkj (Fin.ext (digit_unique hj k.isLt hk hv))).elim
    · rw [mul_zero]
    · rw [mul_zero]
  · simp

end PolyPIR
