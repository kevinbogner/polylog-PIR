import Dyadic.Setup

/-!
A branch that has r reductions left can start at any integer weight w
with w (b-1)^r < b^r, where b = 18 J. A block of b reductions halves
the weight. These integer inequalities avoid rounding at the last step.
-/

set_option autoImplicit false

namespace PolyPIR.Fast

variable {n w v r : ℕ}

def Fits (n r w : ℕ) : Prop :=
  w * (18 * J n - 1)^r < (18 * J n)^r

private lemma half (a : ℕ) : 2 * a^(a+1) ≤ (a+1)^(a+1) := by
  have h (k : ℕ) : (a+k)*a^k ≤ a*(a+1)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, ← mul_assoc a]
      refine le_trans ?_ (Nat.mul_le_mul_right (a+1) ih)
      nlinarith only [Nat.zero_le (k*a^k)]
  calc
    _ = (a+a)*a^a := by rw [pow_succ]; ring
    _ ≤ a*(a+1)^a := h a
    _ ≤ (a+1)^(a+1) := by rw [pow_succ, mul_comm]; gcongr; omega

private lemma initial {j : ℕ} (hj : 1 ≤ j) (hn' : n < 2 ^ j)
    (hw : w ≤ 3*j*n) :
    w * (18*j-1)^((18*j)*(4*j)) < (18*j)^((18*j)*(4*j)) := by
  let b := 18*j
  have hb : 1 < b := by unfold b; omega
  have hj' : j < 2 ^ j := Nat.lt_two_pow_self
  have h3 : 3 ≤ 2 ^ (2*j) :=
    (show 3 ≤ 2^2 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hw' : w < 2 ^ (4*j) := by
    refine hw.trans_lt ?_
    rw [show 4*j = 2*j + j + j by omega, pow_add, pow_add]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul h3 hj'.le))
      (Nat.mul_lt_mul_of_pos_left hn' (by positivity))
  have hh : 2 * (b-1)^b ≤ b^b := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ b)] using half (b-1)

  rw [pow_mul _ (18*j) (4*j), pow_mul (18*j) (18*j) (4*j)]
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_left hh (4*j))
  rw [mul_pow]
  exact Nat.mul_lt_mul_of_pos_right hw' (by
    have hb' : 0 < b-1 := by omega
    positivity)

lemma Fits.start (hw : w ≤ 3 * J n * n) : Fits n (rounds n) w := by
  have hc : n ≤ cap n :=
    (show n ≤ 4*n by omega).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos (gap n)))
  exact initial (Nat.succ_pos _) (hc.trans_lt (dy_large (cap n))) hw

lemma Fits.step (h : Fits n (r+1) w) (hv : v ≤ budget n w) : Fits n r v := by
  let b := 18 * J n
  have hj : 1 ≤ J n := Nat.succ_pos _
  have hb : 0 < b := by unfold b; omega
  have hdrop : v*b ≤ w*(b-1) := by
    change v ≤ w - (w+b-1)/b at hv
    have hc := Nat.mod_add_div (w+b-1) b
    have hm := Nat.mod_lt (w+b-1) hb
    by_cases hz : (w+b-1)/b ≤ w
    · have hsum := Nat.mul_le_mul_left b (show v+(w+b-1)/b ≤ w by omega)
      rw [mul_add] at hsum
      rw [Nat.mul_sub, mul_one, mul_comm v, mul_comm w b]
      omega
    · rw [show v = 0 by omega, zero_mul]
      exact Nat.zero_le _
  change w*(b-1)^(r+1) < b^(r+1) at h
  rw [pow_succ, pow_succ] at h
  apply Nat.lt_of_mul_lt_mul_right (a := b)
  calc
    v*(b-1)^r*b = v*b*(b-1)^r := by ring
    _ ≤ w*(b-1)*(b-1)^r := Nat.mul_le_mul_right _ hdrop
    _ = w*((b-1)^r*(b-1)) := by ring
    _ < b^r*b := h

end PolyPIR.Fast
