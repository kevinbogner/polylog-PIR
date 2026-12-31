import Sequential.Setup
import Sequential.Digit

/-!
The client tape and the two queries use the same finite type. Each incoming
record is obtained by a permutation of this type. We count the tape through
the dimension of the pad space, then include both queries and both answers.
-/

set_option autoImplicit false

namespace PolyPIR

namespace Size
noncomputable section

variable {n : ℕ}

def translateBank {U : Type} [AddGroup U]
    (i : Addr n) (shift : Addr n → U) : Equiv.Perm (Addr n × U) where
  toFun p := (i + p.1, p.2 + shift p.1)
  invFun q := (-i + q.1, q.2 - shift (-i + q.1))
  left_inv := by rintro ⟨y, B⟩; simp
  right_inv := by rintro ⟨a, C⟩; simp

def queryBits (n : ℕ) := n + Fintype.card (Large n) * Module.finrank Bit (Pad n)

lemma query_card (n : ℕ) : Fintype.card (Query n) = 2^queryBits n := by
  unfold queryBits
  rw [← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_fun, Nat.card_fin,
    Nat.card_fun, Module.natCard_eq_pow_finrank (K := Bit) (V := Pad n),
    Nat.card_zmod, Nat.card_eq_fintype_card, ← pow_mul, ← pow_add, Nat.mul_comm]

private lemma rectangle_bound (hn : 1 ≤ n) {e d c : ℕ} (h : e ≤ c * n ^ d) :
    (e+1)*(n*e+1) ≤ (c+1)^2 * n^(2*d+1) := by
  have he : e+1 ≤ (c+1)*n^d := by
    rw [add_mul, one_mul]
    exact Nat.add_le_add h (Nat.one_le_pow _ _ hn)
  have hf : n*e+1 ≤ (c+1)*n^(d+1) := by
    rw [add_mul, one_mul]
    refine Nat.add_le_add ?_ (Nat.one_le_pow _ _ hn)
    exact (Nat.mul_le_mul_left n h).trans_eq (by ring)
  exact (Nat.mul_le_mul he hf).trans_eq (by ring)

private lemma key_bound (hn : 1 ≤ n) {e d c : ℕ} (h : e ≤ c * n ^ d) :
    Fintype.card (Key n e) ≤ (c+1)^2 * n^(2*d+1) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact rectangle_bound hn h

private lemma large_bound (hn : 1 ≤ n) : Fintype.card (Large n) ≤ 16*n^5 := by
  have hn2 : n ≤ n^2 := by simpa using Nat.pow_le_pow_right hn (show 1 ≤ 2 by decide)
  have hc : cap n ≤ 3*n^2 := by
    have h := dy_small (n*n) (Nat.mul_pos hn hn)
    rw [← sq] at h
    unfold cap
    rw [← sq]
    omega
  exact key_bound hn hc

private lemma pad_bound (hn : 1 ≤ n) : Module.finrank Bit (Pad n) ≤ 18*n^8 := by
  have hr : radix n ≤ 2*n^3 :=
    (dy_small (n * depth n) (Nat.mul_pos hn (Nat.mul_pos hn hn))).trans_eq
      (by unfold depth; ring)
  refine (padSpace n).finrank_le.trans ?_
  rw [Module.finrank_fintype_fun_eq_card]
  simp only [Feat, Slot, Fintype.card_sum, Fintype.card_option, Fintype.card_fin,
    Fintype.card_prod]
  calc
    _ = (n+1)*(radix n*(n*radix n+1)+1) := by ring
    _ ≤ (n+1)*((radix n+1)*(n*radix n+1)) := by
      apply Nat.mul_le_mul_left
      rw [add_mul, one_mul]
      omega
    _ ≤ 2*n * ((2+1)^2 * n^(2*3+1)) :=
      Nat.mul_le_mul (by omega) (rectangle_bound hn hr)
    _ = _ := by ring

lemma cost_bound (hn : 2 ≤ n) :
    2*queryBits n + Fintype.card (Small n) + Fintype.card (Last n) ≤ 586*n^13 := by
  have hp : 1 ≤ n := by omega
  have hs : Fintype.card (Small n) ≤ 4*n^3 :=
    key_bound hp (show n ≤ 1*n^1 by simp)
  have hl : Fintype.card (Last n) ≤ 4*n^5 :=
    key_bound hp (show depth n ≤ 1*n^2 by simp [depth, sq])
  have hb : Fintype.card (Large n) * Module.finrank Bit (Pad n) ≤ 288*n^13 :=
    (Nat.mul_le_mul (large_bound hp) (pad_bound hp)).trans_eq (by ring)
  have h1 : n ≤ n^13 := by simpa using Nat.pow_le_pow_right hp (show 1 ≤ 13 by decide)
  have h3 := Nat.pow_le_pow_right hp (show 3 ≤ 13 by decide)
  have h5 := Nat.pow_le_pow_right hp (show 5 ≤ 13 by decide)
  unfold queryBits
  omega

end
end Size

theorem sizes : ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n → ∃ q : ℕ, Fintype.card (Query n) = 2^q ∧
    2*q + Fintype.card (Small n) + Fintype.card (Last n) ≤ C*n^13 :=
  ⟨586, fun n hn => ⟨Size.queryBits n, Size.query_card n, Size.cost_bound hn⟩⟩

theorem query_perm {n : ℕ} (i : Addr n) :
    ∃ T : Equiv.Perm (Query n), ∀ q, T q = inc (i + q.1) q :=
  ⟨Size.translateBank i (fun y r => val (i+y) r • offset y), fun _ => rfl⟩

end PolyPIR
