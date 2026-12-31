import Dyadic.Setup
import Sequential.Digit

/-!
Query size and the complete communication cost. The logarithm in the
public exponent cap contributes a constant factor to the number of
binary digits in n. The number of independent coordinates in each pad
is at most the number of raw features.
-/

set_option autoImplicit false

namespace PolyPIR.Fast
namespace Size
noncomputable section

variable {n : ℕ}

def translateBank {U : Type} [AddGroup U]
    (i : Addr n) (shift : Addr n → U) : Equiv.Perm (Addr n × U) where
  toFun p := (i + p.1, p.2 + shift p.1)
  invFun q := (-i + q.1, q.2 - shift (-i + q.1))
  left_inv := by rintro ⟨y, B⟩; simp
  right_inv := by rintro ⟨a, C⟩; simp

lemma public_digits (hn : 1 ≤ n) :
    J n ≤ 9 * (n.log2+1) := by
  unfold J cap gap low
  rw [Nat.mul_comm n (4*n)]
  have hd : dy (4*n*n)+1 ≤ 9*n^2 := by
    have h := dy_small (4*n*n) (by positivity)
    have h2 := Nat.one_le_pow 2 n hn
    nlinarith only [h, h2]
  have hc : 4*n*(dy (4*n*n)+1) ≤ 36*n^3 :=
    (Nat.mul_le_mul_left (4*n) hd).trans_eq (by ring)
  have he : 4*n*(dy (4*n*n)+1) < 2^(6+(n.log2+1)*3) := by
    rw [pow_add, pow_mul]
    refine hc.trans_lt ?_
    have h1 : n ≤ 2^(n.log2+1) := (dy_large n).le
    exact (Nat.mul_lt_mul_of_pos_right (show 36 < 2^6 by decide)
      (by positivity : 0 < n^3)).trans_le
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _))
  have hl := (Nat.log2_lt (by positivity : 4*n*(dy (4*n*n)+1) ≠ 0)).mpr he
  omega

lemma add_one_bound {m c x : ℕ} (hm : 0 < m) (h : x ≤ c*m) :
    x+1 ≤ (c+1)*m := by
  rw [add_mul, one_mul]
  exact Nat.add_le_add h hm

lemma key_bound (hn : 1 ≤ n) {e c : ℕ} (he : e ≤ c * n * (n.log2+1)^2) :
    Fintype.card (Key n e) ≤ (c+1)^2 * n^3 * (n.log2+1)^4 := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have h₁ : e ≤ c*(n*(n.log2+1)^2) := he.trans_eq (by ring)
  have h₂ : n*e ≤ c*(n^2*(n.log2+1)^2) :=
    (Nat.mul_le_mul_left _ he).trans_eq (by ring)
  exact (Nat.mul_le_mul (add_one_bound (by positivity) h₁)
    (add_one_bound (by positivity) h₂)).trans_eq (by ring)

def D : ℕ := 144 * 9^2
def R : ℕ := 4*D+1
def P : ℕ := 2+R^2*5
def Q : ℕ := P+1

lemma depth_bound (hn : 1 ≤ n) : depth n ≤ D*n*(n.log2+1)^2 := by
  unfold depth rounds
  have hj := public_digits hn
  calc
    _ ≤ 2*n*((18*(9*(n.log2+1)))*(4*(9*(n.log2+1)))) := by gcongr
    _ = _ := by unfold D; ring

lemma radix_bound (hn : 1 ≤ n) : radix n+1 ≤ R*(n^2*(n.log2+1)^2) := by
  apply add_one_bound (by positivity)
  have hd : 0 < depth n := by unfold depth rounds J; positivity
  exact ((dy_small _ (by positivity : 0 < 2*n*depth n)).trans
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (2*n) (depth_bound hn)))).trans_eq (by ring)

lemma pad_bound (hn : 1 ≤ n) : Module.finrank Bit (Pad n) ≤ P*n^5*(n.log2+1)^4 := by
  refine (padSpace n).finrank_le.trans ?_
  rw [Module.finrank_fintype_fun_eq_card]
  simp only [Feat, Slot, Fintype.card_sum, Fintype.card_option, Fintype.card_fin,
    Fintype.card_prod]
  have hr := radix_bound hn
  have hr' := (Nat.le_succ (radix n)).trans hr
  have h₅ : n ≤ n^5 := by simpa using Nat.pow_le_pow_right hn (show 1 ≤ 5 by decide)
  have hlog : 1 ≤ (n.log2+1)^4 := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ 2*n^5*(n.log2+1)^4 +
        (R*(n^2*(n.log2+1)^2))*(R*(n^2*(n.log2+1)^2))*(5*n) :=
      Nat.add_le_add (by
        exact (show n+1 ≤ 2*n^5 by omega).trans
          (Nat.le_mul_of_pos_right _ hlog))
        (Nat.mul_le_mul (Nat.mul_le_mul hr' hr) (by omega))
    _ = _ := by unfold P; ring

def queryBits (n : ℕ) := n + Module.finrank Bit (Pad n) * n

lemma query_card (n : ℕ) : Fintype.card (Query n) = 2^queryBits n := by
  unfold queryBits
  rw [← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_fun, Nat.card_fin,
    Nat.card_fun, Nat.card_fin, Module.natCard_eq_pow_finrank (K := Bit) (V := Pad n),
    Nat.card_zmod, ← pow_mul, ← pow_add]

lemma query_bound (hn : 1 ≤ n) : queryBits n ≤ Q*n^6*(n.log2+1)^4 := by
  have h₆ : n ≤ n^6 := by simpa using Nat.pow_le_pow_right hn (show 1 ≤ 6 by decide)
  have hlog : 1 ≤ (n.log2+1)^4 := Nat.one_le_pow _ _ (by omega)
  exact (Nat.add_le_add (h₆.trans (Nat.le_mul_of_pos_right _ hlog))
    (Nat.mul_le_mul_right n (pad_bound hn))).trans_eq (by unfold Q; ring)

def C₀ : ℕ := 2*Q+25+(D+1)^2

lemma cost_bound (hn : 2 ≤ n) : 2*queryBits n + Fintype.card (Small n)
    + Fintype.card (Last n) ≤ C₀*n^6*(n.log2+1)^4 := by
  have hp : 1 ≤ n := by omega
  have hlog : 1 ≤ (n.log2+1)^2 := Nat.one_le_pow _ _ (by omega)
  have hlo : low n ≤ 4*n*(n.log2+1)^2 := Nat.le_mul_of_pos_right _ hlog
  have h₃ : n^3 ≤ n^6 := Nat.pow_le_pow_right hp (by decide)
  have h₁ := (key_bound hp hlo).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₃))
  have h₂ := (key_bound hp (depth_bound hp)).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₃))
  exact (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left 2 (query_bound hp)) h₁) h₂).trans_eq (by unfold C₀; ring)

lemma first_reply (hn : 1 ≤ n) : Fintype.card (Small n) ≤ C₀*n^3 := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have h₁ : low n + 1 ≤ 5*n := add_one_bound hn (le_refl (4*n))
  have h₂ : n*low n + 1 ≤ 5*n^2 :=
    add_one_bound (by positivity) (show n*low n ≤ 4*n^2 by unfold low; exact le_of_eq (by ring))
  calc
    _ ≤ 5*n * (5*n^2) := Nat.mul_le_mul h₁ h₂
    _ = 25*n^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by unfold C₀; omega)

lemma second_reply (hn : 1 ≤ n) :
    Fintype.card (Last n) ≤ C₀*n^3*(n.log2+1)^4 :=
  (key_bound hn (depth_bound hn)).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold C₀; omega)))

end
end Size

theorem sizes : ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n → ∃ q : ℕ, Fintype.card (Query n) = 2^q ∧
    2*q + Fintype.card (Small n) + Fintype.card (Last n) ≤ C*n^6*(n.log2+1)^4 ∧
    Fintype.card (Small n) ≤ C*n^3 ∧ Fintype.card (Last n) ≤ C*n^3*(n.log2+1)^4 :=
  ⟨Size.C₀, fun n hn => ⟨Size.queryBits n, Size.query_card n, Size.cost_bound hn,
    Size.first_reply (by omega), Size.second_reply (by omega)⟩⟩

theorem query_perm {n : ℕ} (i : Addr n) :
    ∃ T : Equiv.Perm (Query n), ∀ q, T q = inc (i + q.1) q :=
  ⟨Size.translateBank i (fun y r => (i+y) r • offset y), fun _ => rfl⟩

end PolyPIR.Fast
