import Statement

/-!
Select one inner query using each bit of the outer decoding weight.
The second server knows all the inner targets and can add its local
contributions into one bit.
-/

set_option autoImplicit false

namespace OneBitPIR
namespace Compose

noncomputable section

variable {X R L K S A B : Type}

/-- From the first server's inner query recover the seed sent to the
second server. The permutation U is indexed by the inner target. -/
def seed (U : Equiv.Perm S) (v : Bit) : Equiv.Perm S :=
  if v = 0 then Equiv.refl S else U.symm

/-- Apply the outer permutation and then undo each selected inner
permutation. This is a permutation on the entire tape. -/
def pair (T : Equiv.Perm R) (U : R → Equiv.Perm S) (v : R → K → Bit) :
    Equiv.Perm (R × (K → S)) where
  toFun r := (T r.1, fun j => seed (U (T r.1)) (v r.1 j) (r.2 j))
  invFun r := (T.symm r.1, fun j => (seed (U r.1) (v (T.symm r.1) j)).symm (r.2 j))
  left_inv := by rintro ⟨r, p⟩; simp
  right_inv := by rintro ⟨r, p⟩; simp

/-- Only one of the first server's two answer blocks is used. At weight
zero it cancels the second server's bit. At weight one the two
contributions are precisely the inner decoding formula. -/
lemma gate [Fintype A] [Fintype B] (U : Equiv.Perm S)
    (F : S → A → Bit) (G : S → B → Bit) (u : S → A → Bit) (w : S → B → Bit)
    (d : Bit) (h : ∀ s, (∑ a, u (U s) a * F s a) + (∑ b, w s b * G (U s) b) = d)
    (v : Bit) (p : S) :
    ((∑ a, u (U (seed U v p)) a * ((1+v) * F p a)) +
      (∑ b, w (seed U v p) b * (v * G p b))) +
      (∑ a, u (U (seed U v p)) a * F (seed U v p) a) = v * d := by
  have cases : ∀ z : Bit, z = 0 ∨ z = 1 := by decide
  rcases cases v with rfl | rfl
  · simp [seed, CharTwo.add_self_eq_zero]
  · simpa [seed, CharTwo.add_self_eq_zero, add_comm] using h (U.symm p)

abbrev Read (X J : Type) := (X → Bit) →ₗ[Bit] (J → Bit)

/-- The virtual database at j consists of the j-th answer bit at every
possible second query of the outer protocol. -/
def table (G : R → Read X K) (j : K) : Read X R :=
  LinearMap.pi fun r => (LinearMap.proj j).comp (G r)

/-- First server response. Keep the original first answer and one
zero-padded pair of inner answers per outer second-answer coordinate. -/
def first (F : R → Read X L) (G : R → Read X K) (v : R → K → Bit)
    (F' : S → Read R A) (G' : S → Read R B)
    (r : R × (K → S)) : Read X (L ⊕ K × (A ⊕ B)) :=
  LinearMap.pi fun i => match i with
    | .inl l => (LinearMap.proj l).comp (F r.1)
    | .inr (j, .inl a) => (1 + v r.1 j) •
        ((LinearMap.proj a).comp ((F' (r.2 j)).comp (table G j)))
    | .inr (j, .inr b) => v r.1 j •
        ((LinearMap.proj b).comp ((G' (r.2 j)).comp (table G j)))

/-- Every weight used on the first answer depends on the second query alone. -/
def weight (u : R → L → Bit) (U : R → Equiv.Perm S)
    (u' : S → A → Bit) (w' : S → B → Bit) (s : R × (K → S)) :
    L ⊕ K × (A ⊕ B) → Bit
  | .inl l => u s.1 l
  | .inr (j, .inl a) => u' (U s.1 (s.2 j)) a
  | .inr (j, .inr b) => w' (s.2 j) b

/-- The second server can form each missing inner query from the given
inner seed and the common inner target. It returns one sum. -/
def second [Fintype K] [Fintype A] (G : R → Read X K)
    (U : R → Equiv.Perm S) (F' : S → Read R A) (u' : S → A → Bit)
    (s : R × (K → S)) : (X → Bit) →ₗ[Bit] Bit :=
  ∑ j : K, ∑ a : A, u' (U s.1 (s.2 j)) a •
      ((LinearMap.proj a).comp ((F' (s.2 j)).comp (table G j)))

/-- Black-box composition. The inner database is indexed by the outer
query type R. Both protocols have binary linear answers. -/
theorem one_bit [Fintype R] [Fintype L] [Fintype K] {q p h m : ℕ}
    (T : X → Equiv.Perm R) (F : R → Read X L) (G : R → Read X K)
    (u : R → L → Bit) (v : R → K → Bit)
    (hq : Fintype.card R = 2^q)
    (outer : ∀ i r db,
      (∑ j, u (T i r) j * F r db j) + (∑ j, v r j * G (T i r) db j) = db i)
    (inner : PolyPIR.Protocol R p h m) :
    Protocol X (q + Fintype.card K * p)
      (Fintype.card L + Fintype.card K * (h + m)) := by
  classical
  obtain ⟨S, A, B, _, _, _, U, F', G', u', w', hp, ha, hb, hi⟩ := inner
  refine ⟨R × (K → S), L ⊕ K × (A ⊕ B), inferInstance, inferInstance,
    fun i => pair (T i) U v, first F G v F' G', second G U F' u',
    weight u U u' w', ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fun, hq, hp, ← pow_mul, Nat.mul_comm p, pow_add]
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_sum, ha, hb]
  intro i r db
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, weight, pair, Equiv.coe_fn_mk,
    first, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.smul_apply, smul_eq_mul, second, LinearMap.sum_apply]
  rw [add_assoc, ← Finset.sum_add_distrib]
  refine Eq.trans ?_ (outer i r.1 db)
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  exact gate (U (T i r.1)) (fun s => F' s (table G j db))
    (fun s => G' s (table G j db)) u' w' (table G j db (T i r.1))
    (fun s => hi (T i r.1) s (table G j db)) (v r.1 j) (r.2 j)

end
end Compose

/-- Convert the two-vector polynomial bound using one invocation at the
original address length and inner invocations at the outer query length. -/
theorem transfer (h : PolyPIR.PolynomialPIR) : PolynomialPIR := by
  obtain ⟨C, hC⟩ := h
  refine ⟨(C+1) + C * (C * (C+2)^13), ?_⟩
  intro X _ n hn hX
  obtain ⟨q, l, k, hcost, R, L, K, _, _, _, T, F, G, u, v, hq, hl, hk, hout⟩ :=
    hC X n hn hX
  have hd : Fintype.card R ≤ 2^(q+2) :=
    hq.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨p, a, b, hi, hin⟩ := hC R (q+2) (by omega) hd
  have protocol := Compose.one_bit T F G u v hq hout hin
  rw [hl, hk] at protocol
  refine ⟨q + k*p, l + k*(a+b), ?_, protocol⟩
  have hn' : 1 ≤ n := by omega
  have hbase : q+2 ≤ (C+2) * n^13 := by
    have := Nat.one_le_pow 13 n hn'
    rw [add_mul]
    omega
  have hsmall : 2*q+l+1 ≤ (C+1) * n^182 := by
    refine le_trans ?_ (Nat.mul_le_mul_left (C+1)
      (Nat.pow_le_pow_right hn' (show 13 ≤ 182 by decide)))
    have := Nat.one_le_pow 13 n hn'
    rw [add_mul, one_mul]
    omega
  have hlarge : 2*p+a+b ≤ (C * (C+2)^13) * n^169 := by
    refine hi.trans ((Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase 13)).trans_eq ?_)
    rw [mul_pow, ← pow_mul, ← mul_assoc]
  calc
    _ = (2*q+l+1) + k*(2*p+a+b) := by ring
    _ ≤ (C+1)*n^182 + (C*n^13) * ((C * (C+2)^13) * n^169) :=
      Nat.add_le_add hsmall (Nat.mul_le_mul (by omega) hlarge)
    _ = _ := by ring

end OneBitPIR
