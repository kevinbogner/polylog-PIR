import Sequential.Setup

/-!
Choose local answers for the indicator at each embedded database index.
Weight these answers by the stored bits. This makes both replies linear
in the database even if the original choice of answers used no linearity.
-/

set_option autoImplicit false

namespace PolyPIR
namespace Compile

variable {X J : Type} [Fintype X]

/-- Linear extension of a server's replies on the individual index indicators. -/
noncomputable def reply (F : X → J → Bit) : (X → Bit) →ₗ[Bit] (J → Bit) where
  toFun db j := ∑ x, db x * F x j
  map_add' a b := by
    funext j
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

lemma contract [Fintype J] (F : X → J → Bit) (w : J → Bit) (db : X → Bit) :
    (∑ j, w j * reply F db j) = ∑ x, db x * ∑ j, w j * F x j := by
  change (∑ j, w j * ∑ x, db x * F x j) = _
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

lemma cancel {n : ℕ} (a y : Addr n) : a + y + y = a := by
  funext j
  simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]

end Compile

/-- Assemble the exact binary protocol for any finite index type of
cardinality at most the size of the address cube. -/
theorem compile
    (h : ∀ (n : ℕ) (f : Addr n → Bit), Answers (fun a (q : Query n) => f (a + q.1)))
    (hs : ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n → ∃ q : ℕ,
      Fintype.card (Query n) = 2^q ∧
        2*q + Fintype.card (Small n) + Fintype.card (Last n) ≤ C*n^13)
    (hp : ∀ {n : ℕ} (i : Addr n), ∃ T : Equiv.Perm (Query n), ∀ q, T q = inc (i + q.1) q) :
    PolynomialPIR := by
  classical
  obtain ⟨C, hC⟩ := hs
  refine ⟨C, ?_⟩
  intro X _ n hn hX
  obtain ⟨q, hq, hc⟩ := hC n hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card X ≤ Fintype.card (Addr n) by simpa [Addr, Bit, ZMod.card])
  let delta (x : X) (a : Addr n) : Bit := if a = e x then 1 else 0
  have ha (x : X) := h n (delta x)
  unfold Answers at ha
  choose F G hFG using ha
  choose T hT using (fun i : X => hp (e i))
  refine ⟨q, Fintype.card (Small n), Fintype.card (Last n), hc,
    Query n, Small n, Last n, inferInstance, inferInstance, inferInstance, T,
    fun r => Compile.reply (fun x => F x r), fun r => Compile.reply (fun x => G x r),
    fun r => val r.1, fun r => val r.1, hq, rfl, rfl, ?_⟩
  intro i r db
  rw [hT i r, Compile.contract, Compile.contract, ← Finset.sum_add_distrib]
  have hfst : (inc (e i + r.1) r).1 = e i + r.1 := rfl
  simp only [hfst, ← mul_add, ← hFG, Compile.cancel]
  simp [delta, e.injective.eq_iff]

end PolyPIR
