import Sequential.Compile
import Dyadic.Setup

set_option autoImplicit false

namespace PolyPIR.Fast

/-- Assemble the exact binary protocol for any finite index type of
cardinality at most the size of the address cube. -/
theorem compile
    (h : ∀ (n : ℕ), 2 ≤ n → ∀ (f : Addr n → Bit), Answers (fun a (q : Query n) => f (a + q.1)))
    (hs : ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n → ∃ q : ℕ,
      Fintype.card (Query n) = 2^q ∧
        2*q + Fintype.card (Small n) + Fintype.card (Last n) ≤ C*n^6*(n.log2+1)^4 ∧
        Fintype.card (Small n) ≤ C*n^3 ∧ Fintype.card (Last n) ≤ C*n^3*(n.log2+1)^4)
    (hp : ∀ {n : ℕ} (i : Addr n), ∃ T : Equiv.Perm (Query n), ∀ q, T q = inc (i + q.1) q) :
    PolylogPIR := by
  classical
  obtain ⟨C, hC⟩ := hs
  refine ⟨C, ?_⟩
  intro X _ n hn hX
  obtain ⟨q, hq, hc, hl, hk⟩ := hC n hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card X ≤ Fintype.card (Addr n) by simpa [Addr, Bit, ZMod.card])
  let delta (x : X) (a : Addr n) : Bit := if a = e x then 1 else 0
  have ha (x : X) := h n hn (delta x)
  unfold Answers at ha
  choose F G hFG using ha
  choose T hT using (fun i : X => hp (e i))
  refine ⟨q, Fintype.card (Small n), Fintype.card (Last n), hc, hl, hk,
    Query n, Small n, Last n, inferInstance, inferInstance, inferInstance, T,
    fun r => Compile.reply (fun x => F x r), fun r => Compile.reply (fun x => G x r),
    fun r => val r.1, fun r => val r.1, hq, rfl, rfl, ?_⟩
  intro i r db
  rw [hT i r, Compile.contract, Compile.contract, ← Finset.sum_add_distrib]
  have hfst : (inc (e i + r.1) r).1 = e i + r.1 := rfl
  simp only [hfst, ← mul_add, ← hFG, Compile.cancel]
  simp [delta, e.injective.eq_iff]

end PolyPIR.Fast
