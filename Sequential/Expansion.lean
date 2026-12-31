import Sequential.Setup

/-!
Squarefree monomials generate every binary function by addition.
For each address, expand its point indicator as a product of affine bits.
-/

set_option autoImplicit false

namespace PolyPIR
open Finset

namespace Expansion

variable {n : ℕ}

lemma bits (a : Bit) : a = 0 ∨ a = 1 := by
  revert a
  decide

lemma sum_closed (P : (Addr n → Bit) → Prop) (hz : P (fun _ => 0))
    (ha : ∀ f g, P f → P g → P (fun x => f x + g x))
    {ι : Type} (s : Finset ι) (g : ι → Addr n → Bit) (hg : ∀ i, P (g i)) :
    P (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hz
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact ha _ _ (hg i) ih

lemma indicator (a x : Addr n) :
    (∏ i, (x i + (1 + a i))) = if a = x then 1 else 0 := by
  have he (i : Fin n) : x i + (1 + a i) = if a i = x i then 1 else 0 := by
    rcases bits (x i) with hx | hx <;> rcases bits (a i) with ha | ha <;>
      simp [hx, ha, CharTwo.add_self_eq_zero]
  simp [he, prod_boole, funext_iff]

end Expansion

theorem cube_induction {n : ℕ} (P : (Addr n → Bit) → Prop) (hz : P (fun _ => 0))
    (ha : ∀ f g, P f → P g → P (fun x => f x + g x))
    (hm : ∀ S : Finset (Fin n), P (fun x => ∏ i ∈ S, x i)) (f : Addr n → Bit) :
    P f := by
  have he : f = fun x => ∑ a, f a * (∏ i, (x i + (1 + a i))) := by
    funext x
    simp [Expansion.indicator]
  rw [he]
  refine Expansion.sum_closed P hz ha univ
    (fun a x => f a * (∏ i, (x i + (1 + a i)))) ?_
  intro a
  conv => arg 1; intro x; rw [prod_add, mul_sum]
  refine Expansion.sum_closed P hz ha univ.powerset
    (fun S x => f a * ((∏ i ∈ S, x i) * ∏ i ∈ univ \ S, (1 + a i))) ?_
  intro S
  have hp : ∀ c : Bit, P (fun x => c * ∏ i ∈ S, x i) := by
    intro c
    rcases Expansion.bits c with h | h
    · simpa [h] using hz
    · simpa [h] using hm S
  simpa only [mul_assoc, mul_comm, mul_left_comm] using
    hp (f a * ∏ i ∈ univ \ S, (1 + a i))

end PolyPIR
