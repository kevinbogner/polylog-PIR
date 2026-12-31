import Sequential.Combine
import Sequential.Anchor
import Sequential.Carry

/-!
Absorb a product of mask entries into the carried polynomial. The linear
readings depend on the first share. The new products themselves have the
required incoming representation at *every* share. No support condition
is used in a later step.
-/
set_option autoImplicit false

namespace PolyPIR
open Polynomial Finset
variable {n : ℕ} {J : Finset (Fin n)}

/-- Adjoin the entries of l one at a time, with repetitions allowed. -/
lemma Ready.attach (hj : Ready J) (t : Small n) (l : List (Pick n))
    (s : ℕ) (H : Query n → Poly) (hH : Carries s H)
    (hs : s + l.length + J.card*n ≤ depth n) (g : Addr n → Bit) (c : ℕ) :
    Answers (fun a q => bits J a * (val a t * g q.1 * pads q l) * (H q).coeff c) := by
  induction l generalizing s H g c with
  | nil =>
    simp only [pads, List.map_nil, List.prod_nil, mul_one]
    exact hj s H hH (by simpa using hs) t g c
  | cons p l ih =>
    rw [List.length_cons] at hs
    have hs' : s + 1 + l.length + J.card*n ≤ depth n := by omega
    choose φ hφ using fun y : Addr n => anchor y p.2 c
    let V (t : Slot n) (q : Query n) := H q * sec q.1 t (q.2 p.1).val
    have hall (z : Slot n) :
        Answers (fun a q => bits J a * (val a t * g q.1 * pads q l) * φ q.1 z (V z q)) := by
      have hv : Carries (s+1) (V z) := hH.extend p.1 z
      exact all_readings J l t _ _ hv.1 (ih (s+1) _ hv hs') g (fun y => φ y z)
    apply (Answers.sum univ
      (fun z a q => bits J a * (val a t * g q.1 * pads q l) * φ q.1 z (V z q))
      (fun z _ => hall z)).congr
    intro a q
    have hdeg : (H q).natDegree < radix n :=
      (hH.1 q).trans_lt ((Nat.mul_le_mul_left n (show s ≤ depth n by omega)).trans_lt
        (dy_large _))
    dsimp only [V]
    rw [← mul_sum, ← hφ q.1 (H q) hdeg (q.2 p.1)]
    simp only [pads, List.map_cons, List.prod_cons, raw]
    ring

end PolyPIR
