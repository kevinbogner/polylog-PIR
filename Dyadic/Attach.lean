import Dyadic.Anchor
import Dyadic.Carry

/-!
Addition of responses uses the same lists of client weights. An arbitrary
linear reading of H can be expanded against its coefficients. In particular
the choice of linear reading may depend on the whole first share y.
-/

set_option autoImplicit false

namespace PolyPIR.Fast
open Polynomial Finset

variable {n : ℕ}

lemma Answers.zero : Answers (fun (_ : Addr n) _ => 0) :=
  ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => by simp⟩

lemma Answers.add {f g : Expr n} (hf : Answers f) (hg : Answers g) :
    Answers (fun a q => f a q + g a q) := by
  obtain ⟨F, G, h⟩ := hf
  obtain ⟨F', G', h'⟩ := hg
  refine ⟨fun q j => F q j + F' q j, fun q j => G q j + G' q j, fun a q => ?_⟩
  simp only [h, h', mul_add, sum_add_distrib]
  exact add_add_add_comm _ _ _ _

lemma Answers.sum {ι : Type} (s : Finset ι) (f : ι → Expr n)
    (h : ∀ i ∈ s, Answers (f i)) : Answers (fun a q => ∑ i ∈ s, f i a q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (Answers.zero (n := n))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma Answers.congr {f g : Expr n} (hf : Answers f) (h : ∀ a q, f a q = g a q) :
    Answers g := (funext fun a => funext (h a) : f = g) ▸ hf

lemma Answers.old (t : Small n) (F : Query n → Bit) :
    Answers (fun a q => val a t * F q) := by
  refine ⟨fun q j => if t = j then F q else 0, fun _ _ => 0, fun a q => ?_⟩
  simp [mul_ite]

lemma reading (P : Poly) (d : ℕ) (h : P.natDegree ≤ d) (φ : Poly →ₗ[Bit] Bit) :
    φ P = ∑ j ∈ range (d+1), P.coeff j * φ (X^j) := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le h)]
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

/-- Reserve 2n slots per remaining reduction. -/
def Ready (l : List (Factor n)) (r : ℕ) : Prop :=
  ∀ (s : ℕ) (H : Query n → Poly), Carries s H → s + 2*n*r ≤ depth n →
    ∀ (g : Addr n → Bit) (c : ℕ),
      Answers (fun a q => piece l a * g q.1 * (H q).coeff c)

lemma Terminal.ready {l : List (Factor n)} (h : Terminal l) (r : ℕ) : Ready l r := by
  obtain ⟨t, ht⟩ := h
  intro _ H _ _ g c
  apply (Answers.old t (fun q => g q.1 * (H q).coeff c)).congr
  intro a q
  rw [ht, mul_assoc]

/-- Every linear reading of a bounded-degree product is a sum of coefficient
readings. Dependence on the first share is absorbed into the function g. -/
lemma all_readings (l : List (Factor n)) (b : List (Pick n))
    (H : Query n → Poly) (d : ℕ) (hd : ∀ q, (H q).natDegree ≤ d)
    (h : ∀ (g : Addr n → Bit) (c : ℕ),
        Answers (fun a q => piece l a * (g q.1 * pads q b) * (H q).coeff c))
    (g : Addr n → Bit) (φ : Addr n → Poly →ₗ[Bit] Bit) :
    Answers (fun a q => piece l a * (g q.1 * pads q b) * φ q.1 (H q)) := by
  apply (Answers.sum (range (d+1))
    (fun j a q => piece l a * ((g q.1 * φ q.1 (X^j)) * pads q b) *
        (H q).coeff j)
    (fun j _ => h (fun y => g y * φ y (X^j)) j)).congr
  intro a q
  rw [reading _ _ (hd q), mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- Adjoin the entries of b one at a time, with repetitions allowed. -/
lemma Ready.attach {l : List (Factor n)} {r : ℕ} (hj : Ready l r) (b : List (Pick n))
    (s : ℕ) (H : Query n → Poly) (hH : Carries s H)
    (hs : s + b.length + 2*n*r ≤ depth n) (g : Addr n → Bit) (c : ℕ) :
    Answers (fun a q => piece l a * (g q.1 * pads q b) * (H q).coeff c) := by
  induction b generalizing s H g c with
  | nil =>
    simp only [pads, List.map_nil, List.prod_nil, mul_one]
    exact hj s H hH (by simpa using hs) g c
  | cons p b ih =>
    rw [List.length_cons] at hs
    have hs' : s + 1 + b.length + 2*n*r ≤ depth n := by omega
    choose φ hφ using fun y : Addr n => anchor y p.2 c
    let V (t : Slot n) (q : Query n) := H q * sec q.1 t (q.2 p.1).val
    have hall (z : Slot n) :
        Answers (fun a q => piece l a * (g q.1 * pads q b) * φ q.1 z (V z q)) := by
      have hv : Carries (s+1) (V z) := hH.extend p.1 z
      exact all_readings l b _ _ hv.1 (ih (s+1) _ hv hs') g (fun y => φ y z)
    apply (Answers.sum univ
      (fun z a q => piece l a * (g q.1 * pads q b) * φ q.1 z (V z q))
      (fun z _ => hall z)).congr
    intro a q
    have hdeg : (H q).natDegree < radix n :=
      (hH.1 q).trans_lt ((Nat.mul_le_mul_left (2*n) (show s ≤ depth n by omega)).trans_lt
        (dy_large _))
    dsimp only [V]
    rw [← mul_sum, ← hφ q.1 (H q) hdeg (q.2 p.1)]
    simp only [pads, List.map_cons, List.prod_cons, raw]
    ring

end PolyPIR.Fast
