import Dyadic.Rows
import Dyadic.Consensus
import Sequential.Expansion

/-!
Run the transfers on formal copies of the hidden word. The majority
decoder cancels every nonempty set of errors on fewer than half the
copies. The degree bound counts the pads even when several copies
read the same rows.
-/

set_option autoImplicit false

namespace PolyPIR.Fast
noncomputable section
open Finset

namespace GroupStep

variable {n p w d p' w' d' : ℕ} {f h : Expr n}

private lemma relax (hf : Terms n p w d f) (hp : p ≤ p') (hw : w ≤ w') (hd : d ≤ d') :
    Terms n p' w' d' f := by
  induction hf with
  | term l u b hl hc hb => exact .term l u b (hl.trans hp) (hc.trans hw) (hb.trans hd)
  | zero => exact .zero
  | add _ _ h₁ h₂ => exact .add h₁ h₂

private lemma multiply (hf : Terms n p w d f) (hh : Terms n p' w' d' h) :
    Terms n (p+p') (w+w') (d+d') (fun a q => f a q * h a q) := by
  induction hf with
  | zero => simp only [zero_mul]; exact .zero
  | add _ _ h₁ h₂ =>
    simp only [add_mul]
    exact .add h₁ h₂
  | term l u b hl hc hb =>
    induction hh with
    | zero => simp only [mul_zero]; exact .zero
    | add _ _ h₁ h₂ =>
      simp only [mul_add]
      exact .add h₁ h₂
    | term l' u' b' hl' hc' hb' =>
      have he := Terms.term (n:=n) (p:=p+p') (w:=w+w') (d:=d+d')
        (l ++ l') (fun y => u y * u' y) (b ++ b')
        (by simpa only [List.length_append] using Nat.add_le_add hl hl')
        (by simpa only [cost,List.map_append,List.sum_append] using Nat.add_le_add hc hc')
        (by simpa only [List.length_append] using Nat.add_le_add hb hb')
      simpa only [piece,pads,List.map_append,List.prod_append,mul_assoc,mul_comm,mul_left_comm]
        using he

private lemma add_all {ι : Type} (s : Finset ι) (F : ι → Expr n)
    (hF : ∀ i ∈ s, Terms n p w d (F i)) : Terms n p w d (fun a q => ∑ i ∈ s, F i a q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact .add (hF i (by simp)) (ih fun j hj => hF j (by simp [hj]))

private lemma multiply_all {ι : Type} (s : Finset ι) (F : ι → Expr n) (p w d : ι → ℕ)
    (hF : ∀ i, Terms n (p i) (w i) (d i) (F i)) :
    Terms n (∑ i ∈ s, p i) (∑ i ∈ s, w i) (∑ i ∈ s, d i)
      (fun a q => ∏ i ∈ s, F i a q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty,prod_empty]
    simpa [piece,pads] using Terms.term (n:=n) (p:=0) (w:=0) (d:=0) [] (fun _ => 1) []
      (by simp) (by simp [cost]) (by simp)
  | @insert i s hi ih =>
    simp only [sum_insert hi,prod_insert hi]
    exact multiply (hF i) ih

open Maj

-- Match the generic cube used by the moment and tensor identities.
local instance (priority := high) massDomain (n : ℕ) : Fintype (Word (Fin n)) :=
  @Pi.instFintype (Fin n) (fun _ => Bit) (fun a b => Classical.propDecidable (a = b))
    (Fin.fintype n) (fun _ => ZMod.fintype 2)

/-- Represent the incoming computation by its action on monomials. -/
private lemma mass
    (t : Factor n) :
    ∃ W : Query n → Mass (Fin n), (∀ p, ∑ y, W p y = val p.1 t) ∧
      ∀ S : Finset (Fin n), Terms n 1 (limit t) S.card (fun a q =>
        ∑ y, flaw (W (inc a q)) (val a t) q.1 y * mon S y) := by
  choose I hI hT using peel_monomial t
  choose W hW using fun p => moments (fun S => I S p)
  refine ⟨W, fun p => ?_, fun S => ?_⟩
  · simpa [mon,hI ∅ rfl p] using hW p ∅
  · simp only [flaw_moment,hW]
    simpa only [mon,add_comm] using hT S

private lemma decoder {g : ℕ} (f : Addr n → Bit) :
    ∃ D : (Fin g → Addr n) → Bit, Degree atom (n+g-1) D ∧
      ∀ z y, Good univ z y → D z = f y := by
  refine cube_induction (fun h => ∃ D : (Fin g → Addr n) → Bit, Degree atom (n+g-1) D ∧
    ∀ z y, Good univ z y → D z = h y) ⟨fun _ => 0,Degree.zero,fun _ _ _ => rfl⟩ ?_ ?_ f
  · rintro _ _ ⟨D,hD,h⟩ ⟨D',hD',h'⟩
    exact ⟨_,hD.add hD',fun z y hz => by rw [h z y hz,h' z y hz]⟩
  · intro S
    obtain ⟨D,hD,h⟩ := consensus (univ : Finset (Fin g)) S
    have hc : S.card ≤ n := by simpa using S.card_le_univ
    exact ⟨D,hD.mono (by simp only [card_univ,Fintype.card_fin]; omega),h⟩

variable {g : ℕ} {l : List (Factor n)}

/-- In a mixture, keep the full pair at each clean coordinate. At an
error coordinate, replace it or a high singleton by the transfer error.
The total pad count is at most the degree of the decoder. -/
private lemma correction (P : Plan l g) (hl : l.length ≤ n)
    (W : Fin g → Query n → Mass (Fin n))
    (hW : ∀ i (T : Finset (Fin n)), Terms n 1 (limit (P.key i)) T.card (fun a q =>
      ∑ y, flaw (W i (inc a q)) (val a (P.key i)) q.1 y * mon T y))
    (S : Finset (Fin g)) (hS : g ≤ 2*S.card)
    (D : (Fin g → Addr n) → Bit) (hD : Degree atom (n+g-1) D) :
    Terms n l.length (budget n (cost l)) (2*n) (fun a q =>
      piece P.extra a * tensor
        (mixture (fun i => W i (inc a q)) (fun i => val a (P.key i)) q.1 S) D) := by
  let V (a : Addr n) (q : Query n) :=
    mixture (fun i => W i (inc a q)) (fun i => val a (P.key i)) q.1 S
  refine hD.induct (fun B => Terms n l.length (budget n (cost l)) (2*n)
    (fun a q => piece P.extra a * tensor (V a q) B)) ?_ ?_ ?_
  · simp [tensor]; exact .zero
  · intro B C hB hC
    have he (a : Addr n) (q : Query n) :
        tensor (V a q) (fun z => B z + C z) = tensor (V a q) B + tensor (V a q) C := by
      simp only [tensor,mul_add,sum_add_distrib]
    simp only [he,mul_add]
    exact .add hB hC
  · intro s hs
    let F (i : Fin g) : Expr n := fun a q =>
      ∑ y, V a q i y * mon (Maj.block s i) y
    let p (i : Fin g) := if i ∈ S then 1 else (P.part i).length
    let w (i : Fin g) := if i ∈ S then limit (P.key i) else cost (P.part i)
    let d (i : Fin g) := (Maj.block s i).card
    have hF (i : Fin g) : Terms n (p i) (w i) (d i) (F i) := by
      by_cases hi : i ∈ S
      · simpa only [F,V,p,w,d,mixture,ite_eq_left hi] using hW i (Maj.block s i)
      · simp only [F,V,p,w,mixture,ite_eq_right hi,spike_moment,← P.correct]
        simpa [pads] using Terms.term (n:=n) (p:=(P.part i).length) (w:=cost (P.part i))
          (d:=d i) (P.part i) (mon (Maj.block s i)) [] le_rfl le_rfl (Nat.zero_le _)
    have hE : Terms n P.extra.length (cost P.extra) 0 (fun a _ => piece P.extra a) := by
      simpa [pads] using Terms.term (n:=n) (p:=P.extra.length) (w:=cost P.extra)
        (d:=0) P.extra (fun _ => 1) [] le_rfl le_rfl le_rfl
    have hd : 0 + (∑ i, d i) ≤ 2*n := by
      dsimp only [d]
      rw [zero_add,block_count]
      have := P.small
      omega
    simp only [tensor_factor]
    exact relax (multiply hE (multiply_all univ F p w d hF)) (P.count S hS) (P.drop S hS) hd
end GroupStep

open GroupStep Maj in
theorem grouped {n g : ℕ} {l : List (Factor n)}
    (P : Plan l g) (hl : l.length ≤ n) (f : Addr n → Bit) :
    ∃ I : Query n → Bit, Terms n l.length (budget n (cost l)) (2*n)
      (fun a q => piece l a * f q.1 + I (inc a q)) := by
  obtain ⟨D,hD,h⟩ := decoder (g:=g) f
  choose W hm hW using fun i => mass (P.key i)
  let A (a : Addr n) (i : Fin g) := val a (P.key i)
  let I (r : Query n) := piece P.extra r.1 * tensor (fun i => W i r) D
  let E (S : Finset (Fin g)) : Expr n := fun a q =>
    piece P.extra a * tensor (mixture (fun i => W i (inc a q)) (A a) q.1 S) D
  let sets := (univ : Finset (Finset (Fin g))).filter fun S => Fintype.card (Fin g) ≤ 2*S.card
  have he : (fun a q => piece l a * f q.1 + I (inc a q)) =
      (fun a q => ∑ S ∈ sets, E S a q) := by
    funext a q
    have ht := tensor_errors (fun i => W i (inc a q)) (A a) q.1
      (by simpa using P.positive) (fun i => hm i (inc a q))
      (P:=D) (b:=f q.1) (fun z hz => h z q.1 hz)
    change piece l a * f q.1 + piece P.extra a * tensor (fun i => W i (inc a q)) D = _
    rw [ht, P.exact_prod]
    simp only [P.correct, A, E, sets, mul_add, mul_assoc, ← add_assoc,
      CharTwo.add_self_eq_zero, zero_add, mul_sum]
  refine ⟨I, ?_⟩
  rw [he]
  refine add_all sets E (fun S hS => correction P hl W hW S ?_ D hD)
  simpa using (mem_filter.mp hS).2

end
end PolyPIR.Fast
