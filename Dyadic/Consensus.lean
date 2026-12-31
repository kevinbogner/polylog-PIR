import Sequential.Setup

/-!
Majority decoding and tensor identities for shared rows.
Only strict majorities are prescribed. The tensor identities allow
arbitrary linear functionals on each formal copy of the word.
-/

set_option autoImplicit false

namespace PolyPIR.Fast.Maj

abbrev Word (I : Type) := I → Bit

section

def Degree {I M : Type} (bits : I → M → Bit) (d : ℕ) (f : M → Bit) : Prop :=
  f ∈ Submodule.span Bit
    (Set.range fun s : {s : Finset I // s.card ≤ d} =>
      fun u => ∏ i ∈ s.val, bits i u)

def bitAt {Q : Type} (i : Q) (r : Word Q) : Bit := r i

def mon {J : Type} (s : Finset J) (y : Word J) : Bit := ∏ j ∈ s, y j

variable {I M N J : Type} {v : I → M → Bit} {u : J → N → Bit}
variable {d e : ℕ} {f g : M → Bit}

lemma bit_cases (x : Bit) : x = 0 ∨ x = 1 := by
  revert x
  decide

lemma Degree.mono (h : Degree v d f) (hle : d ≤ e) : Degree v e f := by
  exact Submodule.span_mono
    (by rintro _ ⟨⟨a, ha⟩, rfl⟩; exact ⟨⟨a, ha.trans hle⟩, rfl⟩) h

lemma Degree.zero : Degree v d (fun _ => 0) := Submodule.zero_mem _

lemma Degree.monomial (v : I → M → Bit) (s : Finset I) (h : s.card ≤ d) :
    Degree v d (fun z => ∏ i ∈ s, v i z) :=
  Submodule.subset_span ⟨⟨s,h⟩, rfl⟩

lemma Degree.one : Degree v d (fun _ => 1) := by
  simpa only [Finset.prod_empty] using Degree.monomial v ∅ (Nat.zero_le d)

lemma Degree.const (x : Bit) : Degree v d (fun _ => x) := by
  rcases bit_cases x with h|h
  · rw [h]; exact Degree.zero
  · rw [h]; exact Degree.one

lemma Degree.var (v : I → M → Bit) (i : I) : Degree v 1 (v i) := by
  simpa only [Finset.prod_singleton] using Degree.monomial v {i} (by simp : ({i} : Finset I).card ≤ 1)

lemma Degree.add (h : Degree v d f) (k : Degree v d g) :
    Degree v d (fun z => f z + g z) := Submodule.add_mem _ h k

lemma Degree.smul (c : Bit) (h : Degree v d f) :
    Degree v d (fun z => c * f z) := Submodule.smul_mem _ c h

lemma Degree.sum {T : Type} (s : Finset T) {F : T → M → Bit}
    (h : ∀ i ∈ s, Degree v d (F i)) : Degree v d (fun z => ∑ i ∈ s, F i z) := by
  have he : Degree v d (∑ i ∈ s, F i) := Submodule.sum_mem _ h
  have hr : (fun z => ∑ i ∈ s, F i z) = ∑ i ∈ s, F i := by
    funext z
    rw [Finset.sum_apply]
  rwa [hr]

lemma Degree.finsum {T : Type} [Fintype T] {F : T → M → Bit}
    (h : ∀ i, Degree v d (F i)) : Degree v d (fun z => ∑ i, F i z) :=
  Degree.sum Finset.univ (fun i _ => h i)

lemma prod_union (v : I → Bit) [DecidableEq I] (s t : Finset I) :
    (∏ i ∈ s, v i) * (∏ i ∈ t, v i) = ∏ i ∈ s ∪ t, v i := by
  have h : ∀ u : Finset I, (∏ i ∈ u, v i) = 1 ↔ ∀ i ∈ u, v i = 1 := by
    intro u
    constructor
    · intro hp i hi
      rcases bit_cases (v i) with h0|h1
      · rw [Finset.prod_eq_zero hi h0] at hp
        contradiction
      exact h1
    · exact Finset.prod_eq_one
  have hb : ∀ a b : Bit, (a = 1 ↔ b = 1) → a = b := by decide
  apply hb
  rw [show ∀ a b : Bit, a*b = 1 ↔ a = 1 ∧ b = 1 by decide, h, h, h]
  simp only [Finset.mem_union, or_imp, forall_and]

lemma Degree.mul (h : Degree v d f) (k : Degree v e g) :
    Degree v (d+e) (fun z => f z * g z) := by
  classical
  unfold Degree at h k
  induction h using Submodule.span_induction with
  | zero => simpa using (Degree.zero (v:=v) (d:=d+e))
  | add x y _ _ hx hy =>
    simpa only [Pi.add_apply, add_mul] using hx.add hy
  | smul a x _ hx =>
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using hx.smul a
  | mem x hx =>
    rcases hx with ⟨⟨s,hs⟩,rfl⟩
    induction k using Submodule.span_induction with
    | zero => simpa using (Degree.zero (v:=v) (d:=d+e))
    | add x y _ _ hx hy =>
      simpa only [Pi.add_apply, mul_add] using hx.add hy
    | smul a x _ hx =>
      simpa only [Pi.smul_apply, smul_eq_mul, mul_left_comm] using hx.smul a
    | mem y hy =>
      rcases hy with ⟨⟨t,ht⟩,rfl⟩
      change Degree v (d+e) (fun z => (∏ i ∈ s, v i z)*(∏ i ∈ t, v i z))
      simp_rw [prod_union (fun i => v i _)]
      exact Degree.monomial v _ ((Finset.card_union_le _ _).trans (Nat.add_le_add hs ht))

lemma Degree.prod {T : Type} (s : Finset T) {F : T → M → Bit}
    (h : ∀ i ∈ s, Degree v 1 (F i)) : Degree v s.card (fun z => ∏ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Degree.one (v:=v) (d:=0)
  | @insert i s hi ih =>
    have h' := (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
    simpa only [Finset.card_insert_of_notMem hi, Finset.prod_insert hi, Nat.add_comm] using h'

end

section

open Finset
open scoped Classical

variable {I M : Type} {v : I → M → Bit} {d : ℕ} {f : M → Bit}

lemma Degree.induct (h : Degree v d f) (P : (M → Bit) → Prop)
    (hzero : P (fun _ => 0))
    (hadd : ∀ a b, P a → P b → P (fun x => a x + b x))
    (hmon : ∀ s : Finset I, s.card ≤ d → P (fun x => ∏ i ∈ s, v i x)) :
    P f := by
  unfold Degree at h
  induction h using Submodule.span_induction with
  | zero => exact hzero
  | add a b _ _ ha hb => exact hadd a b ha hb
  | smul a b _ hb =>
    rcases bit_cases a with ha|ha
    · rw [ha,zero_smul]; exact hzero
    · rwa [ha,one_smul]
  | mem x hx =>
    rcases hx with ⟨⟨s,hs⟩,rfl⟩
    exact hmon s hs

variable {J : Type} [Fintype J]

def same (x : Word J) (i : J) (y : Word J) : Bit := if x i=y i then 1 else 0

omit [Fintype J] in
lemma same_degree (x : Word J) (i : J) : Degree bitAt 1 (same x i) := by
  have he : same x i = fun y => (1+x i) + bitAt i y := by
    funext y
    rcases bit_cases (x i) with hx|hx <;> rcases bit_cases (y i) with hy|hy <;>
      simp [same,bitAt,hx,hy,CharTwo.add_self_eq_zero]
  rw [he]
  exact (Degree.const _).add (Degree.var bitAt _)

lemma cube_degree (f : Word J → Bit) : Degree bitAt (Fintype.card J) f := by
  have hp (x y : Word J) : (∏ i, same x i y) = if x=y then 1 else 0 := by
    simp [same,prod_boole,funext_iff]
  have he : f = fun y => ∑ x, f x * (∏ i, same x i y) := by
    funext y
    simp [hp]
  rw [he]
  apply Degree.finsum (F := fun x (y : Word J) => f x * (∏ i, same x i y))
  intro x
  have ht := Degree.prod univ (F := same x) (fun i _ => same_degree x i)
  rw [card_univ] at ht
  exact ht.smul _

lemma moments (H : Finset J → Bit) :
    ∃ ω : Word J → Bit, ∀ S, ∑ y, ω y * mon S y = H S := by
  let T (ω : Word J → Bit) (S : Finset J) := ∑ y, ω y * mon S y
  have hinj : Function.Injective T := by
    intro ω ν he
    have hm (g : Word J → Bit) : ∑ y, ω y * g y = ∑ y, ν y * g y := by
      refine (cube_degree g).induct (fun h => ∑ y, ω y * h y = ∑ y, ν y * h y)
        (by simp) ?_ (fun S _ => congrFun he S)
      intro a b ha hb
      simp only [mul_add,sum_add_distrib,ha,hb]
    funext z
    simpa using hm (fun y => if y=z then 1 else 0)
  have hc : Fintype.card (Word J → Bit) = Fintype.card (Finset J → Bit) := by
    simp [Word,Bit,ZMod.card]
  obtain ⟨ω,hω⟩ := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj,hc⟩ |>.surjective H
  exact ⟨ω,congrFun hω⟩

end

section

open Finset
open scoped Classical

variable {I J : Type}

def atom (p : I × J) (z : I → Word J) : Bit := z p.1 p.2

def Good (U : Finset I) (z : I → Word J) (y : Word J) : Prop :=
  U.card < 2 * (U.filter fun i => z i = y).card

lemma erase_one (s : Finset I) (i : I) : s.card ≤ (s.erase i).card + 1 := by
  by_cases hi : i ∈ s
  · rw [card_erase_add_one hi]
  · rw [erase_eq_of_notMem hi]
    omega

lemma still_good {U : Finset I} {z : I → Word J} {y : Word J}
    {i j : I} (hi : i ∈ U) (hj : j ∈ U.erase i)
    (h : Good U z y) (hne : z i ≠ z j) : Good ((U.erase i).erase j) z y := by
  unfold Good at h ⊢
  let V := U.filter fun i => z i=y
  have hc : ((U.erase i).erase j).card + 2 = U.card := by
    rw [← card_erase_add_one hi, ← card_erase_add_one hj]
  have hv : V.card ≤ ((V.erase i).erase j).card + 1 := by
    by_cases hz : z i = y
    · have hnj : j ∉ V.erase i := by
        intro h'
        exact hne (hz.trans (mem_filter.mp (mem_erase.mp h').2).2.symm)
      rw [erase_eq_of_notMem hnj]
      exact erase_one _ _
    · have hni : i ∉ V := by simp [V,hz]
      rw [erase_eq_of_notMem hni]
      exact erase_one _ _
  rw [filter_erase,filter_erase]
  change ((U.erase i).erase j).card < 2*((V.erase i).erase j).card
  change U.card < 2*V.card at h
  omega

def Reads (U : Finset I) (d : ℕ) (f : Word J → Bit) : Prop :=
  ∃ g : (I → Word J) → Bit, Degree atom d g ∧
    ∀ z y, Good U z y → g z = f y

lemma with_factors {d : ℕ} {f : Word J → Bit}
    (tail : ∀ U : Finset I, Reads U (d+U.card-1) f)
    (a : J) (U S : Finset I) (hs : S ⊆ U) :
    ∃ g : (I → Word J) → Bit, Degree atom (d+U.card) g ∧
      ∀ z y, Good U z y → g z = (∏ i ∈ S, z i a) * f y := by
  induction S using Finset.strongInductionOn generalizing U with
  | _ S ih =>
    by_cases hu : U.card = 0
    · refine ⟨fun _ => 0,Degree.zero, fun z y h => ?_⟩
      simp [Good,card_eq_zero.mp hu] at h
    by_cases h1 : S.card ≤ 1
    · obtain ⟨g,hg,h⟩ := tail U
      have hm := Degree.prod S (F:=fun i => (atom (i,a) : (I → Word J) → Bit))
        (fun i _ => Degree.var atom _)
      refine ⟨_,(hm.mul hg).mono (by omega),fun z y hz => ?_⟩
      rw [h z y hz]
      rfl
    obtain ⟨j,hj,i,hi,hji⟩ := one_lt_card.mp (lt_of_not_ge h1)
    have hi' := mem_erase.mpr ⟨Ne.symm hji,hi⟩
    have huj := hs hj
    have hui := erase_subset_erase j hs hi'
    have hc : ((U.erase j).erase i).card + 2 = U.card := by
      rw [← card_erase_add_one huj, ← card_erase_add_one hui]
    obtain ⟨g,hg,h⟩ := ih _ (erase_ssubset hj) U (Subset.trans (erase_subset _ _) hs)
    obtain ⟨g',hg',h'⟩ := ih _ ((erase_ssubset hi').trans (erase_ssubset hj))
      ((U.erase j).erase i) (erase_subset_erase i (erase_subset_erase j hs))
    let l : (I → Word J) → Bit := fun z => z i a * (1+z j a)
    have hd : Degree atom 2 l :=
      (Degree.var atom (i,a)).mul (Degree.one.add (Degree.var atom (j,a)))
    refine ⟨_,hg.add ((hd.mul hg').mono (by omega)),fun z y hz => ?_⟩
    have he : l z * g' z =
        l z * ((∏ u ∈ (S.erase j).erase i, z u a) * f y) := by
      by_cases hne : z j ≠ z i
      · rw [h' z y (still_good huj hui hz hne)]
      · have heq := not_ne_iff.mp hne
        have h0 : l z = 0 := by
          unfold l
          rw [heq]
          exact (show ∀ x : Bit, x * (1+x)=0 from by decide) _
        rw [h0,zero_mul,zero_mul]
    rw [he,h z y hz,← mul_prod_erase S _ hj,← mul_prod_erase (S.erase j) _ hi']
    unfold l
    exact (show ∀ x y u v : Bit, x*u*v+x*(1+y)*(u*v) = y*(x*u)*v by decide) _ _ _ _

end

section

open Finset
open scoped Classical

variable {I J : Type}

noncomputable def votes (a : J) (U : Finset I) (z : I → Word J) : Word I :=
  fun i => if i ∈ U then z i a else 0

def majority (U : Finset I) (u : Word I) : Bit :=
  if U.card < 2 * (U.filter fun i => u i = 1).card then 1 else 0

lemma majority_eq (U : Finset I) (a : J) (z : I → Word J) (y : Word J)
    (h : Good U z y) : majority U (votes a U z) = y a := by
  let v := votes a U z
  let p := fun i => v i=1
  unfold Good at h
  rcases bit_cases (y a) with h0|h1
  · have hs : (U.filter fun i => z i = y) ⊆ U.filter (fun i => ¬p i) := by
      intro i hi
      obtain ⟨hu,hz⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hu, by simp [p,v,votes,hu,hz,h0]⟩
    have hc := card_le_card hs
    have ht := card_filter_add_card_filter_not (s:=U) p
    have hh : ¬ U.card < 2*(U.filter p).card := by omega
    rw [h0]
    exact ite_eq_right hh
  · have hs : (U.filter fun i => z i = y) ⊆ U.filter p := by
      intro i hi
      obtain ⟨hu,hz⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hu, by simp [p,v,votes,hu,hz,h1]⟩
    have hh := h.trans_le (Nat.mul_le_mul_left _ (card_le_card hs))
    rw [h1]
    exact ite_eq_left hh

lemma next_vote [Fintype I] {d : ℕ} {f : Word J → Bit}
    (tail : ∀ U : Finset I, Reads U (d+U.card-1) f)
    (a : J) (U : Finset I) (φ : Word I → Bit) :
    ∃ g : (I → Word J) → Bit, Degree atom (d+U.card) g ∧
      ∀ z y, Good U z y → g z = φ (votes a U z) * f y := by
  refine (cube_degree φ).induct (fun ψ =>
    ∃ g : (I → Word J) → Bit, Degree atom (d+U.card) g ∧
      ∀ z y, Good U z y → g z = ψ (votes a U z) * f y)
    ⟨fun _ => 0,Degree.zero,fun _ _ _ => by simp⟩ ?_ ?_
  · rintro u v ⟨g,hg,h⟩ ⟨k,hk,h'⟩
    exact ⟨_,hg.add hk,fun z y hz => by rw [h z y hz,h' z y hz,add_mul]⟩
  · intro S _
    by_cases hs : S ⊆ U
    · obtain ⟨g,hg,h⟩ := with_factors tail a U S hs
      refine ⟨g,hg,fun z y hz => ?_⟩
      rw [h z y hz]
      congr 1
      exact prod_congr rfl fun i hi => by simp [bitAt,votes,hs hi]
    · obtain ⟨i,hi,hui⟩ := not_subset.mp hs
      refine ⟨fun _ => 0,Degree.zero,fun z _ _ => ?_⟩
      dsimp only
      rw [prod_eq_zero (f:=fun i => bitAt i (votes a U z)) hi (by simp [bitAt,votes,hui]),zero_mul]

theorem consensus [Fintype I] (U : Finset I) (S : Finset J) :
    Reads U (S.card+U.card-1) (mon S) := by
  induction S using Finset.induction_on generalizing U with
  | empty => exact ⟨fun _ => 1,Degree.one,fun _ _ _ => by simp [mon]⟩
  | @insert a S ha ih =>
    obtain ⟨g,hg,h⟩ := next_vote ih a U (majority U)
    rw [card_insert_of_notMem ha]
    refine ⟨g,hg.mono (by omega),fun z y hz => ?_⟩
    rw [h z y hz,majority_eq U a z y hz]
    simp [mon,ha]

end

section

open Finset
open scoped Classical

variable {I J : Type}

noncomputable def block (s : Finset (I × J)) (i : I) :=
  (s.filter fun p => p.1=i).image Prod.snd

lemma block_inj (s : Finset (I × J)) (i : I) :
    Set.InjOn (Prod.snd : I × J → J) ↑(s.filter fun p => p.1=i) := by
  intro u hu v hv h
  exact Prod.ext ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) h

lemma block_count [Fintype I] (s : Finset (I × J)) :
    ∑ i, (block s i).card = s.card := by
  simp only [block,card_image_of_injOn (block_inj s _)]
  simpa using sum_fiberwise s Prod.fst (fun _ => (1:ℕ))

lemma block_factor [Fintype I] (s : Finset (I × J)) (z : I → Word J) :
    (∏ p ∈ s, atom p z) = ∏ i, mon (block s i) (z i) := by
  rw [← prod_fiberwise s Prod.fst]
  refine prod_congr rfl fun i _ => ?_
  rw [mon,block,prod_image (block_inj s i)]
  refine prod_congr rfl fun p hp => ?_
  simp only [atom,(mem_filter.mp hp).2]

abbrev Mass (J : Type) := Word J → Bit

variable [Fintype I] [Fintype J]

noncomputable def tensor (w : I → Mass J) (P : (I → Word J) → Bit) : Bit :=
  ∑ z : I → Word J, (∏ i, w i (z i)) * P z

lemma tensor_factor (w : I → Mass J) (s : Finset (I × J)) :
    tensor w (fun z => ∏ p ∈ s, atom p z) =
      ∏ i, ∑ y, w i y * mon (block s i) y := by
  unfold tensor
  simp_rw [block_factor,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i y => w i y * mon (block s i) y)).symm

lemma tensor_sum (w : I → Mass J) :
    ∑ z : I → Word J, (∏ i, w i (z i)) = ∏ i, ∑ y, w i y :=
  (Fintype.prod_sum w).symm

end

section

open Finset
open scoped Classical

variable {I J : Type}

noncomputable def spike (a : Bit) (y : Word J) : Mass J :=
  fun u => if u=y then a else 0

noncomputable def flaw (w : Mass J) (a : Bit) (y : Word J) : Mass J :=
  fun u => w u + spike a y u

noncomputable def mixture (w : I → Mass J) (a : Word I) (y : Word J) (S : Finset I) :
    I → Mass J :=
  fun i => if i ∈ S then flaw (w i) (a i) y else spike (a i) y

variable [Fintype I] [Fintype J]

omit [Fintype I] in
lemma spike_moment (a : Bit) (y : Word J) (f : Word J → Bit) :
    ∑ u, spike a y u * f u = a * f y := by
  simp [spike]

omit [Fintype I] in
lemma spike_mass (a : Bit) (y : Word J) : ∑ u, spike a y u = a := by
  simpa using spike_moment a y (fun _ => 1)

omit [Fintype I] in
lemma flaw_moment (w : Mass J) (a : Bit) (y : Word J) (f : Word J → Bit) :
    ∑ u, flaw w a y u * f u = (∑ u, w u * f u) + a * f y := by
  simp only [flaw,add_mul,sum_add_distrib,spike_moment]

lemma all_mixtures (w : I → Mass J) (a : Word I) (y : Word J) (P : (I → Word J) → Bit) :
    tensor w P = ∑ S : Finset I, tensor (mixture w a y S) P := by
  unfold tensor
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_mul]
  congr 1
  let f (i : I) := flaw (w i) (a i) y (z i)
  let g (i : I) := spike (a i) y (z i)
  have he (i : I) : w i (z i) = f i+g i := by
    simp [f,g,flaw,add_assoc,CharTwo.add_self_eq_zero]
  simp_rw [he]
  rw [prod_add]
  have hu : (univ : Finset I).powerset = univ := by ext; simp
  rw [hu]
  refine sum_congr rfl fun S _ => ?_
  rw [← prod_mul_prod_compl S]
  congr 1
  · exact prod_congr rfl fun i hi => by simp [mixture,hi,f]
  · have hs : (univ : Finset I) \ S = Sᶜ := by ext; simp
    rw [hs]
    exact prod_congr rfl fun i hi => by simp [mixture,mem_compl.mp hi,g]

omit [Fintype J] in
lemma good_outside {S : Finset I} {z : I → Word J} {y : Word J}
    (hs : 2*S.card < Fintype.card I) (h : ∀ i ∈ Sᶜ, z i=y) : Good univ z y := by
  have hsub : Sᶜ ⊆ univ.filter (fun i => z i = y) :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,h i hi⟩
  have hh := card_le_card hsub
  rw [card_compl] at hh
  unfold Good
  rw [card_univ]
  omega

lemma small_mixture (w : I → Mass J) (a : Word I) (y : Word J) (S : Finset I)
    (hs : 2*S.card < Fintype.card I) (hw : ∀ i, ∑ u, w i u = a i)
    {P : (I → Word J) → Bit} {b : Bit}
    (hP : ∀ z, Good univ z y → P z = b) :
    tensor (mixture w a y S) P = if S=∅ then (∏ i, a i)*b else 0 := by
  let v := mixture w a y S
  have he : tensor v P = (∏ i, ∑ u, v i u)*b := by
    rw [tensor,← tensor_sum,sum_mul]
    refine sum_congr rfl fun z _ => ?_
    by_cases hz : ∏ i, v i (z i) = 0
    · rw [hz,zero_mul,zero_mul]
    have hg : Good univ z y := by
      apply good_outside hs
      intro i hi
      by_contra hne
      exact hz (prod_eq_zero (mem_univ i)
        (by simp [v,mixture,mem_compl.mp hi,spike,hne]))
    rw [hP z hg]
  rw [he]
  by_cases hem : S=∅
  · subst S
    simp [v,mixture,spike_mass]
  · obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hem
    have hu : ∑ u, v i u = 0 := by
      simp only [v,mixture,ite_eq_left hi,flaw,sum_add_distrib,hw]
      rw [spike_mass,CharTwo.add_self_eq_zero]
    rw [prod_eq_zero (mem_univ i) hu,zero_mul,ite_eq_right hem]

theorem tensor_errors (w : I → Mass J) (a : Word I) (y : Word J)
    (hi : 0 < Fintype.card I) (hw : ∀ i, ∑ u, w i u = a i)
    {P : (I → Word J) → Bit} {b : Bit}
    (hP : ∀ z, Good univ z y → P z = b) :
    tensor w P = (∏ i, a i)*b +
      ∑ S : Finset I with Fintype.card I ≤ 2*S.card, tensor (mixture w a y S) P := by
  rw [all_mixtures w a y, ← sum_filter_add_sum_filter_not
    (p:=fun S : Finset I => Fintype.card I ≤ 2*S.card),add_comm]
  congr 1
  have h : ∑ S : Finset I with ¬Fintype.card I ≤ 2*S.card, tensor (mixture w a y S) P =
      ∑ S : Finset I with ¬Fintype.card I ≤ 2*S.card,
        if S=∅ then (∏ i, a i)*b else 0 :=
    sum_congr rfl fun S hS =>
      small_mixture w a y S (lt_of_not_ge (mem_filter.mp hS).2) hw hP
  rw [h]
  simp [hi]

end

end PolyPIR.Fast.Maj
