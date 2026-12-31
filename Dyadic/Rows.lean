import Dyadic.Setup
import Dyadic.Ordinary
import Sequential.Digit

/-!
The transfer on one hidden monomial uses only one pad row per public bit.
At each positive dyadic exponent a slot reads the original row polynomial
with its indeterminate raised to that exponent. Extracting a coefficient
of a product uses at most one raw pad from each slot.
-/

set_option autoImplicit false

namespace PolyPIR.Fast
noncomputable section

open Polynomial Finset

variable {n : ℕ}

private def atomic (f : Query n → Poly) : Prop :=
  ∀ c, (∃ h : Addr n → Bit, ∀ q, (f q).coeff c = h q.1) ∨
       (∃ p : Pick n, ∀ q, (f q).coeff c = raw q p.1 p.2)

private lemma raw_inc (a : Addr n) (q : Query n) (r i : Fin n) :
    raw (inc a q) r i = raw q r i + q.1 i * a r := by
  simp [raw, inc, offset, column, coord, smul_eq_mul, mul_comm]

private def table (i : Fin n) (j : ℕ) (q : Query n) : Poly :=
  expand Bit j (poly (fun r => raw q r i))

private lemma table_atomic (i : Fin n) (j : ℕ) (hj : 0 < j) : atomic (table i j) := by
  intro t
  by_cases hd : j ∣ t
  · by_cases ht : t / j < n
    · refine .inr ⟨(⟨t/j,ht⟩,i), fun q => ?_⟩
      rw [table, coeff_expand hj, ite_eq_left hd]
      exact poly_coeff (fun r => raw q r i) ⟨t/j,ht⟩
    · refine .inl ⟨fun _ => 0, fun q => ?_⟩
      rw [table, coeff_expand hj, ite_eq_left hd]
      simp only [poly, finsetSum_coeff, coeff_C_mul_X_pow]
      exact sum_eq_zero fun l _ => ite_eq_right (by omega)
  · refine .inl ⟨fun _ => 0, fun q => ?_⟩
    rw [table, coeff_expand hj, ite_eq_right hd]

private lemma frobenius_expand (f : Poly) (k : ℕ) :
    f ^ (2^k : ℕ) = expand Bit (2^k) f := by
  rw [← map_iterateFrobenius_expand 2 f k]
  ext u
  rw [coeff_map]
  have hbit : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
  rcases hbit ((expand Bit (2^k) f).coeff u) with h | h <;> simp [h]

private lemma table_inc (i : Fin n) (k : ℕ) (a : Addr n) (q : Query n) :
    table i (2^k) (inc a q) = table i (2^k) q + C (q.1 i) * poly a ^ (2^k : ℕ) := by
  have he : poly (fun r => raw (inc a q) r i) =
      poly (fun r => raw q r i) + C (q.1 i) * poly a := by
    simp only [poly, raw_inc, map_add, map_mul, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  rw [table, table, he, map_add, map_mul, expand_C, frobenius_expand]

private def bitSlots (i : Fin n) : SlotPair (Query n) (Query n) where
  f j q := if j = 0 then C (q.1 i) else table i j q
  g j q := if j = 0 then 0 else table i j q

private lemma bitSlots_atomic (i : Fin n) (j : ℕ) : atomic ((bitSlots i).f j) := by
  by_cases hj : j = 0
  · exact fun t => .inl ⟨fun y => (C (y i)).coeff t, fun q => by simp [bitSlots,hj]⟩
  simpa only [bitSlots, ite_eq_right hj] using table_atomic i j (Nat.pos_of_ne_zero hj)

private lemma bitSlots_aligned (i : Fin n) :
    Aligned (fun x : Addr n × Query n => poly x.1) (fun x => inc x.1 x.2)
      Prod.snd (bitSlots i) := by
  rintro ⟨a,q⟩
  refine ⟨C (q.1 i), fun j hj => ?_⟩
  rcases hj with rfl | ⟨k,rfl⟩
  · simp [bitSlots, CharTwo.add_self_eq_zero]
  · have h0 : (2^k : ℕ) ≠ 0 := by positivity
    simpa only [bitSlots, ite_eq_right h0] using table_inc i k a q

private lemma read_bitSlots (l : List (Fin n)) (q : Query n) :
    readBank (l.map bitSlots) q = C (l.map q.1).prod := by
  induction l with
  | nil => simp [readBank]
  | cons i l ih =>
    rw [List.map_cons, readBank_cons, ih]
    simp [bitSlots]

private lemma terms_sum {ι : Type} {w m : ℕ} (s : Finset ι) (f : ι → Expr n)
    (h : ∀ i ∈ s, Terms n 1 w m (f i)) :
    Terms n 1 w m (fun a q => ∑ i ∈ s, f i a q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact .add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

/-- Each slot contributes at most one pad to a coefficient of the product. -/
private lemma terms_product {m w : ℕ} (l : List (Query n → Poly)) (ha : ∀ f ∈ l, atomic f)
    (t : Factor n) (ht : weight t ≤ w) (c : ℕ) (g : Addr n → Bit) (k : List (Pick n))
    (hk : k.length + l.length ≤ m) :
    Terms n 1 w m (fun a q => val a t * g q.1 * pads q k *
      (l.map (fun f : Query n → Poly => f q)).prod.coeff c) := by
  induction l generalizing c g k with
  | nil =>
    by_cases hc : c = 0
    · simp only [List.map_nil, List.prod_nil, hc, coeff_one, ite_true, mul_one]
      simpa only [piece, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        using Terms.term (n := n) (p := 1) (w := w) (d := m) [t] g k (by simp)
          (by simpa [cost] using ht) (by simpa using hk)
    · simp only [List.map_nil, List.prod_nil, coeff_one, ite_eq_right hc, mul_zero]
      exact .zero
  | cons f l ih =>
    have hl (b) (hb : b ∈ l) := ha b (by simp [hb])
    simp only [List.length_cons] at hk
    simp only [List.map_cons, List.prod_cons, coeff_mul, Finset.mul_sum]
    refine terms_sum _ (fun u : ℕ × ℕ => fun a q =>
      val a t * g q.1 * pads q k *
        ((f q).coeff u.1 * (l.map (fun b : Query n → Poly => b q)).prod.coeff u.2)) ?_
    intro u _
    rcases ha f (by simp) u.1 with ⟨h,hh⟩ | ⟨p,hp⟩
    · convert! ih hl u.2 (fun z => g z * h z) k (by omega) using 1
      funext a q
      rw [hh]
      ring
    · convert! ih hl u.2 g (p :: k) (by simp only [List.length_cons]; omega) using 1
      funext a q
      rw [hp]
      simp only [pads, List.map_cons, List.prod_cons]
      ring

private lemma weight_le_limit (r t : Factor n) (h : r.1.val ≤ residual t) :
    weight r ≤ limit t := by
  unfold weight limit
  split_ifs with h₁ h₂ h₃
  · exact le_rfl
  · omega
  · omega
  · have hpos : 0 < r.1.val - n := by unfold low at h₁; omega
    have hh : (r.1.val-n).log2 ≤ (residual t-n).log2 := by
      exact (Nat.le_log2 (by omega : residual t-n ≠ 0)).mpr
        ((Nat.log2_self_le hpos.ne').trans (by omega))
    omega

private lemma collect {m e : ℕ} (t : Factor n) (he : e ≤ residual t)
    (U : Addr n × Query n → Poly)
    (hU : Short (fun x : Addr n × Query n => poly x.1) Prod.snd atomic e m U)
    (c : ℕ) : Terms n 1 (limit t) m (fun a q => (U (a,q)).coeff c) := by
  induction hU with
  | zero => simp only [coeff_zero]; exact .zero
  | add _ _ h1 h2 => simp only [coeff_add]; exact .add h1 h2
  | pow j l hj hl ha =>
    have hc : n ≤ cap n := by
      unfold cap low
      rw [mul_add,mul_one]
      omega
    have ht : t.1.val ≤ cap n := Nat.le_of_lt_succ t.1.isLt
    have hcap : j ≤ cap n := by unfold residual at he; omega
    simp only [coeff_mul]
    refine terms_sum _ (fun u : ℕ × ℕ => fun a q =>
      (poly a ^ j).coeff u.1 * (l.map (fun f : Query n → Poly => f q)).prod.coeff u.2) ?_
    intro u _
    by_cases hi : u.1 ≤ n*cap n
    · let r : Factor n := (⟨j, by omega⟩, ⟨u.1, by omega⟩)
      simpa only [val, r, mul_one, pads, List.map_nil, List.prod_nil] using
        terms_product (m := m) l ha r (weight_le_limit r t (hj.trans he)) u.2
          (fun _ => 1) [] (by simpa using hl)
    · have hzero (a : Addr n) : (poly a ^ j).coeff u.1 = 0 :=
        coeff_eq_zero_of_natDegree_lt
          ((poly_bound a j).trans_lt ((Nat.mul_le_mul_left n hcap).trans_lt (lt_of_not_ge hi)))
      simp only [hzero, zero_mul]
      exact .zero

/-- At the second query read each public coefficient times a monomial
in the first share. The error uses powers at most ⌊(e+n)/2⌋ and one
possible pad per hidden bit. Constants are read without any error. -/
theorem peel_monomial (t : Factor n) (S : Finset (Fin n)) :
    ∃ I : Query n → Bit, (S = ∅ → ∀ p, I p = val p.1 t) ∧
      Terms n 1 (limit t) S.card (fun a q => val a t * (∏ j ∈ S, q.1 j) + I (inc a q)) := by
  by_cases hem : S = ∅
  · refine ⟨fun p => val p.1 t, fun _ _ => rfl, ?_⟩
    simp only [hem, prod_empty, mul_one, inc, CharTwo.add_self_eq_zero]
    exact .zero
  obtain ⟨U,hU,I,hI⟩ := ordinary (fun x : Addr n × Query n => poly x.1)
    (fun x => inc x.1 x.2) Prod.snd atomic t.1.val (S.toList.map bitSlots)
    ⟨fun p => poly p.1, fun _ => rfl⟩
    (by
      intro b hb
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
      exact bitSlots_aligned i)
    (by
      intro b hb
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
      exact bitSlots_atomic i)
  refine ⟨fun p => (I p).coeff t.2.val, fun hs => (hem hs).elim, ?_⟩
  rw [List.length_map, length_toList] at hU
  have he : (t.1.val+S.card)/2 ≤ residual t := by
    have hs : S.card ≤ n := by simpa using S.card_le_univ
    unfold residual
    omega
  have heq (a : Addr n) (q : Query n) :
      val a t * (∏ j ∈ S, q.1 j) + (I (inc a q)).coeff t.2.val = (U (a,q)).coeff t.2.val := by
    have h := congrArg (fun p : Poly => p.coeff t.2.val) (hI (a,q))
    simp only [read_bitSlots, coeff_mul_C, coeff_add, prod_map_toList] at h
    rw [val, h, add_comm, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  simp_rw [heq]
  exact collect t he U hU _

end
end PolyPIR.Fast
