import Sequential.Setup
import Sequential.Digit
import Sequential.Ordinary

/-!
The large list of public powers gives a slot pair for each hidden bit.
Extracting a coefficient after the ordinary reduction leaves one small
public entry times a function of the hidden word and at most n raw pads.
-/

set_option autoImplicit false

namespace PolyPIR
noncomputable section

open Polynomial Finset

variable {n : ℕ}

private lemma peels_sum {ι : Type} (s : Finset ι) (f : ι → Expr n)
    (h : ∀ i ∈ s, Peels n (f i)) :
    Peels n (fun a q => ∑ i ∈ s, f i a q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact .add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private def atomic (f : Query n → Poly) : Prop :=
  ∀ c, (∃ h : Addr n → Bit, ∀ q, (f q).coeff c = h q.1) ∨
       (∃ p : Pick n, ∀ q, (f q).coeff c = raw q p.1 p.2)

/-- The coefficient of a product of slots can be collected with one
new raw pad at most per slot. The list l records the slots still left. -/
private lemma peels_product (l : List (Query n → Poly)) (ha : ∀ f ∈ l, atomic f)
    (t : Small n) (c : ℕ) (g : Addr n → Bit) (k : List (Pick n))
    (hk : k.length + l.length ≤ n) :
    Peels n (fun a q => val a t * g q.1 * pads q k *
      (l.map (fun f : Query n → Poly => f q)).prod.coeff c) := by
  induction l generalizing c g k with
  | nil =>
    by_cases hc : c = 0
    · simp only [List.map_nil, List.prod_nil, hc, coeff_one, ite_true, mul_one]
      exact .rest _ _ _ (by simpa using hk)
    · simp only [List.map_nil, List.prod_nil, coeff_one, ite_eq_right hc, mul_zero]
      exact .zero
  | cons f l ih =>
    have hl (b) (hb : b ∈ l) := ha b (by simp [hb])
    simp only [List.length_cons] at hk
    simp only [List.map_cons, List.prod_cons, coeff_mul, Finset.mul_sum]
    refine peels_sum _ (fun u : ℕ × ℕ => fun a q =>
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

private lemma collect {m : ℕ} (hm : m ≤ n) (U : Addr n × Query n → Poly)
    (hU : Short (fun x : Addr n × Query n => poly x.1) Prod.snd atomic m U)
    (c : ℕ) : Peels n (fun a q => (U (a,q)).coeff c) := by
  induction hU with
  | zero => simp only [coeff_zero]; exact .zero
  | add _ _ h1 h2 => simp only [coeff_add]; exact .add h1 h2
  | pow j l hj hl ha =>
    simp only [coeff_mul]
    refine peels_sum _ (fun u : ℕ × ℕ => fun a q =>
      (poly a ^ j).coeff u.1 * (l.map (fun f : Query n → Poly => f q)).prod.coeff u.2) ?_
    intro u _
    by_cases hi : u.1 ≤ n*n
    · let t : Small n := (⟨j, by omega⟩, ⟨u.1, by omega⟩)
      simpa only [val, t, mul_one, pads, List.map_nil, List.prod_nil] using
        peels_product l ha t u.2 (fun _ => 1) [] (by simpa using hl.trans hm)
    · have hzero (a : Addr n) : (poly a ^ j).coeff u.1 = 0 :=
        coeff_eq_zero_of_natDegree_lt
          ((poly_bound a j).trans_lt ((Nat.mul_le_mul_left n (by omega : j ≤ n)).trans_lt
            (lt_of_not_ge hi)))
      simp only [hzero, zero_mul]
      exact .zero

/-- Raw coordinates of a translated pad give exactly the shift used
by the polynomial slots. -/
private lemma raw_inc (a : Addr n) (q : Query n) (r : Large n) (i : Fin n) :
    raw (inc a q) r i = raw q r i + q.1 i * val a r := by
  simp [raw, inc, offset, column, coord, smul_eq_mul, mul_comm]

private def table (i : Fin n) (j : ℕ) (hj : j ≤ cap n) (q : Query n) : Poly :=
  ∑ l : Fin (n * cap n + 1), C (raw q (⟨j, Nat.lt_succ_of_le hj⟩, l) i) * X ^ l.val

private lemma table_atomic (i : Fin n) (j : ℕ) (hj : j ≤ cap n) :
    atomic (table i j hj) := by
  intro t
  by_cases ht : t < n * cap n + 1
  · let r : Large n := (⟨j, Nat.lt_succ_of_le hj⟩, ⟨t, ht⟩)
    exact .inr ⟨(r,i), fun q =>
      poly_coeff (fun l : Fin (n * cap n + 1) => raw q (r.1,l) i) ⟨t,ht⟩⟩
  · refine .inl ⟨fun _ => 0, fun q => ?_⟩
    simp only [table, finsetSum_coeff, coeff_C_mul_X_pow]
    exact sum_eq_zero fun l _ => ite_eq_right (by omega)

private lemma table_inc (i : Fin n) (j : ℕ) (hj : j ≤ cap n)
    (a : Addr n) (q : Query n) :
    table i j hj (inc a q) = table i j hj q + C (q.1 i) * poly a ^ j := by
  have hd := (poly_bound a j).trans (Nat.mul_le_mul_left n hj)
  have he := (poly a ^ j).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd)
  rw [sum_range] at he
  simp only [table, raw_inc, val, map_add, map_mul, add_mul, sum_add_distrib]
  simp_rw [mul_assoc]
  rw [← mul_sum, ← he]

private def bitSlots (i : Fin n) : SlotPair (Query n) (Query n) where
  f j q := if j = 0 then C (q.1 i) else if h : j ≤ cap n then table i j h q else 0
  g j q := if j = 0 then 0 else if h : j ≤ cap n then table i j h q else 0

private lemma bitSlots_atomic (i : Fin n) (j : ℕ) : atomic ((bitSlots i).f j) := by
  by_cases hj : j = 0
  · exact fun t => .inl ⟨fun y => (C (y i)).coeff t, fun q => by simp [bitSlots,hj]⟩
  by_cases hc : j ≤ cap n
  · simpa only [bitSlots, ite_eq_right hj, dite_eq_left hc] using table_atomic i j hc
  exact fun _ => .inl ⟨fun _ => 0, fun _ => by simp [bitSlots,hj,hc]⟩

private lemma bitSlots_aligned {e : ℕ} (he : e ≤ cap n) (i : Fin n) :
    Aligned (fun x : Addr n × Query n => poly x.1) (fun x => inc x.1 x.2)
      Prod.snd e (bitSlots i) := by
  rintro ⟨a,q⟩
  refine ⟨C (q.1 i), fun j hj => ?_⟩
  by_cases h0 : j = 0
  · simp [bitSlots, h0, CharTwo.add_self_eq_zero]
  · have hc := hj.trans he
    simpa only [bitSlots, ite_eq_right h0, dite_eq_left hc] using table_inc i j hc a q

private lemma read_bitSlots (l : List (Fin n)) (q : Query n) :
    readBank (l.map bitSlots) q = C (l.map q.1).prod := by
  induction l with
  | nil => simp [readBank]
  | cons i l ih =>
    rw [List.map_cons, readBank_cons, ih]
    simp [bitSlots]

/-- Extract any coefficient after the ordinary reduction. The incoming
function sees only the incoming name. -/
private lemma peel_coeff (e v : ℕ) (he : e ≤ cap n) (l : List (Fin n)) (hl : l.length ≤ n) :
    Peels n (fun a q => (poly a ^ e).coeff v * (l.map q.1).prod) := by
  obtain ⟨U,hU,I,hI⟩ := ordinary (fun x : Addr n × Query n => poly x.1)
    (fun x => inc x.1 x.2) Prod.snd atomic e (l.map bitSlots)
    ⟨fun p => poly p.1, fun _ => rfl⟩
    (by
      intro b hb
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
      exact bitSlots_aligned he i)
    (by
      intro b hb
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
      exact bitSlots_atomic i)
  have hc := collect (by simpa using hl : (l.map bitSlots).length ≤ n) U hU v
  have heq (a : Addr n) (q : Query n) :
      (poly a ^ e).coeff v * (l.map q.1).prod =
      (I (inc a q)).coeff v + (U (a,q)).coeff v := by
    have h := congrArg (fun p : Poly => p.coeff v) (hI (a,q))
    simpa only [read_bitSlots, coeff_mul_C, coeff_add] using h
  simp_rw [heq]
  exact .add (.incoming (fun p => (I p).coeff v)) hc

/-- Absorb one public bit and one small coefficient against an arbitrary
squarefree monomial in the old word. -/
theorem peel_monomial (t : Small n) (i : Fin n) (S : Finset (Fin n)) :
    Peels n (fun a q => a i * val a t * ∏ j ∈ S, q.1 j) := by
  have ht : t.1.val ≤ n := Nat.le_of_lt_succ t.1.isLt
  have hv : t.2.val < dy (n*n) :=
    (Nat.le_of_lt_succ t.2.isLt).trans_lt (dy_large _)
  have he : t.1.val + dy (n*n) ≤ cap n := Nat.add_le_add_right ht _
  have hl : S.toList.length ≤ n := by
    rw [length_toList]
    simpa using S.card_le_univ
  have hd (a : Addr n) : (poly a ^ t.1.val).natDegree < dy (n*n) :=
    ((poly_bound a _).trans (Nat.mul_le_mul_left n ht)).trans_lt (dy_large _)
  have h (a : Addr n) :
      (poly a ^ (t.1.val + dy (n*n))).coeff (i.val * dy (n*n) + t.2.val) =
        a i * val a t := by
    rw [pow_add, take_digit _ _ _ _ _ (hd a) hv, poly_coeff, mul_comm]
    rfl
  simpa [h] using
    peel_coeff _ (i.val * dy (n*n) + t.2.val) he S.toList hl

end
end PolyPIR
