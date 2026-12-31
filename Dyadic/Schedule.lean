import Dyadic.Setup
import Sequential.Digit

/-!
Grouping for the dyadic public transfer. A low pair is a single
coefficient by Frobenius. A high singleton has lower weight after
one error. We count the whole list, including an unused low factor.
-/

set_option autoImplicit false

namespace PolyPIR.Fast
noncomputable section

open Finset Polynomial
variable {n : ℕ}

private lemma pair_factor (u v : Factor n)
    (hu : u.1.val ≤ low n) (hv : v.1.val ≤ low n) :
    ∃ t : Factor n, ∀ a : Addr n, val a t = val a u * val a v := by
  by_cases hi : u.2.val ≤ n * u.1.val
  · by_cases hj : v.2.val ≤ n * v.1.val
    · let e := u.1.val + v.1.val * gap n
      let c := v.2.val * gap n + u.2.val
      have he : e ≤ cap n := by
        calc
          e ≤ low n + low n * gap n := Nat.add_le_add hu (Nat.mul_le_mul_right _ hv)
          _ = cap n := by unfold cap; ring
      have hc : c ≤ n * cap n := by
        calc
          c ≤ n * v.1.val * gap n + n * u.1.val :=
            Nat.add_le_add (Nat.mul_le_mul_right _ hj) hi
          _ = n * e := by unfold e; ring
          _ ≤ n * cap n := Nat.mul_le_mul_left n he
      refine ⟨(⟨e, Nat.lt_succ_of_le he⟩, ⟨c, Nat.lt_succ_of_le hc⟩), fun a => ?_⟩
      have hd := (Nat.mul_le_mul_left n hu).trans_lt (dy_large (n * low n))
      simp only [val, e, c, gap, pow_add, pow_mul]
      exact take_digit _ _ _ _ _ ((poly_bound a _).trans_lt hd) (hi.trans_lt hd)
    · refine ⟨v, fun a => ?_⟩
      have hz : val a v = 0 := coeff_eq_zero_of_natDegree_lt
        ((poly_bound a _).trans_lt (lt_of_not_ge hj))
      rw [hz, mul_zero]
  · refine ⟨u, fun a => ?_⟩
    have hz : val a u = 0 := coeff_eq_zero_of_natDegree_lt
      ((poly_bound a _).trans_lt (lt_of_not_ge hi))
    rw [hz, zero_mul]

private lemma log_step {u v : ℕ} (hu : 0 < u) (h : 2*u ≤ v) :
    u.log2 + 1 ≤ v.log2 := by
  apply (Nat.le_log2 (by omega : v ≠ 0)).mpr
  rw [pow_succ, Nat.mul_comm]
  exact (Nat.mul_le_mul_left 2 (Nat.log2_self_le hu.ne')).trans h

private lemma bits_bound {u : ℕ} (h : u ≤ cap n) : u.log2 + 1 ≤ J n := by
  by_cases hu : u = 0
  · subst u
    simp [J]
  have hc : cap n ≠ 0 := by omega
  exact Nat.succ_le_succ ((Nat.le_log2 hc).mpr ((Nat.log2_self_le hu).trans h))

private lemma weight_bound (t : Factor n) : weight t ≤ 3*J n := by
  have he : t.1.val ≤ cap n := Nat.le_of_lt_succ t.1.isLt
  have h := bits_bound ((Nat.sub_le t.1.val n).trans he)
  unfold weight
  split <;> omega

lemma cost_bound (l : List (Factor n)) : cost l ≤ 3*J n*l.length := by
  induction l with
  | nil => simp [cost]
  | cons t l ih =>
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact Nat.add_le_add (weight_bound t) ih

private lemma empty_terminal : Terminal ([] : List (Factor n)) :=
  ⟨(0,0), fun _ => by simp [piece, val]⟩

lemma cost_pos {l : List (Factor n)} (h : ¬Terminal l) : 0 < cost l := by
  cases l with
  | nil => exact (h empty_terminal).elim
  | cons t l =>
    change 0 < weight t + cost l
    unfold weight J
    omega

private lemma low_terminal (hn : 2 ≤ n) (t : Factor n) (ht : t.1.val ≤ low n) :
    Terminal [t] := by
  by_cases hc : t.2.val ≤ n * low n
  · exact ⟨(⟨t.1.val, Nat.lt_succ_of_le ht⟩, ⟨t.2.val, Nat.lt_succ_of_le hc⟩), fun a => by
      simp [piece, val]⟩
  have h₁ : 1 < n * low n + 1 := by
    have hp : 0 < n := by omega
    exact Nat.succ_lt_succ (Nat.mul_pos hp (Nat.mul_pos (by decide : 0 < 4) hp))
  refine ⟨(0, ⟨1,h₁⟩), fun a => ?_⟩
  have hz : val a t = 0 :=
    coeff_eq_zero_of_natDegree_lt
      (((poly_bound a _).trans (Nat.mul_le_mul_left n ht)).trans_lt (lt_of_not_ge hc))
  simp only [piece, List.map_singleton, List.prod_singleton, hz]
  change 0 = (poly a ^ (0 : ℕ)).coeff 1
  rw [pow_zero, coeff_one]
  simp

private lemma high_drop (t : Factor n) (ht : ¬t.1.val ≤ low n) :
    limit t + 1 ≤ weight t := by
  rw [weight, ite_eq_right ht, limit]
  split
  · omega
  next h =>
    have h' : (residual t - n).log2 + 1 ≤ (t.1.val - n).log2 := by
      unfold low residual at *
      apply log_step <;> omega
    omega

private lemma pair_drop (u v t : Factor n) : limit t + 1 ≤ cost [u,v] := by
  have he : t.1.val ≤ cap n := Nat.le_of_lt_succ t.1.isLt
  have h := bits_bound (n := n) (u := residual t - n) (by unfold residual; omega)
  change limit t + 1 ≤ weight u + (weight v + 0)
  have hj : 0 < J n := by unfold J; omega
  unfold weight limit
  split_ifs <;> omega

/-- Each group uses a single key. Replacing the whole group by any
residual of the key saves at least one unit of cost. -/
private structure Group (n : ℕ) where
  part : List (Factor n)
  key : Factor n
  correct : ∀ a, piece part a = val a key
  lower : 1 ≤ part.length
  upper : part.length ≤ 2
  saves : limit key + 1 ≤ cost part

private structure Packing (l : List (Factor n)) (g : ℕ) where
  extra : List (Factor n)
  leftover : extra = [] ∨ ∃ u, extra = [u] ∧ u.1.val ≤ low n
  groups : Fin g → Group n
  prod_eq : ∀ a, piece l a = piece extra a * ∏ i, piece (groups i).part a
  len_eq : l.length = extra.length + ∑ i, (groups i).part.length
  cost_eq : cost l = cost extra + ∑ i, cost (groups i).part

private lemma packing (l : List (Factor n)) : ∃ g, Nonempty (Packing l g) := by
  induction l with
  | nil =>
    exact ⟨0, ⟨⟨[], .inl rfl, Fin.elim0, by simp, by simp, by simp⟩⟩⟩
  | cons t l ih =>
    obtain ⟨g, ⟨e, he, f, hp, hl, hw⟩⟩ := ih
    by_cases ht : t.1.val ≤ low n
    · rcases he with rfl | ⟨u, rfl, hu⟩
      · refine ⟨g, ⟨⟨[t], .inr ⟨t, rfl, ht⟩, f, ?_, ?_, ?_⟩⟩⟩
        · intro a
          change val a t * piece l a = _
          rw [hp a]
          simp [piece]
        · rw [List.length_cons, hl]
          simp [Nat.add_comm]
        · change weight t + cost l = _
          rw [hw]
          simp [cost]
      · obtain ⟨k, hk⟩ := pair_factor t u ht hu
        let b : Group n := ⟨[t,u], k, fun a => by simp [piece, hk], by simp, by simp,
          pair_drop t u k⟩
        refine ⟨g+1, ⟨⟨[], .inl rfl, Fin.cons b f, ?_, ?_, ?_⟩⟩⟩
        · intro a
          change val a t * piece l a = _
          rw [hp a, Fin.prod_univ_succ]
          simp [b, piece, mul_assoc]
        · rw [List.length_cons, hl, Fin.sum_univ_succ]
          simp [b]
          omega
        · change weight t + cost l = _
          rw [hw, Fin.sum_univ_succ]
          simp [b, cost, add_assoc]
    · let b : Group n := ⟨[t], t, fun a => by simp [piece], by simp, by simp,
        by simpa [cost] using high_drop t ht⟩
      refine ⟨g+1, ⟨⟨e, he, Fin.cons b f, ?_, ?_, ?_⟩⟩⟩
      · intro a
        change val a t * piece l a = _
        rw [hp a, Fin.prod_univ_succ]
        simp [b, piece, mul_left_comm]
      · rw [List.length_cons, hl, Fin.sum_univ_succ]
        simp [b]
        omega
      · change weight t + cost l = _
        rw [hw, Fin.sum_univ_succ]
        simp [b, cost, add_left_comm]

private lemma round_saving (l : List (Factor n)) {s : ℕ} (h : l.length ≤ 6*s) :
    (cost l + 18*J n - 1) / (18*J n) ≤ s := by
  have hpos : 0 < 18*J n := by unfold J; positivity
  have hcost : cost l ≤ s*(18*J n) := by
    calc
      cost l ≤ 3*J n*l.length := cost_bound l
      _ ≤ 3*J n*(6*s) := Nat.mul_le_mul_left _ h
      _ = _ := by ring
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hpos, Nat.succ_mul s]
  omega

/-- Pair the low factors and use each high factor alone. A strict majority
of clean groups suffices even for an even group count. If at least half the
groups use residuals, their total saving is at least the required fraction
of the cost of the full list, including any unpaired low factor. -/
theorem plan (hn : 2 ≤ n) (l : List (Factor n)) :
    Terminal l ∨ ∃ g, Nonempty (Plan l g) := by
  obtain ⟨g, ⟨e, he, f, hp, hl, hw⟩⟩ := packing l
  by_cases hg : g = 0
  · subst g
    simp only [Finset.univ_eq_empty, prod_empty, mul_one] at hp
    have ht : Terminal e := by
      rcases he with rfl | ⟨u, rfl, hu⟩
      · exact empty_terminal
      · exact low_terminal hn u hu
    obtain ⟨t, ht⟩ := ht
    exact .inl ⟨t, fun a => (hp a).trans (ht a)⟩
  have hlow : g ≤ ∑ i, (f i).part.length := by
    simpa using sum_le_sum (s := univ) (fun (i : Fin g) _ => (f i).lower)
  refine .inr ⟨g, ⟨⟨e, fun i => (f i).part, fun i => (f i).key, hp, fun i => (f i).correct,
    Nat.pos_of_ne_zero hg, by omega, ?_, ?_⟩⟩⟩
  · intro S _
    rw [hl]
    refine Nat.add_le_add_left (sum_le_sum fun i _ => ?_) _
    split
    · exact (f i).lower
    · exact le_rfl
  · intro S hS
    have he' : e.length ≤ 1 := by
      rcases he with rfl | ⟨u, rfl, _⟩ <;> simp
    have hu : ∑ i, (f i).part.length ≤ g*2 := by
      simpa using sum_le_sum (s := univ) (fun (i : Fin g) _ => (f i).upper)
    have hsave := round_saving l (s := S.card) (by omega)
    have hsum : (∑ i, if i ∈ S then limit (f i).key else cost (f i).part) +
        (∑ i : Fin g, if i ∈ S then 1 else 0) ≤ ∑ i, cost (f i).part := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      split
      · exact (f i).saves
      · simp
    have hcard : (∑ i : Fin g, if i ∈ S then 1 else 0) = S.card := by
      simp
    rw [hcard] at hsum
    unfold budget
    omega

end
end PolyPIR.Fast
