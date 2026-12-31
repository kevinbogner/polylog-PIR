import Sequential.Ordinary

/-!
A slot starts at zero, moves to one and subsequently doubles.
The current exponent p of the first slot and the remaining power e
are charged together. Advancing leaves e + p unchanged. Removing a
slot costs at most p + 1 and consumes that same amount of power.
This bounds the final visible power by half the original power
plus half the number of slots.
-/

set_option autoImplicit false

namespace PolyPIR.Fast

variable {X Y R : Type} {a b m : ℕ}

/-- Only zero and Frobenius powers occur in the bank. -/
def Mesh (j : ℕ) : Prop := j = 0 ∨ ∃ k : ℕ, j = 2^k

/-- All changes on one slot are controlled by the same multiplier. -/
def Aligned (W : X → Poly) (inc : X → Y) (old : X → R) (B : SlotPair R Y) : Prop :=
  ∀ x, ∃ U : Poly, ∀ j, Mesh j → B.g j (inc x) = B.f j (old x) + U * W x ^ j

/-- A sum of old products of length at most m times powers through a. -/
inductive Short (W : X → Poly) (old : X → R) (P : (R → Poly) → Prop) (a m : ℕ) :
    (X → Poly) → Prop
  | pow (j : ℕ) (l : List (R → Poly)) (hj : j ≤ a) (hl : l.length ≤ m)
      (hp : ∀ f ∈ l, P f) :
      Short W old P a m (fun x => W x ^ j * (l.map (fun f => f (old x))).prod)
  | zero : Short W old P a m (fun _ => 0)
  | add {f g} : Short W old P a m f → Short W old P a m g →
      Short W old P a m (fun x => f x + g x)

variable {W : X → Poly} {inc : X → Y} {old : X → R} {P : (R → Poly) → Prop}

private lemma Short.extend {f : X → Poly} (h : Short W old P a m f)
    (B : SlotPair R Y) (p s : ℕ) (hb : ∀ j, P (B.f j)) (hs : a + s ≤ b) :
    Short W old P b (m + 1)
      (fun x => (W x ^ s * B.f p (old x) + B.f (p+s) (old x)) * f x) := by
  induction h with
  | zero =>
    simp only [mul_zero]
    exact .zero
  | add _ _ h1 h2 =>
    simp only [mul_add]
    exact .add h1 h2
  | pow j l hj hl hp =>
    have hlen (i : ℕ) : (B.f i :: l).length ≤ m + 1 := by simp [hl]
    have hmem (i : ℕ) : ∀ f ∈ B.f i :: l, P f := by
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact hb i
      · exact hp f hf
    have he (x : X) (v : Poly) :
        (W x ^ s * B.f p (old x) + B.f (p+s) (old x)) * (W x ^ j * v) =
          W x ^ (j+s) * (B.f p (old x) * v) +
          W x ^ j * (B.f (p+s) (old x) * v) := by
      rw [pow_add]
      ring
    simp_rw [he]
    have h₀ := Short.pow (W := W) (old := old) (a := b) (m := m + 1)
      (j+s) (B.f p :: l) (by omega) (hlen p) (hmem p)
    have h₁ := Short.pow (W := W) (old := old) (a := b) (m := m + 1)
      j (B.f (p+s) :: l) (by omega) (hlen _) (hmem _)
    simpa only [List.map_cons, List.prod_cons] using h₀.add h₁

private lemma Aligned.factor_fixed {B : SlotPair R Y} (h : Aligned W inc old B)
    {p s : ℕ} (hp : Mesh p) (hs : Mesh (p+s)) (x : X) :
    W x ^ s * B.f p (old x) + B.f (p+s) (old x) =
    W x ^ s * B.g p (inc x) + B.g (p+s) (inc x) := by
  obtain ⟨U, hU⟩ := h x
  have he : W x ^ s * (U * W x ^ p) = U * W x ^ (p+s) := by
    rw [pow_add]
    ring
  rw [hU _ hp, hU _ hs, mul_add, add_add_add_comm, he,
    CharTwo.add_self_eq_zero, add_zero]

private lemma jump {p : ℕ} (hp : Mesh p) :
    ∃ s : ℕ, 0 < s ∧ s ≤ p + 1 ∧ Mesh (p+s) := by
  rcases hp with rfl | ⟨k, rfl⟩
  · exact ⟨1, by decide, by decide, .inr ⟨0, rfl⟩⟩
  · refine ⟨2^k, by positivity, by omega, .inr ⟨k+1, ?_⟩⟩
    rw [pow_succ, mul_two]

private noncomputable def readHead (p : ℕ) (l : List (SlotPair R Y)) (r : R) : Poly :=
  match l with
  | [] => 1
  | B :: t => B.f p r * readBank t r

private lemma readHead_zero (l : List (SlotPair R Y)) (r : R) :
    readHead 0 l r = readBank l r := by
  cases l <;> rfl

private lemma next_step (B : SlotPair R Y) (l : List (SlotPair R Y))
    (W : Poly) (r : R) (e p s : ℕ) (hs : s ≤ e) (U V : Poly) :
    W ^ e * readHead p (B :: l) r + ((W ^ s * B.f p r + B.f (p+s) r) * U + V) =
    (W ^ s * B.f p r + B.f (p+s) r) * (W ^ (e-s) * readHead 0 l r + U) +
      (W ^ (e-s) * readHead (p+s) (B :: l) r + V) := by
  rw [readHead_zero]
  simp only [readHead]
  let T := W ^ (e-s) * (B.f (p+s) r * readBank l r)
  let L := W ^ e * (B.f p r * readBank l r) + ((W ^ s * B.f p r + B.f (p+s) r) * U + V)
  have he : W ^ e = W ^ (e-s) * W ^ s := by rw [← pow_add, Nat.sub_add_cancel hs]
  calc
    _ = L + (T + T) := by rw [CharTwo.add_self_eq_zero, add_zero]
    _ = _ := by unfold L T; rw [he]; ring

private lemma ordinary_aux (W : X → Poly) (inc : X → Y) (old : X → R)
    (P : (R → Poly) → Prop) (e p : ℕ) (l : List (SlotPair R Y))
    (hW : ∃ w : Y → Poly, ∀ x, W x = w (inc x))
    (h : ∀ B ∈ l, Aligned W inc old B) (hp : ∀ B ∈ l, ∀ j, P (B.f j))
    (hm : Mesh p) :
    ∃ U : X → Poly, Short W old P ((e+p+l.length)/2) l.length U ∧
      ∃ I : Y → Poly, ∀ x, W x ^ e * readHead p l (old x) + U x = I (inc x) := by
  obtain ⟨w, hw⟩ := hW
  induction e using Nat.strong_induction_on generalizing p l with
  | ind e ih =>
    cases l with
    | nil =>
      exact ⟨fun _ => 0, .zero, fun y => w y ^ e, fun x => by simp [readHead, hw]⟩
    | cons B l =>
      have hB := h B (by simp)
      have hpB := hp B (by simp)
      have hl (b) (hb : b ∈ l) := h b (by simp [hb])
      have hpl (b) (hb : b ∈ l) := hp b (by simp [hb])
      obtain ⟨s, hs, hs', hm'⟩ := jump hm
      by_cases he : s ≤ e
      · have hlt : e-s < e := by omega
        obtain ⟨U, hU, I, hi⟩ := ih (e-s) hlt 0 l hl hpl (.inl rfl)
        obtain ⟨V, hV, J, hj⟩ := ih (e-s) hlt (p+s) (B :: l) h hp hm'
        have hv : e-s+(p+s) = e+p := by omega
        rw [hv] at hV
        have hcap : (e-s+0+l.length)/2 + s ≤ (e+p+(B :: l).length)/2 := by
          simp only [List.length_cons]
          omega
        refine ⟨fun x => (W x ^ s * B.f p (old x) + B.f (p+s) (old x)) * U x + V x,
          (hU.extend B p s hpB hcap).add hV,
          fun y => (w y ^ s * B.g p y + B.g (p+s) y) * I y + J y, fun x => ?_⟩
        dsimp only
        rw [next_step _ _ _ _ _ _ _ he, hB.factor_fixed hm hm' x, hi, hj, hw]
      · refine ⟨fun x => W x ^ e * readHead p (B :: l) (old x), ?_, fun _ => 0,
          fun _ => CharTwo.add_self_eq_zero _⟩
        let k := B.f p :: l.map (fun b => b.f 0)
        have hk : ∀ f ∈ k, P f := by
          intro f hf
          rcases List.mem_cons.mp hf with rfl | hf
          · exact hpB p
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hf
            exact hpl b hb 0
        simpa only [k, List.map_cons, List.prod_cons, List.map_map, Function.comp_def,
          readHead, readBank] using
          (Short.pow (W := W) (old := old) (m := (B :: l).length)
            (a := (e+p+(B :: l).length)/2) e k
            (by simp only [List.length_cons]; omega) (by simp [k]) hk)

/-- Recover any power times the old reading, with a residual of visible
degree at most half the sum of that power and the number of slots.
The old product length is bounded separately by the number of slots. -/
theorem ordinary (W : X → Poly) (inc : X → Y) (old : X → R)
    (P : (R → Poly) → Prop) (e : ℕ) (l : List (SlotPair R Y))
    (hW : ∃ w : Y → Poly, ∀ x, W x = w (inc x))
    (h : ∀ B ∈ l, Aligned W inc old B) (hp : ∀ B ∈ l, ∀ j, P (B.f j)) :
    ∃ U : X → Poly, Short W old P ((e+l.length)/2) l.length U ∧
      ∃ I : Y → Poly, ∀ x, W x ^ e * readBank l (old x) = I (inc x) + U x := by
  obtain ⟨U, hU, I, hi⟩ := ordinary_aux W inc old P e 0 l hW h hp (.inl rfl)
  rw [Nat.add_zero] at hU
  refine ⟨U, hU, I, fun x => ?_⟩
  rw [← readHead_zero, ← hi, add_assoc, CharTwo.add_self_eq_zero, add_zero]

end PolyPIR.Fast
