import Sequential.Setup

/-!
For a list of aligned slots, replace an explicit power of the public
polynomial by an incoming function and terms of smaller public degree.
Each old product in those terms uses at most the length of the list.
The slots may reuse the same underlying names or entries.

The recurrence is adapted from the earlier affine PIR remainder proof.
-/

set_option autoImplicit false

namespace PolyPIR

variable {X Y R : Type} {a e : ℕ}

/-- An old and incoming list of readings on one slot. -/
structure SlotPair (R Y : Type) where
  f : ℕ → R → Poly
  g : ℕ → Y → Poly

/-- All the changes on a fixed slot are multiples of successive powers
of W, with the same multiplier for each power. -/
def Aligned (W : X → Poly) (inc : X → Y) (old : X → R) (e : ℕ)
    (B : SlotPair R Y) : Prop :=
  ∀ x, ∃ U : Poly, ∀ j ≤ e, B.g j (inc x) = B.f j (old x) + U * W x ^ j

/-- A sum of powers below a. Each accompanying old product has at most a
factors from the chosen class P. -/
inductive Short (W : X → Poly) (old : X → R) (P : (R → Poly) → Prop) (a : ℕ) :
    (X → Poly) → Prop
  | pow (j : ℕ) (l : List (R → Poly)) (hj : j < a) (hl : l.length ≤ a)
      (hp : ∀ f ∈ l, P f) :
      Short W old P a (fun x => W x ^ j * (l.map (fun f => f (old x))).prod)
  | zero : Short W old P a (fun _ => 0)
  | add {f g} : Short W old P a f → Short W old P a g →
      Short W old P a (fun x => f x + g x)

variable {W : X → Poly} {inc : X → Y} {old : X → R} {P : (R → Poly) → Prop}

lemma Short.extend {f : X → Poly} (h : Short W old P a f)
    (B : SlotPair R Y) (hb : ∀ j, P (B.f j)) :
    Short W old P (a + 1)
      (fun x => (W x * B.f 0 (old x) + B.f 1 (old x)) * f x) := by
  induction h with
  | zero =>
    simp only [mul_zero]
    exact .zero
  | add _ _ h1 h2 =>
    simp only [mul_add]
    exact .add h1 h2
  | pow j l hj hl hp =>
    have hlen (i : ℕ) : (B.f i :: l).length ≤ a + 1 := by simp [hl]
    have hmem (i : ℕ) : ∀ f ∈ B.f i :: l, P f := by
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact hb i
      · exact hp f hf
    have he (x : X) (p : Poly) :
        (W x * B.f 0 (old x) + B.f 1 (old x)) * (W x ^ j * p) =
          W x ^ (j+1) * (B.f 0 (old x) * p) + W x ^ j * (B.f 1 (old x) * p) := by ring
    simp_rw [he]
    have h₀ := Short.pow (W := W) (old := old) (a := a + 1)
      (j+1) (B.f 0 :: l) (by omega) (hlen 0) (hmem 0)
    have h₁ := Short.pow (W := W) (old := old) (a := a + 1)
      j (B.f 1 :: l) (by omega) (hlen 1) (hmem 1)
    simpa only [List.map_cons, List.prod_cons] using h₀.add h₁

noncomputable def readBank (l : List (SlotPair R Y)) (r : R) : Poly :=
  (l.map (fun B => B.f 0 r)).prod

lemma readBank_cons (B : SlotPair R Y) (l : List (SlotPair R Y)) (r : R) :
    readBank (B :: l) r = B.f 0 r * readBank l r := rfl

def SlotPair.advance (B : SlotPair R Y) : SlotPair R Y :=
  ⟨fun j => B.f (j+1), fun j => B.g (j+1)⟩

lemma Aligned.lower {B : SlotPair R Y} (h : Aligned W inc old (e+1) B) :
    Aligned W inc old e B := by
  intro x
  obtain ⟨U, hU⟩ := h x
  exact ⟨U, fun j hj => hU j (by omega)⟩

lemma Aligned.advance {B : SlotPair R Y} (h : Aligned W inc old (e+1) B) :
    Aligned W inc old e B.advance := by
  intro x
  obtain ⟨U, hU⟩ := h x
  refine ⟨U * W x, fun j hj => ?_⟩
  simp only [SlotPair.advance]
  rw [hU _ (by omega), pow_succ', ← mul_assoc]

lemma Aligned.factor_fixed {B : SlotPair R Y} (h : Aligned W inc old (e+1) B) (x : X) :
    W x * B.f 0 (old x) + B.f 1 (old x) = W x * B.g 0 (inc x) + B.g 1 (inc x) := by
  obtain ⟨U, hU⟩ := h x
  rw [hU _ (by omega), hU 1 (by omega), pow_zero, pow_one, mul_one, mul_add,
    add_add_add_comm, mul_comm (W x) U, CharTwo.add_self_eq_zero, add_zero]

private lemma next_step (B : SlotPair R Y) (l : List (SlotPair R Y))
    (W : Poly) (r : R) (e : ℕ) (U V : Poly) :
    W ^ (e+1) * readBank (B :: l) r + ((W * B.f 0 r + B.f 1 r) * U + V) =
    (W * B.f 0 r + B.f 1 r) * (W ^ e * readBank l r + U) +
      (W ^ e * readBank (B.advance :: l) r + V) := by
  rw [readBank_cons, readBank_cons]
  simp only [SlotPair.advance, zero_add]
  let T := W ^ e * (B.f 1 r * readBank l r)
  let L := W ^ (e+1) * (B.f 0 r * readBank l r) + ((W * B.f 0 r + B.f 1 r) * U + V)
  calc
    _ = L + (T + T) := by rw [CharTwo.add_self_eq_zero, add_zero]
    _ = _ := by unfold L T; ring

private lemma ordinary_aux (W : X → Poly) (inc : X → Y) (old : X → R)
    (P : (R → Poly) → Prop) (e : ℕ) (l : List (SlotPair R Y))
    (hW : ∃ w : Y → Poly, ∀ x, W x = w (inc x))
    (h : ∀ B ∈ l, Aligned W inc old e B) (hp : ∀ B ∈ l, ∀ j, P (B.f j)) :
    ∃ U : X → Poly, Short W old P l.length U ∧
      ∃ I : Y → Poly, ∀ x, W x ^ e * readBank l (old x) + U x = I (inc x) := by
  obtain ⟨w, hw⟩ := hW
  induction e generalizing l with
  | zero =>
    cases l with
    | nil =>
      exact ⟨fun _ => 0, .zero, fun _ => 1, fun x => by simp [readBank]⟩
    | cons B l =>
      refine ⟨fun x => W x ^ 0 * readBank (B :: l) (old x), ?_, fun _ => 0,
        fun _ => CharTwo.add_self_eq_zero _⟩
      let k := (B :: l).map (fun b => b.f 0)
      have hk : ∀ f ∈ k, P f := by
        intro f hf
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hf
        exact hp b hb 0
      simpa only [k, List.map_map, Function.comp_def, readBank] using
        (Short.pow (W := W) (old := old) (a := (B :: l).length) 0 k
          (by simp) (by simp [k]) hk)
  | succ e ih =>
    cases l with
    | nil =>
      exact ⟨fun _ => 0, .zero, fun y => w y ^ (e+1), fun x => by simp [readBank, hw]⟩
    | cons B l =>
      have hB := h B (by simp)
      have hpB := hp B (by simp)
      have hl (b) (hb : b ∈ l) := (h b (by simp [hb])).lower
      have hpl (b) (hb : b ∈ l) := hp b (by simp [hb])
      obtain ⟨U, hU, I, hi⟩ := ih l hl hpl
      obtain ⟨V, hV, J, hj⟩ := ih (B.advance :: l)
        (by
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact hB.advance
          · exact hl b hb)
        (by
          intro b hb j
          rcases List.mem_cons.mp hb with rfl | hb
          · exact hpB (j+1)
          · exact hpl b hb j)
      refine ⟨fun x => (W x * B.f 0 (old x) + B.f 1 (old x)) * U x + V x,
        (hU.extend B hpB).add hV, fun y => (w y * B.g 0 y + B.g 1 y) * I y + J y,
        fun x => ?_⟩
      dsimp only
      rw [next_step, hB.factor_fixed x, hi, hj, hw]

/-- Recover any power times the old reading, with a residual that only
uses explicit powers below the number of slots. -/
theorem ordinary (W : X → Poly) (inc : X → Y) (old : X → R)
    (P : (R → Poly) → Prop) (e : ℕ) (l : List (SlotPair R Y))
    (hW : ∃ w : Y → Poly, ∀ x, W x = w (inc x))
    (h : ∀ B ∈ l, Aligned W inc old e B) (hp : ∀ B ∈ l, ∀ j, P (B.f j)) :
    ∃ U : X → Poly, Short W old P l.length U ∧
      ∃ I : Y → Poly, ∀ x, W x ^ e * readBank l (old x) = I (inc x) + U x := by
  obtain ⟨U, hU, I, hi⟩ := ordinary_aux W inc old P e l hW h hp
  refine ⟨U, hU, I, fun x => ?_⟩
  rw [← hi, add_assoc, CharTwo.add_self_eq_zero, add_zero]

end PolyPIR
