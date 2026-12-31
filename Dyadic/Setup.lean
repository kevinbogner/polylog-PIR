import Sequential.Digit

/-!
Shared definitions for the dyadic protocol. Public multipliers consist of
the n raw address bits. A pad has coordinates for blocks of coefficients
of powers of an address polynomial and their products with the polynomial.
-/

set_option autoImplicit false

namespace PolyPIR.Fast
noncomputable section
open Polynomial

variable {n : ℕ}

def low (n : ℕ) := 4*n
def gap (n : ℕ) := dy (n * low n)
def cap (n : ℕ) := low n * (gap n + 1)
def J (n : ℕ) := (cap n).log2 + 1
def rounds (n : ℕ) := (18*J n)*(4*J n)
def depth (n : ℕ) := 2*n*rounds n
def radix (n : ℕ) := dy (2*n*depth n)

abbrev Small (n : ℕ) := Key n (low n)
abbrev Factor (n : ℕ) := Key n (cap n)
abbrev Last (n : ℕ) := Key n (depth n)

abbrev Slot (n : ℕ) := Fin (radix n) × Fin (radix n + 1)
abbrev Feat (n : ℕ) := Option (Fin n) ⊕ (Slot n × (Fin (n+1) ⊕ Fin (2*n+1)))
abbrev Row (n : ℕ) := Feat n → Bit

def block (z : Addr n) (t : Slot n) : Poly :=
  ∑ j : Fin (n+1), C ((poly z ^ t.1.val).coeff ((n+1)*t.2.val+j.val)) * X^j.val

def column (z : Addr n) : Row n
  | .inl i => coord z i
  | .inr (t, .inl j) => (block z t).coeff j.val
  | .inr (t, .inr j) => (poly z * block z t).coeff j.val

def padSpace (n : ℕ) : Submodule Bit (Row n) :=
  Submodule.span Bit (Set.range (fun z : Addr n => column z + column 0))

abbrev Pad (n : ℕ) := ↥(padSpace n)
instance padFintype (n : ℕ) : Fintype (Pad n) := Fintype.ofFinite _

def offset (y : Addr n) : Pad n :=
  ⟨column y + column 0, Submodule.subset_span (Set.mem_range_self y)⟩

abbrev PadBank (n : ℕ) := Fin n → Pad n
abbrev Query (n : ℕ) := Addr n × PadBank n

def inc (a : Addr n) (q : Query n) : Query n :=
  (a, fun r => q.2 r + a r • offset q.1)

def full (p : Query n) (r : Fin n) : Row n :=
  (p.2 r).val + p.1 r • column 0

def raw (q : Query n) (r i : Fin n) : Bit := (q.2 r).val (.inl (some i))

def sec (y : Addr n) (t : Slot n) (w : Row n) : Poly :=
  (∑ j : Fin (2*n+1), C (w (.inr (t, .inr j))) * X^j.val) +
    (∑ j : Fin (n+1), C (w (.inr (t, .inl j))) * X^j.val) * poly y

def Carries (s : ℕ) (H : Query n → Poly) : Prop :=
  (∀ q, (H q).natDegree ≤ 2*n*s) ∧
  ∃ D : Query n → Polynomial Poly, (∀ p, (D p).natDegree ≤ s) ∧
    ∀ a q, (D (inc a q)).eval (poly q.1) = H q

abbrev Expr (n : ℕ) := Addr n → Query n → Bit

def Answers (f : Expr n) : Prop :=
  ∃ (F : Query n → Small n → Bit) (G : Query n → Last n → Bit),
    ∀ a q, f a q = (∑ j, val a j * F q j) + (∑ j, val q.1 j * G (inc a q) j)

abbrev Pick (n : ℕ) := Fin n × Fin n
def pads (q : Query n) (l : List (Pick n)) : Bit :=
  (l.map (fun p => raw q p.1 p.2)).prod

def weight (t : Factor n) : ℕ :=
  2*J n + if t.1.val ≤ low n then 0 else (t.1.val - n).log2 + 1

def cost (l : List (Factor n)) : ℕ := (l.map weight).sum
def piece (l : List (Factor n)) (a : Addr n) : Bit := (l.map (val a)).prod
def budget (n w : ℕ) := w - (w + 18*J n - 1) / (18*J n)

def Terminal (l : List (Factor n)) : Prop :=
  ∃ t : Small n, ∀ a, piece l a = val a t

inductive Terms (n p w d : ℕ) : Expr n → Prop
  | term (l : List (Factor n)) (g : Addr n → Bit) (b : List (Pick n))
      (hl : l.length ≤ p) (hw : cost l ≤ w) (hb : b.length ≤ d) :
      Terms n p w d (fun a q => piece l a * g q.1 * pads q b)
  | zero : Terms n p w d (fun _ _ => 0)
  | add {f g : Expr n} : Terms n p w d f → Terms n p w d g →
      Terms n p w d (fun a q => f a q + g a q)

def residual (t : Factor n) := (t.1.val + n) / 2

def limit (t : Factor n) :=
  2*J n + if residual t ≤ low n then 0 else (residual t - n).log2 + 1

structure Plan (l : List (Factor n)) (g : ℕ) where
  extra : List (Factor n)
  part : Fin g → List (Factor n)
  key : Fin g → Factor n
  exact_prod : ∀ a, piece l a = piece extra a * ∏ i, piece (part i) a
  correct : ∀ i a, piece (part i) a = val a (key i)
  positive : 0 < g
  small : g ≤ l.length
  count : ∀ S : Finset (Fin g), g ≤ 2*S.card →
    extra.length + (∑ i, if i ∈ S then 1 else (part i).length) ≤ l.length
  drop : ∀ S : Finset (Fin g), g ≤ 2*S.card →
    cost extra + (∑ i, if i ∈ S then limit (key i) else cost (part i)) ≤ budget n (cost l)

end
end PolyPIR.Fast
