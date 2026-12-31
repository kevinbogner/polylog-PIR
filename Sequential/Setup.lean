import Statement

set_option autoImplicit false

namespace PolyPIR
noncomputable section

open Polynomial

abbrev Poly := Polynomial Bit
variable {n : ℕ}

def poly (z : Addr n) : Poly := ∑ i, C (z i) * X^i.val
def dy (x : ℕ) := 2^(x.log2+1)
def cap (n : ℕ) := n + dy (n*n)
def depth (n : ℕ) := n*n
def radix (n : ℕ) := dy (n * depth n)
abbrev Key (n d : ℕ) := Fin (d+1) × Fin (n*d+1)
abbrev Small (n : ℕ) := Key n n
abbrev Large (n : ℕ) := Key n (cap n)
abbrev Last (n : ℕ) := Key n (depth n)
def val {d : ℕ} (a : Addr n) (r : Key n d) : Bit := (poly a ^ r.1.val).coeff r.2.val

abbrev Slot (n : ℕ) := Fin (radix n) × Fin (n * radix n + 1)
abbrev Feat (n : ℕ) := Option (Fin n) ⊕ (Slot n × Option (Fin n))
abbrev Row (n : ℕ) := Feat n → Bit

def coord (z : Addr n) : Option (Fin n) → Bit
  | none => 1
  | some i => z i

def column (z : Addr n) : Row n
  | .inl i => coord z i
  | .inr (t, i) => (poly z ^ t.1.val).coeff t.2.val * coord z i

def padSpace (n : ℕ) : Submodule Bit (Row n) :=
  Submodule.span Bit (Set.range (fun z : Addr n => column z + column 0))

abbrev Pad (n : ℕ) := ↥(padSpace n)
instance padFintype (n : ℕ) : Fintype (Pad n) := Fintype.ofFinite _

def offset (y : Addr n) : Pad n :=
  ⟨column y + column 0, Submodule.subset_span (Set.mem_range_self y)⟩

abbrev PadBank (n : ℕ) := Large n → Pad n
abbrev Query (n : ℕ) := Addr n × PadBank n

def inc (a : Addr n) (q : Query n) : Query n :=
  (a, fun r => q.2 r + val a r • offset q.1)

def full (p : Query n) (r : Large n) : Row n :=
  (p.2 r).val + val p.1 r • column 0

def raw (q : Query n) (r : Large n) (i : Fin n) : Bit := (q.2 r).val (.inl (some i))

def sec (y : Addr n) (t : Slot n) (w : Row n) : Poly :=
  poly (fun i => w (.inr (t, some i))) + C (w (.inr (t, none))) * poly y

def Carries (s : ℕ) (H : Query n → Poly) : Prop :=
  (∀ q, (H q).natDegree ≤ n*s) ∧
  ∃ D : Query n → Polynomial Poly, (∀ p, (D p).natDegree ≤ s) ∧
    ∀ a q, (D (inc a q)).eval (poly q.1) = H q

abbrev Expr (n : ℕ) := Addr n → Query n → Bit

def Answers (f : Expr n) : Prop :=
  ∃ (F : Query n → Small n → Bit) (G : Query n → Last n → Bit),
    ∀ a q, f a q = (∑ j, val a j * F q j) + (∑ j, val q.1 j * G (inc a q) j)

abbrev Pick (n : ℕ) := Large n × Fin n
def pads (q : Query n) (l : List (Pick n)) : Bit :=
  (l.map (fun p => raw q p.1 p.2)).prod

inductive Peels (n : ℕ) : Expr n → Prop
  | incoming (I : Query n → Bit) : Peels n (fun a q => I (inc a q))
  | rest (t : Small n) (g : Addr n → Bit) (l : List (Pick n)) (hl : l.length ≤ n) :
      Peels n (fun a q => val a t * g q.1 * pads q l)
  | zero : Peels n (fun _ _ => 0)
  | add {f g : Expr n} : Peels n f → Peels n g → Peels n (fun a q => f a q + g a q)

end
end PolyPIR
