import Mathlib

/-!
Perfect simultaneous retrieval from two replicated databases of bits.
-/

set_option autoImplicit false

namespace PolyPIR

abbrev Bit := ZMod 2
abbrev Addr (n : ℕ) := Fin n → Bit

/-- Draw r uniformly with q fair bits. Simultaneously send r and T i r.
Each complete query is uniform for every address i because T i is a permutation.
The first and second servers compute binary linear answers indexed by L and K.
The client combines the replies with weights from the opposite queries.
The equality is required for every address, tape and database. -/
def Protocol (X : Type) (q l k : ℕ) : Prop :=
  ∃ (R L K : Type) (_ : Fintype R) (_ : Fintype L) (_ : Fintype K)
    (T : X → Equiv.Perm R)
    (F : R → ((X → Bit) →ₗ[Bit] (L → Bit)))
    (G : R → ((X → Bit) →ₗ[Bit] (K → Bit)))
    (u : R → L → Bit) (v : R → K → Bit),
    Fintype.card R = 2^q ∧ Fintype.card L = l ∧ Fintype.card K = k ∧
    ∀ i r db, (∑ j, u (T i r) j * F r db j) + (∑ j, v r j * G (T i r) db j) = db i

/-- Both queries and both answers together take at most
C n⁶ (1 + ⌊log₂ n⌋)⁴ bits, for one absolute constant C. The same
protocol has the indicated individual answer lengths. -/
def PolylogPIR : Prop :=
  ∃ C : ℕ, ∀ (X : Type) [Fintype X] (n : ℕ), 2 ≤ n → Fintype.card X ≤ 2^n →
    ∃ q l k : ℕ, 2*q+l+k ≤ C*n^6*(n.log2+1)^4 ∧
      l ≤ C*n^3 ∧ k ≤ C*n^3*(n.log2+1)^4 ∧ Protocol X q l k

/-- For N ≤ 2^n entries, n ≥ 2, both queries and both answers cost
at most C n^13 bits together, for an absolute constant C. -/
def PolynomialPIR : Prop :=
  ∃ C : ℕ, ∀ (X : Type) [Fintype X] (n : ℕ), 2 ≤ n → Fintype.card X ≤ 2^n →
    ∃ q l k : ℕ, 2*q+l+k ≤ C*n^13 ∧ Protocol X q l k

end PolyPIR

namespace OneBitPIR

abbrev Bit := ZMod 2

/-- A uniform q-bit tape determines the queries r and T i r. Each complete
query has the same uniform distribution for every address i. The first
server returns l bits and the second returns one bit. Both local replies
are linear in the database. The client adds the second bit to an inner
product of the first reply with weights from the second query. -/
def Protocol (X : Type) (q l : ℕ) : Prop :=
  ∃ (R L : Type) (_ : Fintype R) (_ : Fintype L)
    (T : X → Equiv.Perm R)
    (F : R → ((X → Bit) →ₗ[Bit] (L → Bit)))
    (G : R → ((X → Bit) →ₗ[Bit] Bit))
    (u : R → L → Bit),
    Fintype.card R = 2^q ∧ Fintype.card L = l ∧
    ∀ i r db, (∑ j, u (T i r) j * F r db j) + G (T i r) db = db i

/-- For every finite address set of size at most 2ⁿ and n at least two,
the two uploads and both replies together cost at most C n^182 bits,
with an absolute constant C. -/
def PolynomialPIR : Prop :=
  ∃ C : ℕ, ∀ (X : Type) [Fintype X] (n : ℕ), 2 ≤ n → Fintype.card X ≤ 2^n →
    ∃ q l : ℕ, 2*q+l+1 ≤ C*n^182 ∧ Protocol X q l

end OneBitPIR
