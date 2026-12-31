# polylog-PIR

Lean 4 formalization of *Two-server private information retrieval with polylogarithmic communication*.

[Statement.lean](Statement.lean) imports only Mathlib and defines the protocols and the three propositions. [Proofs.lean](Proofs.lean) proves them.

| Paper | Lean theorem | Proof |
| --- | --- | --- |
| Theorem 1, total O(n⁶ log⁴ n) and both reply bounds | `PolyPIR.polylogPIR` | [Dyadic](Dyadic/Recursion.lean) |
| Theorem 2, one bit from Bob and total O(n¹⁸²) | `OneBitPIR.polynomialPIR` | [OneBit](OneBit.lean) |
| Lemma 3, total O(n¹³) | `PolyPIR.polynomialPIR` | [Sequential](Sequential/Recursion.lean) |

The statements hold for every finite address set of size N ≤ 2ⁿ and every n ≥ 2. Take n = max(2, ⌈log₂ N⌉). Theorem 1 uses the integer 1 + ⌊log₂ n⌋, between log₂ n and 2 log₂ n.

Encode the query type R by q bits using its cardinality. The client sends a uniform r and its image under the address permutation before either answer. Each complete query is uniform. Both answers are local linear functions of the replicated database. The recovery identity holds for every address, tape and database. The cost counts both queries and both answers. Local computation is unrestricted.

## Build and audit

[Elan](https://github.com/leanprover/elan) selects Lean 4.36.0. The Lake manifest pins Mathlib and its dependencies. From the project root run

```sh
lake exe cache get
lake build
lake env lean --run audit/Kernel.lean
```

The cache step is optional. [Audit.lean](Audit.lean) checks the three types and checks the axioms of every theorem in the proof modules. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. [Kernel.lean](audit/Kernel.lean) replays the project declarations over Lean and Mathlib.
