/-
`Erdos555.EdgeColoring`, `Erdos555.EvenCycleAdj` and `Erdos555.ContainsMonochromaticCopy` below
are copied verbatim from google-deepmind/formal-conjectures,
commit 54914c8e4fcb429392af49d784274db329ae9feb, `FormalConjectures/ErdosProblems/555.lean`
(Copyright 2026 The Formal Conjectures Authors, Apache License 2.0).
-/
module

public import Mathlib

/-!
# Chung–Graham, `R_k(C₄) ≤ k² + k + 1` for `k ≥ 2` (Erdős Problem #555): statement

Let `R_k(C₄)` be the least `m` such that every colouring of the edges of the complete graph `K_m`
with `k` colours contains a monochromatic 4-cycle. Erdős Problem #555 asks to determine
`R_k(C_{2n})`. Chung and Graham (J. Combin. Theory Ser. B 18 (1975), 164–169, Corollary 1)
stated that `R_k(C₄) ≤ k² + k + 1` for `k > 1`, without proof. The earliest written proof we know of is
Theorem 5 of F. R. K. Chung, *On triangular and cyclic Ramsey numbers with k colors* (Lecture
Notes in Math. 406, Springer, 1974):

* `Erdos555ChungGraham.erdos_555_variants_chung_graham`: for every `k ≥ 2` and every
  `m ≥ k² + k + 1`, every `k`-colouring of the edges of `K_m` contains a monochromatic 4-cycle.

## Conventions

* The colourings and the 4-cycle are written exactly as in google-deepmind/formal-conjectures,
  `FormalConjectures/ErdosProblems/555.lean` (commit 54914c8e). `EdgeColoring m k` is a symmetric
  map `Fin m → Fin m → Fin k`. Its diagonal values are irrelevant because `C₄` has no loops.
  `EvenCycleAdj 2` is the adjacency of the cycle `0 - 1 - 2 - 3 - 0` on `Fin (2 * 2)`.
  `ContainsMonochromaticCopy (EvenCycleAdj 2) χ` asks for an injective `emb : Fin 4 → Fin m` and a
  colour `c` such that every cycle edge `emb a, emb b` has colour `c`. The copy is a subgraph,
  not necessarily induced. The three definitions are restated here in the same source form
  because a Challenge may import only Mathlib. Comparator checks that they are the same terms as
  the copies used by the proof.
* The theorem is stated for every `m ≥ k² + k + 1`, not only for `m = k² + k + 1`. This matches
  the paper's definition of `r(G; k)`, which requires a monochromatic copy for every `r ≥ r(G; k)`.
  It is not a bound on an infimum, so `sInf ∅ = 0` plays no role.
* `k = 1` is excluded because the bound is false there: `k² + k + 1 = 3`, and `K_3` has no `C₄`,
  so `R_1(C₄) = 4`. erdosproblems.com/555 and Radziszowski's survey *Small Ramsey numbers*
  (DS1.18, §6.3.2(b)) state the bound for all `k ≥ 1`. The paper has `k > 1`.
  `k = 0` is excluded too (there are no colourings for `m ≥ 1`). The known values
  `R_2(C₄) = 6`, `R_3(C₄) = 11` and `R_4(C₄) = 18` are below `7`, `13` and `21`.
* The theorem has the type of the declaration `Erdos555.erdos_555.variants.chung_graham` planned
  for formal-conjectures. Lean checks that the types are the same terms up to binder names.
  Written with `∀` and `→` in place of named binders, the type is the body of the proposition
  `Erdos555ChungGraham.statement` in `Erdos555ChungGraham/Statement.lean`, which the proof
  development proves.
-/

@[expose] public section

namespace Erdos555

/-- A symmetric edge-colouring of the complete graph on $m$ vertices with $k$ colours. -/
structure EdgeColoring (m k : ℕ) where
  color : Fin m → Fin m → Fin k
  symm : ∀ u v : Fin m, color u v = color v u

/-- The adjacency relation of the cycle $C_{2n}$ on vertices $0,\ldots,2n-1$. -/
def EvenCycleAdj (n : ℕ) (u v : Fin (2 * n)) : Prop :=
  (u.val + 1) % (2 * n) = v.val ∨ (v.val + 1) % (2 * n) = u.val

/-- A monochromatic copy of a graph with adjacency predicate `Adj`. -/
def ContainsMonochromaticCopy {v m k : ℕ}
    (Adj : Fin v → Fin v → Prop) (χ : EdgeColoring m k) : Prop :=
  ∃ emb : Fin v → Fin m,
    Function.Injective emb ∧
      ∃ c : Fin k,
        ∀ a b : Fin v, Adj a b → χ.color (emb a) (emb b) = c

end Erdos555

namespace Erdos555ChungGraham

open Erdos555

/-- **Chung and Graham** (J. Combin. Theory Ser. B 18 (1975), Corollary 1). For every `k ≥ 2`,
`R_k(C₄) ≤ k² + k + 1`: for every `m ≥ k² + k + 1`, every `k`-colouring of the edges of `K_m`
contains a monochromatic 4-cycle. -/
theorem erdos_555_variants_chung_graham (k : ℕ) (hk : 2 ≤ k) (m : ℕ) (hm : k ^ 2 + k + 1 ≤ m)
    (χ : EdgeColoring m k) : ContainsMonochromaticCopy (EvenCycleAdj 2) χ := by
  sorry

end Erdos555ChungGraham
