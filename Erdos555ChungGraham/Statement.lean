/-
`Erdos555.EdgeColoring`, `Erdos555.EvenCycleAdj` and `Erdos555.ContainsMonochromaticCopy` below
are copied verbatim from google-deepmind/formal-conjectures,
commit 54914c8e4fcb429392af49d784274db329ae9feb, `FormalConjectures/ErdosProblems/555.lean`
(Copyright 2026 The Formal Conjectures Authors, Apache License 2.0).
-/
module

public import Mathlib

/-!
# Chung–Graham, `R_k(C₄) ≤ k² + k + 1` for `k ≥ 2` (the solved part of Erdős #555)

For every `k ≥ 2` and every `m ≥ k² + k + 1`, every `k`-colouring of the edges of `K_m` contains a
monochromatic 4-cycle (as a subgraph, not necessarily induced).

The statement uses the definitions of google-deepmind/formal-conjectures at commit
54914c8e4fcb429392af49d784274db329ae9feb, `FormalConjectures/ErdosProblems/555.lean`:
`Erdos555.EdgeColoring`, `Erdos555.ContainsMonochromaticCopy` and `Erdos555.EvenCycleAdj` (with
`n = 2`, i.e. `C₄`). They are copied here so that the development depends on Mathlib only.
`Challenge.lean` restates them in the same source form, and Comparator checks that the copies are
the same terms. formal-conjectures states only the open question `erdos_555`.

Encoding: a colouring is `EdgeColoring m k` (a symmetric `Fin m → Fin m → Fin k`; diagonal
values are irrelevant because `C₄` has no loops). A monochromatic `C₄` is an injective
`emb : Fin 4 → Fin m` and a colour `c` with all four cycle edges `emb i, emb (i+1)` coloured `c`.
Stating it for every `m ≥ k² + k + 1` (not only `m = k² + k + 1`) matches "provided only that
`r ≥ r(G; k)`" in the paper.

The body of `statement` is the type of `chung_graham` in `Challenge.lean`, written with `∀` and `→`
in place of named binders.

Edge cases:
* `k = 1` is excluded and the bound is false there (`k² + k + 1 = 3`, `K_3` has no `C₄`,
  `R_1(C₄) = 4`). erdosproblems.com/555 and Radziszowski's survey *Small Ramsey numbers*
  (DS1.18, §6.3.2(b)) state the bound for all `k ≥ 1`. The paper has `k > 1`.
* `k = 0` is excluded (no colourings exist for `m ≥ 1`, so it would hold vacuously).
* Known values: `R_2(C₄) = 6 ≤ 7`, `R_3(C₄) = 11 ≤ 13`, `R_4(C₄) = 18 ≤ 21`.

## References

* F. R. K. Chung and R. L. Graham, *On multicolor Ramsey numbers for complete bipartite graphs*,
  J. Combin. Theory Ser. B 18 (1975), 164–169, Corollary 1: `r(K_{2,2}; k) ≤ k² + k + 1` for
  `k > 1`, where `r(G; k)` is the least integer such that any `k`-colouring of the edges of `K_r`
  has a monochromatic subgraph isomorphic to `G` "provided only that `r ≥ r(G; k)`". The paper
  states Corollary 1 after Theorem 2 (`r(K_{2,t}; k) ≤ (t-1)k² + k + 2`) as obtainable "by a
  refinement of this argument" and gives no proof.
* F. R. K. Chung, *On triangular and cyclic Ramsey numbers with k colors*, in Graphs and
  Combinatorics, Lecture Notes in Math. 406, Springer, 1974, Theorem 5: the earliest written proof of
  the bound that we know of, by a counting argument whose equality case is ruled out by the friendship theorem.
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

def statement : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ m : ℕ, k ^ 2 + k + 1 ≤ m →
    ∀ χ : EdgeColoring m k, ContainsMonochromaticCopy (EvenCycleAdj 2) χ

end Erdos555ChungGraham
