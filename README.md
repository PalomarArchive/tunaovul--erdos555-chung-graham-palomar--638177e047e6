# Chung and Graham's bound R_k(C4) ≤ k² + k + 1 in Lean 4: Palomar entry

A [Palomar](https://palomar-registry.org/) submission of a complete Lean 4 / Mathlib proof of a
bound of F. R. K. Chung and R. L. Graham (1975) on the multicolour Ramsey number of the 4-cycle,
from [Erdős problem #555](https://www.erdosproblems.com/555): $R_k(C_4) \le k^2 + k + 1$ for
every $k \ge 2$. Chung and Graham state this bound as a corollary without proof. The earliest
written proof we know of is in an earlier paper of Chung (1974). The question of problem #555, the exact
value of $R_k(C_{2n})$, is open, and this entry does not address it.

Submissions go through the form at https://submit.palomar-registry.org/.

## The statement

$R_k(C_4)$ is the least $m$ such that every colouring of the edges of the complete graph $K_m$
with $k$ colours contains a monochromatic 4-cycle. The theorem says that for every $k \ge 2$ and
every $m \ge k^2 + k + 1$, every $k$-colouring of the edges of $K_m$ contains a monochromatic
4-cycle. `Challenge.lean` imports Mathlib only:

```lean
structure Erdos555.EdgeColoring (m k : ℕ) where
  color : Fin m → Fin m → Fin k
  symm : ∀ u v : Fin m, color u v = color v u

def Erdos555.EvenCycleAdj (n : ℕ) (u v : Fin (2 * n)) : Prop :=
  (u.val + 1) % (2 * n) = v.val ∨ (v.val + 1) % (2 * n) = u.val

def Erdos555.ContainsMonochromaticCopy {v m k : ℕ}
    (Adj : Fin v → Fin v → Prop) (χ : EdgeColoring m k) : Prop :=
  ∃ emb : Fin v → Fin m,
    Function.Injective emb ∧
      ∃ c : Fin k,
        ∀ a b : Fin v, Adj a b → χ.color (emb a) (emb b) = c

theorem Erdos555ChungGraham.erdos_555_variants_chung_graham (k : ℕ) (hk : 2 ≤ k) (m : ℕ)
    (hm : k ^ 2 + k + 1 ≤ m) (χ : EdgeColoring m k) :
    ContainsMonochromaticCopy (EvenCycleAdj 2) χ
```

The three definitions are those of
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) at
commit `54914c8e4fcb429392af49d784274db329ae9feb` (`FormalConjectures/ErdosProblems/555.lean`),
copied in the same source form. `EdgeColoring m k` is a symmetric map, and its diagonal values
play no role because $C_4$ has no loops. `EvenCycleAdj 2` is the adjacency of the 4-cycle on
`Fin 4`. A monochromatic copy is a subgraph, not necessarily induced. The theorem has the type of
the declaration `Erdos555.erdos_555.variants.chung_graham` planned for formal-conjectures, and
Lean checks that the two types are the same term up to binder names.

The theorem says that every $m$ from $k^2 + k + 1$ on has the property, so it does not depend on
how an infimum of an empty set is defined. For $k = 2, 3, 4$ the bound is $7$, $13$ and $21$, and
the known values are $R_2(C_4) = 6$, $R_3(C_4) = 11$ and $R_4(C_4) = 18$. The bound is false for
$k = 1$, since one colour on $K_3$ has no 4-cycle and $R_1(C_4) = 4$. Chung and Graham state it
for $k > 1$. The problem page and Radziszowski's survey of small Ramsey numbers (DS1.18, section
6.3.2(b)) state it for all $k \ge 1$.

## Layout

- `Challenge.lean`: the definitions and the statement above, with `sorry`.
- `Solution.lean`: the same theorem, proved by `Erdos555ChungGraham.chung_graham`.
- `Erdos555ChungGraham/Statement.lean`: the copied definitions and `Erdos555ChungGraham.statement`,
  the statement written with `∀` and `→`.
- `Erdos555ChungGraham/Counting.lean`: double counting of paths of length two (87 lines).
- `Erdos555ChungGraham/Friendship.lean`: the regular case of the friendship theorem, an excerpt of
  Mathlib's Archive (209 lines).
- `Erdos555ChungGraham/Proof.lean`: the proof (204 lines).
- `comparator.json`, `formalization.yaml`: Palomar metadata.

## The proof

Let $n = k^2 + k + 1$. A colouring of $K_m$ with $m \ge n$ restricts to a colouring of $K_n$, so
it is enough to treat $m = n$. Suppose a $k$-colouring of $K_n$ has no monochromatic 4-cycle. For
a colour $c$ let $G_c$ be the graph of the edges of colour $c$ and $d_c(x)$ the degree of $x$ in
$G_c$.

1. $G_c$ has no 4-cycle, so two distinct vertices have at most one common neighbour in $G_c$.
2. Count the paths $u - x - w$ of length two in $G_c$, with $u = w$ allowed, by their middle
   vertex and by their ends. This gives $\sum_x d_c(x)^2 \le \sum_x d_c(x) + n(n - 1)$.
3. Every vertex is joined to each of the other $n - 1 = k(k + 1)$ vertices in exactly one colour,
   so $\sum_c d_c(x) = k(k + 1)$ for every $x$.
4. Summing 2 over the $k$ colours and using 3 gives
   $\sum_c \sum_x (d_c(x) - (k + 1))^2 \le 0$. So every $G_c$ is $(k + 1)$-regular.
5. A $(k + 1)$-regular graph on $k(k + 1) + 1$ vertices in which two distinct vertices have at
   most one common neighbour has exactly one common neighbour for every pair. This is the same
   double counting, now with equality.
6. Friendship. A $d$-regular graph with $d \ge 3$ in which any two distinct vertices have exactly
   one common neighbour does not exist. This is the regular case of the friendship theorem of
   Erdős, Rényi and Sós. The proof reduces the adjacency matrix modulo a prime factor of $d - 1$
   and compares two computations of a trace. Here $d = k + 1 \ge 3$ because $k \ge 2$, which
   gives the contradiction.

This is the argument of Theorem 5 of F. R. K. Chung, *On triangular and cyclic Ramsey numbers
with k colors* (1974), the earliest written proof of the bound that we know of: a counting argument whose equality
case is ruled out by the friendship theorem.

Step 5 is `regular_friendship` in `Erdos555ChungGraham/Counting.lean`. That lemma and the
definition `UCN` are copied verbatim from the proof of Parsons' theorems in
[erdos552-parsons-lean](https://github.com/tunaovul/erdos552-parsons-lean/tree/e6faec8999b4251e82826b6b628d734c1b966a3d),
where they serve the same purpose. `Erdos555ChungGraham/Friendship.lean` is an excerpt of
Mathlib's
[`Archive/Wiedijk100Theorems/FriendshipGraphs.lean`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Archive/Wiedijk100Theorems/FriendshipGraphs.lean)
by Aaron Anderson, Jalex Stark and Kyle Miller, with its copyright header. Mathlib's `Archive` is
not part of the library that other projects can import, so the lemmas leading to
`Friendship.false_of_three_le_degree` are copied verbatim, at the Mathlib version this project
builds against (`v4.35.0`). New in that file are the title and the description, the namespace and
the final theorem `regular_friendship_false`, which restates the result for any graph with
decidable adjacency.

This repository is a port of
[erdos555-chung-graham-lean](https://github.com/tunaovul/erdos555-chung-graham-lean/tree/d11c2c0084a88b0e32151362419d22be932d1d59)
(Lean v4.33.1, built against formal-conjectures) to Lean v4.35.0, Mathlib `v4.35.0` alone, and the
module system. The mathematical argument is unchanged. The changes are:

- The three definitions are copied into `Erdos555ChungGraham/Statement.lean` instead of being
  imported from formal-conjectures, and `Statement.lean` imports Mathlib. Its sanity checks
  (the bound fails at $k = 1$, `EvenCycleAdj 2` is Mathlib's `cycleGraph 4`) stay in the
  standalone repository.
- The friendship excerpt is taken from the Archive at Mathlib `v4.35.0`.
- `Proof.lean` writes four rewrites with `ite_eq_left` and `ite_eq_right` in place of `if_pos`
  and `if_neg`, which Mathlib `v4.35.0` deprecates.
- Module headers: every file starts with `module`, uses `public import`, and opens
  `@[expose] public section`. The text of `Counting.lean` and `Proof.lean` is otherwise
  unchanged.

## Checking

```text
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh     # Linux with bubblewrap, as in Palomar's CI
```

`#print axioms` gives exactly `propext`, `Classical.choice` and `Quot.sound` for the theorem.

## Provenance and AI use

The proof was written by AI agents (Claude Fable 5.2 for the proof, in a blind attempt given only
the locked statement, Claude Opus 5.5 for reading the paper, statement checks, cleanup and this
port) in Claude Code, inside a research harness with a locked statement, kernel-checked
verification and standard axioms only. The blind attempt reused the counting lemma and the
friendship excerpt of the earlier Erdős #552 proof. No human wrote the Lean proof. The human
maintainer chose the target and approved the formal statement before any proving. See
`formalization.yaml` for details.

The mathematics is Chung's (1974), and the friendship argument is from Mathlib's Archive. This
entry contributes the formal proof, not a new proof. It is the first Lean proof of this bound
that we know of (searched 2026-12-14).

## References

- F. R. K. Chung, *On triangular and cyclic Ramsey numbers with k colors*, in Graphs and
  Combinatorics, Lecture Notes in Math. 406, Springer, 1974, Theorem 5.
- F. R. K. Chung and R. L. Graham, *On multicolor Ramsey numbers for complete bipartite graphs*,
  J. Combin. Theory Ser. B 18 (1975), 164–169, Corollary 1 (and Theorems 2 and 3).
- P. Erdős, A. Rényi and V. T. Sós, *On a problem of graph theory*, Studia Sci. Math. Hungar. 1
  (1966), 215–235. (The friendship theorem.)
- S. P. Radziszowski, *Small Ramsey numbers*, Electron. J. Combin., Dynamic Survey DS1.18.
  (The values of $R_k(C_4)$ for $k \le 4$, and section 6.3.2(b).)
- [Erdős problem #555](https://www.erdosproblems.com/555)

## Licence

Apache-2.0 (`LICENSE`). `Erdos555ChungGraham/Friendship.lean` keeps the copyright notice of its
Mathlib authors and is under the same licence. The definitions `Erdos555.EdgeColoring`,
`Erdos555.EvenCycleAdj` and `Erdos555.ContainsMonochromaticCopy` are copied from
formal-conjectures (Apache-2.0, copyright The Formal Conjectures Authors).
