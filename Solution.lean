module

public import Erdos555ChungGraham

/-!
# Chung–Graham, `R_k(C₄) ≤ k² + k + 1` for `k ≥ 2` (Erdős Problem #555): proof

The proof development is in `Erdos555ChungGraham/`, and `Erdos555ChungGraham/Proof.lean` proves
`Erdos555ChungGraham.chung_graham : Erdos555ChungGraham.statement`. The type of
`Erdos555ChungGraham.erdos_555_variants_chung_graham` below is the body of
`Erdos555ChungGraham.statement` (`Erdos555ChungGraham/Statement.lean`), with named binders in
place of `∀` and `→`, so the proof is that theorem. `Erdos555.EdgeColoring`, `Erdos555.EvenCycleAdj`
and `Erdos555.ContainsMonochromaticCopy`, copied from formal-conjectures, are in
`Erdos555ChungGraham/Statement.lean`.

Comparator checks that `Erdos555ChungGraham.erdos_555_variants_chung_graham` has the same type
here as in `Challenge.lean`, that the definitions it uses agree, and that the proof uses only
`propext`, `Classical.choice` and `Quot.sound`.
-/

public section

namespace Erdos555ChungGraham

open Erdos555

/-- **Chung and Graham.** See `Challenge.lean`. -/
theorem erdos_555_variants_chung_graham (k : ℕ) (hk : 2 ≤ k) (m : ℕ) (hm : k ^ 2 + k + 1 ≤ m)
    (χ : EdgeColoring m k) : ContainsMonochromaticCopy (EvenCycleAdj 2) χ :=
  chung_graham k hk m hm χ

end Erdos555ChungGraham
