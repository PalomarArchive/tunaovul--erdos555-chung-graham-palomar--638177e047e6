module

public import Erdos555ChungGraham.Statement
public import Erdos555ChungGraham.Counting
public import Erdos555ChungGraham.Friendship
public import Erdos555ChungGraham.Proof

/-!
# Chung–Graham, `R_k(C₄) ≤ k² + k + 1` for `k ≥ 2` (Erdős #555)

`Erdos555ChungGraham.statement` says that for every `k ≥ 2` and every `m ≥ k² + k + 1`, every
`k`-colouring of the edges of `K_m` contains a monochromatic 4-cycle.
`Erdos555ChungGraham.chung_graham` in `Erdos555ChungGraham/Proof.lean` is its proof.
-/
