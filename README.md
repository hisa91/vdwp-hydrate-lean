# Theorems on the van der Waals–Platteeuw model of mixed-gas hydrates, verified in Lean 4

This repository contains a formal verification, in [Lean 4](https://lean-lang.org/) with
[Mathlib](https://github.com/leanprover-community/mathlib4), of mathematical results on the
stability of mixed-gas clathrate hydrates in the van der Waals–Platteeuw (vdWP) model. All
results concern mixtures at **fixed total pressure and temperature**: how the stability of
the hydrate depends on the composition of the gas, how many guest species an optimal mixture
needs, and when adding a second guest stabilizes the hydrate.

All proofs are complete: there is no `sorry`, no `admit`, and no new axiom. Every theorem
depends only on the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## The model

A hydrate structure `s` has finitely many kinds of cages `m`. For a gas mixture with
fugacities `f_j ≥ 0` of the guest species `j`, the chemical potential of water in the hydrate
is lowered, relative to the empty lattice, by

$$\Delta\mu_w^s(\boldsymbol f) = -RT\sum_m \nu_m \ln\Bigl(1 + \sum_j C_{mj} f_j\Bigr),$$

where

| symbol | meaning | in Lean |
|---|---|---|
| $\nu_m > 0$ | number of cages of kind $m$ per water molecule | `ν : κ → ℝ` |
| $C_{mj} \ge 0$ | Langmuir constant of guest $j$ for cage $m$ | `C : κ → ι → ℝ` |
| $f_j \ge 0$ | fugacity of guest $j$ | `f : ι → ℝ` |
| $RT > 0$ | gas constant times temperature | `RT : ℝ` |
| $S_m = \sum_j C_{mj} f_j$ | filling of cage $m$ | `∑ j, C m j * f j` |
| $\Delta\mu_w^s(\boldsymbol f)$ | lowering of the chemical potential of water | `dmu RT ν C f` |

A more negative $\Delta\mu_w^s$ means a more stable hydrate.

For a binary mixture of a main guest `A` and an added guest `B` at total pressure `P`, with
mole fraction `α ∈ [0,1]` of `B` (ideal gas, so the fugacities are `(1-α)P` and `αP`), the
stability of the hydrate with a fixed structure `s` is

$$G_s(\alpha) = \mu_s - RT\sum_m \nu_m \ln\bigl(1 + P((1-\alpha)a_m + \alpha b_m)\bigr),$$

with `a_m = C_{mA}`, `b_m = C_{mB}`, and `μ_s` the chemical potential of water in the empty
lattice (`Gs μ RT P ν a b α` in Lean). When two structures compete, the stability of the
mixture is `D(α) = min (G_{s₁}(α), G_{s₂}(α))`.

## Main results

| | Result | Lean theorem(s) |
|---|---|---|
| (a) | **Adding a guest always stabilizes.** Raising the fugacity of any guest while keeping the other partial pressures fixed never raises $\Delta\mu_w^s$. | `dmu_antitone` |
| (b) | **No cooperative stabilization.** The stabilization of a mixture never exceeds the sum of the stabilizations of its components taken one at a time: $\Delta\mu_w^s(\boldsymbol f) \ge \sum_j \Delta\mu_w^s(f_j\boldsymbol e_j)$. | `dmu_two_ge`, `dmu_ge_sum_single`, `log_one_add_sum_le` |
| (c) | **Strict convexity at fixed structure.** $G_s$ is strictly convex in the composition `α` whenever the two guests differ in at least one Langmuir constant; consequently a mixture is always more stable than the less stable of the two pure hydrates of the same structure. | `Gs_strictConvexOn`, `lt_max_of_le_Gs` |
| (d) | **Exactly seven sign patterns for binary mixtures.** Marking each composition `−` if the mixture is more stable than the pure main guest and `+` otherwise, the sign pattern along `α ∈ (0,1]` is one of `+`, `−`, `−+`, `+−`, `+−+`, `−+−`, `−+−+`, and all seven occur. The pattern is determined by the slope at the left end, the comparison of the endpoint values, and the interior extrema; interior maxima of `D` occur only at points where the stable structure switches. | `SevenTypes.seven_types`, `SevenTypes.all_seven_types_occur`, `Bridge.seven_types_Gs`, `TableOne.table_one`, `TableOne.table_one_Gs`, `TableOne.localMax_switch` |
| (e) | **Small addition and the threshold pressure.** A small amount of `B` stabilizes `A` exactly when $\sum_m \nu_m (C_{mB} - C_{mA})/(1 + P C_{mA}) > 0$. For two kinds of cages this condition is affine in `P` after clearing denominators, which yields a threshold pressure above which a small addition stabilizes. | `Gs_hasDerivAt_zero`, `slope_neg_iff`, `two_cage_linear`, `threshold_iff`, `Bridge.starts_neg_iff_eq9` |
| (f) | **Few components suffice.** A composition that maximizes the stabilization uses at most as many guest species as there are kinds of cages (two for structures with two kinds of cages). The same bound holds for the added guests when the fraction of a main guest is fixed. | `card_le_of_isMinOn`, `card_le_of_isMinOn_fixed`, `exists_isMinOn_Φ` |

A detailed list with the exact hypotheses of each theorem is in
[`VERIFICATION.md`](VERIFICATION.md).

## Approach

Physical quantities are treated as real numbers and real vectors that carry only sign
conditions (positive cage numbers, nonnegative Langmuir constants and fugacities, positive
`RT` and `P`). The formula for $\Delta\mu_w^s$ above is the starting point; everything else is
proved from it by real and convex analysis. Statements about binary mixtures with two
competing structures are first proved for arbitrary strictly convex continuous functions
(`HydrateLean/SevenTypes.lean`, `HydrateLean/TableOne.lean`) and then applied to the
stability functions $G_s$ of the model (`HydrateLean/Bridge.lean`).

## Scope

The following are **not** verified here:

* the validity of the physical model: the assumptions of the vdWP theory, the definition of
  the Langmuir constants by integrals over the cage potential, and the ideal-gas
  approximation for the fugacities of a mixture;
* numerical computations of Langmuir constants, phase equilibria, or classifications of
  specific guest pairs.

## Relation to the accompanying paper

This formalization accompanies a paper in preparation. A correspondence table between the
paper and the Lean theorems will be added upon publication.

## Building

* Lean `v4.36.0` (pinned in `lean-toolchain`)
* Mathlib `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, pinned in
  `lake-manifest.json`)

With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
```

## Files

| file | content |
|---|---|
| `HydrateLean/Subadditivity.lean` | The model `dmu`; adding a guest always stabilizes; no cooperative stabilization. |
| `HydrateLean/Convexity.lean` | The fixed-structure stability `Gs`; its strict convexity in the composition. |
| `HydrateLean/Threshold.lean` | The slope at the pure main guest; the small-addition condition; the threshold pressure for two kinds of cages. |
| `HydrateLean/CompositionBound.lean` | An optimal mixture needs at most as many guests as there are kinds of cages. |
| `HydrateLean/SevenTypes.lean` | The seven sign patterns of a binary mixture, for arbitrary strictly convex continuous functions, with examples of all seven. |
| `HydrateLean/Bridge.lean` | Application of the classification to the stability functions `Gs` of two structures; the left and right ends of the sign pattern. |
| `HydrateLean/TableOne.lean` | Characterization of the seven sign patterns by the left end, the endpoint comparison, and the interior extrema; location of interior maxima. |

## License

Copyright (c) 2026 the authors.

Licensed under the Apache License, Version 2.0 (the same license as Mathlib); see
[`LICENSE`](LICENSE).

## Acknowledgments

The proofs were derived with the help of Claude, and the Lean code was written with Claude
Code. All statements and the content of all proofs were checked by the author.
