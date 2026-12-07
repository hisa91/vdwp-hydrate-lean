import Mathlib
import HydrateLean.Convexity
import HydrateLean.Threshold
import HydrateLean.SevenTypes

/-!
# Applying the abstract results to the stability functions of the model

The classification of sign patterns (`HydrateLean.SevenTypes`) is stated for arbitrary
functions `g₁, g₂` that are strictly convex and continuous on `[0,1]`. This file shows that
it applies to the actual stability functions `G_s(α)` (`Gs`) of two hydrate structures.

The two structures are described by separate finite types of cages `κ₁` and `κ₂`, so the
kinds of cages, the cage numbers `ν_m`, the Langmuir constants, and the empty-lattice
chemical potentials `μ` may all differ between the structures. The structure taken by the
pure main guest `A` is the first one, i.e. `g₁ 0 < g₂ 0` for `g₁ = Gs μ₁ …` and
`g₂ = Gs μ₂ …`.

**Results.**
* `G_s` is continuous on `[0,1]`, and its values at the endpoints are those of the pure
  guests (`Gs_continuousOn`, `Gs_zero`, `Gs_one`).
* The two stability functions satisfy all hypotheses of the classification
  (`admissible_Gs`), so the sign pattern is one of the seven possible ones
  (`seven_types_Gs`).
* The left end of the sign pattern is determined by the small-addition condition: the
  pattern starts with `−` exactly when `∑_m ν_m (b_m - a_m) / (1 + P a_m) > 0` in the structure
  of the pure main guest, and with `+` exactly when this sum is `≤ 0`
  (`starts_neg_iff_eq9`, `starts_pos_iff_eq9`).
* The right end of the sign pattern is determined by comparing the two endpoint values
  (`ends_neg_iff`).
-/

open Set Filter Topology

namespace Hydrate.Bridge

/-! ### Continuity of `Gs` and its endpoint values -/

/-- `G_s(α)` is continuous on `[0,1]` (the argument of `log` is at least `1` there). -/
theorem Gs_continuousOn {κ : Type*} [Fintype κ] {μ RT P : ℝ} {ν a b : κ → ℝ}
    (hP : 0 ≤ P) (hab : ∀ m, 0 ≤ a m ∧ 0 ≤ b m) :
    ContinuousOn (Gs μ RT P ν a b) (Icc 0 1) := by
  unfold Gs
  refine continuousOn_const.sub (continuousOn_const.mul (continuousOn_finsetSum
    (f := fun m (α : ℝ) => ν m * Real.log (1 + P * ((1 - α) * a m + α * b m)))
    Finset.univ ?_))
  intro m _
  refine continuousOn_const.mul (ContinuousOn.log (by fun_prop) ?_)
  intro α hα
  exact (lt_of_lt_of_le one_pos (one_le_fill hP (hab m).1 (hab m).2 hα)).ne'

/-- The value at `α = 0` is that of the pure main guest,
$\mu - RT\sum_m \nu_m \ln(1 + P a_m)$, and does not depend on `b`. -/
theorem Gs_zero {κ : Type*} [Fintype κ] (μ RT P : ℝ) (ν a b : κ → ℝ) :
    Gs μ RT P ν a b 0 = μ - RT * ∑ m, ν m * Real.log (1 + P * a m) := by
  simp [Gs]

/-- The value at `α = 1` is that of the pure added guest,
$\mu - RT\sum_m \nu_m \ln(1 + P b_m)$, and does not depend on `a`. -/
theorem Gs_one {κ : Type*} [Fintype κ] (μ RT P : ℝ) (ν a b : κ → ℝ) :
    Gs μ RT P ν a b 1 = μ - RT * ∑ m, ν m * Real.log (1 + P * b m) := by
  simp [Gs]

/-! ### Applying the classification of sign patterns -/

section

variable {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
  {RT P : ℝ} {μ₁ μ₂ : ℝ} {ν₁ a₁ b₁ : κ₁ → ℝ} {ν₂ a₂ b₂ : κ₂ → ℝ}

/-- In this setting the stability functions of the two structures satisfy all hypotheses of
the classification of sign patterns (`SevenTypes.Admissible`). -/
theorem admissible_Gs (hRT : 0 < RT) (hP : 0 < P)
    (hν₁ : ∀ m, 0 < ν₁ m) (hab₁ : ∀ m, 0 ≤ a₁ m ∧ 0 ≤ b₁ m) (hne₁ : ∃ m, a₁ m ≠ b₁ m)
    (hν₂ : ∀ m, 0 < ν₂ m) (hab₂ : ∀ m, 0 ≤ a₂ m ∧ 0 ≤ b₂ m) (hne₂ : ∃ m, a₂ m ≠ b₂ m)
    (h0 : Gs μ₁ RT P ν₁ a₁ b₁ 0 < Gs μ₂ RT P ν₂ a₂ b₂ 0)
    (hG1 : min (Gs μ₁ RT P ν₁ a₁ b₁ 1) (Gs μ₂ RT P ν₂ a₂ b₂ 1) ≠ Gs μ₁ RT P ν₁ a₁ b₁ 0)
    (hG2 : ∀ α ∈ Ioo (0 : ℝ) 1,
      min (Gs μ₁ RT P ν₁ a₁ b₁ α) (Gs μ₂ RT P ν₂ a₂ b₂ α) = Gs μ₁ RT P ν₁ a₁ b₁ 0 →
      ∃ δ > 0,
        ((∀ x ∈ Ioo (α - δ) α,
            min (Gs μ₁ RT P ν₁ a₁ b₁ x) (Gs μ₂ RT P ν₂ a₂ b₂ x) < Gs μ₁ RT P ν₁ a₁ b₁ 0) ∧
          (∀ x ∈ Ioo α (α + δ),
            Gs μ₁ RT P ν₁ a₁ b₁ 0 < min (Gs μ₁ RT P ν₁ a₁ b₁ x) (Gs μ₂ RT P ν₂ a₂ b₂ x))) ∨
        ((∀ x ∈ Ioo (α - δ) α,
            Gs μ₁ RT P ν₁ a₁ b₁ 0 < min (Gs μ₁ RT P ν₁ a₁ b₁ x) (Gs μ₂ RT P ν₂ a₂ b₂ x)) ∧
          (∀ x ∈ Ioo α (α + δ),
            min (Gs μ₁ RT P ν₁ a₁ b₁ x) (Gs μ₂ RT P ν₂ a₂ b₂ x) < Gs μ₁ RT P ν₁ a₁ b₁ 0))) :
    SevenTypes.Admissible (Gs μ₁ RT P ν₁ a₁ b₁) (Gs μ₂ RT P ν₂ a₂ b₂) :=
  ⟨Gs_strictConvexOn hRT hP hν₁ hab₁ hne₁, Gs_strictConvexOn hRT hP hν₂ hab₂ hne₂,
    Gs_continuousOn hP.le hab₁, Gs_continuousOn hP.le hab₂, h0, hG1, hG2⟩

/-- **The classification applied to the model.** Let `g₁, g₂` be the stability functions of
the structure of the pure main guest and of the other structure. Under the genericity
conditions (G1) and (G2), the set `N` of compositions at which the mixture is more stable than
the pure main guest has one of the seven possible forms.
Physically, every binary mixture in the vdWP model shows one of seven sign patterns. -/
theorem seven_types_Gs (hRT : 0 < RT) (hP : 0 < P)
    (hν₁ : ∀ m, 0 < ν₁ m) (hab₁ : ∀ m, 0 ≤ a₁ m ∧ 0 ≤ b₁ m) (hne₁ : ∃ m, a₁ m ≠ b₁ m)
    (hν₂ : ∀ m, 0 < ν₂ m) (hab₂ : ∀ m, 0 ≤ a₂ m ∧ 0 ≤ b₂ m) (hne₂ : ∃ m, a₂ m ≠ b₂ m)
    (h0 : Gs μ₁ RT P ν₁ a₁ b₁ 0 < Gs μ₂ RT P ν₂ a₂ b₂ 0)
    (hG1 : min (Gs μ₁ RT P ν₁ a₁ b₁ 1) (Gs μ₂ RT P ν₂ a₂ b₂ 1) ≠ Gs μ₁ RT P ν₁ a₁ b₁ 0)
    (hG2 : ∀ α ∈ Ioo (0 : ℝ) 1,
      min (Gs μ₁ RT P ν₁ a₁ b₁ α) (Gs μ₂ RT P ν₂ a₂ b₂ α) = Gs μ₁ RT P ν₁ a₁ b₁ 0 →
      ∃ δ > 0,
        ((∀ x ∈ Ioo (α - δ) α,
            min (Gs μ₁ RT P ν₁ a₁ b₁ x) (Gs μ₂ RT P ν₂ a₂ b₂ x) < Gs μ₁ RT P ν₁ a₁ b₁ 0) ∧
          (∀ x ∈ Ioo α (α + δ),
            Gs μ₁ RT P ν₁ a₁ b₁ 0 < min (Gs μ₁ RT P ν₁ a₁ b₁ x) (Gs μ₂ RT P ν₂ a₂ b₂ x))) ∨
        ((∀ x ∈ Ioo (α - δ) α,
            Gs μ₁ RT P ν₁ a₁ b₁ 0 < min (Gs μ₁ RT P ν₁ a₁ b₁ x) (Gs μ₂ RT P ν₂ a₂ b₂ x)) ∧
          (∀ x ∈ Ioo α (α + δ),
            min (Gs μ₁ RT P ν₁ a₁ b₁ x) (Gs μ₂ RT P ν₂ a₂ b₂ x) < Gs μ₁ RT P ν₁ a₁ b₁ 0))) :
    let N := SevenTypes.N (Gs μ₁ RT P ν₁ a₁ b₁) (Gs μ₂ RT P ν₂ a₂ b₂)
    N = ∅ ∨
    N = Ioc 0 1 ∨
    (∃ a, 0 < a ∧ a < 1 ∧ N = Ioo 0 a) ∨
    (∃ u, 0 < u ∧ u < 1 ∧ N = Ioc u 1) ∨
    (∃ u v, 0 < u ∧ u < v ∧ v < 1 ∧ N = Ioo u v) ∨
    (∃ a u, 0 < a ∧ a < u ∧ u < 1 ∧ N = Ioo 0 a ∪ Ioc u 1) ∨
    (∃ a u v, 0 < a ∧ a < u ∧ u < v ∧ v < 1 ∧ N = Ioo 0 a ∪ Ioo u v) :=
  SevenTypes.seven_types (Gs_strictConvexOn hRT hP hν₁ hab₁ hne₁)
    (Gs_strictConvexOn hRT hP hν₂ hab₂ hne₂) (Gs_continuousOn hP.le hab₁)
    (Gs_continuousOn hP.le hab₂) h0 hG1 hG2

/-- In the model, the compositions in `(0,1]` at which the mixture is exactly as stable as
the pure main guest are at most three. -/
theorem level_set_finite_Gs (hRT : 0 < RT) (hP : 0 < P)
    (hν₁ : ∀ m, 0 < ν₁ m) (hab₁ : ∀ m, 0 ≤ a₁ m ∧ 0 ≤ b₁ m) (hne₁ : ∃ m, a₁ m ≠ b₁ m)
    (hν₂ : ∀ m, 0 < ν₂ m) (hab₂ : ∀ m, 0 ≤ a₂ m ∧ 0 ≤ b₂ m) (hne₂ : ∃ m, a₂ m ≠ b₂ m) :
    {α ∈ Ioc (0 : ℝ) 1 | min (Gs μ₁ RT P ν₁ a₁ b₁ α) (Gs μ₂ RT P ν₂ a₂ b₂ α)
        = Gs μ₁ RT P ν₁ a₁ b₁ 0}.Finite ∧
      {α ∈ Ioc (0 : ℝ) 1 | min (Gs μ₁ RT P ν₁ a₁ b₁ α) (Gs μ₂ RT P ν₂ a₂ b₂ α)
        = Gs μ₁ RT P ν₁ a₁ b₁ 0}.ncard ≤ 3 :=
  SevenTypes.level_set_finite (Gs_strictConvexOn hRT hP hν₁ hab₁ hne₁)
    (Gs_strictConvexOn hRT hP hν₂ hab₂ hne₂)

/-! ### The left end of the sign pattern and the small-addition condition -/

/-- If the small-addition sum is positive, there is a point just to the right of `α = 0` with
$g_1 < g_1(0)$ (the derivative is negative). -/
lemma exists_lt_of_eq9_pos (hRT : 0 < RT) (hP : 0 < P) (hab₁ : ∀ m, 0 ≤ a₁ m ∧ 0 ≤ b₁ m)
    (hS : 0 < ∑ m, ν₁ m * (b₁ m - a₁ m) / (1 + P * a₁ m)) :
    ∃ x ∈ Ioc (0 : ℝ) 1, Gs μ₁ RT P ν₁ a₁ b₁ x < Gs μ₁ RT P ν₁ a₁ b₁ 0 := by
  have hd := Gs_hasDerivAt_zero (μ := μ₁) (RT := RT) (ν := ν₁) (b := b₁) hP.le
    (fun m => (hab₁ m).1)
  have hneg := (slope_neg_iff (ν := ν₁) (a := a₁) (b := b₁) hRT hP).2 hS
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t⁻¹ • (Gs μ₁ RT P ν₁ a₁ b₁ (0 + t) - Gs μ₁ RT P ν₁ a₁ b₁ 0) < 0 :=
    hd.tendsto_slope_zero_right.eventually (gt_mem_nhds hneg)
  obtain ⟨t, ht, ht01⟩ := (hev.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  refine ⟨t, ⟨ht01.1, ht01.2.le⟩, ?_⟩
  rw [zero_add, smul_eq_mul] at ht
  have htpos : 0 < t⁻¹ := inv_pos.2 ht01.1
  by_contra hge
  have := mul_nonneg htpos.le (sub_nonneg.2 (not_lt.1 hge))
  linarith

/-- If the small-addition sum is `≤ 0`, then $g_1 > g_1(0)$ on all of `(0,1]` (the derivative
is `≥ 0`, and the secant slopes of a strictly convex function exceed its derivative). -/
lemma gt_of_eq9_nonpos (hRT : 0 < RT) (hP : 0 < P)
    (hν₁ : ∀ m, 0 < ν₁ m) (hab₁ : ∀ m, 0 ≤ a₁ m ∧ 0 ≤ b₁ m) (hne₁ : ∃ m, a₁ m ≠ b₁ m)
    (hS : ∑ m, ν₁ m * (b₁ m - a₁ m) / (1 + P * a₁ m) ≤ 0) :
    ∀ x ∈ Ioc (0 : ℝ) 1, Gs μ₁ RT P ν₁ a₁ b₁ 0 < Gs μ₁ RT P ν₁ a₁ b₁ x := by
  intro x hx
  have hd := Gs_hasDerivAt_zero (μ := μ₁) (RT := RT) (ν := ν₁) (b := b₁) hP.le
    (fun m => (hab₁ m).1)
  have hnn : 0 ≤ -RT * ∑ m, ν₁ m * (P * (b₁ m - a₁ m) / (1 + P * a₁ m)) :=
    not_lt.1 fun h => (not_lt.2 hS) ((slope_neg_iff hRT hP).1 h)
  have hsl := (Gs_strictConvexOn (μ := μ₁) hRT hP hν₁ hab₁ hne₁).lt_slope_of_hasDerivAt
    (left_mem_Icc.2 zero_le_one) (Ioc_subset_Icc_self hx) hx.1 hd
  rw [slope_def_field, sub_zero] at hsl
  have hpos : 0 < (Gs μ₁ RT P ν₁ a₁ b₁ x - Gs μ₁ RT P ν₁ a₁ b₁ 0) / x := by linarith
  have := (div_pos_iff_of_pos_right hx.1).1 hpos
  linarith

/-- From $g_1(0) < g_2(0)$ and continuity, $g_2 > g_1(0)$ near `0`, so there `N = N₁`. -/
lemma g₂_gt_near_zero (hP : 0 < P) (hab₂ : ∀ m, 0 ≤ a₂ m ∧ 0 ≤ b₂ m)
    (h0 : Gs μ₁ RT P ν₁ a₁ b₁ 0 < Gs μ₂ RT P ν₂ a₂ b₂ 0) :
    ∃ η > 0, ∀ x ∈ Ioo (0 : ℝ) η, x ≤ 1 ∧
      Gs μ₁ RT P ν₁ a₁ b₁ 0 < Gs μ₂ RT P ν₂ a₂ b₂ x := by
  obtain ⟨ε, hε, h⟩ := SevenTypes.nbhd_gt (Gs_continuousOn hP.le hab₂)
    (left_mem_Icc.2 zero_le_one) h0
  refine ⟨min ε 1, lt_min hε one_pos, fun x hx => ⟨?_, ?_⟩⟩
  · linarith [hx.2, min_le_right ε 1]
  · exact h x ⟨hx.1.le, by linarith [hx.2, min_le_right ε 1]⟩
      (by rw [sub_zero, abs_of_pos hx.1]; linarith [hx.2, min_le_left ε 1])

/-- The sign pattern starts with `−` (i.e. $(0,\delta) \subseteq N$ for some
$\delta > 0$) if and only if the small-addition condition holds in the structure of the pure
main guest: $\sum_m \nu_m (C_{mB} - C_{mA})/(1 + P C_{mA}) > 0$.
Physically, a small addition of `B` stabilizes `A` exactly when this sum is positive. -/
theorem starts_neg_iff_eq9 (hRT : 0 < RT) (hP : 0 < P)
    (hν₁ : ∀ m, 0 < ν₁ m) (hab₁ : ∀ m, 0 ≤ a₁ m ∧ 0 ≤ b₁ m) (hne₁ : ∃ m, a₁ m ≠ b₁ m)
    (hab₂ : ∀ m, 0 ≤ a₂ m ∧ 0 ≤ b₂ m)
    (h0 : Gs μ₁ RT P ν₁ a₁ b₁ 0 < Gs μ₂ RT P ν₂ a₂ b₂ 0) :
    (∃ δ > 0, Ioo 0 δ ⊆ SevenTypes.N (Gs μ₁ RT P ν₁ a₁ b₁) (Gs μ₂ RT P ν₂ a₂ b₂)) ↔
      0 < ∑ m, ν₁ m * (b₁ m - a₁ m) / (1 + P * a₁ m) := by
  constructor
  · rintro ⟨δ, hδ, hsub⟩
    by_contra hS
    obtain ⟨η, hη, hnear⟩ := g₂_gt_near_zero (μ₁ := μ₁) (ν₁ := ν₁) (a₁ := a₁) (b₁ := b₁)
      (μ₂ := μ₂) (ν₂ := ν₂) (RT := RT) hP hab₂ h0
    have hx : min δ η / 2 ∈ Ioo (0 : ℝ) δ :=
      ⟨by positivity, by linarith [min_le_left δ η, lt_min hδ hη]⟩
    have hxη : min δ η / 2 ∈ Ioo (0 : ℝ) η :=
      ⟨by positivity, by linarith [min_le_right δ η, lt_min hδ hη]⟩
    obtain ⟨hx1, hg2⟩ := hnear _ hxη
    have hg1 := gt_of_eq9_nonpos (μ₁ := μ₁) hRT hP hν₁ hab₁ hne₁ (not_lt.1 hS) _ ⟨hxη.1, hx1⟩
    exact absurd (hsub hx).2 (not_lt.2 (le_min hg1.le hg2.le))
  · intro hS
    obtain ⟨x, hx, hgx⟩ := exists_lt_of_eq9_pos (μ₁ := μ₁) hRT hP hab₁ hS
    refine ⟨x, hx.1, fun t ht => ?_⟩
    have ht1 : t ∈ SevenTypes.N₁ (Gs μ₁ RT P ν₁ a₁ b₁) :=
      SevenTypes.N₁_initial (Gs_strictConvexOn hRT hP hν₁ hab₁ hne₁) x ⟨hx, hgx⟩
        ⟨ht.1, ht.2.le⟩
    rw [SevenTypes.N_eq_union]
    exact Or.inl ht1

/-- The sign pattern starts with `+` (i.e. $(0,\delta) \cap N = \varnothing$ for some
$\delta > 0$) if and only if the small-addition sum is `≤ 0`.
When the sum is exactly `0` the slope at `α = 0` vanishes; strict convexity then makes
`g₁ > g₁ 0` on `(0,1]`, so the pattern starts with `+`. -/
theorem starts_pos_iff_eq9 (hRT : 0 < RT) (hP : 0 < P)
    (hν₁ : ∀ m, 0 < ν₁ m) (hab₁ : ∀ m, 0 ≤ a₁ m ∧ 0 ≤ b₁ m) (hne₁ : ∃ m, a₁ m ≠ b₁ m)
    (hab₂ : ∀ m, 0 ≤ a₂ m ∧ 0 ≤ b₂ m)
    (h0 : Gs μ₁ RT P ν₁ a₁ b₁ 0 < Gs μ₂ RT P ν₂ a₂ b₂ 0) :
    (∃ δ > 0, Ioo 0 δ ∩ SevenTypes.N (Gs μ₁ RT P ν₁ a₁ b₁) (Gs μ₂ RT P ν₂ a₂ b₂) = ∅) ↔
      ∑ m, ν₁ m * (b₁ m - a₁ m) / (1 + P * a₁ m) ≤ 0 := by
  constructor
  · rintro ⟨δ, hδ, hempty⟩
    by_contra hS
    obtain ⟨δ', hδ', hsub⟩ := (starts_neg_iff_eq9 (μ₂ := μ₂) (ν₂ := ν₂) hRT hP hν₁ hab₁ hne₁
      hab₂ h0).2 (not_le.1 hS)
    have hx : min δ δ' / 2 ∈ Ioo (0 : ℝ) δ :=
      ⟨by positivity, by linarith [min_le_left δ δ', lt_min hδ hδ']⟩
    have hx' : min δ δ' / 2 ∈ Ioo (0 : ℝ) δ' :=
      ⟨by positivity, by linarith [min_le_right δ δ', lt_min hδ hδ']⟩
    have : min δ δ' / 2 ∈ Ioo 0 δ ∩
        SevenTypes.N (Gs μ₁ RT P ν₁ a₁ b₁) (Gs μ₂ RT P ν₂ a₂ b₂) := ⟨hx, hsub hx'⟩
    rw [hempty] at this
    exact this
  · intro hS
    obtain ⟨η, hη, hnear⟩ := g₂_gt_near_zero (μ₁ := μ₁) (ν₁ := ν₁) (a₁ := a₁) (b₁ := b₁)
      (μ₂ := μ₂) (ν₂ := ν₂) (RT := RT) hP hab₂ h0
    refine ⟨η, hη, eq_empty_of_forall_notMem fun x ⟨hx, hxN⟩ => ?_⟩
    obtain ⟨hx1, hg2⟩ := hnear x hx
    have hg1 := gt_of_eq9_nonpos (μ₁ := μ₁) hRT hP hν₁ hab₁ hne₁ hS x ⟨hx.1, hx1⟩
    exact absurd hxN.2 (not_lt.2 (le_min hg1.le hg2.le))

/-- If the small-addition sum is nonzero, the sign pattern starts with `+` if and only if
the sum is negative. -/
theorem starts_pos_iff_eq9_neg (hRT : 0 < RT) (hP : 0 < P)
    (hν₁ : ∀ m, 0 < ν₁ m) (hab₁ : ∀ m, 0 ≤ a₁ m ∧ 0 ≤ b₁ m) (hne₁ : ∃ m, a₁ m ≠ b₁ m)
    (hab₂ : ∀ m, 0 ≤ a₂ m ∧ 0 ≤ b₂ m)
    (h0 : Gs μ₁ RT P ν₁ a₁ b₁ 0 < Gs μ₂ RT P ν₂ a₂ b₂ 0)
    (hS0 : ∑ m, ν₁ m * (b₁ m - a₁ m) / (1 + P * a₁ m) ≠ 0) :
    (∃ δ > 0, Ioo 0 δ ∩ SevenTypes.N (Gs μ₁ RT P ν₁ a₁ b₁) (Gs μ₂ RT P ν₂ a₂ b₂) = ∅) ↔
      ∑ m, ν₁ m * (b₁ m - a₁ m) / (1 + P * a₁ m) < 0 := by
  rw [starts_pos_iff_eq9 hRT hP hν₁ hab₁ hne₁ hab₂ h0]
  exact ⟨fun h => lt_of_le_of_ne h hS0, le_of_lt⟩

/-! ### The right end of the sign pattern -/

/-- The sign pattern ends with `−` (i.e. $1 \in N$) if and only if
$\min\{g_1(1), g_2(1)\} < g_1(0)$.
Physically, the pattern ends with `−` exactly when the pure added guest forms a more stable
hydrate than the pure main guest. -/
theorem ends_neg_iff :
    (1 : ℝ) ∈ SevenTypes.N (Gs μ₁ RT P ν₁ a₁ b₁) (Gs μ₂ RT P ν₂ a₂ b₂) ↔
      min (Gs μ₁ RT P ν₁ a₁ b₁ 1) (Gs μ₂ RT P ν₂ a₂ b₂ 1) < Gs μ₁ RT P ν₁ a₁ b₁ 0 :=
  ⟨fun h => h.2, fun h => ⟨⟨one_pos, le_refl _⟩, h⟩⟩

end

end Hydrate.Bridge
