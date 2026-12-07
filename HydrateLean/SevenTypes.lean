import Mathlib

/-!
# Binary mixtures: the seven possible sign patterns

Add a guest `B` to a main guest `A` at fixed total pressure and temperature, and let
`α ∈ [0,1]` be the mole fraction of `B`. Two hydrate structures compete, so the stability of
the mixture is `D(α) = min (g₁ α) (g₂ α)`, where `g₁` and `g₂` are the stabilities of the two
structures at fixed structure. Each of them is strictly convex in `α` (see
`HydrateLean.Convexity`). We label the structure taken by the pure main guest as the first one,
so `g₁ 0 < g₂ 0` and `D(0) = g₁ 0 =: c`.

At each composition the mixture is either more stable than the pure main guest
(`D(α) < c`, written `−`) or less stable (`D(α) > c`, written `+`). As `α` runs from `0` to
`1`, the resulting **sign pattern** is, apart from boundary cases, one of exactly seven:
`+`, `−`, `−+`, `+−`, `+−+`, `−+−`, `−+−+`.

This file works with arbitrary functions `g₁, g₂` that are strictly convex and continuous on
`[0,1]`; `HydrateLean.Bridge` applies the results to the stability functions of the model.

**Results.**
* The set `N = {α ∈ (0,1] | D α < c}` of stabilizing compositions is the union of
  `N₁ = {g₁ < c}`, which is an interval starting at `0`, and `N₂ = {g₂ < c}`, which is an
  interval (`N_eq_union`, `N₁_initial`, `N₂_ordConnected`, `exists_interval_form`).
* Under two genericity conditions, (G1) `D(1) ≠ c` and (G2) `D − c` really changes sign at
  each interior point where `D = c`, the set `N` has one of seven forms, corresponding to the
  seven sign patterns (`seven_types`).
* Only finitely many (at most three) compositions satisfy `D = c`; outside `N` and away from
  them, `D > c` (`level_set_finite`, `gt_outside_N`). Hence the form of `N` determines the
  sign pattern.
* All seven forms occur, already for quadratic `g₁, g₂` (`all_seven_types_occur`), so there
  are exactly seven sign patterns.
-/

open Set

namespace Hydrate.SevenTypes

/-- The set of stabilizing compositions, $N = \{\alpha \in (0,1] \mid D(\alpha) < c\}$
with $D = \min\{g_1, g_2\}$ and $c = g_1(0)$. -/
def N (g₁ g₂ : ℝ → ℝ) : Set ℝ := {α ∈ Ioc (0 : ℝ) 1 | min (g₁ α) (g₂ α) < g₁ 0}

/-- $N_1 = \{\alpha \in (0,1] \mid g_1(\alpha) < c\}$: compositions that are stabilized
while keeping the structure of the pure main guest. -/
def N₁ (g₁ : ℝ → ℝ) : Set ℝ := {α ∈ Ioc (0 : ℝ) 1 | g₁ α < g₁ 0}

/-- $N_2 = \{\alpha \in (0,1] \mid g_2(\alpha) < c\}$: compositions that are stabilized
in the other structure. -/
def N₂ (g₁ g₂ : ℝ → ℝ) : Set ℝ := {α ∈ Ioc (0 : ℝ) 1 | g₂ α < g₁ 0}

/-! ### General lemmas -/

/-- Near a point where a continuous function is below `c`, it stays below `c`
(within $[0,1]$). -/
lemma nbhd_lt {g : ℝ → ℝ} {c p : ℝ} (hc : ContinuousOn g (Icc 0 1)) (hp : p ∈ Icc (0 : ℝ) 1)
    (hgp : g p < c) : ∃ ε > 0, ∀ y ∈ Icc (0 : ℝ) 1, |y - p| < ε → g y < c := by
  have hcw := hc p hp
  rw [Metric.continuousWithinAt_iff] at hcw
  obtain ⟨ε, hε, h⟩ := hcw (c - g p) (sub_pos.2 hgp)
  refine ⟨ε, hε, fun y hy hyp => ?_⟩
  have := h hy (by rw [Real.dist_eq]; exact hyp)
  rw [Real.dist_eq] at this
  linarith [(abs_lt.1 this).2]

/-- Near a point where a continuous function is above `c`, it stays above `c`
(within $[0,1]$). -/
lemma nbhd_gt {g : ℝ → ℝ} {c p : ℝ} (hc : ContinuousOn g (Icc 0 1)) (hp : p ∈ Icc (0 : ℝ) 1)
    (hgp : c < g p) : ∃ ε > 0, ∀ y ∈ Icc (0 : ℝ) 1, |y - p| < ε → c < g y := by
  have hcw := hc p hp
  rw [Metric.continuousWithinAt_iff] at hcw
  obtain ⟨ε, hε, h⟩ := hcw (g p - c) (sub_pos.2 hgp)
  refine ⟨ε, hε, fun y hy hyp => ?_⟩
  have := h hy (by rw [Real.dist_eq]; exact hyp)
  rw [Real.dist_eq] at this
  linarith [(abs_lt.1 this).1]

/-- If `g < c` on an interval $(b,p)$ to the left of `p`, then `g p ≤ c` (by continuity). -/
lemma le_of_lt_on_left {g : ℝ → ℝ} {c b p : ℝ} (hc : ContinuousOn g (Icc 0 1))
    (hb : 0 ≤ b) (hbp : b < p) (hp : p ≤ 1) (h : ∀ x ∈ Ioo b p, g x < c) : g p ≤ c := by
  by_contra hgt
  obtain ⟨ε, hε, hh⟩ := nbhd_gt hc ⟨by linarith, hp⟩ (not_le.1 hgt)
  have hy1 : b < max ((b + p) / 2) (p - ε / 2) := lt_max_of_lt_left (by linarith)
  have hy2 : max ((b + p) / 2) (p - ε / 2) < p := max_lt (by linarith) (by linarith)
  have hgt' := hh (max ((b + p) / 2) (p - ε / 2)) ⟨by linarith, by linarith⟩
    (abs_sub_lt_iff.2 ⟨by linarith, by linarith [le_max_right ((b + p) / 2) (p - ε / 2)]⟩)
  linarith [h _ ⟨hy1, hy2⟩]

/-- A strict sublevel set $\{\alpha \in (0,1] \mid g(\alpha) < c\}$ of a convex function is an
interval (`OrdConnected`). -/
lemma sublevel_ordConnected {g : ℝ → ℝ} (h : ConvexOn ℝ (Icc 0 1) g) (c : ℝ) :
    ({α ∈ Ioc (0 : ℝ) 1 | g α < c}).OrdConnected := by
  have hconv : Convex ℝ ({α ∈ Ioc (0 : ℝ) 1 | g α < c}) := by
    have h1 := h.convex_lt c
    have h2 : {α ∈ Ioc (0 : ℝ) 1 | g α < c} = {x ∈ Icc (0 : ℝ) 1 | g x < c} ∩ Ioc 0 1 := by
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff]
      exact ⟨fun hx => ⟨⟨Ioc_subset_Icc_self hx.1, hx.2⟩, hx.1⟩, fun hx => ⟨hx.2, hx.1.2⟩⟩
    rw [h2]
    exact h1.inter (convex_Ioc 0 1)
  exact convex_iff_ordConnected.1 hconv

/-- A strict sublevel set of a continuous function is relatively open in $(0,1]$. -/
lemma sublevel_relOpen {g : ℝ → ℝ} (hc : ContinuousOn g (Icc 0 1)) (c : ℝ) :
    ∀ x ∈ {α ∈ Ioc (0 : ℝ) 1 | g α < c}, ∃ ε > 0, ∀ y ∈ Ioc (0 : ℝ) 1, |y - x| < ε →
      y ∈ {α ∈ Ioc (0 : ℝ) 1 | g α < c} := by
  intro x ⟨hx, hgx⟩
  obtain ⟨ε, hε, h⟩ := nbhd_lt hc (Ioc_subset_Icc_self hx) hgx
  exact ⟨ε, hε, fun y hy hyx => ⟨hy, h y (Ioc_subset_Icc_self hy) hyx⟩⟩

/-- A subset of $(0,1]$ that is an interval and relatively open in $(0,1]$ is empty, or of
the form $(u,1]$, or of the form $(u,v)$ with $0 \le u < v \le 1$. -/
lemma normal_form {S : Set ℝ} (hsub : S ⊆ Ioc 0 1) (hoc : S.OrdConnected)
    (hopen : ∀ x ∈ S, ∃ ε > 0, ∀ y ∈ Ioc (0 : ℝ) 1, |y - x| < ε → y ∈ S) :
    S = ∅ ∨ (∃ u, 0 ≤ u ∧ u < 1 ∧ S = Ioc u 1) ∨
      (∃ u v, 0 ≤ u ∧ u < v ∧ v ≤ 1 ∧ S = Ioo u v) := by
  rcases S.eq_empty_or_nonempty with h | ⟨x0, hx0⟩
  · exact Or.inl h
  right
  have hbb : BddBelow S := ⟨0, fun x hx => (hsub hx).1.le⟩
  have hba : BddAbove S := ⟨1, fun x hx => (hsub hx).2⟩
  have hu0 : 0 ≤ sInf S := le_csInf ⟨x0, hx0⟩ (fun x hx => (hsub hx).1.le)
  -- points of `S` are strictly above the infimum (`S` is open on the left)
  have hlt_u : ∀ x ∈ S, sInf S < x := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := hopen x hx
    have hx0' := (hsub hx).1
    have hy1 : max (x - ε / 2) (x / 2) < x := max_lt (by linarith) (by linarith)
    have hyS : max (x - ε / 2) (x / 2) ∈ S := hball _
      ⟨lt_max_of_lt_right (by linarith), by linarith [(hsub hx).2]⟩
      (abs_sub_lt_iff.2 ⟨by linarith, by linarith [le_max_left (x - ε / 2) (x / 2)]⟩)
    exact lt_of_le_of_lt (csInf_le hbb hyS) hy1
  -- a point above the infimum and below some point of `S` lies in `S`
  have hmem_of : ∀ z, sInf S < z → ∀ w ∈ S, z ≤ w → z ∈ S := by
    intro z huz w hw hzw
    obtain ⟨s1, hs1, hs1z⟩ := exists_lt_of_csInf_lt ⟨x0, hx0⟩ huz
    exact hoc.out hs1 hw ⟨hs1z.le, hzw⟩
  by_cases h1 : (1 : ℝ) ∈ S
  · left
    refine ⟨sInf S, hu0, hlt_u 1 h1, ?_⟩
    ext z
    exact ⟨fun hz => ⟨hlt_u z hz, (hsub hz).2⟩, fun hz => hmem_of z hz.1 1 h1 hz.2⟩
  · right
    have hv1 : sSup S ≤ 1 := csSup_le ⟨x0, hx0⟩ (fun x hx => (hsub hx).2)
    -- points of `S` are strictly below the supremum (`S` is open on the right since `1 ∉ S`)
    have hlt_v : ∀ x ∈ S, x < sSup S := by
      intro x hx
      obtain ⟨ε, hε, hball⟩ := hopen x hx
      have hx1 : x < 1 := lt_of_le_of_ne (hsub hx).2 (fun h => h1 (h ▸ hx))
      have hy1 : x < min (x + ε / 2) ((x + 1) / 2) := lt_min (by linarith) (by linarith)
      have hyS : min (x + ε / 2) ((x + 1) / 2) ∈ S := hball _
        ⟨by linarith [(hsub hx).1], by linarith [min_le_right (x + ε / 2) ((x + 1) / 2)]⟩
        (abs_sub_lt_iff.2 ⟨by linarith [min_le_left (x + ε / 2) ((x + 1) / 2)], by linarith⟩)
      exact lt_of_lt_of_le hy1 (le_csSup hba hyS)
    refine ⟨sInf S, sSup S, hu0, (hlt_u x0 hx0).trans (hlt_v x0 hx0), hv1, ?_⟩
    ext z
    refine ⟨fun hz => ⟨hlt_u z hz, hlt_v z hz⟩, fun hz => ?_⟩
    obtain ⟨w, hw, hzw⟩ := exists_lt_of_lt_csSup ⟨x0, hx0⟩ hz.2
    exact hmem_of z hz.1 w hw hzw.le

/-- A strictly convex function that takes the value `c` at two points is below `c`
strictly between them. -/
lemma lt_of_between {g : ℝ → ℝ} (h : StrictConvexOn ℝ (Icc 0 1) g) {x y z c : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) (hxy : x < y) (hyz : y < z)
    (hgx : g x = c) (hgz : g z = c) : g y < c := by
  have hθ0 : 0 < (y - x) / (z - x) := div_pos (by linarith) (by linarith)
  have hθ1 : (y - x) / (z - x) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have key := h.2 hx hz (by linarith : x ≠ z) (by linarith : (0 : ℝ) < 1 - (y - x) / (z - x))
    hθ0 (by ring)
  have hzx : z - x ≠ 0 := (sub_pos.2 (hxy.trans hyz)).ne'
  have hy : (1 - (y - x) / (z - x)) • x + ((y - x) / (z - x)) • z = y := by
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [hy, hgx, hgz, smul_eq_mul, smul_eq_mul] at key
  linarith

/-! ### The shape of the set of stabilizing compositions -/

section

variable {g₁ g₂ : ℝ → ℝ}

/-- The stabilizing compositions form the union $N = N_1 \cup N_2$
($\min\{g_1, g_2\} < c$ if and only if one of them is below `c`). -/
theorem N_eq_union : N g₁ g₂ = N₁ g₁ ∪ N₂ g₁ g₂ := by
  ext α
  simp only [N, N₁, N₂, mem_ofPred_eq, mem_union, min_lt_iff]
  tauto

/-- $N_1$ starts at `0`: if $x \in N_1$, then $(0, x] \subseteq N_1$.
(Since $g_1(0) = c$, convexity gives $g_1(t) \le (1 - t/x)c + (t/x)g_1(x) < c$ for
$0 < t \le x$.)
Physically, if some amount of `B` stabilizes `A` without changing the structure, so does any
smaller amount. -/
theorem N₁_initial (h₁ : StrictConvexOn ℝ (Icc 0 1) g₁) :
    ∀ x ∈ N₁ g₁, Ioc 0 x ⊆ N₁ g₁ := by
  rintro x ⟨⟨hx0, hx1⟩, hgx⟩ t ⟨ht0, htx⟩
  refine ⟨⟨ht0, htx.trans hx1⟩, ?_⟩
  have hθ0 : 0 < t / x := div_pos ht0 hx0
  have hθ1 : t / x ≤ 1 := (div_le_one hx0).2 htx
  have key := h₁.convexOn.2 (left_mem_Icc.2 zero_le_one : (0 : ℝ) ∈ Icc 0 1)
    (⟨hx0.le, hx1⟩ : x ∈ Icc (0 : ℝ) 1) (by linarith : (0 : ℝ) ≤ 1 - t / x) hθ0.le (by ring)
  have ht : (1 - t / x) • (0 : ℝ) + (t / x) • x = t := by
    simp only [smul_eq_mul, mul_zero, zero_add]
    field_simp
  rw [ht, smul_eq_mul, smul_eq_mul] at key
  have : (t / x) * g₁ x < (t / x) * g₁ 0 := mul_lt_mul_of_pos_left hgx hθ0
  linarith

/-- $N_2$ is an interval (`OrdConnected`), being a sublevel set of a strictly convex
function. -/
theorem N₂_ordConnected (h₂ : StrictConvexOn ℝ (Icc 0 1) g₂) : (N₂ g₁ g₂).OrdConnected :=
  sublevel_ordConnected h₂.convexOn (g₁ 0)

/-- Normal form of $N_1$: empty, all of $(0,1]$, or $(0,a)$ with $0 < a \le 1$. -/
lemma N₁_cases (h₁ : StrictConvexOn ℝ (Icc 0 1) g₁) (hc₁ : ContinuousOn g₁ (Icc 0 1)) :
    N₁ g₁ = ∅ ∨ N₁ g₁ = Ioc 0 1 ∨ ∃ a, 0 < a ∧ a ≤ 1 ∧ N₁ g₁ = Ioo 0 a := by
  rcases normal_form (S := N₁ g₁) (fun x hx => hx.1)
      (sublevel_ordConnected h₁.convexOn (g₁ 0)) (sublevel_relOpen hc₁ (g₁ 0)) with
    h | ⟨u, hu0, hu1, h⟩ | ⟨u, v, hu0, huv, hv1, h⟩
  · exact Or.inl h
  · rcases hu0.eq_or_lt with hu | hu
    · subst hu; exact Or.inr (Or.inl h)
    · exfalso
      have h1 : (1 : ℝ) ∈ N₁ g₁ := by rw [h]; exact ⟨hu1, le_refl _⟩
      have := N₁_initial h₁ 1 h1 ⟨hu, hu1.le⟩
      rw [h] at this
      exact lt_irrefl _ this.1
  · rcases hu0.eq_or_lt with hu | hu
    · subst hu; exact Or.inr (Or.inr ⟨v, huv, hv1, h⟩)
    · exfalso
      have hm : (u + v) / 2 ∈ N₁ g₁ := by rw [h]; exact ⟨by linarith, by linarith⟩
      have := N₁_initial h₁ _ hm ⟨hu, by linarith⟩
      rw [h] at this
      exact lt_irrefl _ this.1

/-- Normal form of $N_2$: empty, $(u,1]$ with $0 < u < 1$, or $(u,v)$ with
$0 < u < v \le 1$. Since $g_2(0) > c$, $N_2$ stays away from `0`. -/
lemma N₂_cases (h₂ : StrictConvexOn ℝ (Icc 0 1) g₂) (hc₂ : ContinuousOn g₂ (Icc 0 1))
    (h0 : g₁ 0 < g₂ 0) :
    N₂ g₁ g₂ = ∅ ∨ (∃ u, 0 < u ∧ u < 1 ∧ N₂ g₁ g₂ = Ioc u 1) ∨
      ∃ u v, 0 < u ∧ u < v ∧ v ≤ 1 ∧ N₂ g₁ g₂ = Ioo u v := by
  obtain ⟨η, hη, hnear⟩ := nbhd_gt hc₂ (left_mem_Icc.2 zero_le_one) h0
  -- points near `0` are not in `N₂`
  have hfar : ∀ y ∈ N₂ g₁ g₂, η ≤ y := by
    intro y hy
    by_contra hlt
    have := hnear y (Ioc_subset_Icc_self hy.1)
      (by rw [sub_zero, abs_of_pos hy.1.1]; exact not_le.1 hlt)
    exact lt_asymm hy.2 this
  rcases normal_form (S := N₂ g₁ g₂) (fun x hx => hx.1)
      (N₂_ordConnected h₂) (sublevel_relOpen hc₂ (g₁ 0)) with
    h | ⟨u, hu0, hu1, h⟩ | ⟨u, v, hu0, huv, hv1, h⟩
  · exact Or.inl h
  · rcases hu0.eq_or_lt with hu | hu
    · exfalso
      subst hu
      have hm : min (η / 2) 1 ∈ N₂ g₁ g₂ := by
        rw [h]; exact ⟨lt_min (by linarith) one_pos, min_le_right _ _⟩
      linarith [hfar _ hm, min_le_left (η / 2) 1]
    · exact Or.inr (Or.inl ⟨u, hu, hu1, h⟩)
  · rcases hu0.eq_or_lt with hu | hu
    · exfalso
      subst hu
      have hm : min (η / 2) (v / 2) ∈ N₂ g₁ g₂ := by
        rw [h]
        exact ⟨lt_min (by linarith) (by linarith), by linarith [min_le_right (η / 2) (v / 2)]⟩
      linarith [hfar _ hm, min_le_left (η / 2) (v / 2)]
    · exact Or.inr (Or.inr ⟨u, v, hu, huv, hv1, h⟩)

/-- The interval form: for some $a, u, v$,
$N_1 = (0,a) \cap (0,1]$ and $N_2 = (u,v) \cap (0,1]$.
(Here `a` and `v` may exceed `1`, in which case `1 ∈ N`; empty sets are represented by
$a \le 0$ or $v \le u$.) -/
theorem exists_interval_form (h₁ : StrictConvexOn ℝ (Icc 0 1) g₁)
    (h₂ : StrictConvexOn ℝ (Icc 0 1) g₂) (hc₁ : ContinuousOn g₁ (Icc 0 1))
    (hc₂ : ContinuousOn g₂ (Icc 0 1)) (h0 : g₁ 0 < g₂ 0) :
    ∃ a u v : ℝ, N₁ g₁ = Ioo 0 a ∩ Ioc 0 1 ∧ N₂ g₁ g₂ = Ioo u v ∩ Ioc 0 1 := by
  have hA : ∃ a : ℝ, N₁ g₁ = Ioo 0 a ∩ Ioc 0 1 := by
    rcases N₁_cases h₁ hc₁ with h | h | ⟨a, _, ha1, h⟩
    · exact ⟨0, by rw [h, Ioo_self, empty_inter]⟩
    · refine ⟨2, ?_⟩
      rw [h]
      exact (inter_eq_right.2 (fun z (hz : z ∈ Ioc (0 : ℝ) 1) =>
        (⟨hz.1, by linarith [hz.2]⟩ : z ∈ Ioo (0 : ℝ) 2))).symm
    · refine ⟨a, ?_⟩
      rw [h]
      exact (inter_eq_left.2 (fun z (hz : z ∈ Ioo 0 a) =>
        (⟨hz.1, by linarith [hz.2]⟩ : z ∈ Ioc (0 : ℝ) 1))).symm
  have hB : ∃ u v : ℝ, N₂ g₁ g₂ = Ioo u v ∩ Ioc 0 1 := by
    rcases N₂_cases h₂ hc₂ h0 with h | ⟨u, hu0, _, h⟩ | ⟨u, v, hu0, _, hv1, h⟩
    · exact ⟨0, 0, by rw [h, Ioo_self, empty_inter]⟩
    · refine ⟨u, 2, ?_⟩
      rw [h]
      ext z
      simp only [mem_Ioc, mem_Ioo, mem_inter_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, by linarith, h2⟩
      · rintro ⟨⟨h1, _⟩, _, h2⟩; exact ⟨h1, h2⟩
    · refine ⟨u, v, ?_⟩
      rw [h]
      exact (inter_eq_left.2 (fun z (hz : z ∈ Ioo u v) =>
        (⟨by linarith [hz.1], by linarith [hz.2]⟩ : z ∈ Ioc (0 : ℝ) 1))).symm
  obtain ⟨a, ha⟩ := hA
  obtain ⟨u, v, huv⟩ := hB
  exact ⟨a, u, v, ha, huv⟩

/-! ### The seven sign patterns -/

/-- Under the genericity condition (G2), `D < c` cannot hold on both sides of an interior
point where `D = c`. -/
lemma no_touch {F : ℝ → ℝ} {c a w : ℝ}
    (hG2 : ∀ α ∈ Ioo (0 : ℝ) 1, F α = c → ∃ δ > 0,
      ((∀ x ∈ Ioo (α - δ) α, F x < c) ∧ (∀ x ∈ Ioo α (α + δ), c < F x)) ∨
      ((∀ x ∈ Ioo (α - δ) α, c < F x) ∧ (∀ x ∈ Ioo α (α + δ), F x < c)))
    (ha : a ∈ Ioo (0 : ℝ) 1) (hFa : F a = c) (haw : a < w)
    (hl : ∀ x ∈ Ioo 0 a, F x < c) (hr : ∀ x ∈ Ioo a w, F x < c) : False := by
  obtain ⟨δ, hδ, hsign⟩ := hG2 a ha hFa
  have hxl1 : a - δ < max (a - δ / 2) (a / 2) := lt_max_of_lt_left (by linarith)
  have hxl2 : max (a - δ / 2) (a / 2) < a := max_lt (by linarith) (by linarith [ha.1])
  have hxl0 : 0 < max (a - δ / 2) (a / 2) := lt_max_of_lt_right (by linarith [ha.1])
  have hxr1 : a < min (a + δ / 2) ((a + w) / 2) := lt_min (by linarith) (by linarith)
  have hxr2 : min (a + δ / 2) ((a + w) / 2) < a + δ := by
    linarith [min_le_left (a + δ / 2) ((a + w) / 2)]
  have hxrw : min (a + δ / 2) ((a + w) / 2) < w := by
    linarith [min_le_right (a + δ / 2) ((a + w) / 2)]
  rcases hsign with ⟨_, hR⟩ | ⟨hL, _⟩
  · exact lt_asymm (hr _ ⟨hxr1, hxrw⟩) (hR _ ⟨hxr1, hxr2⟩)
  · exact lt_asymm (hl _ ⟨hxl0, hxl2⟩) (hL _ ⟨hxl1, hxl2⟩)

/-- If $x \notin N_1$, then $g_1(x) \ge c$. -/
lemma ge_of_not_mem_N₁ {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (hn : x ∉ N₁ g₁) : g₁ 0 ≤ g₁ x :=
  not_lt.1 fun h => hn ⟨hx, h⟩

/-- If $x \notin N_2$, then $g_2(x) \ge c$. -/
lemma ge_of_not_mem_N₂ {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (hn : x ∉ N₂ g₁ g₂) : g₁ 0 ≤ g₂ x :=
  not_lt.1 fun h => hn ⟨hx, h⟩

/-- **The seven sign patterns.** Let $g_1, g_2$ be strictly convex and continuous on
$[0,1]$ with $g_1(0) < g_2(0)$ (the pure main guest takes the first structure), and put
$D = \min\{g_1, g_2\}$, $c = g_1(0) = D(0)$. Assume the genericity conditions
(G1) $D(1) \ne c$, and
(G2) at each interior point $\alpha \in (0,1)$ with $D(\alpha) = c$, the sign of $D - c$
really changes.
Then the set $N = \{\alpha \in (0,1] \mid D(\alpha) < c\}$ is one of
$\varnothing$ (pattern `+`), $(0,1]$ (`−`), $(0,a)$ (`−+`), $(u,1]$ (`+−`), $(u,v)$ (`+−+`),
$(0,a) \cup (u,1]$ (`−+−`), $(0,a) \cup (u,v)$ (`−+−+`), with $0 < a < u < v < 1$.
Physically, adding `B` to `A` produces one of exactly seven stabilization patterns along the
composition axis. -/
theorem seven_types (h₁ : StrictConvexOn ℝ (Icc 0 1) g₁) (h₂ : StrictConvexOn ℝ (Icc 0 1) g₂)
    (hc₁ : ContinuousOn g₁ (Icc 0 1)) (hc₂ : ContinuousOn g₂ (Icc 0 1)) (h0 : g₁ 0 < g₂ 0)
    (hG1 : min (g₁ 1) (g₂ 1) ≠ g₁ 0)
    (hG2 : ∀ α ∈ Ioo (0 : ℝ) 1, min (g₁ α) (g₂ α) = g₁ 0 → ∃ δ > 0,
      ((∀ x ∈ Ioo (α - δ) α, min (g₁ x) (g₂ x) < g₁ 0) ∧
        (∀ x ∈ Ioo α (α + δ), g₁ 0 < min (g₁ x) (g₂ x))) ∨
      ((∀ x ∈ Ioo (α - δ) α, g₁ 0 < min (g₁ x) (g₂ x)) ∧
        (∀ x ∈ Ioo α (α + δ), min (g₁ x) (g₂ x) < g₁ 0))) :
    N g₁ g₂ = ∅ ∨
    N g₁ g₂ = Ioc 0 1 ∨
    (∃ a, 0 < a ∧ a < 1 ∧ N g₁ g₂ = Ioo 0 a) ∨
    (∃ u, 0 < u ∧ u < 1 ∧ N g₁ g₂ = Ioc u 1) ∨
    (∃ u v, 0 < u ∧ u < v ∧ v < 1 ∧ N g₁ g₂ = Ioo u v) ∨
    (∃ a u, 0 < a ∧ a < u ∧ u < 1 ∧ N g₁ g₂ = Ioo 0 a ∪ Ioc u 1) ∨
    (∃ a u v, 0 < a ∧ a < u ∧ u < v ∧ v < 1 ∧ N g₁ g₂ = Ioo 0 a ∪ Ioo u v) := by
  have hU := N_eq_union (g₁ := g₁) (g₂ := g₂)
  have one_mem : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_refl _⟩
  -- on `N₁` and `N₂` we have `D < c`
  have hD_of_N₁ : ∀ x ∈ N₁ g₁, min (g₁ x) (g₂ x) < g₁ 0 := fun x hx =>
    lt_of_le_of_lt (min_le_left _ _) hx.2
  have hD_of_N₂ : ∀ x ∈ N₂ g₁ g₂, min (g₁ x) (g₂ x) < g₁ 0 := fun x hx =>
    lt_of_le_of_lt (min_le_right _ _) hx.2
  -- (G1) in usable form: if both values are `≥ c` and one is `≤ c`, contradiction
  have hG1' : g₁ 0 ≤ g₁ 1 → g₁ 0 ≤ g₂ 1 → (g₁ 1 ≤ g₁ 0 ∨ g₂ 1 ≤ g₁ 0) → False :=
    fun h1 h2 h3 => hG1 (le_antisymm (min_le_iff.2 h3) (le_min h1 h2))
  rcases N₁_cases h₁ hc₁ with hN1 | hN1 | ⟨a, ha0, ha1, hN1⟩
  · -- N₁ = ∅
    have hg1 : g₁ 0 ≤ g₁ 1 := ge_of_not_mem_N₁ one_mem (by rw [hN1]; exact fun h => h)
    rcases N₂_cases h₂ hc₂ h0 with hN2 | ⟨u, hu0, hu1, hN2⟩ | ⟨u, v, hu0, huv, hv1, hN2⟩
    · left; rw [hU, hN1, hN2, union_empty]
    · right; right; right; left
      exact ⟨u, hu0, hu1, by rw [hU, hN1, hN2, empty_union]⟩
    · rcases hv1.lt_or_eq with hv | hv
      · right; right; right; right; left
        exact ⟨u, v, hu0, huv, hv, by rw [hU, hN1, hN2, empty_union]⟩
      · exfalso
        have hlim : g₂ v ≤ g₁ 0 := le_of_lt_on_left hc₂ hu0.le huv hv1
          (fun x hx => by have : x ∈ N₂ g₁ g₂ := by rw [hN2]; exact hx
                          exact this.2)
        subst hv
        exact hG1' hg1 (ge_of_not_mem_N₂ one_mem (by rw [hN2]; exact fun h => lt_irrefl _ h.2))
          (Or.inr hlim)
  · -- N₁ = (0,1]
    right; left
    rw [hU, hN1]
    exact union_eq_left.2 (fun x hx => hx.1)
  · -- N₁ = (0,a)
    have hlim1 : g₁ a ≤ g₁ 0 := le_of_lt_on_left hc₁ (le_refl 0) ha0 ha1
      (fun x hx => by have : x ∈ N₁ g₁ := by rw [hN1]; exact hx
                      exact this.2)
    have hga : g₁ 0 ≤ g₁ a := ge_of_not_mem_N₁ ⟨ha0, ha1⟩
      (by rw [hN1]; exact fun h => lt_irrefl _ h.2)
    have hg11 : g₁ 0 ≤ g₁ 1 := ge_of_not_mem_N₁ one_mem
      (by rw [hN1]; exact fun h => by linarith [h.2])
    have hl : ∀ x ∈ Ioo 0 a, min (g₁ x) (g₂ x) < g₁ 0 := fun x hx =>
      hD_of_N₁ x (by rw [hN1]; exact hx)
    rcases N₂_cases h₂ hc₂ h0 with hN2 | ⟨u, hu0, hu1, hN2⟩ | ⟨u, v, hu0, huv, hv1, hN2⟩
    · -- N₂ = ∅
      rcases ha1.lt_or_eq with ha | ha
      · right; right; left
        exact ⟨a, ha0, ha, by rw [hU, hN1, hN2, union_empty]⟩
      · exfalso
        subst ha
        exact hG1' hg11 (ge_of_not_mem_N₂ one_mem (by rw [hN2]; exact fun h => h))
          (Or.inl hlim1)
    · -- N₂ = (u,1]
      rcases lt_trichotomy u a with hua | hua | hua
      · right; left
        rw [hU, hN1, hN2]
        ext z
        simp only [mem_union, mem_Ioo, mem_Ioc]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, by linarith⟩
          · exact ⟨by linarith, h2⟩
        · rintro ⟨h1, h2⟩
          rcases lt_or_ge z a with hza | hza
          · exact Or.inl ⟨h1, hza⟩
          · exact Or.inr ⟨by linarith, h2⟩
      · exfalso
        subst hua
        have hg2u : g₁ 0 ≤ g₂ u := ge_of_not_mem_N₂ ⟨hu0, hu1.le⟩
          (by rw [hN2]; exact fun h => lt_irrefl _ h.1)
        exact no_touch hG2 ⟨hu0, hu1⟩
          (le_antisymm (min_le_iff.2 (Or.inl hlim1)) (le_min hga hg2u)) hu1 hl
          (fun x hx => hD_of_N₂ x (by rw [hN2]; exact ⟨hx.1, hx.2.le⟩))
      · right; right; right; right; right; left
        exact ⟨a, u, ha0, hua, hu1, by rw [hU, hN1, hN2]⟩
    · -- N₂ = (u,v)
      have hg21 : g₁ 0 ≤ g₂ 1 := ge_of_not_mem_N₂ one_mem
        (by rw [hN2]; exact fun h => by linarith [h.2])
      have hlim2 : g₂ v ≤ g₁ 0 := le_of_lt_on_left hc₂ hu0.le huv hv1
        (fun x hx => by have : x ∈ N₂ g₁ g₂ := by rw [hN2]; exact hx
                        exact this.2)
      rcases lt_trichotomy u a with hua | hua | hua
      · -- overlapping intervals: N = (0, max a v)
        have hset : N g₁ g₂ = Ioo 0 (max a v) := by
          rw [hU, hN1, hN2]
          ext z
          simp only [mem_union, mem_Ioo, lt_max_iff]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h1, Or.inl h2⟩
            · exact ⟨by linarith, Or.inr h2⟩
          · rintro ⟨h1, h2⟩
            rcases lt_or_ge z a with hza | hza
            · exact Or.inl ⟨h1, hza⟩
            · rcases h2 with h2 | h2
              · exact absurd h2 (not_lt.2 hza)
              · exact Or.inr ⟨by linarith, h2⟩
        rcases (max_le ha1 hv1).lt_or_eq with hm | hm
        · right; right; left
          exact ⟨max a v, lt_max_of_lt_left ha0, hm, hset⟩
        · exfalso
          rcases max_choice a v with h | h <;> rw [h] at hm <;> subst hm
          · exact hG1' hg11 hg21 (Or.inl hlim1)
          · exact hG1' hg11 hg21 (Or.inr hlim2)
      · exfalso
        subst hua
        have hg2u : g₁ 0 ≤ g₂ u := ge_of_not_mem_N₂ ⟨hu0, ha1⟩
          (by rw [hN2]; exact fun h => lt_irrefl _ h.1)
        exact no_touch hG2 ⟨hu0, by linarith⟩
          (le_antisymm (min_le_iff.2 (Or.inl hlim1)) (le_min hga hg2u)) huv hl
          (fun x hx => hD_of_N₂ x (by rw [hN2]; exact hx))
      · rcases hv1.lt_or_eq with hv | hv
        · right; right; right; right; right; right
          exact ⟨a, u, v, ha0, hua, huv, hv, by rw [hU, hN1, hN2]⟩
        · exfalso
          subst hv
          exact hG1' hg11 hg21 (Or.inr hlim2)

/-! ### Finitely many boundary points -/

/-- A strictly convex function takes a given value `c` at most twice on $[0,1]$. -/
lemma level_subset_pair {g : ℝ → ℝ} (h : StrictConvexOn ℝ (Icc 0 1) g) (c : ℝ) :
    ∃ p q : ℝ, {α ∈ Icc (0 : ℝ) 1 | g α = c} ⊆ {p, q} := by
  set E := {α ∈ Icc (0 : ℝ) 1 | g α = c}
  have no_three : ∀ x y z, x ∈ E → y ∈ E → z ∈ E → x < y → y < z → False := by
    intro x y z hx hy hz hxy hyz
    have := lt_of_between h hx.1 hz.1 hxy hyz hx.2 hz.2
    exact lt_irrefl _ (hy.2 ▸ this)
  rcases E.eq_empty_or_nonempty with he | ⟨p, hp⟩
  · exact ⟨0, 0, by rw [he]; exact empty_subset _⟩
  by_cases hsub : E ⊆ {p}
  · exact ⟨p, p, fun x hx => by simp [hsub hx]⟩
  obtain ⟨q, hq, hqp⟩ := not_subset.1 hsub
  have hqp' : q ≠ p := hqp
  refine ⟨p, q, fun r hr => ?_⟩
  by_contra hne
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
  obtain ⟨hrp, hrq⟩ := hne
  rcases lt_or_gt_of_ne hqp' with h1 | h1 <;> rcases lt_or_gt_of_ne hrp with h2 | h2 <;>
    rcases lt_or_gt_of_ne hrq with h3 | h3 <;>
    first
    | exact no_three _ _ _ hp hq hr (by linarith) (by linarith)
    | exact no_three _ _ _ hp hr hq (by linarith) (by linarith)
    | exact no_three _ _ _ hq hp hr (by linarith) (by linarith)
    | exact no_three _ _ _ hq hr hp (by linarith) (by linarith)
    | exact no_three _ _ _ hr hp hq (by linarith) (by linarith)
    | exact no_three _ _ _ hr hq hp (by linarith) (by linarith)

/-- The compositions $\{\alpha \in (0,1] \mid D(\alpha) = c\}$ form a finite set with at most
three elements. (A strictly convex function takes the value `c` at most twice, and $g_1$
already takes it at $\alpha = 0$.) -/
theorem level_set_finite (h₁ : StrictConvexOn ℝ (Icc 0 1) g₁)
    (h₂ : StrictConvexOn ℝ (Icc 0 1) g₂) :
    {α ∈ Ioc (0 : ℝ) 1 | min (g₁ α) (g₂ α) = g₁ 0}.Finite ∧
      {α ∈ Ioc (0 : ℝ) 1 | min (g₁ α) (g₂ α) = g₁ 0}.ncard ≤ 3 := by
  -- `g₁ = c` at most once in `(0,1]`
  obtain ⟨p₁, q₁, hpq₁⟩ := level_subset_pair h₁ (g₁ 0)
  have h0mem : (0 : ℝ) ∈ {α ∈ Icc (0 : ℝ) 1 | g₁ α = g₁ 0} :=
    ⟨left_mem_Icc.2 zero_le_one, rfl⟩
  have hE1 : ∃ r : ℝ, {α ∈ Ioc (0 : ℝ) 1 | g₁ α = g₁ 0} ⊆ {r} := by
    by_cases hp : p₁ = 0
    · refine ⟨q₁, fun x hx => ?_⟩
      have := hpq₁ ⟨Ioc_subset_Icc_self hx.1, hx.2⟩
      rcases this with h | h
      · exact absurd (h.trans hp) hx.1.1.ne'
      · exact h
    · refine ⟨p₁, fun x hx => ?_⟩
      have hq : q₁ = 0 := by
        rcases hpq₁ h0mem with h | h
        · exact absurd h.symm hp
        · exact h.symm
      rcases hpq₁ ⟨Ioc_subset_Icc_self hx.1, hx.2⟩ with h | h
      · exact h
      · exact absurd (h.trans hq) hx.1.1.ne'
  obtain ⟨r, hr⟩ := hE1
  obtain ⟨p, q, hpq⟩ := level_subset_pair h₂ (g₁ 0)
  have hsub : {α ∈ Ioc (0 : ℝ) 1 | min (g₁ α) (g₂ α) = g₁ 0} ⊆ ({r, p, q} : Set ℝ) := by
    intro x ⟨hx, hD⟩
    rcases min_choice (g₁ x) (g₂ x) with h | h <;> rw [h] at hD
    · have hxr := hr ⟨hx, hD⟩
      rw [mem_singleton_iff] at hxr
      rw [hxr]
      exact mem_insert _ _
    · exact mem_insert_of_mem _ (hpq ⟨Ioc_subset_Icc_self hx, hD⟩)
  refine ⟨(toFinite _).subset hsub, (ncard_le_ncard hsub).trans ?_⟩
  calc ({r, p, q} : Set ℝ).ncard ≤ ({p, q} : Set ℝ).ncard + 1 := ncard_insert_le _ _
    _ ≤ (({q} : Set ℝ).ncard + 1) + 1 := by gcongr; exact ncard_insert_le _ _
    _ = 3 := by rw [ncard_singleton]

/-- Outside $N$, apart from the finitely many points where $D = c$, we have $D > c$.
Hence the form of $N$ determines the sign pattern. -/
theorem gt_outside_N {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) (hN : α ∉ N g₁ g₂)
    (hne : min (g₁ α) (g₂ α) ≠ g₁ 0) : g₁ 0 < min (g₁ α) (g₂ α) :=
  lt_of_le_of_ne (not_lt.1 fun h => hN ⟨hα, h⟩) hne.symm

end

/-! ### All seven sign patterns occur -/

/-- The hypotheses of the classification bundled together: strict convexity, continuity,
$g_1(0) < g_2(0)$, and the genericity conditions (G1) and (G2). -/
def Admissible (g₁ g₂ : ℝ → ℝ) : Prop :=
  StrictConvexOn ℝ (Icc 0 1) g₁ ∧ StrictConvexOn ℝ (Icc 0 1) g₂ ∧
  ContinuousOn g₁ (Icc 0 1) ∧ ContinuousOn g₂ (Icc 0 1) ∧ g₁ 0 < g₂ 0 ∧
  min (g₁ 1) (g₂ 1) ≠ g₁ 0 ∧
  (∀ α ∈ Ioo (0 : ℝ) 1, min (g₁ α) (g₂ α) = g₁ 0 → ∃ δ > 0,
      ((∀ x ∈ Ioo (α - δ) α, min (g₁ x) (g₂ x) < g₁ 0) ∧
        (∀ x ∈ Ioo α (α + δ), g₁ 0 < min (g₁ x) (g₂ x))) ∨
      ((∀ x ∈ Ioo (α - δ) α, g₁ 0 < min (g₁ x) (g₂ x)) ∧
        (∀ x ∈ Ioo α (α + δ), min (g₁ x) (g₂ x) < g₁ 0)))

/-- A quadratic $kx^2 + px + q$ with $k > 0$ is strictly convex on $[0,1]$. -/
lemma strictConvexOn_quad {k : ℝ} (hk : 0 < k) (p q : ℝ) {f : ℝ → ℝ}
    (hf : ∀ x, f x = k * x ^ 2 + p * x + q) : StrictConvexOn ℝ (Icc 0 1) f := by
  refine ⟨convex_Icc 0 1, fun x _ y _ hxy a b ha hb hab => ?_⟩
  have hb' : b = 1 - a := by linarith
  subst hb'
  have hsq : 0 < (x - y) ^ 2 := by have := sub_ne_zero.2 hxy; positivity
  simp only [smul_eq_mul, hf]
  nlinarith [mul_pos hk (mul_pos (mul_pos ha hb) hsq)]

/-- An example with sign pattern `+`: $g_1 = x^2$, $g_2 = x^2 + 1$, $N = \varnothing$. -/
theorem type1_occurs : ∃ g₁ g₂ : ℝ → ℝ, Admissible g₁ g₂ ∧ N g₁ g₂ = ∅ := by
  refine ⟨fun x => x ^ 2, fun x => x ^ 2 + 1,
    ⟨strictConvexOn_quad one_pos 0 0 (fun x => by ring),
     strictConvexOn_quad one_pos 0 1 (fun x => by ring),
     by fun_prop, by fun_prop, by norm_num, by norm_num, ?_⟩, ?_⟩
  · intro α ⟨h0, _⟩ hD
    exfalso
    dsimp only at hD
    have : 0 < min (α ^ 2) (α ^ 2 + 1) := lt_min (by positivity) (by positivity)
    norm_num at hD this
    linarith
  · ext x
    simp only [N, mem_ofPred_eq, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
    intro ⟨h0, _⟩ h
    have : 0 < min (x ^ 2) (x ^ 2 + 1) := lt_min (by positivity) (by positivity)
    norm_num at h this
    linarith

/-- An example with sign pattern `−`: $g_1 = x^2 - 2x$, $g_2 = x^2 + 1$, $N = (0,1]$. -/
theorem type2_occurs : ∃ g₁ g₂ : ℝ → ℝ, Admissible g₁ g₂ ∧ N g₁ g₂ = Ioc 0 1 := by
  refine ⟨fun x => x ^ 2 - 2 * x, fun x => x ^ 2 + 1,
    ⟨strictConvexOn_quad one_pos (-2) 0 (fun x => by ring),
     strictConvexOn_quad one_pos 0 1 (fun x => by ring),
     by fun_prop, by fun_prop, by norm_num, by norm_num [min_def], ?_⟩, ?_⟩
  · intro α ⟨h0, h1⟩ hD
    exfalso
    dsimp only at hD
    have : min (α ^ 2 - 2 * α) (α ^ 2 + 1) < 0 := min_lt_iff.2 (Or.inl (by nlinarith))
    norm_num at hD
    linarith
  · ext x
    simp only [N, mem_ofPred_eq, mem_Ioc, and_iff_left_iff_imp]
    intro ⟨h0, h1⟩
    norm_num
    exact Or.inl (by nlinarith)

/-- An example with sign pattern `−+`: $g_1 = x^2 - x/2$, $g_2 = x^2 + 1$,
$N = (0, 1/2)$. -/
theorem type3_occurs : ∃ g₁ g₂ : ℝ → ℝ, Admissible g₁ g₂ ∧
    ∃ a, 0 < a ∧ a < 1 ∧ N g₁ g₂ = Ioo 0 a := by
  refine ⟨fun x => x ^ 2 - x / 2, fun x => x ^ 2 + 1,
    ⟨strictConvexOn_quad one_pos (-1 / 2) 0 (fun x => by ring),
     strictConvexOn_quad one_pos 0 1 (fun x => by ring),
     by fun_prop, by fun_prop, by norm_num, by norm_num [min_def], ?_⟩,
    1 / 2, by norm_num, by norm_num, ?_⟩
  · intro α ⟨h0, h1⟩ hD
    dsimp only at hD ⊢
    norm_num at hD
    have hα : α = 1 / 2 := by
      rcases min_choice (α ^ 2 - α / 2) (α ^ 2 + 1) with h | h <;> rw [h] at hD
      · have : α * (α - 1 / 2) = 0 := by linear_combination hD
        rcases mul_eq_zero.1 this with h' | h'
        · linarith
        · linarith
      · nlinarith
    subst hα
    refine ⟨1 / 4, by norm_num, Or.inl ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
    · obtain ⟨hx1, hx2⟩ := hx; exact min_lt_iff.2 (Or.inl (by nlinarith))
    · obtain ⟨hx1, hx2⟩ := hx; exact lt_min (by nlinarith) (by nlinarith)
  · ext x
    simp only [N, mem_ofPred_eq, mem_Ioc, mem_Ioo]
    norm_num
    constructor
    · rintro ⟨⟨h0, _⟩, h | h⟩
      · exact ⟨h0, by nlinarith⟩
      · nlinarith
    · rintro ⟨h0, h1⟩
      exact ⟨⟨h0, by linarith⟩, Or.inl (by nlinarith)⟩

/-- An example with sign pattern `+−`: $g_1 = x^2$, $g_2 = x^2 - 2x + 3/4$,
$N = (1/2, 1]$. -/
theorem type4_occurs : ∃ g₁ g₂ : ℝ → ℝ, Admissible g₁ g₂ ∧
    ∃ u, 0 < u ∧ u < 1 ∧ N g₁ g₂ = Ioc u 1 := by
  refine ⟨fun x => x ^ 2, fun x => x ^ 2 - 2 * x + 3 / 4,
    ⟨strictConvexOn_quad one_pos 0 0 (fun x => by ring),
     strictConvexOn_quad one_pos (-2) (3 / 4) (fun x => by ring),
     by fun_prop, by fun_prop, by norm_num, by norm_num [min_def], ?_⟩,
    1 / 2, by norm_num, by norm_num, ?_⟩
  · intro α ⟨h0, h1⟩ hD
    dsimp only at hD ⊢
    norm_num at hD
    have hα : α = 1 / 2 := by
      rcases min_choice (α ^ 2) (α ^ 2 - 2 * α + 3 / 4) with h | h <;> rw [h] at hD
      · nlinarith
      · have : (α - 1 / 2) * (α - 3 / 2) = 0 := by linear_combination hD
        rcases mul_eq_zero.1 this with h' | h'
        · linarith
        · linarith
    subst hα
    refine ⟨1 / 4, by norm_num, Or.inr ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
    · obtain ⟨hx1, hx2⟩ := hx; exact lt_min (by nlinarith) (by nlinarith)
    · obtain ⟨hx1, hx2⟩ := hx; exact min_lt_iff.2 (Or.inr (by nlinarith))
  · ext x
    simp only [N, mem_ofPred_eq, mem_Ioc]
    norm_num
    constructor
    · rintro ⟨⟨h0, h1⟩, h | h⟩
      · nlinarith
      · exact ⟨by nlinarith, h1⟩
    · rintro ⟨h0, h1⟩
      exact ⟨⟨by linarith, h1⟩, Or.inr (by nlinarith)⟩

/-- An example with sign pattern `+−+`: $g_1 = x^2$, $g_2 = x^2 - x + 3/16$,
$N = (1/4, 3/4)$. -/
theorem type5_occurs : ∃ g₁ g₂ : ℝ → ℝ, Admissible g₁ g₂ ∧
    ∃ u v, 0 < u ∧ u < v ∧ v < 1 ∧ N g₁ g₂ = Ioo u v := by
  refine ⟨fun x => x ^ 2, fun x => x ^ 2 - x + 3 / 16,
    ⟨strictConvexOn_quad one_pos 0 0 (fun x => by ring),
     strictConvexOn_quad one_pos (-1) (3 / 16) (fun x => by ring),
     by fun_prop, by fun_prop, by norm_num, by norm_num [min_def], ?_⟩,
    1 / 4, 3 / 4, by norm_num, by norm_num, by norm_num, ?_⟩
  · intro α ⟨h0, h1⟩ hD
    dsimp only at hD ⊢
    norm_num at hD
    have hα : α = 1 / 4 ∨ α = 3 / 4 := by
      rcases min_choice (α ^ 2) (α ^ 2 - α + 3 / 16) with h | h <;> rw [h] at hD
      · nlinarith
      · have : (α - 1 / 4) * (α - 3 / 4) = 0 := by linear_combination hD
        rcases mul_eq_zero.1 this with h' | h'
        · left; linarith
        · right; linarith
    rcases hα with hα | hα <;> subst hα
    · refine ⟨1 / 8, by norm_num, Or.inr ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
      · obtain ⟨hx1, hx2⟩ := hx; exact lt_min (by nlinarith) (by nlinarith)
      · obtain ⟨hx1, hx2⟩ := hx; exact min_lt_iff.2 (Or.inr (by nlinarith))
    · refine ⟨1 / 8, by norm_num, Or.inl ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
      · obtain ⟨hx1, hx2⟩ := hx; exact min_lt_iff.2 (Or.inr (by nlinarith))
      · obtain ⟨hx1, hx2⟩ := hx; exact lt_min (by nlinarith) (by nlinarith)
  · ext x
    simp only [N, mem_ofPred_eq, mem_Ioc, mem_Ioo]
    norm_num
    constructor
    · rintro ⟨⟨h0, h1⟩, h | h⟩
      · nlinarith
      · exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h0, h1⟩
      exact ⟨⟨by linarith, by linarith⟩, Or.inr (by nlinarith)⟩

/-- An example with sign pattern `−+−`: $g_1 = x^2 - x/4$, $g_2 = x^2 - 2x + 3/4$,
$N = (0, 1/4) \cup (1/2, 1]$. -/
theorem type6_occurs : ∃ g₁ g₂ : ℝ → ℝ, Admissible g₁ g₂ ∧
    ∃ a u, 0 < a ∧ a < u ∧ u < 1 ∧ N g₁ g₂ = Ioo 0 a ∪ Ioc u 1 := by
  refine ⟨fun x => x ^ 2 - x / 4, fun x => x ^ 2 - 2 * x + 3 / 4,
    ⟨strictConvexOn_quad one_pos (-1 / 4) 0 (fun x => by ring),
     strictConvexOn_quad one_pos (-2) (3 / 4) (fun x => by ring),
     by fun_prop, by fun_prop, by norm_num, by norm_num [min_def], ?_⟩,
    1 / 4, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  · intro α ⟨h0, h1⟩ hD
    dsimp only at hD ⊢
    norm_num at hD
    have hα : α = 1 / 4 ∨ α = 1 / 2 := by
      rcases min_choice (α ^ 2 - α / 4) (α ^ 2 - 2 * α + 3 / 4) with h | h <;> rw [h] at hD
      · have : α * (α - 1 / 4) = 0 := by linear_combination hD
        rcases mul_eq_zero.1 this with h' | h'
        · linarith
        · left; linarith
      · have : (α - 1 / 2) * (α - 3 / 2) = 0 := by linear_combination hD
        rcases mul_eq_zero.1 this with h' | h'
        · right; linarith
        · linarith
    rcases hα with hα | hα <;> subst hα
    · refine ⟨1 / 8, by norm_num, Or.inl ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
      · obtain ⟨hx1, hx2⟩ := hx; exact min_lt_iff.2 (Or.inl (by nlinarith))
      · obtain ⟨hx1, hx2⟩ := hx; exact lt_min (by nlinarith) (by nlinarith)
    · refine ⟨1 / 8, by norm_num, Or.inr ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
      · obtain ⟨hx1, hx2⟩ := hx; exact lt_min (by nlinarith) (by nlinarith)
      · obtain ⟨hx1, hx2⟩ := hx; exact min_lt_iff.2 (Or.inr (by nlinarith))
  · ext x
    simp only [N, mem_ofPred_eq, mem_Ioc, mem_Ioo, mem_union]
    norm_num
    constructor
    · rintro ⟨⟨h0, h1⟩, h | h⟩
      · exact Or.inl ⟨h0, by nlinarith⟩
      · exact Or.inr ⟨by nlinarith, h1⟩
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · exact ⟨⟨h0, by linarith⟩, Or.inl (by nlinarith)⟩
      · exact ⟨⟨by linarith, h1⟩, Or.inr (by nlinarith)⟩

/-- An example with sign pattern `−+−+`: $g_1 = x^2 - x/4$, $g_2 = x^2 - x + 15/64$,
$N = (0, 1/4) \cup (3/8, 5/8)$. -/
theorem type7_occurs : ∃ g₁ g₂ : ℝ → ℝ, Admissible g₁ g₂ ∧
    ∃ a u v, 0 < a ∧ a < u ∧ u < v ∧ v < 1 ∧ N g₁ g₂ = Ioo 0 a ∪ Ioo u v := by
  refine ⟨fun x => x ^ 2 - x / 4, fun x => x ^ 2 - x + 15 / 64,
    ⟨strictConvexOn_quad one_pos (-1 / 4) 0 (fun x => by ring),
     strictConvexOn_quad one_pos (-1) (15 / 64) (fun x => by ring),
     by fun_prop, by fun_prop, by norm_num, by norm_num [min_def], ?_⟩,
    1 / 4, 3 / 8, 5 / 8, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  · intro α ⟨h0, h1⟩ hD
    dsimp only at hD ⊢
    norm_num at hD
    have hα : α = 1 / 4 ∨ α = 3 / 8 ∨ α = 5 / 8 := by
      rcases min_choice (α ^ 2 - α / 4) (α ^ 2 - α + 15 / 64) with h | h <;> rw [h] at hD
      · have : α * (α - 1 / 4) = 0 := by linear_combination hD
        rcases mul_eq_zero.1 this with h' | h'
        · linarith
        · left; linarith
      · have : (α - 3 / 8) * (α - 5 / 8) = 0 := by linear_combination hD
        rcases mul_eq_zero.1 this with h' | h'
        · right; left; linarith
        · right; right; linarith
    rcases hα with hα | hα | hα <;> subst hα
    · refine ⟨1 / 16, by norm_num, Or.inl ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
      · obtain ⟨hx1, hx2⟩ := hx; exact min_lt_iff.2 (Or.inl (by nlinarith))
      · obtain ⟨hx1, hx2⟩ := hx; exact lt_min (by nlinarith) (by nlinarith)
    · refine ⟨1 / 16, by norm_num, Or.inr ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
      · obtain ⟨hx1, hx2⟩ := hx; exact lt_min (by nlinarith) (by nlinarith)
      · obtain ⟨hx1, hx2⟩ := hx; exact min_lt_iff.2 (Or.inr (by nlinarith))
    · refine ⟨1 / 16, by norm_num, Or.inl ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
      · obtain ⟨hx1, hx2⟩ := hx; exact min_lt_iff.2 (Or.inr (by nlinarith))
      · obtain ⟨hx1, hx2⟩ := hx; exact lt_min (by nlinarith) (by nlinarith)
  · ext x
    simp only [N, mem_ofPred_eq, mem_Ioc, mem_Ioo, mem_union]
    norm_num
    constructor
    · rintro ⟨⟨h0, h1⟩, h | h⟩
      · exact Or.inl ⟨h0, by nlinarith⟩
      · exact Or.inr ⟨by nlinarith, by nlinarith⟩
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · exact ⟨⟨h0, by linarith⟩, Or.inl (by nlinarith)⟩
      · exact ⟨⟨by linarith, by linarith⟩, Or.inr (by nlinarith)⟩

/-- All seven sign patterns occur: for each of the seven forms of `N` there are quadratic
functions satisfying all hypotheses of the classification (strict convexity, continuity,
$g_1(0) < g_2(0)$, (G1), (G2)). Together with `seven_types`, there are exactly seven sign
patterns. -/
theorem all_seven_types_occur :
    (∃ g₁ g₂ : ℝ → ℝ, Admissible g₁ g₂ ∧ N g₁ g₂ = ∅) ∧
    (∃ g₁ g₂ : ℝ → ℝ, Admissible g₁ g₂ ∧ N g₁ g₂ = Ioc 0 1) ∧
    (∃ g₁ g₂ : ℝ → ℝ, Admissible g₁ g₂ ∧ ∃ a, 0 < a ∧ a < 1 ∧ N g₁ g₂ = Ioo 0 a) ∧
    (∃ g₁ g₂ : ℝ → ℝ, Admissible g₁ g₂ ∧ ∃ u, 0 < u ∧ u < 1 ∧ N g₁ g₂ = Ioc u 1) ∧
    (∃ g₁ g₂ : ℝ → ℝ, Admissible g₁ g₂ ∧
      ∃ u v, 0 < u ∧ u < v ∧ v < 1 ∧ N g₁ g₂ = Ioo u v) ∧
    (∃ g₁ g₂ : ℝ → ℝ, Admissible g₁ g₂ ∧
      ∃ a u, 0 < a ∧ a < u ∧ u < 1 ∧ N g₁ g₂ = Ioo 0 a ∪ Ioc u 1) ∧
    (∃ g₁ g₂ : ℝ → ℝ, Admissible g₁ g₂ ∧
      ∃ a u v, 0 < a ∧ a < u ∧ u < v ∧ v < 1 ∧ N g₁ g₂ = Ioo 0 a ∪ Ioo u v) :=
  ⟨type1_occurs, type2_occurs, type3_occurs, type4_occurs, type5_occurs, type6_occurs,
    type7_occurs⟩

end Hydrate.SevenTypes
