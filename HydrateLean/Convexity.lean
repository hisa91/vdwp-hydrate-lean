import Mathlib

/-!
# Strict convexity of the stability at fixed structure

Consider a binary gas mixture of a main guest `A` and an added guest `B` at fixed total
pressure `P > 0`, with mole fraction `α ∈ [0,1]` of `B`. For an ideal gas the fugacities are
`(1 - α) P` and `α P`. Writing `a_m = C_{mA}` and `b_m = C_{mB}` for the Langmuir constants of
the two guests in cage `m`, the stability of the hydrate with a fixed structure `s` is
$$G_s(\alpha) = \mu - RT\sum_m \nu_m \ln\bigl(1 + P((1-\alpha)a_m + \alpha b_m)\bigr),$$
where `μ` is the chemical potential of water in the empty lattice of structure `s`
(`Gs μ RT P ν a b α` in Lean).

**Results.**
* If the two guests have different Langmuir constants in at least one cage, `G_s` is strictly
  convex on `[0,1]` (`Gs_strictConvexOn`). The proof composes the strict concavity of `log`
  with the affine filling `α ↦ 1 + P((1-α)a_m + α b_m)`, rather than computing the second
  derivative.
* Consequently, any function `D` that lies below `G_s` on `[0,1]` and agrees with it at both
  endpoints satisfies `D(α) < max (D 0) (D 1)` in the interior (`lt_max_of_le_Gs`). Taking
  `D` to be the minimum over structures, this says that when both pure hydrates have the same
  structure, a mixture is always more stable than the less stable of the two pure hydrates.
-/

open Finset Set

namespace Hydrate

/-- The stability of the hydrate with a fixed structure as a function of the mole fraction
`α` of the added guest `B`:
$G_s(\alpha) = \mu - RT\sum_m \nu_m \ln(1 + P((1-\alpha)a_m + \alpha b_m))$,
where `a_m` and `b_m` are the Langmuir constants of `A` and `B` in cage `m`. -/
noncomputable def Gs {κ : Type*} [Fintype κ]
    (μ RT P : ℝ) (ν a b : κ → ℝ) (α : ℝ) : ℝ :=
  μ - RT * ∑ m, ν m * Real.log (1 + P * ((1 - α) * a m + α * b m))

/-- The cage filling $L_m(\alpha) = 1 + P((1-\alpha)a_m + \alpha b_m)$ is at least `1` on
`[0,1]`, hence positive. -/
lemma one_le_fill {P a b α : ℝ} (hP : 0 ≤ P) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα : α ∈ Icc (0 : ℝ) 1) : 1 ≤ 1 + P * ((1 - α) * a + α * b) := by
  obtain ⟨h0, h1⟩ := hα
  have : 0 ≤ (1 - α) * a + α * b := by
    have := mul_nonneg (sub_nonneg.2 h1) ha; have := mul_nonneg h0 hb; linarith
  nlinarith [mul_nonneg hP this]

/-- Strict convexity at fixed structure: $G_s$ is strictly convex in `α` on `[0,1]`,
provided `RT > 0`, `P > 0`, all `ν_m > 0`, all `a_m, b_m ≥ 0`, and `a_m ≠ b_m` for at least
one cage `m`.
Physically, at fixed structure the stability changes with composition without any interior
maximum. -/
theorem Gs_strictConvexOn {κ : Type*} [Fintype κ]
    {μ RT P : ℝ} {ν a b : κ → ℝ}
    (hRT : 0 < RT) (hP : 0 < P) (hν : ∀ m, 0 < ν m)
    (hab : ∀ m, 0 ≤ a m ∧ 0 ≤ b m) (hne : ∃ m, a m ≠ b m) :
    StrictConvexOn ℝ (Icc 0 1) (Gs μ RT P ν a b) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy hxy s t hs ht hst
  -- the affine cage filling of each cage
  set L : κ → ℝ → ℝ := fun m α => 1 + P * ((1 - α) * a m + α * b m) with hL
  have Lpos : ∀ m, ∀ α ∈ Icc (0 : ℝ) 1, 0 < L m α := fun m α hα =>
    lt_of_lt_of_le one_pos (one_le_fill hP.le (hab m).1 (hab m).2 hα)
  have Laff : ∀ m, L m (s • x + t • y) = s • L m x + t • L m y := by
    intro m; simp only [hL, smul_eq_mul]
    have : t = 1 - s := by linarith
    subst this; ring
  -- in each cage `ln L_m` is concave, and strictly concave when `a_m ≠ b_m`
  have hle : ∀ m, s * (ν m * Real.log (L m x)) + t * (ν m * Real.log (L m y))
      ≤ ν m * Real.log (L m (s • x + t • y)) := by
    intro m
    rw [Laff]
    have h : s • Real.log (L m x) + t • Real.log (L m y) ≤ Real.log (s • L m x + t • L m y) :=
      strictConcaveOn_log_Ioi.concaveOn.2 (Lpos m x hx) (Lpos m y hy) hs.le ht.le hst
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
    rw [smul_eq_mul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left h (hν m).le]
  obtain ⟨m0, hm0⟩ := hne
  have hlt : s * (ν m0 * Real.log (L m0 x)) + t * (ν m0 * Real.log (L m0 y))
      < ν m0 * Real.log (L m0 (s • x + t • y)) := by
    rw [Laff]
    have hLne : L m0 x ≠ L m0 y := by
      intro h; simp only [hL] at h
      apply hxy
      have h' : P * (b m0 - a m0) * (x - y) = 0 := by linarith
      rcases mul_eq_zero.1 h' with h'' | h''
      · rcases mul_eq_zero.1 h'' with h3 | h3
        · exact absurd h3 hP.ne'
        · exact absurd (sub_eq_zero.1 h3).symm hm0
      · exact sub_eq_zero.1 h''
    have h : s • Real.log (L m0 x) + t • Real.log (L m0 y)
        < Real.log (s • L m0 x + t • L m0 y) :=
      strictConcaveOn_log_Ioi.2 (Lpos m0 x hx) (Lpos m0 y hy) hLne hs ht hst
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
    rw [smul_eq_mul, smul_eq_mul]
    nlinarith [mul_lt_mul_of_pos_left h (hν m0)]
  have hsum : ∑ m, (s * (ν m * Real.log (L m x)) + t * (ν m * Real.log (L m y)))
      < ∑ m, ν m * Real.log (L m (s • x + t • y)) :=
    Finset.sum_lt_sum (fun m _ => hle m) ⟨m0, Finset.mem_univ _, hlt⟩
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  simp only [Gs, smul_eq_mul]
  simp only [hL, smul_eq_mul] at hsum
  have : μ = s * μ + t * μ := by rw [← add_mul, hst, one_mul]
  nlinarith [mul_lt_mul_of_pos_left hsum hRT]

/-- If $G_s$ is strictly convex and `D : ℝ → ℝ` satisfies `D ≤ G_s` on `[0,1]` with equality
at both endpoints, then `D(α) < max (D 0) (D 1)` for `0 < α < 1`.
Physically, a mixture is always more stable than the less stable of the two pure hydrates. -/
theorem lt_max_of_le_Gs {κ : Type*} [Fintype κ]
    {μ RT P : ℝ} {ν a b : κ → ℝ}
    (hRT : 0 < RT) (hP : 0 < P) (hν : ∀ m, 0 < ν m)
    (hab : ∀ m, 0 ≤ a m ∧ 0 ≤ b m) (hne : ∃ m, a m ≠ b m)
    (D : ℝ → ℝ) (hD : ∀ α ∈ Icc (0 : ℝ) 1, D α ≤ Gs μ RT P ν a b α)
    (hD0 : D 0 = Gs μ RT P ν a b 0) (hD1 : D 1 = Gs μ RT P ν a b 1)
    {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    D α < max (D 0) (D 1) := by
  have hconv := (Gs_strictConvexOn (μ := μ) hRT hP hν hab hne).2
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    zero_ne_one (by linarith : (0 : ℝ) < 1 - α) h0 (by ring : 1 - α + α = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hconv
  have hDα := hD α ⟨h0.le, h1.le⟩
  rw [← hD0, ← hD1] at hconv
  have : (1 - α) * D 0 + α * D 1 ≤ max (D 0) (D 1) := by
    have := le_max_left (D 0) (D 1); have := le_max_right (D 0) (D 1)
    nlinarith
  linarith

end Hydrate
