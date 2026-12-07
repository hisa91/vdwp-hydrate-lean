import Mathlib
import HydrateLean.Convexity

/-!
# Stabilization by a small addition, and the threshold pressure

Start from the pure hydrate of the main guest `A` (`α = 0`) and replace a small amount of `A`
by an added guest `B` at fixed total pressure `P`. Whether this stabilizes the hydrate is
decided by the sign of the slope of `G_s` at `α = 0`.

**Results.**
* The derivative of `G_s` at `α = 0` is `-RT ∑_m ν_m P (b_m - a_m) / (1 + P a_m)`
  (`Gs_hasDerivAt_zero`). Hence a small addition of `B` stabilizes `A` exactly when
  `∑_m ν_m (b_m - a_m) / (1 + P a_m) > 0` (`slope_neg_iff`).
* For a structure with two kinds of cages, multiplying this sum by the positive factor
  `(1 + P a_0)(1 + P a_1)` turns it into an affine function of the total pressure
  (`two_cage_linear`).
* Hence there is a threshold pressure `P* = -K_0 / K_1`, where
  `K_0 = ∑_m ν_m (b_m - a_m)` and `K_1 = a_0 a_1 ∑_m ν_m (b_m / a_m - 1)`: when `K_1 > 0`,
  a small addition of `B` stabilizes `A` exactly when `P > P*` (`threshold_iff`). It balances
  the stabilization in cages that `B` enters more strongly than `A` against the
  destabilization caused by removing `A`.
-/

open Finset

namespace Hydrate

/-- The derivative at `α = 0` of the contribution
$\nu_m \ln(1 + P((1-\alpha)a_m + \alpha b_m))$ of one cage is $\nu_m P(b_m - a_m)/(1 + P a_m)$. -/
lemma hasDerivAt_cage_term {P ν a b : ℝ} (hP : 0 ≤ P) (ha : 0 ≤ a) :
    HasDerivAt (fun α => ν * Real.log (1 + P * ((1 - α) * a + α * b)))
      (ν * (P * (b - a) / (1 + P * a))) 0 := by
  have hlin : (fun α : ℝ => 1 + P * ((1 - α) * a + α * b))
      = fun α => P * (b - a) * α + (1 + P * a) := by
    funext α; ring
  have h1 : HasDerivAt (fun α : ℝ => 1 + P * ((1 - α) * a + α * b)) (P * (b - a)) 0 := by
    rw [hlin]
    simpa using ((hasDerivAt_id' (x := (0 : ℝ))).const_mul (P * (b - a))).add_const (1 + P * a)
  have hpos : (fun α : ℝ => 1 + P * ((1 - α) * a + α * b)) 0 ≠ 0 := by
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    nlinarith [mul_nonneg hP ha]
  have h2 := (h1.log hpos).const_mul ν
  simpa using h2

/-- The slope at the pure main guest: the derivative of $G_s$ at `α = 0` is
$-RT\sum_m \nu_m \dfrac{P(b_m - a_m)}{1 + P a_m}$.
The hypotheses `P ≥ 0` and `a_m ≥ 0` make the argument of `log` positive at `α = 0`. -/
theorem Gs_hasDerivAt_zero {κ : Type*} [Fintype κ]
    {μ RT P : ℝ} {ν a b : κ → ℝ} (hP : 0 ≤ P) (ha : ∀ m, 0 ≤ a m) :
    HasDerivAt (Gs μ RT P ν a b)
      (-RT * ∑ m, ν m * (P * (b m - a m) / (1 + P * a m))) 0 := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (fun m _ => hasDerivAt_cage_term (ν := ν m) (b := b m) hP (ha m))
  have := (hsum.const_mul RT).const_sub μ
  unfold Gs
  convert this using 1
  ring

/-- Condition for stabilization by a small addition: the slope of $G_s$ at `α = 0` is
negative if and only if $\sum_m \nu_m (b_m - a_m)/(1 + P a_m) > 0$ (for `RT > 0`, `P > 0`).
Physically, replacing a small amount of the main guest `A` by `B` stabilizes the hydrate
exactly when this weighted sum is positive. -/
theorem slope_neg_iff {κ : Type*} [Fintype κ]
    {RT P : ℝ} {ν a b : κ → ℝ} (hRT : 0 < RT) (hP : 0 < P) :
    -RT * ∑ m, ν m * (P * (b m - a m) / (1 + P * a m)) < 0
      ↔ 0 < ∑ m, ν m * (b m - a m) / (1 + P * a m) := by
  have hfac : ∑ m, ν m * (P * (b m - a m) / (1 + P * a m))
      = P * ∑ m, ν m * (b m - a m) / (1 + P * a m) := by
    rw [mul_sum]; apply sum_congr rfl; intro m _; ring
  rw [hfac]
  constructor
  · intro h
    by_contra hc
    replace hc := not_lt.1 hc
    have : P * ∑ m, ν m * (b m - a m) / (1 + P * a m) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hP.le hc
    nlinarith [mul_nonneg hRT.le (neg_nonneg.2 this)]
  · intro h
    have := mul_pos hRT (mul_pos hP h)
    linarith

/-- Two kinds of cages (`κ = Fin 2`, `a 0, a 1 > 0`): multiplying the sum in the
small-addition condition by the positive factor $(1+Pa_0)(1+Pa_1)$ gives an affine function
of the total pressure, $\sum_m \nu_m(b_m - a_m) + P a_0 a_1 \sum_m \nu_m(b_m/a_m - 1)$. -/
theorem two_cage_linear {P : ℝ} {ν a b : Fin 2 → ℝ}
    (ha0 : 0 < a 0) (ha1 : 0 < a 1) (hP : 0 < P) :
    (1 + P * a 0) * (1 + P * a 1) * ∑ m, ν m * (b m - a m) / (1 + P * a m)
      = ∑ m, ν m * (b m - a m) + P * a 0 * a 1 * ∑ m, ν m * (b m / a m - 1) := by
  have h0 : 1 + P * a 0 ≠ 0 := by positivity
  have h1 : 1 + P * a 1 ≠ 0 := by positivity
  simp only [Fin.sum_univ_two]
  field_simp
  ring

/-- Threshold pressure. Let $K_0 = \sum_m \nu_m (b_m - a_m)$ and
$K_1 = a_0 a_1 \sum_m \nu_m (b_m/a_m - 1)$. If $K_0 < 0 < K_1$, then for `P > 0` the
small-addition condition $\sum_m \nu_m (b_m - a_m)/(1+Pa_m) > 0$ holds if and only if
$P > -K_0/K_1$.
Physically, a small addition of `B` turns from destabilizing to stabilizing as the total
pressure rises past `-K_0/K_1`. (The hypothesis `K_0 < 0` is not needed for the equivalence;
it is the condition under which the threshold is positive.) -/
theorem threshold_iff {P : ℝ} {ν a b : Fin 2 → ℝ}
    (ha0 : 0 < a 0) (ha1 : 0 < a 1) (hP : 0 < P)
    (_hK0 : ∑ m, ν m * (b m - a m) < 0)
    (hK1 : 0 < a 0 * a 1 * ∑ m, ν m * (b m / a m - 1)) :
    0 < ∑ m, ν m * (b m - a m) / (1 + P * a m)
      ↔ -(∑ m, ν m * (b m - a m)) / (a 0 * a 1 * ∑ m, ν m * (b m / a m - 1)) < P := by
  set K0 := ∑ m, ν m * (b m - a m)
  set K1 := a 0 * a 1 * ∑ m, ν m * (b m / a m - 1)
  set Q := ∑ m, ν m * (b m - a m) / (1 + P * a m)
  have hlin : (1 + P * a 0) * (1 + P * a 1) * Q = K0 + P * K1 := by
    simp only [Q, K0, K1]; rw [two_cage_linear ha0 ha1 hP]; ring
  have hF : 0 < (1 + P * a 0) * (1 + P * a 1) := by positivity
  rw [div_lt_iff₀ hK1]
  constructor
  · intro hQ
    have := mul_pos hF hQ
    linarith
  · intro h
    have h' : 0 < (1 + P * a 0) * (1 + P * a 1) * Q := by linarith
    exact pos_of_mul_pos_right h' hF.le

end Hydrate
