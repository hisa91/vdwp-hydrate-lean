import Mathlib

/-!
# Stabilization by adding guests, and the absence of cooperative stabilization

This file sets up the van der Waals–Platteeuw (vdWP) model of a clathrate hydrate and proves
two basic facts about it.

**The model.** A hydrate structure `s` has finitely many kinds of cages `m`. For a gas mixture
with fugacities `f_j ≥ 0` of the guest species `j`, the chemical potential of water in the
hydrate is lowered, relative to the empty lattice, by
$$\Delta\mu_w^s(\boldsymbol f) = -RT\sum_m \nu_m \ln\Bigl(1 + \sum_j C_{mj} f_j\Bigr),$$
where `ν_m > 0` is the number of cages of kind `m` per water molecule, `C_{mj} ≥ 0` is the
Langmuir constant of guest `j` for cage `m`, and `RT > 0`. The quantity
`S_m = ∑_j C_{mj} f_j` measures how strongly cage `m` is filled. A more negative
`Δμ_w^s` means a more stable hydrate. In Lean this function is `dmu RT ν C f`.

**Results.**
* Adding a guest while keeping the other partial pressures fixed never destabilizes the
  hydrate: `dmu` is antitone in the fugacity vector (`dmu_antitone`).
* There is no cooperative stabilization: the stabilization of a mixture never exceeds the sum
  of the stabilizations of its components taken one at a time (`dmu_two_ge` for two guests,
  `dmu_ge_sum_single` for any number of guests). The key inequality is the subadditivity of
  `t ↦ ln(1 + t)` on `t ≥ 0` (`log_one_add_sum_le`). Physically, guests compete for the same
  cages; they do not help each other.
-/

open Finset

namespace Hydrate

/-- The lowering of the chemical potential of water in the vdWP model,
$\Delta\mu_w^s(\boldsymbol f) = -RT\sum_m \nu_m \ln(1 + \sum_j C_{mj} f_j)$. -/
noncomputable def dmu {ι κ : Type*} [Fintype ι] [Fintype κ]
    (RT : ℝ) (ν : κ → ℝ) (C : κ → ι → ℝ) (f : ι → ℝ) : ℝ :=
  -RT * ∑ m, ν m * Real.log (1 + ∑ j, C m j * f j)

/-- For `0 ≤ a` and `0 ≤ b`, `ln(1 + (a + b)) ≤ ln(1 + a) + ln(1 + b)`.
This follows from $(1+a)(1+b) \ge 1 + a + b$. -/
lemma log_one_add_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.log (1 + (a + b)) ≤ Real.log (1 + a) + Real.log (1 + b) := by
  rw [← Real.log_mul (by linarith) (by linarith)]
  apply Real.log_le_log (by linarith)
  nlinarith [mul_nonneg ha hb]

/-- Subadditivity of `t ↦ ln(1 + t)`: for nonnegative `x` and a finite set `s`,
$\ln(1 + \sum_{j\in s} x_j) \le \sum_{j\in s} \ln(1 + x_j)$. -/
theorem log_one_add_sum_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ j, 0 ≤ x j) :
    Real.log (1 + ∑ j ∈ s, x j) ≤ ∑ j ∈ s, Real.log (1 + x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    calc Real.log (1 + (x a + ∑ j ∈ s, x j))
        ≤ Real.log (1 + x a) + Real.log (1 + ∑ j ∈ s, x j) :=
          log_one_add_add_le (hx a) (sum_nonneg fun j _ => hx j)
      _ ≤ Real.log (1 + x a) + ∑ j ∈ s, Real.log (1 + x j) := by linarith

/-- Monotonicity under adding guests: if `0 ≤ f ≤ g` componentwise, then
$\Delta\mu_w^s(\boldsymbol g) \le \Delta\mu_w^s(\boldsymbol f)$.
Physically, raising the fugacity of any guest while keeping the others fixed lowers the
chemical potential of water, i.e. stabilizes the hydrate. -/
theorem dmu_antitone {ι κ : Type*} [Fintype ι] [Fintype κ]
    {RT : ℝ} {ν : κ → ℝ} {C : κ → ι → ℝ} {f g : ι → ℝ}
    (hRT : 0 ≤ RT) (hν : ∀ m, 0 ≤ ν m) (hC : ∀ m j, 0 ≤ C m j)
    (hf : ∀ j, 0 ≤ f j) (hfg : ∀ j, f j ≤ g j) :
    dmu RT ν C g ≤ dmu RT ν C f := by
  unfold dmu
  have key : ∑ m, ν m * Real.log (1 + ∑ j, C m j * f j)
      ≤ ∑ m, ν m * Real.log (1 + ∑ j, C m j * g j) := by
    apply sum_le_sum
    intro m _
    apply mul_le_mul_of_nonneg_left _ (hν m)
    have h0 : 0 ≤ ∑ j, C m j * f j := sum_nonneg fun j _ => mul_nonneg (hC m j) (hf j)
    apply Real.log_le_log (by linarith)
    have : ∑ j, C m j * f j ≤ ∑ j, C m j * g j :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hfg j) (hC m j)
    linarith
  nlinarith [mul_le_mul_of_nonneg_left key hRT]

/-- Filling by a single guest: `∑ i, c i * Pi.single j p i = c j * p`. -/
lemma sum_mul_single {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ) (j : ι) (p : ℝ) :
    ∑ i, c i * (Pi.single j p : ι → ℝ) i = c j * p := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · simp

/-- No cooperative stabilization, any number of guests: if `f ≥ 0`, then
$\Delta\mu_w^s(\boldsymbol f) \ge \sum_j \Delta\mu_w^s(f_j \boldsymbol e_j)$.
Physically, the stabilization achieved by a mixture never exceeds the sum of the
stabilizations achieved by each guest alone. -/
theorem dmu_ge_sum_single {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {RT : ℝ} {ν : κ → ℝ} {C : κ → ι → ℝ} {f : ι → ℝ}
    (hRT : 0 ≤ RT) (hν : ∀ m, 0 ≤ ν m) (hC : ∀ m j, 0 ≤ C m j) (hf : ∀ j, 0 ≤ f j) :
    ∑ j, dmu RT ν C (Pi.single j (f j)) ≤ dmu RT ν C f := by
  unfold dmu
  simp_rw [sum_mul_single]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have key : ∑ m, ν m * Real.log (1 + ∑ j, C m j * f j)
      ≤ ∑ m, ∑ j, ν m * Real.log (1 + C m j * f j) := by
    apply sum_le_sum
    intro m _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (log_one_add_sum_le _ _ fun j => mul_nonneg (hC m j) (hf j)) (hν m)
  nlinarith [mul_le_mul_of_nonneg_left key hRT]

/-- No cooperative stabilization, two guests: for `A ≠ B` and `pA, pB ≥ 0`,
$\Delta\mu_w^s(p_A\boldsymbol e_A + p_B\boldsymbol e_B)
  \ge \Delta\mu_w^s(p_A\boldsymbol e_A) + \Delta\mu_w^s(p_B\boldsymbol e_B)$.
Physically, two guests that compete for cages stabilize the hydrate less than the sum of
their separate effects. -/
theorem dmu_two_ge {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {RT : ℝ} {ν : κ → ℝ} {C : κ → ι → ℝ} {A B : ι} {pA pB : ℝ}
    (hRT : 0 ≤ RT) (hν : ∀ m, 0 ≤ ν m) (hC : ∀ m j, 0 ≤ C m j)
    (_hAB : A ≠ B) (hpA : 0 ≤ pA) (hpB : 0 ≤ pB) :
    dmu RT ν C (Pi.single A pA) + dmu RT ν C (Pi.single B pB)
      ≤ dmu RT ν C (Pi.single A pA + Pi.single B pB) := by
  unfold dmu
  have hS : ∀ m, ∑ j, C m j * (Pi.single A pA + Pi.single B pB : ι → ℝ) j
      = C m A * pA + C m B * pB := by
    intro m
    simp only [Pi.add_apply, mul_add, sum_add_distrib, sum_mul_single]
  simp_rw [hS, sum_mul_single]
  have key : ∑ m, ν m * Real.log (1 + (C m A * pA + C m B * pB))
      ≤ ∑ m, ν m * Real.log (1 + C m A * pA) + ∑ m, ν m * Real.log (1 + C m B * pB) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro m _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (log_one_add_add_le (mul_nonneg (hC m A) hpA) (mul_nonneg (hC m B) hpB)) (hν m)
  nlinarith [mul_le_mul_of_nonneg_left key hRT]

end Hydrate
