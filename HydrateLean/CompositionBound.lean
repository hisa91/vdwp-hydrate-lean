import Mathlib

/-!
# The number of components of an optimal mixture is at most the number of cage kinds

Fix the total pressure and temperature and a hydrate structure with `M` kinds of cages. A gas
mixture of finitely many guests fills cage `m` to the extent
`S_m = P ∑_j y_j C_{mj}`, where `y_j ≥ 0`, `∑_j y_j = 1` are the mole fractions. Thus the
filling vector `S ∈ ℝ^M` of any mixture is a convex combination of the points `P C_j`, one for
each guest (the finite set `pts`), and the stability of the hydrate is governed by
$$\Phi(\boldsymbol S) = -\sum_m \nu_m \ln(1 + S_m),$$
which is `Δμ_w / RT` as a function of the filling. The positive factor `RT` does not change
the minimizers and is omitted.

**Results.**
* A minimizer of `Φ` over the convex hull of `pts` exists (`exists_isMinOn_Φ`).
* Every minimizer lies in the convex hull of at most `M` of the points
  (`card_le_of_isMinOn`): the most stable mixture needs at most as many guests as there are
  kinds of cages. For structures with two kinds of cages, two guests suffice.
* The same bound holds for the added guests when the fraction of a main guest is held fixed
  (`card_le_of_isMinOn_fixed`).

The proof uses no derivatives. By Carathéodory's theorem a point of the hull is a positive
convex combination of affinely independent points. If `M + 1` points were needed, they would
form an affine basis, the point would lie in the interior of their hull, and moving it in the
direction `(1, …, 1)` would stay in the hull while strictly decreasing `Φ`.
-/

open Finset Set

namespace Hydrate

/-- The objective on the space of cage fillings,
$\Phi(\boldsymbol S) = -\sum_m \nu_m \ln(1 + S_m)$ (the factor `RT > 0` is omitted since it
does not change the minimizers). -/
noncomputable def Φ {M : ℕ} (ν : Fin M → ℝ) (S : Fin M → ℝ) : ℝ :=
  -∑ m, ν m * Real.log (1 + S m)

/-- A point in the convex hull of nonnegative points is nonnegative. -/
lemma nonneg_of_mem_convexHull {M : ℕ} {s : Set (Fin M → ℝ)} (hs : ∀ p ∈ s, ∀ m, 0 ≤ p m)
    {S : Fin M → ℝ} (hS : S ∈ convexHull ℝ s) : ∀ m, 0 ≤ S m := by
  have hsub : convexHull ℝ s ⊆ Ici 0 :=
    convexHull_min (fun p hp => Pi.le_def.2 (hs p hp)) (convex_Ici 0)
  exact Pi.le_def.1 (hsub hS)

/-- Raising every filling by `ε > 0` strictly decreases $\Phi$ (when there is at least one
kind of cage). -/
lemma Φ_add_const_lt {M : ℕ} (hM : 0 < M) {ν : Fin M → ℝ} (hν : ∀ m, 0 < ν m)
    {S : Fin M → ℝ} (hS : ∀ m, 0 ≤ S m) {ε : ℝ} (hε : 0 < ε) :
    Φ ν (S + ε • (1 : Fin M → ℝ)) < Φ ν S := by
  unfold Φ
  have : ∑ m, ν m * Real.log (1 + S m)
      < ∑ m, ν m * Real.log (1 + (S + ε • (1 : Fin M → ℝ)) m) := by
    have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    apply Finset.sum_lt_sum_of_nonempty hne
    intro m _
    apply mul_lt_mul_of_pos_left _ (hν m)
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    exact Real.log_lt_log (by linarith [hS m]) (by linarith)
  linarith

/-- From a point in the interior of a set one can move a little in the direction
`(1, …, 1)` and stay in the set. -/
lemma exists_add_const_mem {M : ℕ} {C : Set (Fin M → ℝ)} {S : Fin M → ℝ}
    (hS : S ∈ interior C) : ∃ ε : ℝ, 0 < ε ∧ S + ε • (1 : Fin M → ℝ) ∈ C := by
  have hcont : Continuous fun ε : ℝ => S + ε • (1 : Fin M → ℝ) := by fun_prop
  have hopen : IsOpen ((fun ε : ℝ => S + ε • (1 : Fin M → ℝ)) ⁻¹' interior C) :=
    isOpen_interior.preimage hcont
  have h0 : (0 : ℝ) ∈ (fun ε : ℝ => S + ε • (1 : Fin M → ℝ)) ⁻¹' interior C := by
    simpa using hS
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen 0 h0
  refine ⟨δ / 2, by positivity, interior_subset (hball ?_)⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  linarith

/-- The key dichotomy (via Carathéodory's theorem): a point `S` of the convex hull of `pts`
either lies in the convex hull of at most `M` of the points, or
$\boldsymbol S + \varepsilon\mathbb 1$ is still in the hull for some $\varepsilon > 0$. -/
lemma card_le_or_add_const_mem {M : ℕ} {pts : Finset (Fin M → ℝ)}
    {S : Fin M → ℝ} (hS : S ∈ convexHull ℝ (pts : Set (Fin M → ℝ))) :
    (∃ t ⊆ pts, t.card ≤ M ∧ S ∈ convexHull ℝ (t : Set (Fin M → ℝ))) ∨
      ∃ ε : ℝ, 0 < ε ∧ S + ε • (1 : Fin M → ℝ) ∈ convexHull ℝ (pts : Set (Fin M → ℝ)) := by
  classical
  -- 1. Carathéodory: write `S` as a positive convex combination of affinely independent points
  obtain ⟨ι, _, z, w, hz, hind, hw, hw1, hwS⟩ := eq_pos_convex_span_of_mem_convexHull hS
  -- 2. by affine independence there are at most `M + 1` points
  have hcard : Fintype.card ι ≤ M + 1 := by
    have h1 := hind.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (range z)) ≤ M := by
      have := Submodule.finrank_le (vectorSpan ℝ (range z))
      rwa [Module.finrank_fin_fun] at this
    omega
  by_cases hle : Fintype.card ι ≤ M
  · -- with at most `M` points, take `t` to be the image of `z`
    left
    have hzt : ∀ i, z i ∈ (Finset.univ.image z : Finset (Fin M → ℝ)) := fun i =>
      Finset.mem_image_of_mem z (Finset.mem_univ i)
    refine ⟨Finset.univ.image z, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
      exact hz (mem_range_self i)
    · exact le_trans Finset.card_image_le (by rw [Finset.card_univ]; exact hle)
    · rw [← hwS]
      exact (convex_convexHull ℝ _).sum_mem (fun i _ => (hw i).le) hw1
        (fun i _ => subset_convexHull ℝ _ (hzt i))
  · -- 3. with `M + 1` points they form an affine basis, and `S`, having positive weights,
    --    lies in the interior of their convex hull
    right
    have hcardeq : Fintype.card ι = Module.finrank ℝ (Fin M → ℝ) + 1 := by
      rw [Module.finrank_fin_fun]; omega
    have htot : affineSpan ℝ (range z) = ⊤ :=
      (hind.affineSpan_eq_top_iff_card_eq_finrank_add_one).2 hcardeq
    let b : AffineBasis ι ℝ (Fin M → ℝ) := ⟨z, hind, htot⟩
    have hbz : (b : ι → Fin M → ℝ) = z := rfl
    have hcoord : ∀ i, b.coord i S = w i := by
      intro i
      have hS' : S = (Finset.univ : Finset ι).affineCombination ℝ b w := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1, hbz, hwS]
      rw [hS', b.coord_apply_combination_of_mem (Finset.mem_univ i) hw1]
    have hint : S ∈ interior (convexHull ℝ (range b)) := by
      rw [b.interior_convexHull]
      intro i; rw [hcoord]; exact hw i
    -- 4. hence `S + ε𝟙` also lies in the hull
    obtain ⟨ε, hε, hmem⟩ := exists_add_const_mem hint
    refine ⟨ε, hε, convexHull_mono ?_ hmem⟩
    rw [hbz]; exact hz

/-- The number of components of an optimal mixture is at most the number of cage kinds.
Let `0 < M`, all `ν_m > 0`, and let the guest points $P\boldsymbol C_j$ (the finite set `pts`)
be nonnegative. If $\boldsymbol S$ minimizes $\Phi$ over the convex hull of `pts`, then
$\boldsymbol S$ is a convex combination of at most `M` points of `pts`.
Physically, the most stable mixture can be realized with at most `M` guest species.
The hypothesis `0 < M` excludes the trivial case `M = 0`, in which the statement fails:
then `Φ` is constant and only the empty set has at most `0` points. -/
theorem card_le_of_isMinOn {M : ℕ} (hM : 0 < M) {ν : Fin M → ℝ} (hν : ∀ m, 0 < ν m)
    {pts : Finset (Fin M → ℝ)} (hpts : ∀ p ∈ pts, ∀ m, 0 ≤ p m)
    {S : Fin M → ℝ} (hS : S ∈ convexHull ℝ (pts : Set (Fin M → ℝ)))
    (hmin : IsMinOn (Φ ν) (convexHull ℝ (pts : Set (Fin M → ℝ))) S) :
    ∃ t ⊆ pts, t.card ≤ M ∧ S ∈ convexHull ℝ (t : Set (Fin M → ℝ)) := by
  rcases card_le_or_add_const_mem hS with h | ⟨ε, hε, hmem⟩
  · exact h
  · -- 5. `Φ` strictly decreases, contradicting minimality
    have hlt := Φ_add_const_lt hM hν (nonneg_of_mem_convexHull hpts hS) hε (ν := ν)
    have hle := isMinOn_iff.1 hmin _ hmem
    linarith

/-- Existence of an optimal mixture: if `pts` is nonempty and its points are nonnegative,
then $\Phi$ (continuous on the compact convex hull) attains its minimum on the convex hull. -/
theorem exists_isMinOn_Φ {M : ℕ} (ν : Fin M → ℝ)
    {pts : Finset (Fin M → ℝ)} (hpts : ∀ p ∈ pts, ∀ m, 0 ≤ p m) (hne : pts.Nonempty) :
    ∃ S ∈ convexHull ℝ (pts : Set (Fin M → ℝ)),
      IsMinOn (Φ ν) (convexHull ℝ (pts : Set (Fin M → ℝ))) S := by
  have hcpt : IsCompact (convexHull ℝ (pts : Set (Fin M → ℝ))) :=
    pts.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hne' : (convexHull ℝ (pts : Set (Fin M → ℝ))).Nonempty :=
    (convexHull_nonempty_iff (𝕜 := ℝ)).2 (by exact_mod_cast hne)
  have hcont : ContinuousOn (Φ ν) (convexHull ℝ (pts : Set (Fin M → ℝ))) := by
    unfold Φ
    refine ContinuousOn.neg (continuousOn_finsetSum
      (f := fun m (S : Fin M → ℝ) => ν m * Real.log (1 + S m)) Finset.univ ?_)
    intro m _
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.log ?_ ?_)
    · exact (continuous_const.add (continuous_apply m)).continuousOn
    intro S hS
    have := nonneg_of_mem_convexHull hpts hS m
    linarith
  exact hcpt.exists_isMinOn hne' hcont

/-- The bound with a fixed fraction of the main guest. Fix the point
$\boldsymbol p_0 \ge 0$ of the main guest and its fraction $c \in (0,1)$, and consider the
region $c\,\boldsymbol p_0 + (1-c)\,\mathrm{conv}(\texttt{pts})$. If, for a mixture
$\boldsymbol X \in \mathrm{conv}(\texttt{pts})$ of the added guests,
$c\,\boldsymbol p_0 + (1-c)\boldsymbol X$ minimizes $\Phi$ over this region, then
$\boldsymbol X$ is a convex combination of at most `M` points of `pts`.
Physically, even with the main guest's fraction fixed, at most `M` added guests are needed. -/
theorem card_le_of_isMinOn_fixed {M : ℕ} (hM : 0 < M) {ν : Fin M → ℝ} (hν : ∀ m, 0 < ν m)
    {pts : Finset (Fin M → ℝ)} (hpts : ∀ p ∈ pts, ∀ m, 0 ≤ p m)
    {p0 : Fin M → ℝ} (hp0 : ∀ m, 0 ≤ p0 m) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {X : Fin M → ℝ} (hX : X ∈ convexHull ℝ (pts : Set (Fin M → ℝ)))
    (hmin : IsMinOn (Φ ν)
      ((fun x => c • p0 + (1 - c) • x) '' convexHull ℝ (pts : Set (Fin M → ℝ)))
      (c • p0 + (1 - c) • X)) :
    ∃ t ⊆ pts, t.card ≤ M ∧ X ∈ convexHull ℝ (t : Set (Fin M → ℝ)) := by
  rcases card_le_or_add_const_mem hX with h | ⟨ε, hε, hmem⟩
  · exact h
  · have hXnn := nonneg_of_mem_convexHull hpts hX
    have hSnn : ∀ m, 0 ≤ (c • p0 + (1 - c) • X) m := by
      intro m
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := mul_nonneg hc0.le (hp0 m)
      have := mul_nonneg (sub_nonneg.2 hc1.le) (hXnn m)
      linarith
    have hε' : 0 < (1 - c) * ε := mul_pos (sub_pos.2 hc1) hε
    have hlt := Φ_add_const_lt hM hν hSnn hε' (ν := ν)
    have heq : c • p0 + (1 - c) • (X + ε • (1 : Fin M → ℝ))
        = c • p0 + (1 - c) • X + ((1 - c) * ε) • (1 : Fin M → ℝ) := by
      rw [smul_add, smul_smul, add_assoc]
    have hle := isMinOn_iff.1 hmin _ ⟨_, hmem, heq⟩
    linarith

end Hydrate
