import Mathlib
import HydrateLean.SevenTypes
import HydrateLean.Bridge

/-!
# The sign pattern is determined by the slope at the left end, the endpoint values, and the interior extrema

For a binary mixture (main guest `A`, added guest `B`, mole fraction `α` of `B`), the sign
pattern of `D(α) - D(0)` along `α ∈ (0,1]` is one of seven (`HydrateLean.SevenTypes`). This
file shows that the pattern is determined by three pieces of information:

1. **the left end**: whether the pattern starts with `−` (a small addition of `B` stabilizes
   `A`) or with `+` (`StartsNeg`, `StartsPos`);
2. **the comparison of the endpoint values**: whether `D(1) < D(0)` (the pure added guest
   forms the more stable hydrate) or `D(1) > D(0)`;
3. **the interior extrema**, expressed by the conditions
   * `Q5`: the stability of the other structure drops below `D(0)` somewhere
     (a minimum of the other structure lies below `D(0)`);
   * `Q6`: `D` rises above `D(0)` at some interior point
     (an interior maximum lies above `D(0)`);
   * `Q7`: `D` rises above `D(0)` and later drops below it again
     (a separate minimum lies below `D(0)`).

**Results.**
* The pattern starts with exactly one of `−` and `+`; it starts with `−` exactly when the
  structure of the pure main guest alone already stabilizes somewhere (`starts_dichotomy`,
  `startsNeg_iff`, `startsPos_iff`).
* Each of the seven patterns is characterized by these conditions (`table_one`).
* Interior local maxima of `D` occur only where the two structures switch, i.e. where
  `g₁ = g₂` (`localMax_switch`); for the pattern `−+−` such a maximum exists and lies above
  `D(0)` (`type6_switch_max`).
* For the stability functions of the model, the left end can be read off from the
  small-addition condition, which gives a characterization of the seven patterns in terms
  of Langmuir constants and endpoint values (`table_one_Gs`).
-/

open Set Filter Topology

namespace Hydrate.TableOne

/-- The sign pattern starts with `−`: $(0,\delta) \subseteq N$ for some $\delta > 0$. -/
def StartsNeg (g₁ g₂ : ℝ → ℝ) : Prop := ∃ δ > 0, Ioo 0 δ ⊆ SevenTypes.N g₁ g₂

/-- The sign pattern starts with `+`: $(0,\delta) \cap N = \varnothing$ for some
$\delta > 0$. -/
def StartsPos (g₁ g₂ : ℝ → ℝ) : Prop := ∃ δ > 0, Ioo 0 δ ∩ SevenTypes.N g₁ g₂ = ∅

/-- The stability of the other structure ($g_2$) drops below $D(0)$ somewhere in $(0,1]$. -/
def Q5 (g₁ g₂ : ℝ → ℝ) : Prop := ∃ β ∈ Ioc (0 : ℝ) 1, g₂ β < g₁ 0

/-- $D$ rises above $D(0)$ at some interior point. -/
def Q6 (g₁ g₂ : ℝ → ℝ) : Prop := ∃ α ∈ Ioo (0 : ℝ) 1, g₁ 0 < min (g₁ α) (g₂ α)

/-- $D$ rises above $D(0)$ and later drops below it again. -/
def Q7 (g₁ g₂ : ℝ → ℝ) : Prop :=
  ∃ α β : ℝ, 0 < α ∧ α < β ∧ β < 1 ∧ g₁ 0 < min (g₁ α) (g₂ α) ∧ min (g₁ β) (g₂ β) < g₁ 0

section

variable {g₁ g₂ : ℝ → ℝ}

/-! ### The left end of the sign pattern -/

/-- Near `0`, $g_2 > g_1(0)$. -/
lemma g₂_gt_near_zero (hA : SevenTypes.Admissible g₁ g₂) :
    ∃ η > 0, ∀ x ∈ Ioo (0 : ℝ) η, x ≤ 1 ∧ g₁ 0 < g₂ x := by
  obtain ⟨_, _, _, hc₂, h0, _, _⟩ := hA
  obtain ⟨ε, hε, h⟩ := SevenTypes.nbhd_gt hc₂ (left_mem_Icc.2 zero_le_one) h0
  refine ⟨min ε 1, lt_min hε one_pos, fun x hx => ⟨?_, ?_⟩⟩
  · linarith [hx.2, min_le_right ε 1]
  · exact h x ⟨hx.1.le, by linarith [hx.2, min_le_right ε 1]⟩
      (by rw [sub_zero, abs_of_pos hx.1]; linarith [hx.2, min_le_left ε 1])

/-- Near `0`, $N = N_1$. -/
lemma mem_N₁_of_mem_N_near (hA : SevenTypes.Admissible g₁ g₂) :
    ∃ η > 0, ∀ x ∈ Ioo (0 : ℝ) η, x ∈ SevenTypes.N g₁ g₂ → x ∈ SevenTypes.N₁ g₁ := by
  obtain ⟨η, hη, h⟩ := g₂_gt_near_zero hA
  refine ⟨η, hη, fun x hx hxN => ?_⟩
  rw [SevenTypes.N_eq_union] at hxN
  rcases hxN with h1 | h2
  · exact h1
  · exact absurd h2.2 (not_lt.2 (h x hx).2.le)

/-- The sign pattern starts with `−` if and only if $N_1 \ne \varnothing$, i.e. the
stability of the structure of the pure main guest drops below $D(0)$ somewhere.
Physically, a small addition of `B` stabilizes `A` exactly when some addition of `B` does so
without a change of structure. -/
theorem startsNeg_iff (hA : SevenTypes.Admissible g₁ g₂) :
    StartsNeg g₁ g₂ ↔ (SevenTypes.N₁ g₁).Nonempty := by
  constructor
  · rintro ⟨δ, hδ, hsub⟩
    obtain ⟨η, hη, h⟩ := mem_N₁_of_mem_N_near hA
    have hx : min δ η / 2 ∈ Ioo (0 : ℝ) δ :=
      ⟨by positivity, by linarith [min_le_left δ η, lt_min hδ hη]⟩
    have hxη : min δ η / 2 ∈ Ioo (0 : ℝ) η :=
      ⟨by positivity, by linarith [min_le_right δ η, lt_min hδ hη]⟩
    exact ⟨_, h _ hxη (hsub hx)⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, hx.1.1, fun t ht => ?_⟩
    have := SevenTypes.N₁_initial hA.1 x hx ⟨ht.1, ht.2.le⟩
    rw [SevenTypes.N_eq_union]
    exact Or.inl this

/-- The sign pattern starts with `+` if and only if $N_1 = \varnothing$. -/
theorem startsPos_iff (hA : SevenTypes.Admissible g₁ g₂) :
    StartsPos g₁ g₂ ↔ SevenTypes.N₁ g₁ = ∅ := by
  constructor
  · rintro ⟨δ, hδ, hemp⟩
    by_contra hne
    obtain ⟨δ', hδ', hsub⟩ := (startsNeg_iff hA).2 (nonempty_iff_ne_empty.2 hne)
    have hx : min δ δ' / 2 ∈ Ioo 0 δ ∩ SevenTypes.N g₁ g₂ :=
      ⟨⟨by positivity, by linarith [min_le_left δ δ', lt_min hδ hδ']⟩,
        hsub ⟨by positivity, by linarith [min_le_right δ δ', lt_min hδ hδ']⟩⟩
    rw [hemp] at hx
    exact hx
  · intro hemp
    obtain ⟨η, hη, h⟩ := mem_N₁_of_mem_N_near hA
    refine ⟨η, hη, eq_empty_of_forall_notMem fun x ⟨hx, hxN⟩ => ?_⟩
    have := h x hx hxN
    rw [hemp] at this
    exact this

/-- The sign pattern starts with exactly one of `−` and `+`. -/
theorem starts_dichotomy (hA : SevenTypes.Admissible g₁ g₂) :
    (StartsNeg g₁ g₂ ∨ StartsPos g₁ g₂) ∧ ¬(StartsNeg g₁ g₂ ∧ StartsPos g₁ g₂) := by
  rw [startsNeg_iff hA, startsPos_iff hA]
  refine ⟨?_, fun ⟨h1, h2⟩ => h1.ne_empty h2⟩
  rcases (SevenTypes.N₁ g₁).eq_empty_or_nonempty with h | h
  · exact Or.inr h
  · exact Or.inl h

/-! ### Comparison of the endpoint values -/

/-- $D(1) < D(0)$ if and only if $1 \in N$ (the pattern ends with `−`). -/
lemma D1_lt_iff : min (g₁ 1) (g₂ 1) < g₁ 0 ↔ (1 : ℝ) ∈ SevenTypes.N g₁ g₂ :=
  ⟨fun h => ⟨⟨one_pos, le_refl _⟩, h⟩, fun h => h.2⟩

/-- Under (G1), $D(0) < D(1)$ if and only if $1 \notin N$ (the pattern ends with `+`). -/
lemma D1_gt_iff (hA : SevenTypes.Admissible g₁ g₂) :
    g₁ 0 < min (g₁ 1) (g₂ 1) ↔ (1 : ℝ) ∉ SevenTypes.N g₁ g₂ :=
  ⟨fun h h1 => lt_asymm h h1.2,
    fun h => lt_of_le_of_ne (not_lt.1 fun h' => h ⟨⟨one_pos, le_refl _⟩, h'⟩)
      hA.2.2.2.2.2.1.symm⟩

/-- An open interval $(a,u) \subseteq (0,1]$ disjoint from $N$ contains a point with
$D > D(0)$ (there are only finitely many points with $D = D(0)$). -/
lemma exists_gt_in_gap (hA : SevenTypes.Admissible g₁ g₂) {a u : ℝ}
    (ha : 0 ≤ a) (hau : a < u) (hu : u ≤ 1) (hgap : ∀ x ∈ Ioo a u, x ∉ SevenTypes.N g₁ g₂) :
    ∃ α ∈ Ioo a u, g₁ 0 < min (g₁ α) (g₂ α) := by
  obtain ⟨hfin, _⟩ := SevenTypes.level_set_finite hA.1 hA.2.1
  obtain ⟨α, hα, hαE⟩ := ((Ioo_infinite hau).sdiff hfin).nonempty
  have hα01 : α ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  exact ⟨α, hα, SevenTypes.gt_outside_N hα01 (hgap α hα) (fun h => hαE ⟨hα01, h⟩)⟩

/-! ### The three conditions for each of the seven forms of `N` -/

lemma profile1 (hA : SevenTypes.Admissible g₁ g₂) (h : SevenTypes.N g₁ g₂ = ∅) :
    StartsPos g₁ g₂ ∧ g₁ 0 < min (g₁ 1) (g₂ 1) ∧ ¬Q5 g₁ g₂ := by
  refine ⟨⟨1, one_pos, by rw [h, inter_empty]⟩,
    (D1_gt_iff hA).2 (by rw [h]; exact fun h' => h'), ?_⟩
  rintro ⟨β, hβ, hg⟩
  have : β ∈ SevenTypes.N g₁ g₂ := ⟨hβ, lt_of_le_of_lt (min_le_right _ _) hg⟩
  rw [h] at this
  exact this

lemma profile2 (h : SevenTypes.N g₁ g₂ = Ioc 0 1) :
    StartsNeg g₁ g₂ ∧ min (g₁ 1) (g₂ 1) < g₁ 0 ∧ ¬Q6 g₁ g₂ := by
  refine ⟨⟨1, one_pos, fun x hx => by rw [h]; exact Ioo_subset_Ioc_self hx⟩,
    D1_lt_iff.2 (by rw [h]; exact ⟨one_pos, le_refl _⟩), ?_⟩
  rintro ⟨α, hα, hgt⟩
  have : α ∈ SevenTypes.N g₁ g₂ := by rw [h]; exact Ioo_subset_Ioc_self hα
  exact lt_asymm hgt this.2

lemma profile3 (hA : SevenTypes.Admissible g₁ g₂) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (h : SevenTypes.N g₁ g₂ = Ioo 0 a) :
    StartsNeg g₁ g₂ ∧ g₁ 0 < min (g₁ 1) (g₂ 1) ∧ ¬Q7 g₁ g₂ := by
  refine ⟨⟨a, ha0, fun x hx => by rw [h]; exact hx⟩,
    (D1_gt_iff hA).2 (by rw [h]; exact fun h' => by linarith [h'.2]), ?_⟩
  rintro ⟨α, β, hα0, hαβ, hβ1, hgt, hlt⟩
  have hβN : β ∈ SevenTypes.N g₁ g₂ := ⟨⟨by linarith, hβ1.le⟩, hlt⟩
  have hαN : α ∉ SevenTypes.N g₁ g₂ := fun hh => lt_asymm hgt hh.2
  rw [h] at hβN hαN
  exact hαN ⟨hα0, by linarith [hβN.2]⟩

lemma profile4 {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (h : SevenTypes.N g₁ g₂ = Ioc u 1) :
    StartsPos g₁ g₂ ∧ min (g₁ 1) (g₂ 1) < g₁ 0 :=
  ⟨⟨u, hu0, by rw [h]; exact eq_empty_of_forall_notMem fun x hx => by linarith [hx.1.2, hx.2.1]⟩,
    D1_lt_iff.2 (by rw [h]; exact ⟨hu1, le_refl _⟩)⟩

lemma profile5 (hA : SevenTypes.Admissible g₁ g₂) {u v : ℝ} (hu0 : 0 < u) (huv : u < v)
    (hv1 : v < 1) (h : SevenTypes.N g₁ g₂ = Ioo u v) :
    StartsPos g₁ g₂ ∧ g₁ 0 < min (g₁ 1) (g₂ 1) ∧ Q5 g₁ g₂ := by
  have hpos : StartsPos g₁ g₂ :=
    ⟨u, hu0, by rw [h]; exact eq_empty_of_forall_notMem fun x hx => by linarith [hx.1.2, hx.2.1]⟩
  refine ⟨hpos, (D1_gt_iff hA).2 (by rw [h]; exact fun h' => by linarith [h'.2]), ?_⟩
  have hN1 := (startsPos_iff hA).1 hpos
  have hm : (u + v) / 2 ∈ SevenTypes.N g₁ g₂ := by rw [h]; exact ⟨by linarith, by linarith⟩
  rw [SevenTypes.N_eq_union, hN1, empty_union] at hm
  exact ⟨_, hm.1, hm.2⟩

lemma profile6 (hA : SevenTypes.Admissible g₁ g₂) {a u : ℝ} (ha0 : 0 < a) (hau : a < u)
    (hu1 : u < 1) (h : SevenTypes.N g₁ g₂ = Ioo 0 a ∪ Ioc u 1) :
    StartsNeg g₁ g₂ ∧ min (g₁ 1) (g₂ 1) < g₁ 0 ∧ Q6 g₁ g₂ := by
  refine ⟨⟨a, ha0, fun x hx => by rw [h]; exact Or.inl hx⟩,
    D1_lt_iff.2 (by rw [h]; exact Or.inr ⟨hu1, le_refl _⟩), ?_⟩
  obtain ⟨α, hα, hgt⟩ := exists_gt_in_gap hA ha0.le hau hu1.le
    (fun x hx => by rw [h]; rintro (h' | h') <;> linarith [h'.1, h'.2, hx.1, hx.2])
  exact ⟨α, ⟨by linarith [hα.1], by linarith [hα.2]⟩, hgt⟩

lemma profile7 (hA : SevenTypes.Admissible g₁ g₂) {a u v : ℝ} (ha0 : 0 < a) (hau : a < u)
    (huv : u < v) (hv1 : v < 1) (h : SevenTypes.N g₁ g₂ = Ioo 0 a ∪ Ioo u v) :
    StartsNeg g₁ g₂ ∧ g₁ 0 < min (g₁ 1) (g₂ 1) ∧ Q7 g₁ g₂ := by
  refine ⟨⟨a, ha0, fun x hx => by rw [h]; exact Or.inl hx⟩,
    (D1_gt_iff hA).2 (by rw [h]; rintro (h' | h') <;> linarith [h'.2]), ?_⟩
  obtain ⟨α, hα, hgt⟩ := exists_gt_in_gap hA ha0.le hau (by linarith)
    (fun x hx => by rw [h]; rintro (h' | h') <;> linarith [h'.1, h'.2, hx.1, hx.2])
  have hβ : (u + v) / 2 ∈ SevenTypes.N g₁ g₂ := by
    rw [h]; exact Or.inr ⟨by linarith, by linarith⟩
  exact ⟨α, (u + v) / 2, by linarith [hα.1], by linarith [hα.2], by linarith, hgt, hβ.2⟩

/-- Each of the seven forms of `N`, together with the values of the three conditions
(left end, endpoint comparison, interior extrema) for that form. -/
lemma classify (hA : SevenTypes.Admissible g₁ g₂) :
    (SevenTypes.N g₁ g₂ = ∅ ∧
      (StartsPos g₁ g₂ ∧ g₁ 0 < min (g₁ 1) (g₂ 1) ∧ ¬Q5 g₁ g₂)) ∨
    (SevenTypes.N g₁ g₂ = Ioc 0 1 ∧
      (StartsNeg g₁ g₂ ∧ min (g₁ 1) (g₂ 1) < g₁ 0 ∧ ¬Q6 g₁ g₂)) ∨
    ((∃ a, 0 < a ∧ a < 1 ∧ SevenTypes.N g₁ g₂ = Ioo 0 a) ∧
      (StartsNeg g₁ g₂ ∧ g₁ 0 < min (g₁ 1) (g₂ 1) ∧ ¬Q7 g₁ g₂)) ∨
    ((∃ u, 0 < u ∧ u < 1 ∧ SevenTypes.N g₁ g₂ = Ioc u 1) ∧
      (StartsPos g₁ g₂ ∧ min (g₁ 1) (g₂ 1) < g₁ 0)) ∨
    ((∃ u v, 0 < u ∧ u < v ∧ v < 1 ∧ SevenTypes.N g₁ g₂ = Ioo u v) ∧
      (StartsPos g₁ g₂ ∧ g₁ 0 < min (g₁ 1) (g₂ 1) ∧ Q5 g₁ g₂)) ∨
    ((∃ a u, 0 < a ∧ a < u ∧ u < 1 ∧ SevenTypes.N g₁ g₂ = Ioo 0 a ∪ Ioc u 1) ∧
      (StartsNeg g₁ g₂ ∧ min (g₁ 1) (g₂ 1) < g₁ 0 ∧ Q6 g₁ g₂)) ∨
    ((∃ a u v, 0 < a ∧ a < u ∧ u < v ∧ v < 1 ∧ SevenTypes.N g₁ g₂ = Ioo 0 a ∪ Ioo u v) ∧
      (StartsNeg g₁ g₂ ∧ g₁ 0 < min (g₁ 1) (g₂ 1) ∧ Q7 g₁ g₂)) := by
  obtain ⟨h₁, h₂, hc₁, hc₂, h0, hG1, hG2⟩ := id hA
  rcases SevenTypes.seven_types h₁ h₂ hc₁ hc₂ h0 hG1 hG2 with
    h | h | ⟨a, ha0, ha1, h⟩ | ⟨u, hu0, hu1, h⟩ | ⟨u, v, hu0, huv, hv1, h⟩ |
    ⟨a, u, ha0, hau, hu1, h⟩ | ⟨a, u, v, ha0, hau, huv, hv1, h⟩
  · exact Or.inl ⟨h, profile1 hA h⟩
  · exact Or.inr (Or.inl ⟨h, profile2 h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨⟨a, ha0, ha1, h⟩, profile3 hA ha0 ha1 h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨u, hu0, hu1, h⟩, profile4 hu0 hu1 h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨u, v, hu0, huv, hv1, h⟩, profile5 hA hu0 huv hv1 h⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨a, u, ha0, hau, hu1, h⟩, profile6 hA ha0 hau hu1 h⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨⟨a, u, v, ha0, hau, huv, hv1, h⟩, profile7 hA ha0 hau huv hv1 h⟩)))))

/-! ### Characterization of the seven sign patterns -/

/-- **The sign pattern is determined by the left end, the endpoint comparison, and the
interior extrema.** Under the hypotheses of the classification, with
$c = D(0) = g_1(0)$ and $D = \min\{g_1, g_2\}$, all of the following equivalences hold.
- pattern `+` ⇔ starts with `+` ∧ $D(1) > D(0)$ ∧ the other structure never drops below
  $D(0)$ (¬`Q5`)
- pattern `−` ⇔ starts with `−` ∧ $D(1) < D(0)$ ∧ $D$ never rises above $D(0)$ (¬`Q6`)
- pattern `−+` ⇔ starts with `−` ∧ $D(1) > D(0)$ ∧ no separate minimum below $D(0)$ (¬`Q7`)
- pattern `+−` ⇔ starts with `+` ∧ $D(1) < D(0)$
- pattern `+−+` ⇔ starts with `+` ∧ $D(1) > D(0)$ ∧ the other structure drops below
  $D(0)$ (`Q5`)
- pattern `−+−` ⇔ starts with `−` ∧ $D(1) < D(0)$ ∧ $D$ rises above $D(0)$ (`Q6`)
- pattern `−+−+` ⇔ starts with `−` ∧ $D(1) > D(0)$ ∧ a separate minimum lies below
  $D(0)$ (`Q7`) -/
theorem table_one (hA : SevenTypes.Admissible g₁ g₂) :
    (SevenTypes.N g₁ g₂ = ∅ ↔
      StartsPos g₁ g₂ ∧ g₁ 0 < min (g₁ 1) (g₂ 1) ∧ ¬Q5 g₁ g₂) ∧
    (SevenTypes.N g₁ g₂ = Ioc 0 1 ↔
      StartsNeg g₁ g₂ ∧ min (g₁ 1) (g₂ 1) < g₁ 0 ∧ ¬Q6 g₁ g₂) ∧
    ((∃ a, 0 < a ∧ a < 1 ∧ SevenTypes.N g₁ g₂ = Ioo 0 a) ↔
      StartsNeg g₁ g₂ ∧ g₁ 0 < min (g₁ 1) (g₂ 1) ∧ ¬Q7 g₁ g₂) ∧
    ((∃ u, 0 < u ∧ u < 1 ∧ SevenTypes.N g₁ g₂ = Ioc u 1) ↔
      StartsPos g₁ g₂ ∧ min (g₁ 1) (g₂ 1) < g₁ 0) ∧
    ((∃ u v, 0 < u ∧ u < v ∧ v < 1 ∧ SevenTypes.N g₁ g₂ = Ioo u v) ↔
      StartsPos g₁ g₂ ∧ g₁ 0 < min (g₁ 1) (g₂ 1) ∧ Q5 g₁ g₂) ∧
    ((∃ a u, 0 < a ∧ a < u ∧ u < 1 ∧ SevenTypes.N g₁ g₂ = Ioo 0 a ∪ Ioc u 1) ↔
      StartsNeg g₁ g₂ ∧ min (g₁ 1) (g₂ 1) < g₁ 0 ∧ Q6 g₁ g₂) ∧
    ((∃ a u v, 0 < a ∧ a < u ∧ u < v ∧ v < 1 ∧ SevenTypes.N g₁ g₂ = Ioo 0 a ∪ Ioo u v) ↔
      StartsNeg g₁ g₂ ∧ g₁ 0 < min (g₁ 1) (g₂ 1) ∧ Q7 g₁ g₂) := by
  have hc := classify hA
  have hnb := (starts_dichotomy hA).2
  have hxd : ¬(min (g₁ 1) (g₂ 1) < g₁ 0 ∧ g₁ 0 < min (g₁ 1) (g₂ 1)) :=
    fun ⟨h1, h2⟩ => lt_asymm h1 h2
  refine ⟨⟨fun h => profile1 hA h, ?_⟩, ⟨fun h => profile2 h, ?_⟩,
    ⟨fun ⟨a, ha0, ha1, h⟩ => profile3 hA ha0 ha1 h, ?_⟩,
    ⟨fun ⟨u, hu0, hu1, h⟩ => profile4 hu0 hu1 h, ?_⟩,
    ⟨fun ⟨u, v, hu0, huv, hv1, h⟩ => profile5 hA hu0 huv hv1 h, ?_⟩,
    ⟨fun ⟨a, u, ha0, hau, hu1, h⟩ => profile6 hA ha0 hau hu1 h, ?_⟩,
    ⟨fun ⟨a, u, v, ha0, hau, huv, hv1, h⟩ => profile7 hA ha0 hau huv hv1 h, ?_⟩⟩ <;>
  intro hC <;>
  rcases hc with ⟨hF, hC'⟩ | ⟨hF, hC'⟩ | ⟨hF, hC'⟩ | ⟨hF, hC'⟩ | ⟨hF, hC'⟩ | ⟨hF, hC'⟩ |
    ⟨hF, hC'⟩ <;>
  first
  | exact hF
  | (exfalso; tauto)

/-! ### Location of the interior extrema -/

/-- If a strictly convex $f$ is below $g$ at an interior point $\alpha$, then
$\min\{f, g\}$ has no local maximum at $\alpha$ (near $\alpha$ it equals $f$, and a strictly
convex function has no interior local maximum). -/
lemma not_isLocalMax_min {f g : ℝ → ℝ} (hf : StrictConvexOn ℝ (Icc 0 1) f)
    (hcf : ContinuousOn f (Icc 0 1)) (hcg : ContinuousOn g (Icc 0 1)) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hlt : f α < g α) :
    ¬IsLocalMax (fun x => min (f x) (g x)) α := by
  intro hmax
  obtain ⟨ε, hε, hfg⟩ := SevenTypes.nbhd_gt (g := fun x => g x - f x) (hcg.sub hcf)
    (Ioo_subset_Icc_self hα) (sub_pos.2 hlt)
  unfold IsLocalMax IsMaxFilter at hmax
  obtain ⟨ε', hε', hloc⟩ := Metric.eventually_nhds_iff.1 hmax
  have hα0 := hα.1
  have hα1 := hα.2
  have hm : 0 < min (min ε ε') (min α (1 - α)) :=
    lt_min (lt_min hε hε') (lt_min hα0 (by linarith))
  set h := min (min ε ε') (min α (1 - α)) / 2 with hh
  have h0 : 0 < h := by positivity
  have hε1 : h < ε := by
    linarith [min_le_left (min ε ε') (min α (1 - α)), min_le_left ε ε']
  have hε2 : h < ε' := by
    linarith [min_le_left (min ε ε') (min α (1 - α)), min_le_right ε ε']
  have hα2 : h < α := by
    linarith [min_le_right (min ε ε') (min α (1 - α)), min_le_left α (1 - α)]
  have hα3 : h < 1 - α := by
    linarith [min_le_right (min ε ε') (min α (1 - α)), min_le_right α (1 - α)]
  -- at `α ± h` the minimum equals `f`, and its value is at most the value at `α`
  have side : ∀ y, y ∈ Icc (0 : ℝ) 1 → |y - α| < ε → dist y α < ε' → f y ≤ f α := by
    intro y hy hyε hyε'
    have hfy : f y < g y := sub_pos.1 (hfg y hy hyε)
    have := hloc hyε'
    simp only [min_eq_left hfy.le, min_eq_left hlt.le] at this
    exact this
  have hL := side (α - h) ⟨by linarith, by linarith⟩
    (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩)
    (by rw [Real.dist_eq]; exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩)
  have hR := side (α + h) ⟨by linarith, by linarith⟩
    (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩)
    (by rw [Real.dist_eq]; exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩)
  have key := hf.2 (⟨by linarith, by linarith⟩ : α - h ∈ Icc (0 : ℝ) 1)
    (⟨by linarith, by linarith⟩ : α + h ∈ Icc (0 : ℝ) 1) (by linarith : α - h ≠ α + h)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (α - h) + (1 / 2 : ℝ) • (α + h) = α := by
    simp only [smul_eq_mul]; ring
  rw [hmid, smul_eq_mul, smul_eq_mul] at key
  linarith

/-- An interior local maximum of $D$ occurs only at a switching point of the two
structures, where $g_1 = g_2$.
Physically, the stability of the mixture can only peak where the stable structure changes. -/
theorem localMax_switch (hA : SevenTypes.Admissible g₁ g₂) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hmax : IsLocalMax (fun x => min (g₁ x) (g₂ x)) α) : g₁ α = g₂ α := by
  obtain ⟨h₁, h₂, hc₁, hc₂, _, _, _⟩ := hA
  rcases lt_trichotomy (g₁ α) (g₂ α) with h | h | h
  · exact absurd hmax (not_isLocalMax_min h₁ hc₁ hc₂ hα h)
  · exact h
  · have hcomm : (fun x => min (g₁ x) (g₂ x)) = fun x => min (g₂ x) (g₁ x) :=
      funext fun x => min_comm _ _
    rw [hcomm] at hmax
    exact absurd hmax (not_isLocalMax_min h₂ hc₂ hc₁ hα h)

/-- If `g < c` on an interval $(p,b)$ to the right of `p`, then `g p ≤ c` (by continuity). -/
lemma le_of_lt_on_right {g : ℝ → ℝ} {c p b : ℝ} (hc : ContinuousOn g (Icc 0 1))
    (hp : 0 ≤ p) (hpb : p < b) (hb : b ≤ 1) (h : ∀ x ∈ Ioo p b, g x < c) : g p ≤ c := by
  by_contra hgt
  obtain ⟨ε, hε, hh⟩ := SevenTypes.nbhd_gt hc ⟨hp, by linarith⟩ (not_le.1 hgt)
  have hy1 : p < min ((p + b) / 2) (p + ε / 2) := lt_min (by linarith) (by linarith)
  have hy2 : min ((p + b) / 2) (p + ε / 2) < b :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hgt' := hh (min ((p + b) / 2) (p + ε / 2)) ⟨by linarith, by linarith⟩
    (abs_sub_lt_iff.2 ⟨by linarith [min_le_right ((p + b) / 2) (p + ε / 2)], by linarith⟩)
  linarith [h _ ⟨hy1, hy2⟩]

/-- For the sign pattern `−+−` ($N = (0,a) \cup (u,1]$), $D$ attains its maximum over
$[a,u]$ at some $m \in (a,u)$; this maximum lies above $D(0)$, and $g_1 = g_2$ at $m$.
Physically, the destabilized middle range is bounded by a peak at the switch between the
two structures. -/
theorem type6_switch_max (hA : SevenTypes.Admissible g₁ g₂) {a u : ℝ} (ha0 : 0 < a)
    (hau : a < u) (hu1 : u < 1) (hN : SevenTypes.N g₁ g₂ = Ioo 0 a ∪ Ioc u 1) :
    ∃ m ∈ Ioo a u, (∀ α ∈ Icc a u, min (g₁ α) (g₂ α) ≤ min (g₁ m) (g₂ m)) ∧
      g₁ 0 < min (g₁ m) (g₂ m) ∧ g₁ m = g₂ m := by
  have hcD : ContinuousOn (fun x => min (g₁ x) (g₂ x)) (Icc 0 1) :=
    ContinuousOn.inf hA.2.2.1 hA.2.2.2.1
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hau.le)
    (hcD.mono (Icc_subset_Icc ha0.le hu1.le))
  have hDa : min (g₁ a) (g₂ a) ≤ g₁ 0 :=
    SevenTypes.le_of_lt_on_left (g := fun x => min (g₁ x) (g₂ x)) hcD (le_refl 0) ha0
      (by linarith) (fun x hx => by
        have : x ∈ SevenTypes.N g₁ g₂ := by rw [hN]; exact Or.inl hx
        exact this.2)
  have hDu : min (g₁ u) (g₂ u) ≤ g₁ 0 :=
    le_of_lt_on_right (g := fun x => min (g₁ x) (g₂ x)) hcD (by linarith) hu1 (le_refl 1)
      (fun x hx => by
        have : x ∈ SevenTypes.N g₁ g₂ := by rw [hN]; exact Or.inr ⟨hx.1, hx.2.le⟩
        exact this.2)
  obtain ⟨α, hα, hgt⟩ := exists_gt_in_gap hA ha0.le hau hu1.le
    (fun x hx => by rw [hN]; rintro (h' | h') <;> linarith [h'.1, h'.2, hx.1, hx.2])
  have hDm : g₁ 0 < min (g₁ m) (g₂ m) :=
    lt_of_lt_of_le hgt (isMaxOn_iff.1 hmax α ⟨hα.1.le, hα.2.le⟩)
  have hma : m ≠ a := fun h => by rw [h] at hDm; linarith
  have hmu : m ≠ u := fun h => by rw [h] at hDm; linarith
  have hmI : m ∈ Ioo a u := ⟨lt_of_le_of_ne hm.1 (Ne.symm hma), lt_of_le_of_ne hm.2 hmu⟩
  refine ⟨m, hmI, fun x hx => isMaxOn_iff.1 hmax x hx, hDm, ?_⟩
  exact localMax_switch hA ⟨by linarith [hmI.1], by linarith [hmI.2]⟩
    (hmax.isLocalMax (Icc_mem_nhds hmI.1 hmI.2))

end

/-! ### Application to the stability functions of the model -/

/-- **The characterization for the stability functions of the model.** Let $g_1$ and $g_2$
be the stability functions of the structure of the pure main guest and of the other
structure. Replacing "starts with `−`" by the small-addition condition
$S := \sum_m \nu_m (C_{mB} - C_{mA})/(1 + P C_{mA}) > 0$ and "starts with `+`" by $S \le 0$,
the seven equivalences of `table_one` hold. The boundary case $S = 0$ belongs to the `+`
side: there the slope at `α = 0` vanishes, and strict convexity makes $g_1 > g_1(0)$ on
$(0,1]$. -/
theorem table_one_Gs {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    {RT P μ₁ μ₂ : ℝ} {ν₁ a₁ b₁ : κ₁ → ℝ} {ν₂ a₂ b₂ : κ₂ → ℝ}
    (hRT : 0 < RT) (hP : 0 < P)
    (hν₁ : ∀ m, 0 < ν₁ m) (hab₁ : ∀ m, 0 ≤ a₁ m ∧ 0 ≤ b₁ m) (hne₁ : ∃ m, a₁ m ≠ b₁ m)
    (hν₂ : ∀ m, 0 < ν₂ m) (hab₂ : ∀ m, 0 ≤ a₂ m ∧ 0 ≤ b₂ m) (hne₂ : ∃ m, a₂ m ≠ b₂ m)
    {g₁ g₂ : ℝ → ℝ} (hg₁ : g₁ = Gs μ₁ RT P ν₁ a₁ b₁) (hg₂ : g₂ = Gs μ₂ RT P ν₂ a₂ b₂)
    (h0 : g₁ 0 < g₂ 0) (hG1 : min (g₁ 1) (g₂ 1) ≠ g₁ 0)
    (hG2 : ∀ α ∈ Ioo (0 : ℝ) 1, min (g₁ α) (g₂ α) = g₁ 0 → ∃ δ > 0,
      ((∀ x ∈ Ioo (α - δ) α, min (g₁ x) (g₂ x) < g₁ 0) ∧
        (∀ x ∈ Ioo α (α + δ), g₁ 0 < min (g₁ x) (g₂ x))) ∨
      ((∀ x ∈ Ioo (α - δ) α, g₁ 0 < min (g₁ x) (g₂ x)) ∧
        (∀ x ∈ Ioo α (α + δ), min (g₁ x) (g₂ x) < g₁ 0))) :
    let S := ∑ m, ν₁ m * (b₁ m - a₁ m) / (1 + P * a₁ m)
    (SevenTypes.N g₁ g₂ = ∅ ↔
      S ≤ 0 ∧ g₁ 0 < min (g₁ 1) (g₂ 1) ∧ ¬Q5 g₁ g₂) ∧
    (SevenTypes.N g₁ g₂ = Ioc 0 1 ↔
      0 < S ∧ min (g₁ 1) (g₂ 1) < g₁ 0 ∧ ¬Q6 g₁ g₂) ∧
    ((∃ a, 0 < a ∧ a < 1 ∧ SevenTypes.N g₁ g₂ = Ioo 0 a) ↔
      0 < S ∧ g₁ 0 < min (g₁ 1) (g₂ 1) ∧ ¬Q7 g₁ g₂) ∧
    ((∃ u, 0 < u ∧ u < 1 ∧ SevenTypes.N g₁ g₂ = Ioc u 1) ↔
      S ≤ 0 ∧ min (g₁ 1) (g₂ 1) < g₁ 0) ∧
    ((∃ u v, 0 < u ∧ u < v ∧ v < 1 ∧ SevenTypes.N g₁ g₂ = Ioo u v) ↔
      S ≤ 0 ∧ g₁ 0 < min (g₁ 1) (g₂ 1) ∧ Q5 g₁ g₂) ∧
    ((∃ a u, 0 < a ∧ a < u ∧ u < 1 ∧ SevenTypes.N g₁ g₂ = Ioo 0 a ∪ Ioc u 1) ↔
      0 < S ∧ min (g₁ 1) (g₂ 1) < g₁ 0 ∧ Q6 g₁ g₂) ∧
    ((∃ a u v, 0 < a ∧ a < u ∧ u < v ∧ v < 1 ∧ SevenTypes.N g₁ g₂ = Ioo 0 a ∪ Ioo u v) ↔
      0 < S ∧ g₁ 0 < min (g₁ 1) (g₂ 1) ∧ Q7 g₁ g₂) := by
  intro S
  subst hg₁ hg₂
  have hA := Bridge.admissible_Gs hRT hP hν₁ hab₁ hne₁ hν₂ hab₂ hne₂ h0 hG1 hG2
  have hn : StartsNeg (Gs μ₁ RT P ν₁ a₁ b₁) (Gs μ₂ RT P ν₂ a₂ b₂) ↔ 0 < S :=
    Bridge.starts_neg_iff_eq9 hRT hP hν₁ hab₁ hne₁ hab₂ h0
  have hp : StartsPos (Gs μ₁ RT P ν₁ a₁ b₁) (Gs μ₂ RT P ν₂ a₂ b₂) ↔ S ≤ 0 :=
    Bridge.starts_pos_iff_eq9 hRT hP hν₁ hab₁ hne₁ hab₂ h0
  have hT := table_one hA
  rw [hn, hp] at hT
  exact hT

end Hydrate.TableOne
