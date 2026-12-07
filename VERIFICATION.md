# Verified results

This document lists the theorems of this repository with their exact hypotheses. All
theorems live in the namespace `Hydrate` (some in the sub-namespaces `Hydrate.SevenTypes`,
`Hydrate.Bridge`, `Hydrate.TableOne`). Every listed theorem depends only on the standard
axioms `propext`, `Classical.choice`, and `Quot.sound`, as checked with `#print axioms`.

Notation (see also `README.md`):

* $\Delta\mu_w^s(\boldsymbol f) = -RT\sum_m \nu_m \ln(1 + \sum_j C_{mj} f_j)$ — `dmu RT ν C f`
* $G_s(\alpha) = \mu - RT\sum_m \nu_m \ln(1 + P((1-\alpha)a_m + \alpha b_m))$ with
  $a_m = C_{mA}$, $b_m = C_{mB}$ — `Gs μ RT P ν a b α`
* $\Phi(\boldsymbol S) = -\sum_m \nu_m \ln(1 + S_m)$ on the space of cage fillings — `Φ ν S`
* For a binary mixture with two competing structures: $g_1, g_2$ are the fixed-structure
  stabilities of the structure of the pure main guest and of the other structure,
  $D = \min\{g_1, g_2\}$, $c = g_1(0) = D(0)$, and
  $N = \{\alpha \in (0,1] \mid D(\alpha) < c\}$ is the set of compositions at which the mixture
  is more stable than the pure main guest — `SevenTypes.N g₁ g₂`.
  Also $N_1 = \{\alpha \in (0,1] \mid g_1(\alpha) < c\}$ and
  $N_2 = \{\alpha \in (0,1] \mid g_2(\alpha) < c\}$.
* The small-addition sum: $S = \sum_m \nu_m (C_{mB} - C_{mA})/(1 + P C_{mA})$, taken in the
  structure of the pure main guest.

## (a) Adding a guest always stabilizes

| Lean theorem | Statement | Hypotheses |
|---|---|---|
| `dmu_antitone` | If $0 \le \boldsymbol f \le \boldsymbol g$ componentwise, then $\Delta\mu_w^s(\boldsymbol g) \le \Delta\mu_w^s(\boldsymbol f)$. | $RT \ge 0$, $\nu_m \ge 0$, $C_{mj} \ge 0$ |

## (b) No cooperative stabilization

| Lean theorem | Statement | Hypotheses |
|---|---|---|
| `log_one_add_sum_le` | $\ln(1 + \sum_{j \in s} x_j) \le \sum_{j \in s} \ln(1 + x_j)$ for a finite set $s$. | $x_j \ge 0$ |
| `dmu_two_ge` | $\Delta\mu_w^s(p_A\boldsymbol e_A + p_B\boldsymbol e_B) \ge \Delta\mu_w^s(p_A\boldsymbol e_A) + \Delta\mu_w^s(p_B\boldsymbol e_B)$. | $RT \ge 0$, $\nu_m \ge 0$, $C_{mj} \ge 0$, $A \ne B$, $p_A, p_B \ge 0$ |
| `dmu_ge_sum_single` | $\Delta\mu_w^s(\boldsymbol f) \ge \sum_j \Delta\mu_w^s(f_j \boldsymbol e_j)$. | $RT \ge 0$, $\nu_m \ge 0$, $C_{mj} \ge 0$, $\boldsymbol f \ge 0$ |

## (c) Strict convexity at fixed structure

| Lean theorem | Statement | Hypotheses |
|---|---|---|
| `Gs_strictConvexOn` | $G_s$ is strictly convex on $[0,1]$. | $RT > 0$, $P > 0$, $\nu_m > 0$, $a_m, b_m \ge 0$, $a_m \ne b_m$ for some $m$ |
| `lt_max_of_le_Gs` | If $D \le G_s$ on $[0,1]$ with equality at $0$ and $1$, then $D(\alpha) < \max\{D(0), D(1)\}$ for $0 < \alpha < 1$. | as for `Gs_strictConvexOn` |
| `Bridge.Gs_continuousOn` | $G_s$ is continuous on $[0,1]$. | $P \ge 0$, $a_m, b_m \ge 0$ |
| `Bridge.Gs_zero`, `Bridge.Gs_one` | $G_s(0) = \mu - RT\sum_m \nu_m \ln(1 + P a_m)$ and $G_s(1) = \mu - RT\sum_m \nu_m \ln(1 + P b_m)$ (the values of the pure guests). | none |

## (d) The seven sign patterns of a binary mixture

### Abstract setting

Here $g_1, g_2 : \mathbb R \to \mathbb R$ are arbitrary. "Admissible" (`SevenTypes.Admissible`)
means: $g_1, g_2$ strictly convex and continuous on $[0,1]$, $g_1(0) < g_2(0)$, and the
genericity conditions (G1), (G2) (see the notes below).

| Lean theorem | Statement | Hypotheses |
|---|---|---|
| `SevenTypes.N_eq_union` | $N = N_1 \cup N_2$. | none |
| `SevenTypes.N₁_initial` | If $x \in N_1$, then $(0, x] \subseteq N_1$. | $g_1$ strictly convex on $[0,1]$ |
| `SevenTypes.N₂_ordConnected` | $N_2$ is an interval. | $g_2$ strictly convex on $[0,1]$ |
| `SevenTypes.exists_interval_form` | For some $a, u, v$: $N_1 = (0,a) \cap (0,1]$ and $N_2 = (u,v) \cap (0,1]$. | strict convexity, continuity, $g_1(0) < g_2(0)$ |
| `SevenTypes.seven_types` | $N$ is one of $\varnothing$ (`+`), $(0,1]$ (`−`), $(0,a)$ (`−+`), $(u,1]$ (`+−`), $(u,v)$ (`+−+`), $(0,a) \cup (u,1]$ (`−+−`), $(0,a) \cup (u,v)$ (`−+−+`), with $0 < a < u < v < 1$. | admissible |
| `SevenTypes.level_set_finite` | $\{\alpha \in (0,1] \mid D(\alpha) = c\}$ is finite with at most three elements. | $g_1, g_2$ strictly convex on $[0,1]$ |
| `SevenTypes.gt_outside_N` | If $\alpha \in (0,1] \setminus N$ and $D(\alpha) \ne c$, then $D(\alpha) > c$. | none |
| `SevenTypes.all_seven_types_occur` | Each of the seven forms of $N$ is realized by some admissible pair of quadratic functions. | none |
| `TableOne.starts_dichotomy` | The sign pattern starts with exactly one of `−` and `+`. | admissible |
| `TableOne.startsNeg_iff`, `TableOne.startsPos_iff` | The pattern starts with `−` iff $N_1 \ne \varnothing$, and with `+` iff $N_1 = \varnothing$. | admissible |
| `TableOne.table_one` | The seven characterizations listed below. | admissible |
| `TableOne.localMax_switch` | If $\alpha \in (0,1)$ is a local maximum of $D$, then $g_1(\alpha) = g_2(\alpha)$. | admissible |
| `TableOne.type6_switch_max` | If $N = (0,a) \cup (u,1]$, then $D$ attains its maximum over $[a,u]$ at some $m \in (a,u)$ with $D(m) > c$ and $g_1(m) = g_2(m)$. | admissible, $0 < a < u < 1$ |

The characterizations of `TableOne.table_one` (with "starts with `−`" = `StartsNeg`,
"starts with `+`" = `StartsPos`):

| sign pattern | form of $N$ | left end | endpoint comparison | interior extrema |
|---|---|---|---|---|
| `+` | $\varnothing$ | starts with `+` | $D(1) > D(0)$ | ¬`Q5` |
| `−` | $(0,1]$ | starts with `−` | $D(1) < D(0)$ | ¬`Q6` |
| `−+` | $(0,a)$ | starts with `−` | $D(1) > D(0)$ | ¬`Q7` |
| `+−` | $(u,1]$ | starts with `+` | $D(1) < D(0)$ | (no condition) |
| `+−+` | $(u,v)$ | starts with `+` | $D(1) > D(0)$ | `Q5` |
| `−+−` | $(0,a) \cup (u,1]$ | starts with `−` | $D(1) < D(0)$ | `Q6` |
| `−+−+` | $(0,a) \cup (u,v)$ | starts with `−` | $D(1) > D(0)$ | `Q7` |

Each row is an equivalence: the form of $N$ holds if and only if the three conditions in that
row hold.

### Application to the model

Setting: two structures with separate finite types of cages `κ₁`, `κ₂`; $RT > 0$, $P > 0$;
in each structure $\nu_m > 0$, $a_m, b_m \ge 0$, and $a_m \ne b_m$ for some $m$;
$g_1 = G_{s_1}$, $g_2 = G_{s_2}$ with $g_1(0) < g_2(0)$ (the pure main guest takes the first
structure).

| Lean theorem | Statement | Hypotheses |
|---|---|---|
| `Bridge.admissible_Gs` | $(G_{s_1}, G_{s_2})$ is admissible. | setting, (G1), (G2) |
| `Bridge.seven_types_Gs` | The conclusion of `SevenTypes.seven_types` for $G_{s_1}, G_{s_2}$. | setting, (G1), (G2) |
| `Bridge.level_set_finite_Gs` | The conclusion of `SevenTypes.level_set_finite` for $G_{s_1}, G_{s_2}$. | setting (without $g_1(0) < g_2(0)$) |
| `Bridge.ends_neg_iff` | The pattern ends with `−` ($1 \in N$) iff $\min\{g_1(1), g_2(1)\} < g_1(0)$. | none |
| `TableOne.table_one_Gs` | The seven characterizations of `table_one`, with "starts with `−`" replaced by $S > 0$ and "starts with `+`" by $S \le 0$. | setting, (G1), (G2) |

## (e) Small addition and the threshold pressure

| Lean theorem | Statement | Hypotheses |
|---|---|---|
| `Gs_hasDerivAt_zero` | $G_s'(0) = -RT\sum_m \nu_m P(b_m - a_m)/(1 + P a_m)$. | $P \ge 0$, $a_m \ge 0$ |
| `slope_neg_iff` | $G_s'(0) < 0$ iff $\sum_m \nu_m (b_m - a_m)/(1 + P a_m) > 0$. | $RT > 0$, $P > 0$ |
| `two_cage_linear` | For two kinds of cages, $(1+Pa_0)(1+Pa_1)\sum_m \nu_m (b_m - a_m)/(1 + P a_m) = \sum_m \nu_m (b_m - a_m) + P a_0 a_1 \sum_m \nu_m (b_m/a_m - 1)$. | $a_0, a_1 > 0$, $P > 0$ |
| `threshold_iff` | With $K_0 = \sum_m \nu_m (b_m - a_m)$ and $K_1 = a_0 a_1 \sum_m \nu_m (b_m/a_m - 1)$: $\sum_m \nu_m (b_m - a_m)/(1 + P a_m) > 0$ iff $P > -K_0/K_1$. | two kinds of cages, $a_0, a_1 > 0$, $P > 0$, $K_0 < 0 < K_1$ |
| `Bridge.starts_neg_iff_eq9` | The sign pattern starts with `−` iff $S > 0$. | setting of (d), $g_1(0) < g_2(0)$ |
| `Bridge.starts_pos_iff_eq9` | The sign pattern starts with `+` iff $S \le 0$. | same |
| `Bridge.starts_pos_iff_eq9_neg` | If $S \ne 0$: the sign pattern starts with `+` iff $S < 0$. | same, $S \ne 0$ |

## (f) Few components suffice

Setting: $M$ kinds of cages, filling space $\mathbb R^M$ (`Fin M → ℝ`), and a finite set `pts`
of guest points $P\boldsymbol C_j$ with nonnegative coordinates.

| Lean theorem | Statement | Hypotheses |
|---|---|---|
| `exists_isMinOn_Φ` | $\Phi$ attains its minimum on $\mathrm{conv}(\texttt{pts})$. | `pts` nonempty and nonnegative |
| `card_le_of_isMinOn` | If $\boldsymbol S$ minimizes $\Phi$ over $\mathrm{conv}(\texttt{pts})$, then $\boldsymbol S \in \mathrm{conv}(t)$ for some $t \subseteq \texttt{pts}$ with at most $M$ elements. | $0 < M$, $\nu_m > 0$, `pts` nonnegative, $\boldsymbol S \in \mathrm{conv}(\texttt{pts})$ |
| `card_le_of_isMinOn_fixed` | If $c\boldsymbol p_0 + (1-c)\boldsymbol X$ minimizes $\Phi$ over $c\boldsymbol p_0 + (1-c)\,\mathrm{conv}(\texttt{pts})$, then $\boldsymbol X \in \mathrm{conv}(t)$ for some $t \subseteq \texttt{pts}$ with at most $M$ elements. | $0 < M$, $\nu_m > 0$, `pts` and $\boldsymbol p_0$ nonnegative, $0 < c < 1$, $\boldsymbol X \in \mathrm{conv}(\texttt{pts})$ |

## Notes

**The genericity conditions (G1) and (G2).** The classification into seven sign patterns
excludes boundary cases in which `D` touches the reference value `c = D(0)` without crossing
it. The two conditions are:

* (G1) $D(1) \ne c$: the two pure hydrates are not equally stable;
* (G2) at every interior point $\alpha \in (0,1)$ with $D(\alpha) = c$, the sign of $D - c$
  really changes: for some $\delta > 0$, $D - c$ is nonzero on $(\alpha - \delta, \alpha)$ and
  on $(\alpha, \alpha + \delta)$ with opposite signs on the two sides.

In the proof, (G2) is used only to exclude the case $N = (0,a) \cup (a,v)$, where the two
intervals touch at a single point, and (G1) only to exclude an interval of $N$ ending exactly
at $1$, such as $N = (0,1)$ or $N = (u,1)$.

**Interior extrema.** The conditions on interior extrema are expressed as follows:

* `Q5`: $\exists \beta \in (0,1],\ g_2(\beta) < c$ — the stability of the other structure
  drops below $D(0)$ somewhere (a minimum of the other structure lies below $D(0)$);
* `Q6`: $\exists \alpha \in (0,1),\ D(\alpha) > c$ — $D$ rises above $D(0)$ at an interior
  point (an interior maximum lies above $D(0)$);
* `Q7`: $\exists\, 0 < \alpha < \beta < 1,\ D(\alpha) > c$ and $D(\beta) < c$ — $D$ rises above
  $D(0)$ and later drops below it again (a separate minimum lies below $D(0)$).

That interior maxima occur only at switching points of the structures is proved separately
(`TableOne.localMax_switch`, `TableOne.type6_switch_max`).

**The boundary case $S = 0$ of the small-addition condition.** When the small-addition sum
vanishes, the slope of $g_1$ at $\alpha = 0$ is zero, and strict convexity gives
$g_1(\alpha) > g_1(0)$ for all $\alpha \in (0,1]$; the sign pattern then starts with `+`.
Hence "starts with `+`" is equivalent to $S \le 0$ without further hypotheses, and to $S < 0$
under the additional hypothesis $S \ne 0$. "Starts with `−`" is equivalent to $S > 0$ without
further hypotheses.

**Hypotheses that are needed or not needed.**

* `card_le_of_isMinOn` and `card_le_of_isMinOn_fixed` assume $0 < M$. For $M = 0$ the
  statement fails: $\Phi$ is constant, and the only set with at most $0$ points is empty,
  whose convex hull is empty.
* `Gs_hasDerivAt_zero` assumes $P \ge 0$ and $a_m \ge 0$ so that the argument $1 + P a_m$ of
  the logarithm is positive at $\alpha = 0$; without them the derivative need not exist.
* In `threshold_iff` the hypothesis $K_0 < 0$ is not used in the proof (the equivalence
  holds whenever $K_1 > 0$); it is the condition under which the threshold $-K_0/K_1$ is
  positive. Likewise, the hypothesis $A \ne B$ of `dmu_two_ge` is not used in the proof.

**Proof methods.**

* Strict convexity of $G_s$ (`Gs_strictConvexOn`) is proved without second derivatives:
  the strict concavity of `log` is composed with the affine cage filling
  $\alpha \mapsto 1 + P((1-\alpha)a_m + \alpha b_m)$, and the terms are summed with positive
  weights.
* The bound on the number of components (`card_le_of_isMinOn`) is proved without
  derivatives. By Carathéodory's theorem, a point of the convex hull is a positive convex
  combination of affinely independent points. If $M + 1$ points were needed, they would form
  an affine basis of $\mathbb R^M$, the point would lie in the interior of their convex hull,
  and moving it slightly in the direction $(1, \dots, 1)$ would stay in the hull while
  strictly decreasing $\Phi$, contradicting minimality.
* The seven sign patterns are first classified for arbitrary strictly convex continuous
  $g_1, g_2$ (`HydrateLean/SevenTypes.lean`), then applied to the stability functions of the
  model (`HydrateLean/Bridge.lean`). That all seven patterns occur is shown with explicit
  quadratic functions.
