import ReportFacts.LogIntegral

/-!
# Deterministic steps of Lemma `lem:shortclock` and of the overview

* `sum_g_le`, `tsum_g_le`: `∑_{j≥1} log(1 + s/j²) ≤ π√s`, the first display of the proof of
  Lemma `lem:shortclock` (there written as `-log 𝔼[e^{-sS}] = ∑_{j≥1} g(j) ≤ π√s`).
  The report argues by `g(j) ≤ ∫_{j-1}^j g`; here each such step is the mean value theorem
  applied to the antiderivative `F`, which avoids the integrability of `g` near `0`.
* `chernoff_exponent_ge`, `chernoff_exponent_min`: the Chernoff exponent `s·u - π√s` is at least
  `-π²/(4u)`, with equality at `√s = π/(2u)` (Section `sec:overview`).
* `tilt_exponent`: with `√s = πℓ/(2c')`, `-π√s + s·(2c'-c)/ℓ = -π²cℓ/(4c'²)` (proof of
  Lemma `lem:shortclock`).
-/

open Real Filter Topology Set

namespace ReportFacts

lemma F_monotoneOn (s : ℝ) (hs : 0 < s) : MonotoneOn (F s) (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuous_F s hs).continuousOn ?_ ?_
  · rw [interior_Ici]
    exact fun x hx => (hasDerivAt_F s hx hs).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx
    rw [(hasDerivAt_F s hx hs).deriv]
    exact g_nonneg s x hs.le

lemma F_le_limit (s : ℝ) (hs : 0 < s) {x : ℝ} (hx : 0 ≤ x) : F s x ≤ π * √s := by
  refine ge_of_tendsto (tendsto_F s hs) ?_
  filter_upwards [eventually_ge_atTop x] with y hy
  exact F_monotoneOn s hs hx (le_trans hx hy) hy

/-- One step: `g(j) ≤ F(j) - F(j-1)` for `j ≥ 1`, by the mean value theorem and `g` decreasing. -/
lemma g_le_F_sub (s : ℝ) (hs : 0 < s) (j : ℕ) :
    g s ((j : ℝ) + 1) ≤ F s ((j : ℝ) + 1) - F s j := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (F s) (g s) (by linarith : (j : ℝ) < j + 1)
    (continuous_F s hs).continuousOn
    (fun x hx => hasDerivAt_F s (lt_of_le_of_lt hj hx.1) hs)
  have hc0 : 0 < c := lt_of_le_of_lt hj hc.1
  have hmono : g s ((j : ℝ) + 1) ≤ g s c := by
    unfold g
    apply log_le_log (by positivity)
    gcongr
    exact hc.2.le
  rw [hslope, show (j : ℝ) + 1 - j = 1 by ring, div_one] at hmono
  exact hmono

/-- **Proof of Lemma `lem:shortclock`, partial sums.** `∑_{j=1}^{N} log(1 + s/j²) ≤ π√s`. -/
theorem sum_g_le (s : ℝ) (hs : 0 < s) (N : ℕ) :
    ∑ j ∈ Finset.range N, log (1 + s / ((j : ℝ) + 1) ^ 2) ≤ π * √s := by
  have htel : ∑ j ∈ Finset.range N, (F s ((j : ℝ) + 1) - F s j) = F s N - F s 0 := by
    have := Finset.sum_range_sub (fun j : ℕ => F s j) N
    simpa using this
  calc ∑ j ∈ Finset.range N, log (1 + s / ((j : ℝ) + 1) ^ 2)
      ≤ ∑ j ∈ Finset.range N, (F s ((j : ℝ) + 1) - F s j) :=
        Finset.sum_le_sum fun j _ => g_le_F_sub s hs j
    _ = F s N := by rw [htel, F_zero, sub_zero]
    _ ≤ π * √s := F_le_limit s hs (Nat.cast_nonneg N)

/-- **Proof of Lemma `lem:shortclock`.** The series `∑_{j≥1} log(1 + s/j²)` converges and its sum is
at most `π√s`. -/
theorem tsum_g_le (s : ℝ) (hs : 0 < s) :
    Summable (fun j : ℕ => log (1 + s / ((j : ℝ) + 1) ^ 2)) ∧
      ∑' j : ℕ, log (1 + s / ((j : ℝ) + 1) ^ 2) ≤ π * √s := by
  have hnn : ∀ j : ℕ, 0 ≤ log (1 + s / ((j : ℝ) + 1) ^ 2) := fun j => g_nonneg s _ hs.le
  exact ⟨summable_of_sum_range_le hnn (sum_g_le s hs),
    Real.tsum_le_of_sum_range_le hnn (sum_g_le s hs)⟩

/-- **Section `sec:overview`.** For `u > 0` the Chernoff exponent `s·u - π√s`, as a function of
`t = √s ≥ 0`, is at least `-π²/(4u)`. -/
theorem chernoff_exponent_ge {u : ℝ} (hu : 0 < u) (t : ℝ) :
    -(π ^ 2 / (4 * u)) ≤ t ^ 2 * u - π * t := by
  have : t ^ 2 * u - π * t + π ^ 2 / (4 * u) = u * (t - π / (2 * u)) ^ 2 := by
    field_simp; ring
  nlinarith [mul_nonneg hu.le (sq_nonneg (t - π / (2 * u)))]

/-- **Section `sec:overview`.** The minimum is attained at `√s = π/(2u)`. -/
theorem chernoff_exponent_min {u : ℝ} (hu : 0 < u) :
    (π / (2 * u)) ^ 2 * u - π * (π / (2 * u)) = -(π ^ 2 / (4 * u)) := by
  field_simp; ring

/-- **Proof of Lemma `lem:shortclock`.** With `√s = πℓ/(2c')`, the exponent
`-π√s + s·(2c'-c)/ℓ` equals `-π²cℓ/(4c'²)`. -/
theorem tilt_exponent {c c' ℓ t : ℝ} (hc' : 0 < c') (hℓ : 0 < ℓ) (ht : t = π * ℓ / (2 * c')) :
    -(π * t) + t ^ 2 * (2 * c' - c) / ℓ = -(π ^ 2 * c * ℓ / (4 * c' ^ 2)) := by
  subst ht
  field_simp
  ring

end ReportFacts
