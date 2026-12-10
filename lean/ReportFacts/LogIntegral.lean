import Mathlib

/-!
# The integral `∫₀^∞ log(1 + s/x²) dx = π√s`

Used in the overview, in the proof of Lemma `lem:shortclock` and in the proof of Lemma `lem:laplace`.
The antiderivative is `F(x) = x·log(1+s/x²) + 2√s·arctan(x/√s)`. We write it as
`x·log(x²+s) - 2·(x·log x) + 2√s·arctan(x/√s)`, which agrees with it for `x > 0`
and is continuous on all of `ℝ`.
-/

open Real Filter Topology MeasureTheory Set

namespace ReportFacts

/-- The integrand `g(x) = log(1 + s/x²)`. -/
noncomputable def g (s x : ℝ) : ℝ := log (1 + s / x ^ 2)

/-- The antiderivative of `g`, written in a form that is continuous on `ℝ`. -/
noncomputable def F (s x : ℝ) : ℝ :=
  x * log (x ^ 2 + s) - 2 * (x * log x) + 2 * √s * arctan (x / √s)

lemma g_eq (s : ℝ) {x : ℝ} (hx : 0 < x) (hs : 0 < s) :
    g s x = log (x ^ 2 + s) - 2 * log x := by
  have hx2 : 0 < x ^ 2 := by positivity
  rw [g, show 1 + s / x ^ 2 = (x ^ 2 + s) / x ^ 2 by field_simp,
    log_div (by positivity) hx2.ne', log_pow]
  push_cast; ring

lemma F_eq (s : ℝ) {x : ℝ} (hx : 0 < x) (hs : 0 < s) :
    F s x = x * g s x + 2 * √s * arctan (x / √s) := by
  rw [F, g_eq s hx hs]; ring

lemma g_nonneg (s x : ℝ) (hs : 0 ≤ s) : 0 ≤ g s x :=
  log_nonneg (by have : 0 ≤ s / x ^ 2 := by positivity
                 linarith)

lemma g_le (s : ℝ) {x : ℝ} (hx : 0 < x) (hs : 0 ≤ s) : g s x ≤ s / x ^ 2 := by
  have h : 0 < 1 + s / x ^ 2 := by positivity
  have := log_le_sub_one_of_pos h
  rw [g]; linarith

lemma hasDerivAt_F (s : ℝ) {x : ℝ} (hx : 0 < x) (hs : 0 < s) :
    HasDerivAt (F s) (g s x) x := by
  have hr : 0 < √s := sqrt_pos.mpr hs
  have hxs : 0 < x ^ 2 + s := by positivity
  have h1 : HasDerivAt (fun y => y * log (y ^ 2 + s))
      (1 * log (x ^ 2 + s) + x * ((2 * x) / (x ^ 2 + s))) x := by
    refine (hasDerivAt_id x).mul ?_
    have := ((hasDerivAt_pow 2 x).add_const s).log hxs.ne'
    convert this using 1; push_cast; ring
  have h2 : HasDerivAt (fun y => y * log y) (log x + 1) x := by
    convert (hasDerivAt_id x).mul (hasDerivAt_log hx.ne') using 1
    · rfl
    · simp [hx.ne']
  have h3 : HasDerivAt (fun y => arctan (y / √s)) (1 / (1 + (x / √s) ^ 2) * (1 / √s)) x :=
    ((hasDerivAt_id x).div_const √s).arctan |>.congr_deriv (by simp [div_eq_mul_inv])
  have := (h1.sub (h2.const_mul 2)).add (h3.const_mul (2 * √s))
  convert this using 1
  · funext y; simp only [F, Pi.add_apply, Pi.sub_apply]
  rw [g_eq s hx hs]
  have hss : √s ^ 2 = s := sq_sqrt hs.le
  field_simp
  rw [hss]
  ring

lemma continuous_F (s : ℝ) (hs : 0 < s) : Continuous (F s) := by
  have hr : 0 < √s := sqrt_pos.mpr hs
  unfold F
  refine ((continuous_id.mul ?_).sub (continuous_const.mul continuous_mul_log)).add
    (continuous_const.mul (continuous_arctan.comp (continuous_id.div_const _)))
  exact (by fun_prop : Continuous fun y : ℝ => y ^ 2 + s).log (fun y => by positivity)

lemma F_zero (s : ℝ) : F s 0 = 0 := by simp [F]

/-- `x·log(1+s/x²) → 0` as `x → ∞`, by `0 ≤ x·g(x) ≤ s/x`. -/
lemma tendsto_mul_g (s : ℝ) (hs : 0 < s) :
    Tendsto (fun x => x * g s x) atTop (𝓝 0) := by
  have hup : Tendsto (fun x : ℝ => s / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact mul_nonneg hx.le (g_nonneg s x hs.le)
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have := mul_le_mul_of_nonneg_left (g_le s hx hs.le) hx.le
    calc x * g s x ≤ x * (s / x ^ 2) := this
      _ = s / x := by field_simp

lemma tendsto_F (s : ℝ) (hs : 0 < s) : Tendsto (F s) atTop (𝓝 (π * √s)) := by
  have hr : 0 < √s := sqrt_pos.mpr hs
  have ha : Tendsto (fun x => arctan (x / √s)) atTop (𝓝 (π / 2)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp
      (tendsto_id.atTop_div_const hr)
  have := (tendsto_mul_g s hs).add (ha.const_mul (2 * √s))
  rw [show π * √s = 0 + 2 * √s * (π / 2) by ring]
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [F_eq s hx hs]

/-- **Report fact.** `∫₀^∞ log(1 + s/x²) dx = π√s` for `s > 0`. -/
theorem integral_log_one_add_div_sq (s : ℝ) (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), log (1 + s / x ^ 2) = π * √s := by
  have := integral_Ioi_of_hasDerivAt_of_nonneg (continuous_F s hs).continuousWithinAt
    (fun x (hx : x ∈ Ioi 0) => hasDerivAt_F s hx hs) (fun x _ => g_nonneg s x hs.le) (tendsto_F s hs)
  simpa [g, F_zero] using this

end ReportFacts
