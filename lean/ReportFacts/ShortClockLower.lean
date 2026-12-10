import ReportFacts.ClockTilt
import ReportFacts.TiltedMean

/-!
# Lemma `lem:shortclock` (Short clock)

For independent `E_j ~ Exp(1)`, `c > 0` and `δ > 0` there is `n₀`, depending only on `c` and `δ`, such that for
`n ≥ n₀` and every `J`, `ℙ(S_{1,J} ≤ c/log n) ≥ n^{-π²/(4c) - δ}`.

The report states this for `J ≤ n` and for the full clock `S`. Here `J` is arbitrary. The proof tilts the finite
clock `S_{1,M}` with `M ≥ J` large enough that its tail beyond `M` is negligible, and uses `S_{1,J} ≤ S_{1,M}`.
The steps are those of the report: the transform `𝔼[e^{-sS}] ≥ e^{-π√s}` (`sum_g_le`), the tilted mean and
variance (`TiltedMean.lean`), and Chebyshev with the change of measure (`clock_window`).
-/

open Real MeasureTheory ProbabilityTheory Set Filter

namespace ReportFacts

/-- `Exp(1)` is supported on `[0, ∞)`. -/
lemma ae_nonneg_expMeasure : ∀ᵐ x ∂(expMeasure 1), 0 ≤ x := by
  have hmeas : Measurable (gammaPDF 1 1) :=
    ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal 1 1)
  rw [expMeasure, gammaMeasure, ae_withDensity_iff' hmeas.aemeasurable]
  refine Filter.Eventually.of_forall fun x hx => ?_
  by_contra h
  exact hx (gammaPDF_of_neg (not_le.mp h))

/-- `∏_{j=1}^{M-1}(1 + s/j²)⁻¹ ≥ e^{-π√s}`, the first display of the proof of Lemma `lem:shortclock`. -/
lemma prod_inv_ge {s : ℝ} (hs : 0 < s) (M : ℕ) :
    exp (-(π * √s)) ≤ ∏ j ∈ Finset.Ico 1 M, (1 + s / (j : ℝ) ^ 2)⁻¹ := by
  have hprod : ∏ j ∈ Finset.Ico 1 M, (1 + s / (j : ℝ) ^ 2)⁻¹
      = exp (-∑ j ∈ Finset.Ico 1 M, log (1 + s / (j : ℝ) ^ 2)) := by
    rw [← Finset.sum_neg_distrib, exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [exp_neg, exp_log (by positivity)]
  rw [hprod, exp_le_exp, neg_le_neg_iff, Finset.sum_Ico_eq_sum_range]
  have h := sum_g_le s hs (M - 1)
  convert h using 2 with k
  push_cast
  ring_nf

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The clock grows with its upper index, almost surely. -/
lemma clock_mono_ae (E : ℕ → Ω → ℝ) (hlaw : ∀ j, P.map (E j) = expMeasure 1)
    (hmeas : ∀ j, Measurable (E j)) {J M : ℕ} (hJM : J ≤ M) :
    ∀ᵐ ω ∂P, clock E 1 J ω ≤ clock E 1 M ω := by
  have hnn : ∀ j, ∀ᵐ ω ∂P, 0 ≤ E j ω := fun j => by
    have h := ae_nonneg_expMeasure
    rw [← hlaw j] at h
    exact ae_of_ae_map (hmeas j).aemeasurable h
  filter_upwards [ae_all_iff.2 hnn] with ω hω
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hJM)
    fun j _ _ => div_nonneg (hω j) (by positivity)

set_option maxHeartbeats 1600000 in
/-- **Lemma `lem:shortclock` (Short clock).** For `c, δ > 0` there is `n₀` such that for every `n ≥ n₀`, every
family of independent `E_j ~ Exp(1)` and every `J`, `ℙ(S_{1,J} ≤ c/log n) ≥ n^{-π²/(4c) - δ}`. -/
theorem short_clock {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (E : ℕ → Ω → ℝ),
      (∀ j, Measurable (E j)) → iIndepFun E P → (∀ j, P.map (E j) = expMeasure 1) → ∀ J : ℕ,
        (n : ℝ) ^ (-(π ^ 2 / (4 * c)) - δ) ≤ P.real {ω | clock E 1 J ω ≤ c / log n} := by
  -- The tilt parameter `c' = c/(1+κ)`.
  set κ := min 1 (2 * c * δ / (3 * π ^ 2)) with hκ
  have hκ0 : 0 < κ := lt_min one_pos (by positivity)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκ2 : κ ≤ 2 * c * δ / (3 * π ^ 2) := min_le_right _ _
  set c' := c / (1 + κ) with hc'
  have hc'0 : 0 < c' := by positivity
  have hc'c : c' < c := by rw [hc', div_lt_iff₀ (by linarith)]; nlinarith
  have hexpo : π ^ 2 * c / (4 * c' ^ 2) ≤ π ^ 2 / (4 * c) + δ / 2 := by
    have h1 : π ^ 2 * c / (4 * c' ^ 2) = π ^ 2 * (1 + κ) ^ 2 / (4 * c) := by
      rw [hc']; field_simp
    have h2 : (1 + κ) ^ 2 ≤ 1 + 2 * c * δ / π ^ 2 := by
      have : 3 * κ ≤ 2 * c * δ / π ^ 2 := by
        have := hκ2; rw [le_div_iff₀ (by positivity)] at this ⊢; nlinarith
      nlinarith
    rw [h1, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h2 (sq_nonneg π)
    have hpi : 0 < π ^ 2 := by positivity
    field_simp at this ⊢
    nlinarith
  -- The threshold.
  set ℓ₀ := max 1 (max (6 / δ) (8 * c' ^ 3 / (π ^ 2 * (c - c') ^ 2))) with hℓ₀
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, ℓ₀ ≤ log n₀ := by
    obtain ⟨m, hm⟩ := exists_nat_gt (exp ℓ₀)
    exact ⟨m, by rw [← log_exp ℓ₀]; exact log_le_log (exp_pos _) hm.le⟩
  refine ⟨n₀, fun n hn Ω _ P E hmeas hind hlaw J => ?_⟩
  have hP : IsProbabilityMeasure P := hind.isProbabilityMeasure
  set ℓ := log n with hℓdef
  have hn0pos : (0 : ℝ) < n₀ := by
    by_contra h
    have : (n₀ : ℝ) = 0 := by have := Nat.cast_nonneg (α := ℝ) n₀; linarith
    rw [this, log_zero] at hn₀
    linarith [le_max_left 1 (max (6 / δ) (8 * c' ^ 3 / (π ^ 2 * (c - c') ^ 2)))]
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le hn0pos (by exact_mod_cast hn)
  have hℓ : ℓ₀ ≤ ℓ := le_trans hn₀ (log_le_log hn0pos (by exact_mod_cast hn))
  have hℓ1 : 1 ≤ ℓ := le_trans (le_max_left _ _) hℓ
  have hℓpos : 0 < ℓ := by linarith
  have hℓδ : 6 / δ ≤ ℓ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hℓ
  have hℓV : 8 * c' ^ 3 / (π ^ 2 * (c - c') ^ 2) ≤ ℓ :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hℓ
  -- The tilt `√s = πℓ/(2c')`.
  set t := π * ℓ / (2 * c') with ht
  have ht0 : 0 < t := by positivity
  set s := t ^ 2 with hs
  have hs0 : 0 < s := by positivity
  have hsqrt : √s = t := sqrt_sq ht0.le
  have hmean0 : π / (2 * √s) = c' / ℓ := by rw [hsqrt, ht]; field_simp
  -- The comparison clock `S_{1,M}`.
  set M := max J 1 + ⌈s⌉₊ with hM
  have hM1 : 1 ≤ M := le_trans (le_max_right J 1) (Nat.le_add_right _ _)
  have hJM : J ≤ M := le_trans (le_max_left J 1) (Nat.le_add_right _ _)
  have hMs : s ≤ M := by
    have : (⌈s⌉₊ : ℝ) ≤ M := by
      rw [hM]; push_cast
      have := le_max_right (J : ℝ) 1
      linarith
    exact (Nat.le_ceil s).trans this
  set S := clock E 1 M
  set m := clockCgf1 1 M (-s) with hm
  set V := clockCgf2 1 M (-s) with hV
  set Z := mgf S P (-s) with hZ
  set r := (c - c') / ℓ with hr
  have hr0 : 0 < r := by rw [hr]; exact div_pos (by linarith) hℓpos
  have hmsum : m = ∑ j ∈ Finset.Ico 1 M, (((j : ℝ) ^ 2 + s))⁻¹ := by
    rw [hm, clockCgf1]; simp [sub_neg_eq_add]
  have hVsum : V = ∑ j ∈ Finset.Ico 1 M, ((((j : ℝ) ^ 2 + s)) ^ 2)⁻¹ := by
    rw [hV, clockCgf2]; simp [sub_neg_eq_add]
  have hmle : m ≤ c' / ℓ := by rw [hmsum, ← hmean0]; exact sum_f_le hs0 M
  have hmge : c' / ℓ - 2 / s ≤ m := by
    have h := sum_f_ge hs0 hM1
    rw [hmean0] at h
    have : 1 / (M : ℝ) ≤ 1 / s := one_div_le_one_div_of_le hs0 hMs
    have h2 : 2 / s = 1 / s + 1 / s := by ring
    rw [hmsum]; linarith
  have hVle : V ≤ m / s := by
    rw [hVsum, hmsum, div_eq_inv_mul, ← one_div]; exact sum_f2_le hs0 M
  -- The three factors of `clock_window`.
  have hwin := clock_window E hmeas hind hlaw le_rfl M hs0.le hr0
  have hX : exp (s * (2 * c' - c) / ℓ - 2) ≤ exp (s * (m - r)) := by
    apply exp_le_exp.2
    have : s * (c' / ℓ - 2 / s - r) ≤ s * (m - r) := mul_le_mul_of_nonneg_left (by linarith) hs0.le
    have h2 : s * (c' / ℓ - 2 / s - r) = s * (2 * c' - c) / ℓ - 2 := by
      rw [hr]; field_simp; ring
    linarith
  have hZge : exp (-(π * t)) ≤ Z := by
    have h := clock_transform E hmeas hind hlaw 1 M hs0.le
    have hZ' : Z = ∫ ω, exp (-s * clock E 1 M ω) ∂P := rfl
    rw [hZ', h, ← hsqrt]
    exact prod_inv_ge hs0 M
  have hW : 1 / 2 ≤ 1 - V / r ^ 2 := by
    have hV2 : V / r ^ 2 ≤ 4 * c' ^ 3 / (π ^ 2 * ℓ * (c - c') ^ 2) := by
      have hVc : V ≤ c' / ℓ / s := hVle.trans (div_le_div_of_nonneg_right hmle hs0.le)
      calc V / r ^ 2 ≤ c' / ℓ / s / r ^ 2 := div_le_div_of_nonneg_right hVc (by positivity)
        _ = 4 * c' ^ 3 / (π ^ 2 * ℓ * (c - c') ^ 2) := by
          rw [hs, ht, hr]
          have : c - c' ≠ 0 := by linarith
          field_simp
          ring
    have hhalf : 4 * c' ^ 3 / (π ^ 2 * ℓ * (c - c') ^ 2) ≤ 1 / 2 := by
      have hcc : 0 < c - c' := by linarith
      rw [div_le_iff₀ (by positivity)]
      have := hℓV
      rw [div_le_iff₀ (by positivity)] at this
      nlinarith [sq_nonneg π, pow_pos hcc 2]
    linarith
  -- The window lies below the deadline.
  have hsub : {ω | |S ω - m| < r} ⊆ {ω | S ω ≤ c / ℓ} := by
    intro ω hω
    have h := (abs_lt.1 (show |S ω - m| < r from hω)).2
    show S ω ≤ c / ℓ
    have : m + r ≤ c / ℓ := by
      rw [hr]
      calc m + (c - c') / ℓ ≤ c' / ℓ + (c - c') / ℓ := by linarith
        _ = c / ℓ := by field_simp; ring
    linarith
  -- From `S_{1,M}` to `S_{1,J}`.
  have hmono : P.real {ω | S ω ≤ c / ℓ} ≤ P.real {ω | clock E 1 J ω ≤ c / ℓ} := by
    rw [measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [clock_mono_ae E hlaw hmeas hJM] with ω hω h
    exact le_trans hω h
  -- Collect.
  have hexp_t : -(π * t) + s * (2 * c' - c) / ℓ = -(π ^ 2 * c * ℓ / (4 * c' ^ 2)) := by
    have := tilt_exponent (c := c) hc'0 hℓpos ht
    rw [hs]; linarith
  have hfinal : (n : ℝ) ^ (-(π ^ 2 / (4 * c)) - δ)
      ≤ exp (s * (2 * c' - c) / ℓ - 2) * exp (-(π * t)) * (1 / 2) := by
    rw [rpow_def_of_pos hnpos, ← hℓdef]
    have hlog2 : log 2 < 1 := by have := log_two_lt_d9; norm_num at this ⊢; linarith
    have h3 : 3 ≤ δ * ℓ / 2 := by rw [div_le_iff₀ hδ] at hℓδ; linarith
    have hrhs : exp (s * (2 * c' - c) / ℓ - 2) * exp (-(π * t)) * (1 / 2)
        = exp (-(π ^ 2 * c * ℓ / (4 * c' ^ 2)) - 2 - log 2) := by
      rw [← exp_add, show (1 : ℝ) / 2 = exp (-log 2) by rw [exp_neg, exp_log two_pos, one_div],
        ← exp_add]
      congr 1; linarith
    rw [hrhs, exp_le_exp]
    have : π ^ 2 * c * ℓ / (4 * c' ^ 2) ≤ (π ^ 2 / (4 * c) + δ / 2) * ℓ := by
      rw [show π ^ 2 * c * ℓ / (4 * c' ^ 2) = π ^ 2 * c / (4 * c' ^ 2) * ℓ by ring]
      exact mul_le_mul_of_nonneg_right hexpo hℓpos.le
    have hexpand : ℓ * (-(π ^ 2 / (4 * c)) - δ) = -((π ^ 2 / (4 * c) + δ / 2) * ℓ) - δ * ℓ / 2 := by ring
    rw [hexpand]
    linarith
  calc (n : ℝ) ^ (-(π ^ 2 / (4 * c)) - δ)
      ≤ exp (s * (2 * c' - c) / ℓ - 2) * exp (-(π * t)) * (1 / 2) := hfinal
    _ ≤ exp (s * (m - r)) * Z * (1 - V / r ^ 2) := by
        apply mul_le_mul (mul_le_mul hX hZge (exp_pos _).le (exp_pos _).le) hW (by norm_num)
        exact mul_nonneg (exp_pos _).le (le_trans (exp_pos _).le hZge)
    _ ≤ P.real {ω | |S ω - m| < r} := hwin
    _ ≤ P.real {ω | S ω ≤ c / ℓ} := measureReal_mono hsub
    _ ≤ P.real {ω | clock E 1 J ω ≤ c / ℓ} := hmono

end ReportFacts
