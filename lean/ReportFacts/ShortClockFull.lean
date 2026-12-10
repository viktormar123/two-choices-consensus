import ReportFacts.ShortClockLower
import Mathlib.Probability.HasLawExists

/-!
# Lemma `lem:shortclock` (Short clock) for the full clock `S`

The report defines the full clock `S := ∑_{j≥1} E_j/j²` for independent `E_j ~ Exp(1)`. We prove

* `fullClock_summable_ae`: the series converges almost surely (its terms are nonnegative and
  `𝔼[∑_j E_j/j²] ≤ 4·∑_j 1/j² < ∞`);
* `fullClock_eq_clock_add_tail`, `clock_le_fullClock_ae`: `S = S_{1,M} + ∑_{j≥M} E_j/j²` and `S_{1,J} ≤ S`
  almost surely;
* `short_clock_full`: **Lemma `lem:shortclock`** as the report states it, for `S` and for `S_{1,J}`;
* `exists_fullClock`: a probability space carrying the i.i.d. `Exp(1)` family exists, so the hypotheses are
  satisfiable.

The proof differs from the report's. The report tilts `S` itself. Here we apply the finite tilt
(`short_clock`, which follows the report's proof for `S_{1,M}`) with a slightly smaller deadline `c'/log n`,
and bound the tail `∑_{j≥M} E_j/j²` by Markov's inequality, choosing `M` so large (depending on `n`) that
the tail exceeds `(c-c')/log n` with probability at most half the finite bound.
-/

open Real MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace ReportFacts

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The full clock `S(ω) = ∑_{j≥1} E_j(ω)/j²` of the report (Section `sec:overview` and the clock display).
The `j = 0` term is `E_0/0 = 0` by Lean's convention, so the sum over all `j : ℕ` is the sum over `j ≥ 1`.
Where the series diverges, `tsum` is `0`; by `fullClock_summable_ae` this happens only on a null set. -/
noncomputable def fullClock (E : ℕ → Ω → ℝ) (ω : Ω) : ℝ := ∑' j : ℕ, E j ω / (j : ℝ) ^ 2

/-- `x ≤ 2·e^{x/2}` integrated against `Exp(1)`: the mean of `Exp(1)` is at most `4`. -/
lemma lintegral_ofReal_expMeasure_le : ∫⁻ x, ENNReal.ofReal x ∂(expMeasure 1) ≤ 4 := by
  have hint : Integrable (fun x : ℝ => exp ((1 / 2) * x)) (expMeasure 1) := by
    by_contra h
    have h1 := integral_undef h
    rw [integral_exp_mul_expMeasure (by norm_num)] at h1
    norm_num at h1
  have hval : ∫ x, 2 * exp ((1 / 2) * x) ∂(expMeasure 1) = 4 := by
    rw [integral_const_mul, integral_exp_mul_expMeasure (by norm_num)]; norm_num
  calc ∫⁻ x, ENNReal.ofReal x ∂(expMeasure 1)
      ≤ ∫⁻ x, ENNReal.ofReal (2 * exp ((1 / 2) * x)) ∂(expMeasure 1) := by
        refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
        have := add_one_le_exp ((1 / 2) * x)
        have := exp_pos ((1 / 2) * x)
        linarith
    _ = ENNReal.ofReal (∫ x, 2 * exp ((1 / 2) * x) ∂(expMeasure 1)) :=
        (ofReal_integral_eq_lintegral_ofReal (hint.const_mul 2)
          (Eventually.of_forall fun x => by positivity)).symm
    _ = 4 := by rw [hval]; norm_num

/-- Each term of the clock has mean at most `4/j²`. -/
lemma lintegral_term_le (E : ℕ → Ω → ℝ) (hmeas : ∀ j, Measurable (E j))
    (hlaw : ∀ j, P.map (E j) = expMeasure 1) (j : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (E j ω / (j : ℝ) ^ 2) ∂P ≤ 4 * ENNReal.ofReal (1 / (j : ℝ) ^ 2) := by
  have hrw : (fun ω => ENNReal.ofReal (E j ω / (j : ℝ) ^ 2))
      = fun ω => ENNReal.ofReal (1 / (j : ℝ) ^ 2) * ENNReal.ofReal (E j ω) := by
    funext ω
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [hrw, lintegral_const_mul _ (hmeas j).ennreal_ofReal, mul_comm]
  have h : ∫⁻ ω, ENNReal.ofReal (E j ω) ∂P ≤ 4 := by
    rw [← lintegral_map ENNReal.measurable_ofReal (hmeas j), hlaw j]
    exact lintegral_ofReal_expMeasure_le
  gcongr

/-- `∑_j 4/j² < ∞` in `ℝ≥0∞`. -/
lemma tsum_four_div_sq_ne_top : ∑' j : ℕ, 4 * ENNReal.ofReal (1 / (j : ℝ) ^ 2) ≠ ∞ := by
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
    (Real.summable_one_div_nat_pow.mpr one_lt_two)]
  exact ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top

/-- The mean of a tail `∑_{j≥M} E_j/j²` is at most `∑_{j≥M} 4/j²`. -/
lemma lintegral_tail_le (E : ℕ → Ω → ℝ) (hmeas : ∀ j, Measurable (E j))
    (hlaw : ∀ j, P.map (E j) = expMeasure 1) (M : ℕ) :
    ∫⁻ ω, ∑' j, ENNReal.ofReal (E (j + M) ω / ((j + M : ℕ) : ℝ) ^ 2) ∂P
      ≤ ∑' j, 4 * ENNReal.ofReal (1 / ((j + M : ℕ) : ℝ) ^ 2) := by
  rw [lintegral_tsum fun j => ((hmeas (j + M)).div_const _).ennreal_ofReal.aemeasurable]
  exact tsum_le_tsum fun j => lintegral_term_le E hmeas hlaw (j + M)

/-- Almost surely every `E_j` is nonnegative and `∑_j E_j/j²` is finite in `ℝ≥0∞`. -/
lemma good_ae (E : ℕ → Ω → ℝ) (hmeas : ∀ j, Measurable (E j))
    (hlaw : ∀ j, P.map (E j) = expMeasure 1) :
    ∀ᵐ ω ∂P, (∀ j, 0 ≤ E j ω) ∧ ∑' j, ENNReal.ofReal (E j ω / (j : ℝ) ^ 2) ≠ ∞ := by
  have hnn : ∀ j, ∀ᵐ ω ∂P, 0 ≤ E j ω := fun j => by
    have h := ae_nonneg_expMeasure
    rw [← hlaw j] at h
    exact ae_of_ae_map (hmeas j).aemeasurable h
  have hfin : ∀ᵐ ω ∂P, ∑' j, ENNReal.ofReal (E j ω / (j : ℝ) ^ 2) < ∞ := by
    refine ae_lt_top' (AEMeasurable.tsum fun j =>
      ((hmeas j).div_const _).ennreal_ofReal.aemeasurable) ?_
    rw [lintegral_tsum fun j => ((hmeas j).div_const _).ennreal_ofReal.aemeasurable]
    exact ne_top_of_le_ne_top tsum_four_div_sq_ne_top
      (tsum_le_tsum fun j => lintegral_term_le E hmeas hlaw j)
  filter_upwards [ae_all_iff.2 hnn, hfin] with ω h1 h2
  exact ⟨h1, h2.ne⟩

/-- **The full clock converges.** For `E_j ~ Exp(1)` (independence is not needed), the series
`S = ∑_{j≥1} E_j/j²` converges almost surely. -/
theorem fullClock_summable_ae (E : ℕ → Ω → ℝ) (hmeas : ∀ j, Measurable (E j))
    (hlaw : ∀ j, P.map (E j) = expMeasure 1) :
    ∀ᵐ ω ∂P, Summable (fun j : ℕ => E j ω / (j : ℝ) ^ 2) := by
  filter_upwards [good_ae E hmeas hlaw] with ω ⟨hnn, hfin⟩
  have h := ENNReal.summable_toReal hfin
  convert h using 2 with j
  rw [ENNReal.toReal_ofReal (div_nonneg (hnn j) (by positivity))]

omit [MeasurableSpace Ω] in
/-- On a summable path, `S = S_{1,M} + ∑_{j≥M} E_j/j²` for `M ≥ 1`. -/
lemma fullClock_eq_clock_add_tail (E : ℕ → Ω → ℝ) (ω : Ω)
    (hsum : Summable (fun j : ℕ => E j ω / (j : ℝ) ^ 2)) {M : ℕ} (hM : 1 ≤ M) :
    fullClock E ω = clock E 1 M ω + ∑' j, E (j + M) ω / ((j + M : ℕ) : ℝ) ^ 2 := by
  rw [fullClock, ← hsum.sum_add_tsum_nat_add M, clock, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  simp

/-- **`S_{1,J} ≤ S` almost surely**, the last sentence of the proof of Lemma `lem:shortclock`. -/
theorem clock_le_fullClock_ae (E : ℕ → Ω → ℝ) (hmeas : ∀ j, Measurable (E j))
    (hlaw : ∀ j, P.map (E j) = expMeasure 1) (J : ℕ) :
    ∀ᵐ ω ∂P, clock E 1 J ω ≤ fullClock E ω := by
  filter_upwards [good_ae E hmeas hlaw, fullClock_summable_ae E hmeas hlaw,
    clock_mono_ae E hlaw hmeas (le_max_left J 1)] with ω ⟨hnn, _⟩ hsum hmono
  rw [fullClock_eq_clock_add_tail E ω hsum (le_max_right J 1)]
  have : 0 ≤ ∑' j, E (j + max J 1) ω / ((j + max J 1 : ℕ) : ℝ) ^ 2 :=
    tsum_nonneg fun j => div_nonneg (hnn _) (by positivity)
  linarith

set_option maxHeartbeats 1600000 in
/-- **Lemma `lem:shortclock` (Short clock), for the full clock.** For `c, δ > 0` there is `n₀`, depending only on
`c` and `δ`, such that for every `n ≥ n₀` and every family of independent `E_j ~ Exp(1)`, the full clock
`S = ∑_{j≥1} E_j/j²` satisfies `ℙ(S ≤ c/log n) ≥ n^{-π²/(4c) - δ}`, and the same bound holds for `S_{1,J}`
for every `J` (the report states it for `J ≤ n`). -/
theorem short_clock_full {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (E : ℕ → Ω → ℝ),
      (∀ j, Measurable (E j)) → iIndepFun E P → (∀ j, P.map (E j) = expMeasure 1) →
        (n : ℝ) ^ (-(π ^ 2 / (4 * c)) - δ) ≤ P.real {ω | fullClock E ω ≤ c / log n} ∧
        ∀ J : ℕ, (n : ℝ) ^ (-(π ^ 2 / (4 * c)) - δ) ≤ P.real {ω | clock E 1 J ω ≤ c / log n} := by
  -- The smaller deadline `c'` with `π²/(4c') = π²/(4c) + δ/3`.
  set c' := 1 / (1 / c + 4 * δ / (3 * π ^ 2)) with hc'
  have hc'0 : 0 < c' := by positivity
  have hc'c : c' < c := by
    rw [hc', div_lt_iff₀ (by positivity)]
    have : 0 < c * (4 * δ / (3 * π ^ 2)) := by positivity
    rw [mul_add, mul_one_div_cancel hc.ne']; linarith
  have hexpo : π ^ 2 / (4 * c') = π ^ 2 / (4 * c) + δ / 3 := by
    rw [hc']; field_simp
  obtain ⟨n₁, hn₁⟩ := short_clock hc'0 (show 0 < δ / 3 by positivity)
  -- The threshold `log n ≥ max 1 (3/δ)`.
  set ℓ₀ := max 1 (3 / δ) with hℓ₀
  obtain ⟨n₂, hn₂⟩ : ∃ n₂ : ℕ, ℓ₀ ≤ log n₂ := by
    obtain ⟨m, hm⟩ := exists_nat_gt (exp ℓ₀)
    exact ⟨m, by rw [← log_exp ℓ₀]; exact log_le_log (exp_pos _) hm.le⟩
  refine ⟨max n₁ n₂, fun n hn Ω _ P E hmeas hind hlaw => ?_⟩
  have hP : IsProbabilityMeasure P := hind.isProbabilityMeasure
  set ℓ := log n with hℓdef
  have hn2pos : (0 : ℝ) < n₂ := by
    by_contra h
    have : (n₂ : ℝ) = 0 := by have := Nat.cast_nonneg (α := ℝ) n₂; linarith
    rw [this, log_zero] at hn₂
    linarith [le_max_left 1 (3 / δ)]
  have hnpos : (0 : ℝ) < n :=
    lt_of_lt_of_le hn2pos (by exact_mod_cast (le_max_right n₁ n₂).trans hn)
  have hℓ : ℓ₀ ≤ ℓ :=
    le_trans hn₂ (log_le_log hn2pos (by exact_mod_cast (le_max_right n₁ n₂).trans hn))
  have hℓ1 : 1 ≤ ℓ := le_trans (le_max_left _ _) hℓ
  have hℓpos : 0 < ℓ := by linarith
  have hℓδ : 3 / δ ≤ ℓ := le_trans (le_max_right _ _) hℓ
  -- The finite bound `p` at the deadline `c'/log n`, valid for every `J`.
  set p := (n : ℝ) ^ (-(π ^ 2 / (4 * c')) - δ / 3) with hp
  have hp0 : 0 < p := rpow_pos_of_pos hnpos _
  have hfin : ∀ J, p ≤ P.real {ω | clock E 1 J ω ≤ c' / ℓ} := fun J =>
    hn₁ n ((le_max_left n₁ n₂).trans hn) P E hmeas hind hlaw J
  -- The target is at most `p/2`.
  have htarget : (n : ℝ) ^ (-(π ^ 2 / (4 * c)) - δ) ≤ p / 2 := by
    have hsplit : (n : ℝ) ^ (-(π ^ 2 / (4 * c)) - δ) = p * (n : ℝ) ^ (-(δ / 3)) := by
      rw [hp, ← rpow_add hnpos, hexpo]; congr 1; ring
    have hsmall : (n : ℝ) ^ (-(δ / 3)) ≤ 1 / 2 := by
      rw [rpow_def_of_pos hnpos, ← hℓdef]
      have h1 : 1 ≤ δ / 3 * ℓ := by
        rw [div_le_iff₀ hδ] at hℓδ; linarith
      calc exp (ℓ * -(δ / 3)) ≤ exp (-1) := exp_le_exp.2 (by linarith)
        _ ≤ 1 / 2 := by
          have := exp_neg_one_lt_half; linarith
    rw [hsplit]
    calc p * (n : ℝ) ^ (-(δ / 3)) ≤ p * (1 / 2) := mul_le_mul_of_nonneg_left hsmall hp0.le
      _ = p / 2 := by ring
  -- The gap `r` between the two deadlines.
  set r := (c - c') / ℓ with hr
  have hr0 : 0 < r := div_pos (by linarith) hℓpos
  have hdead : c' / ℓ + r = c / ℓ := by rw [hr]; field_simp; ring
  -- Choose `M ≥ 1` with `∑_{j≥M} 4/j² ≤ (p/2)·r`.
  have htend := ENNReal.tendsto_sum_nat_add _ tsum_four_div_sq_ne_top
  have hev : ∀ᶠ M in atTop, ∑' j, 4 * ENNReal.ofReal (1 / ((j + M : ℕ) : ℝ) ^ 2)
      < ENNReal.ofReal (p / 2 * r) :=
    htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (by positivity)))
  obtain ⟨M, hMsmall, hM⟩ := (hev.and (eventually_ge_atTop 1)).exists
  -- Markov's inequality for the tail.
  set G : Ω → ℝ≥0∞ := fun ω => ∑' j, ENNReal.ofReal (E (j + M) ω / ((j + M : ℕ) : ℝ) ^ 2) with hG
  have hGmeas : AEMeasurable G P := AEMeasurable.tsum fun j =>
    ((hmeas (j + M)).div_const _).ennreal_ofReal.aemeasurable
  have hmarkov : P {ω | ENNReal.ofReal r ≤ G ω} ≤ ENNReal.ofReal (p / 2) := by
    refine (meas_ge_le_lintegral_div hGmeas (ENNReal.ofReal_pos.2 hr0).ne' ENNReal.ofReal_ne_top).trans ?_
    refine ENNReal.div_le_of_le_mul ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact (lintegral_tail_le E hmeas hlaw M).trans hMsmall.le
  -- Almost surely, `S_{1,M} ≤ c'/ℓ` and `G < r` force `S ≤ c/ℓ`.
  have hincl : {ω | clock E 1 M ω ≤ c' / ℓ}
      ≤ᵐ[P] ({ω | fullClock E ω ≤ c / ℓ} ∪ {ω | ENNReal.ofReal r ≤ G ω} : Set Ω) := by
    filter_upwards [good_ae E hmeas hlaw, fullClock_summable_ae E hmeas hlaw] with ω ⟨hnn, _⟩ hsum hω
    by_cases hGr : ENNReal.ofReal r ≤ G ω
    · exact Or.inr hGr
    · left
      push Not at hGr
      have hts : Summable fun j => E (j + M) ω / ((j + M : ℕ) : ℝ) ^ 2 :=
        (summable_nat_add_iff M).2 hsum
      have htnn : ∀ j, 0 ≤ E (j + M) ω / ((j + M : ℕ) : ℝ) ^ 2 :=
        fun j => div_nonneg (hnn _) (by positivity)
      have hGeq : G ω = ENNReal.ofReal (∑' j, E (j + M) ω / ((j + M : ℕ) : ℝ) ^ 2) :=
        (ENNReal.ofReal_tsum_of_nonneg htnn hts).symm
      rw [hGeq, ENNReal.ofReal_lt_ofReal_iff hr0] at hGr
      show fullClock E ω ≤ c / ℓ
      rw [fullClock_eq_clock_add_tail E ω hsum hM, ← hdead]
      have : clock E 1 M ω ≤ c' / ℓ := hω
      linarith
  have hS : p / 2 ≤ P.real {ω | fullClock E ω ≤ c / ℓ} := by
    have h1 : P {ω | clock E 1 M ω ≤ c' / ℓ}
        ≤ P {ω | fullClock E ω ≤ c / ℓ} + ENNReal.ofReal (p / 2) :=
      (measure_mono_ae hincl).trans ((measure_union_le _ _).trans (add_le_add_right hmarkov _))
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) h1
    rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at h2
    have h3 := hfin M
    rw [measureReal_def] at h3 ⊢
    linarith
  refine ⟨htarget.trans (by linarith), fun J => ?_⟩
  -- `S_{1,J} ≤ S` almost surely.
  calc (n : ℝ) ^ (-(π ^ 2 / (4 * c)) - δ) ≤ P.real {ω | fullClock E ω ≤ c / ℓ} :=
        htarget.trans (by linarith)
    _ ≤ P.real {ω | clock E 1 J ω ≤ c / ℓ} := by
        rw [measureReal_def, measureReal_def]
        refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
        filter_upwards [clock_le_fullClock_ae E hmeas hlaw J] with ω hω h
        exact le_trans hω h

/-- The hypotheses of `short_clock_full` are satisfiable: some probability space carries independent
`E_j ~ Exp(1)`, and on it the full clock converges almost surely. -/
theorem exists_fullClock :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (E : ℕ → Ω → ℝ),
      IsProbabilityMeasure P ∧ (∀ j, Measurable (E j)) ∧ iIndepFun E P ∧
      (∀ j, P.map (E j) = expMeasure 1) ∧ ∀ᵐ ω ∂P, Summable (fun j : ℕ => E j ω / (j : ℝ) ^ 2) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  obtain ⟨Ω, _, P, E, hmeas, hlaw, hind, hP⟩ := exists_iid ℕ (expMeasure 1)
  exact ⟨Ω, _, P, E, hP, hmeas, hind, fun j => (hlaw j).map_eq,
    fullClock_summable_ae E hmeas fun j => (hlaw j).map_eq⟩

end ReportFacts
