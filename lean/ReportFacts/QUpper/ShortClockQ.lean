import ReportFacts.QUpper.ShortClockQTilt
import ReportFacts.QUpper.ShortClockQSums
import ReportFacts.Constants

/-!
# Lemma `lem:shortclock` at power `q`

For an integer `q ≥ 2`, independent `E_j ~ Exp(1)` and the clock `S^{(q)}_{1,J} = ∑_{j=1}^{J-1} E_j/j^q`:
for `c, δ > 0` there is `n₀` such that for `n ≥ n₀` and every `J`,
`ℙ(S^{(q)}_{1,J} ≤ c/(log n)^{q-1}) ≥ n^{-(𝒞_q/c)^{1/(q-1)} - δ}`.

The proof is that of `short_clock` (`ShortClockLower.lean`). Tilt the finite clock `S^{(q)}_{1,M}` by
`e^{-sS}` with `s^{1/q} = (I/c')^{1/(q-1)}·log n`, where `I = π/(q·sin(π/q))` and `c' < c` is close to `c`.
Then `𝔼[e^{-sS}] ≥ e^{-q·I·s^{1/q}}`, the tilted mean is `c'/(log n)^{q-1} - O(1/s)`, the tilted variance is
at most the mean over `s`, and Chebyshev with the change of measure gives the bound. The exponent tends to
`(𝒞_q/c)^{1/(q-1)}` as `c' → c` (`phi_eq`, and continuity).
-/

open Real MeasureTheory ProbabilityTheory Set Filter

namespace ReportFacts.QUpper

lemma rpow_natSub_one (x : ℝ) {q : ℕ} (hq : 1 ≤ q) : x ^ ((q : ℝ) - 1) = x ^ (q - 1) := by
  rw [show (q : ℝ) - 1 = ((q - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hq]; simp, rpow_natCast]

/-- The exponent at `c' = c`: `(I/c)^{1/(q-1)}·I·(q-1) = (𝒞_q/c)^{1/(q-1)}` with `I = π/(q·sin(π/q))`. -/
lemma phi_eq {q : ℕ} (hq : 2 ≤ q) {c : ℝ} (hc : 0 < c) :
    (π / (q * sin (π / q)) / c) ^ (1 / ((q : ℝ) - 1)) * (π / (q * sin (π / q))) * ((q : ℝ) - 1)
      = (C q / c) ^ (1 / ((q : ℝ) - 1)) := by
  have hq1 : 1 ≤ q := by omega
  have hQ1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hp0 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  set I := π / (q * sin (π / q)) with hI
  have hI0 : 0 < I := Iq_pos hq
  have hIq : I ^ q = I ^ (q - 1) * I := by rw [← pow_succ, Nat.sub_add_cancel hq1]
  have hC : C q / c = (((q : ℝ) - 1) * I) ^ ((q : ℝ) - 1) * (I / c) := by
    unfold C
    rw [← hI, hIq, rpow_natSub_one _ hq1, mul_pow]
    ring
  rw [hC, mul_rpow (by positivity) (by positivity), one_div, rpow_rpow_inv (by positivity) hp0.ne']
  ring

set_option maxHeartbeats 2000000 in
/-- **Lemma `lem:shortclock` at power `q` (Short clock).** For an integer `q ≥ 2` and `c, δ > 0` there is `n₀`
such that for every `n ≥ n₀`, every family of independent `E_j ~ Exp(1)` and every `J`,
`ℙ(S^{(q)}_{1,J} ≤ c/(log n)^{q-1}) ≥ n^{-(𝒞_q/c)^{1/(q-1)} - δ}`. -/
theorem short_clock_q {q : ℕ} (hq : 2 ≤ q) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (E : ℕ → Ω → ℝ),
      (∀ j, Measurable (E j)) → iIndepFun E P → (∀ j, P.map (E j) = expMeasure 1) → ∀ J : ℕ,
        (n : ℝ) ^ (-((C q / c) ^ (1 / ((q : ℝ) - 1))) - δ)
          ≤ P.real {ω | clockq q E 1 J ω ≤ c / log n ^ (q - 1)} := by
  have hq1 : 1 ≤ q := by omega
  have hQ1 : (1 : ℝ) < q := by exact_mod_cast hq
  set I := π / (q * sin (π / q)) with hI
  have hI0 : 0 < I := Iq_pos hq
  set p := 1 / ((q : ℝ) - 1) with hp
  set K := (C q / c) ^ p with hK
  -- The exponent as a function of the tilt parameter `c'`.
  set φ : ℝ → ℝ := fun x => (I / x) ^ p * I * ((q : ℝ) - 2 + c / x) with hφ
  have hφc : φ c = K := by
    simp only [hφ, div_self hc.ne']
    rw [hK, ← phi_eq hq hc]; ring
  have hφcont : ContinuousAt φ c :=
    (((continuousAt_const.div continuousAt_id hc.ne').rpow_const
      (Or.inl (div_pos hI0 hc).ne')).mul continuousAt_const).mul
      (continuousAt_const.add (continuousAt_const.div continuousAt_id hc.ne'))
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.1 hφcont (δ / 2) (half_pos hδ)
  set c' := c - min (ε / 2) (c / 2) with hc'
  have hmin0 : 0 < min (ε / 2) (c / 2) := lt_min (half_pos hε) (half_pos hc)
  have hc'0 : 0 < c' := by have := min_le_right (ε / 2) (c / 2); linarith
  have hc'c : c' < c := by linarith
  have hcc : 0 < c - c' := by linarith
  have hφc' : φ c' ≤ K + δ / 2 := by
    have h := hball (x := c') (by
      rw [Real.dist_eq, hc', show c - min (ε / 2) (c / 2) - c = -min (ε / 2) (c / 2) by ring,
        abs_neg, abs_of_pos hmin0]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))
    rw [Real.dist_eq, hφc] at h
    linarith [le_abs_self (φ c' - K)]
  set A := (I / c') ^ p with hA
  have hA0 : 0 < A := rpow_pos_of_pos (div_pos hI0 hc'0) _
  have hAq1 : A ^ (q - 1) = I / c' := by
    rw [← rpow_natSub_one A hq1, hA, hp, one_div,
      rpow_inv_rpow (div_pos hI0 hc'0).le (by linarith)]
  set B := A ^ q with hB
  have hB0 : 0 < B := by positivity
  -- The threshold.
  set ℓ₀ := max 1 (max (6 / δ) (2 * c' / (B * (c - c') ^ 2))) with hℓ₀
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
    linarith [le_max_left 1 (max (6 / δ) (2 * c' / (B * (c - c') ^ 2)))]
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le hn0pos (by exact_mod_cast hn)
  have hℓ : ℓ₀ ≤ ℓ := le_trans hn₀ (log_le_log hn0pos (by exact_mod_cast hn))
  have hℓ1 : 1 ≤ ℓ := le_trans (le_max_left _ _) hℓ
  have hℓpos : 0 < ℓ := by linarith
  have hℓδ : 6 / δ ≤ ℓ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hℓ
  have hℓV : 2 * c' / (B * (c - c') ^ 2) ≤ ℓ :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hℓ
  set Lq := ℓ ^ (q - 1) with hLq
  have hLq0 : 0 < Lq := by positivity
  -- The tilt `s^{1/q} = σ = (I/c')^{1/(q-1)}·ℓ`.
  set σ := A * ℓ with hσ
  have hσ0 : 0 < σ := by positivity
  set s := σ ^ q with hs
  have hs0 : 0 < s := by positivity
  have hsroot : s ^ (1 / (q : ℝ)) = σ := by
    rw [hs, ← rpow_natCast, one_div, rpow_rpow_inv hσ0.le (by positivity)]
  have hσq : σ ^ q = σ ^ (q - 1) * σ := by rw [← pow_succ, Nat.sub_add_cancel hq1]
  have hsσ : s = σ * (I / c') * Lq := by
    rw [hs, hσq, hσ, mul_pow, hAq1]; ring
  have hsB : s = B * ℓ * Lq := by
    have hℓq : ℓ ^ q = ℓ ^ (q - 1) * ℓ := by rw [← pow_succ, Nat.sub_add_cancel hq1]
    rw [hs, hσ, mul_pow, hℓq]; ring
  have hmu : s ^ (1 / (q : ℝ) - 1) * I = c' / Lq := by
    rw [rpow_sub hs0, rpow_one, hsroot, hsσ]
    field_simp
  -- The comparison clock `S^{(q)}_{1,M}`.
  set M := max J 1 + ⌈s⌉₊ with hM
  have hM1 : 1 ≤ M := le_trans (le_max_right J 1) (Nat.le_add_right _ _)
  have hJM : J ≤ M := le_trans (le_max_left J 1) (Nat.le_add_right _ _)
  have hMs : s ≤ M := by
    have : (⌈s⌉₊ : ℝ) ≤ M := by
      rw [hM]; push_cast
      have := le_max_right (J : ℝ) 1
      linarith
    exact (Nat.le_ceil s).trans this
  set w : ℕ → ℝ := fun j => (j : ℝ) ^ q with hw
  have hw1 : ∀ j ∈ Finset.Ico 1 M, 1 ≤ w j := fun j hj =>
    one_le_pow₀ (by exact_mod_cast (Finset.mem_Ico.1 hj).1)
  set S := wclock w E 1 M with hSdef
  set m := wCgf1 w 1 M (-s) with hm
  set V := wCgf2 w 1 M (-s) with hV
  set Z := mgf S P (-s) with hZ
  set r := (c - c') / Lq with hr
  have hr0 : 0 < r := div_pos hcc hLq0
  have hmsum : m = ∑ j ∈ Finset.Ico 1 M, ((j : ℝ) ^ q + s)⁻¹ := by
    rw [hm, wCgf1]; simp [hw, sub_neg_eq_add]
  have hVsum : V = ∑ j ∈ Finset.Ico 1 M, (((j : ℝ) ^ q + s) ^ 2)⁻¹ := by
    rw [hV, wCgf2]; simp [hw, sub_neg_eq_add]
  have hmle : m ≤ c' / Lq := by rw [hmsum, ← hmu]; exact sumq_f_le hq hs0 M
  have hmge : c' / Lq - 2 / s ≤ m := by
    have h := sumq_f_ge hq hs0 hM1
    rw [hmu] at h
    have : 1 / (M : ℝ) ≤ 1 / s := one_div_le_one_div_of_le hs0 hMs
    have h2 : 2 / s = 1 / s + 1 / s := by ring
    rw [hmsum]; linarith
  have hVle : V ≤ m / s := by
    rw [hVsum, hmsum, div_eq_inv_mul, ← one_div]; exact sumq_f2_le hs0 M
  -- The three factors of `wclock_window`.
  have hwin := wclock_window w E hmeas hind hlaw hw1 hs0.le hr0
  have hX : exp (s * (2 * c' - c) / Lq - 2) ≤ exp (s * (m - r)) := by
    apply exp_le_exp.2
    have : s * (c' / Lq - 2 / s - r) ≤ s * (m - r) :=
      mul_le_mul_of_nonneg_left (by linarith) hs0.le
    have h2 : s * (c' / Lq - 2 / s - r) = s * (2 * c' - c) / Lq - 2 := by
      rw [hr]; field_simp; ring
    linarith
  have hZge : exp (-((q : ℝ) * I * σ)) ≤ Z := by
    have h := wclock_mgf w E hmeas hind hlaw hw1 (show -s < 1 by linarith)
    rw [hZ, h, ← hsroot]
    refine (prodq_inv_ge hq hs0 M).trans (le_of_eq (Finset.prod_congr rfl fun j _ => ?_))
    simp [hw, neg_div, sub_neg_eq_add]
  have hW : 1 / 2 ≤ 1 - V / r ^ 2 := by
    have hV2 : V / r ^ 2 ≤ c' / (B * ℓ * (c - c') ^ 2) := by
      have hVc : V ≤ c' / Lq / s := hVle.trans (div_le_div_of_nonneg_right hmle hs0.le)
      calc V / r ^ 2 ≤ c' / Lq / s / r ^ 2 := div_le_div_of_nonneg_right hVc (by positivity)
        _ = c' / (B * ℓ * (c - c') ^ 2) := by
          rw [hsB, hr]
          field_simp
    have hhalf : c' / (B * ℓ * (c - c') ^ 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have := hℓV
      rw [div_le_iff₀ (by positivity)] at this
      nlinarith
    linarith
  -- The window lies below the deadline.
  have hsub : {ω | |S ω - m| < r} ⊆ {ω | S ω ≤ c / Lq} := by
    intro ω hω
    have h := (abs_lt.1 (show |S ω - m| < r from hω)).2
    show S ω ≤ c / Lq
    have : m + r ≤ c / Lq := by
      rw [hr]
      calc m + (c - c') / Lq ≤ c' / Lq + (c - c') / Lq := by linarith
        _ = c / Lq := by field_simp; ring
    linarith
  -- From `S^{(q)}_{1,M}` to `S^{(q)}_{1,J}`.
  have hmono : P.real {ω | S ω ≤ c / Lq} ≤ P.real {ω | clockq q E 1 J ω ≤ c / Lq} := by
    rw [measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [clockq_mono_ae q E hlaw hmeas hJM] with ω hω h
    exact le_trans hω h
  -- Collect.
  have hφA : φ c' = A * I * ((q : ℝ) - 2 + c / c') := rfl
  have hexp_t : -((q : ℝ) * I * σ) + s * (2 * c' - c) / Lq = -(φ c' * ℓ) := by
    rw [hφA, hsσ, hσ]
    field_simp
    ring
  have hfinal : (n : ℝ) ^ (-K - δ)
      ≤ exp (s * (2 * c' - c) / Lq - 2) * exp (-((q : ℝ) * I * σ)) * (1 / 2) := by
    rw [rpow_def_of_pos hnpos, ← hℓdef]
    have h3 : 3 ≤ δ * ℓ / 2 := by rw [div_le_iff₀ hδ] at hℓδ; linarith
    have hrhs : exp (s * (2 * c' - c) / Lq - 2) * exp (-((q : ℝ) * I * σ)) * (1 / 2)
        = exp (-(φ c' * ℓ) - 2 - log 2) := by
      rw [← exp_add, show (1 : ℝ) / 2 = exp (-log 2) by rw [exp_neg, exp_log two_pos, one_div],
        ← exp_add]
      congr 1; linarith
    rw [hrhs, exp_le_exp]
    have hlog2 : log 2 < 1 := by have := log_two_lt_d9; norm_num at this ⊢; linarith
    have : φ c' * ℓ ≤ (K + δ / 2) * ℓ := mul_le_mul_of_nonneg_right hφc' hℓpos.le
    nlinarith
  calc (n : ℝ) ^ (-K - δ)
      ≤ exp (s * (2 * c' - c) / Lq - 2) * exp (-((q : ℝ) * I * σ)) * (1 / 2) := hfinal
    _ ≤ exp (s * (m - r)) * Z * (1 - V / r ^ 2) := by
        apply mul_le_mul (mul_le_mul hX hZge (exp_pos _).le (exp_pos _).le) hW (by norm_num)
        exact mul_nonneg (exp_pos _).le (le_trans (exp_pos _).le hZge)
    _ ≤ P.real {ω | |S ω - m| < r} := hwin
    _ ≤ P.real {ω | S ω ≤ c / Lq} := measureReal_mono hsub
    _ ≤ P.real {ω | clockq q E 1 J ω ≤ c / Lq} := hmono

end ReportFacts.QUpper
