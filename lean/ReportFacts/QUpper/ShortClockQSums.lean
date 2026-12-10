import ReportFacts.GeneralQ

/-!
# Sums of the power-`q` clock against integrals

For an integer `q ≥ 2` and `s > 0`, with `I = π/(q·sin(π/q))`:

* `prodq_inv_ge`: `∏_{j=1}^{M-1} (1 + s/j^q)⁻¹ ≥ exp(-q·I·s^{1/q})`;
* `sumq_f_le`: `∑_{j=1}^{M-1} 1/(j^q + s) ≤ s^{1/q-1}·I`;
* `sumq_f_ge`: `∑_{j=1}^{M-1} 1/(j^q + s) ≥ s^{1/q-1}·I - 1/s - 1/M` for `M ≥ 1`;
* `sumq_f2_le`: `∑ 1/(j^q + s)² ≤ (1/s)·∑ 1/(j^q + s)`.

The integrals are `∫₀^∞ log(1 + s/x^q) dx = q·I·s^{1/q}` and `∫₀^∞ dx/(x^q + s) = s^{1/q-1}·I`
(`GeneralQ.lean`); each sum is compared with its integral one unit interval at a time.
-/

open Real MeasureTheory Set

namespace ReportFacts.QUpper

/-- A decreasing nonnegative function on `(0, ∞)`: `∑_{j=1}^{M-1} f(j) ≤ ∫₀^∞ f`. -/
lemma sum_Ico_le_integral_Ioi {f : ℝ → ℝ} (hanti : AntitoneOn f (Ioi 0))
    (hnn : ∀ x, 0 < x → 0 ≤ f x) (hint : IntegrableOn f (Ioi 0)) (M : ℕ) :
    ∑ j ∈ Finset.Ico 1 M, f j ≤ ∫ x in Ioi (0 : ℝ), f x := by
  have hII : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b := fun a b ha hab =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      (hint.mono_set fun x hx => lt_of_le_of_lt ha hx.1)
  have key : ∀ N : ℕ, ∑ j ∈ Finset.Ico 1 (N + 1), f j ≤ ∫ x in (0 : ℝ)..N, f x := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Ico_succ_top (by omega)]
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := (N : ℝ))
        (hII 0 N le_rfl hN) (hII N _ hN (by push_cast; linarith))]
      have hstep : f ((N + 1 : ℕ) : ℝ) ≤ ∫ x in (N : ℝ)..((N + 1 : ℕ) : ℝ), f x := by
        rw [intervalIntegral.integral_of_le (by push_cast; linarith)]
        have h := setIntegral_mono_on (integrableOn_const (μ := volume) (s := Ioc (N : ℝ) (N + 1 : ℕ))
            (C := f ((N + 1 : ℕ) : ℝ)) (by simp))
          (hint.mono_set fun x hx => lt_of_le_of_lt hN hx.1) measurableSet_Ioc
          (fun x hx => hanti (lt_of_le_of_lt hN hx.1) (mem_Ioi.2 (by positivity)) hx.2)
        rw [setIntegral_const] at h
        simpa [Measure.real, Real.volume_Ioc] using h
      linarith
  have hmono : ∀ N : ℕ, ∫ x in (0 : ℝ)..N, f x ≤ ∫ x in Ioi (0 : ℝ), f x := by
    intro N
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
    exact setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioi hnn)
      (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
  rcases M with _ | N
  · simp only [Finset.Ico_eq_empty_of_le (Nat.zero_le 1), Finset.sum_empty]
    exact setIntegral_nonneg measurableSet_Ioi hnn
  · exact (key N).trans (hmono N)

/-- A decreasing function on `(0, ∞)`: `∑_{j=1}^{M-1} f(j) ≥ ∫_1^M f` for `M ≥ 1`. -/
lemma integral_le_sum_Ico {f : ℝ → ℝ} (hanti : AntitoneOn f (Ioi 0)) (hint : IntegrableOn f (Ioi 0))
    (N : ℕ) : ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), f x ≤ ∑ j ∈ Finset.Ico 1 (N + 1), f j := by
  have hII : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b := fun a b ha hab =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      (hint.mono_set fun x hx => lt_of_le_of_lt ha hx.1)
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Ico_succ_top (by omega)]
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := ((N + 1 : ℕ) : ℝ))
      (hII 1 _ zero_le_one (by push_cast; linarith)) (hII _ _ (by positivity) (by push_cast; linarith))]
    have hstep : ∫ x in ((N + 1 : ℕ) : ℝ)..((N + 1 + 1 : ℕ) : ℝ), f x ≤ f ((N + 1 : ℕ) : ℝ) := by
      rw [intervalIntegral.integral_of_le (by push_cast; linarith)]
      have h := setIntegral_mono_on
          (hint.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by positivity))))
          (integrableOn_const (μ := volume) (s := Ioc ((N + 1 : ℕ) : ℝ) (N + 1 + 1 : ℕ))
            (C := f ((N + 1 : ℕ) : ℝ)) (by simp)) measurableSet_Ioc
          (fun x hx => hanti (mem_Ioi.2 (by positivity))
            (mem_Ioi.2 (lt_trans (by positivity) hx.1)) hx.1.le)
      rw [setIntegral_const] at h
      simpa [Measure.real, Real.volume_Ioc] using h
    linarith

variable {q : ℕ}

/-- `∫₀^∞ dx/(x^q + s) = s^{1/q-1}·I` with natural power `x^q`. -/
lemma integral_inv_pow_add (hq : 2 ≤ q) {s : ℝ} (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), (x ^ q + s)⁻¹ = s ^ (1 / (q : ℝ) - 1) * (π / (q * sin (π / q))) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have h := integral_one_div_rpow_add hq1 hs
  simp only [rpow_natCast, one_div] at h ⊢
  exact h

/-- `∫₀^∞ log(1 + s/x^q) dx = q·I·s^{1/q}` with natural power `x^q`. -/
lemma integral_log_pow (hq : 2 ≤ q) {s : ℝ} (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), log (1 + s / x ^ q) = q * (π / (q * sin (π / q))) * s ^ (1 / (q : ℝ)) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have h := integral_log_one_add_div_rpow hq1 hs
  simp only [rpow_natCast] at h
  exact h

lemma Iq_pos (hq : 2 ≤ q) : 0 < π / (q * sin (π / q)) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hsin : 0 < sin (π / q) := sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self pi_pos hq1)
  have : (0 : ℝ) < q := by linarith
  positivity

/-- `∏_{j=1}^{M-1} (1 + s/j^q)⁻¹ ≥ exp(-q·I·s^{1/q})`. -/
theorem prodq_inv_ge (hq : 2 ≤ q) {s : ℝ} (hs : 0 < s) (M : ℕ) :
    exp (-((q : ℝ) * (π / (q * sin (π / q))) * s ^ (1 / (q : ℝ))))
      ≤ ∏ j ∈ Finset.Ico 1 M, (1 + s / (j : ℝ) ^ q)⁻¹ := by
  have hprod : ∏ j ∈ Finset.Ico 1 M, (1 + s / (j : ℝ) ^ q)⁻¹
      = exp (-∑ j ∈ Finset.Ico 1 M, log (1 + s / (j : ℝ) ^ q)) := by
    rw [← Finset.sum_neg_distrib, exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [exp_neg, exp_log (by positivity)]
  rw [hprod, exp_le_exp, neg_le_neg_iff, ← integral_log_pow hq hs]
  have hq0 : 0 < q := by omega
  have hval := integral_log_pow hq hs
  have hpos : 0 < (q : ℝ) * (π / (q * sin (π / q))) * s ^ (1 / (q : ℝ)) := by
    have := Iq_pos hq; positivity
  refine sum_Ico_le_integral_Ioi (f := fun x => log (1 + s / x ^ q)) ?_ ?_ ?_ M
  · intro x hx y hy hxy
    have hx : (0 : ℝ) < x := hx
    apply log_le_log (by have : (0 : ℝ) < y := hy; positivity)
    gcongr
  · intro x hx
    exact log_nonneg (by have : 0 ≤ s / x ^ q := by positivity
                         linarith)
  · exact Integrable.of_integral_ne_zero (by rw [hval]; exact hpos.ne')

lemma inv_pow_add_antitoneOn {s : ℝ} (hs : 0 < s) : AntitoneOn (fun x : ℝ => (x ^ q + s)⁻¹) (Ioi 0) := by
  intro x hx y hy hxy
  have hx : (0 : ℝ) < x := hx
  simp only
  apply inv_anti₀ (by positivity)
  gcongr

lemma inv_pow_add_integrableOn (hq : 2 ≤ q) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => (x ^ q + s)⁻¹) (Ioi 0) := by
  have hpos : 0 < s ^ (1 / (q : ℝ) - 1) * (π / (q * sin (π / q))) := by
    have := Iq_pos hq; positivity
  exact Integrable.of_integral_ne_zero (by rw [integral_inv_pow_add hq hs]; exact hpos.ne')

/-- **Upper bound on the tilted mean.** `∑_{j=1}^{M-1} 1/(j^q + s) ≤ s^{1/q-1}·I`. -/
theorem sumq_f_le (hq : 2 ≤ q) {s : ℝ} (hs : 0 < s) (M : ℕ) :
    ∑ j ∈ Finset.Ico 1 M, ((j : ℝ) ^ q + s)⁻¹ ≤ s ^ (1 / (q : ℝ) - 1) * (π / (q * sin (π / q))) := by
  rw [← integral_inv_pow_add hq hs]
  exact sum_Ico_le_integral_Ioi (f := fun x : ℝ => (x ^ q + s)⁻¹) (inv_pow_add_antitoneOn hs)
    (fun x hx => by positivity) (inv_pow_add_integrableOn hq hs) M

/-- **Lower bound on the tilted mean.** For `M ≥ 1`,
`∑_{j=1}^{M-1} 1/(j^q + s) ≥ s^{1/q-1}·I - 1/s - 1/M`. -/
theorem sumq_f_ge (hq : 2 ≤ q) {s : ℝ} (hs : 0 < s) {M : ℕ} (hM : 1 ≤ M) :
    s ^ (1 / (q : ℝ) - 1) * (π / (q * sin (π / q))) - 1 / s - 1 / (M : ℝ)
      ≤ ∑ j ∈ Finset.Ico 1 M, ((j : ℝ) ^ q + s)⁻¹ := by
  set f : ℝ → ℝ := fun x => (x ^ q + s)⁻¹ with hf
  have hint := inv_pow_add_integrableOn hq hs
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hsplit : ∫ x in Ioi (0 : ℝ), f x = (∫ x in Ioc 0 (1 : ℝ), f x) + (∫ x in Ioc (1 : ℝ) M, f x)
      + ∫ x in Ioi (M : ℝ), f x := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one)),
      ← Ioc_union_Ioi_eq_Ioi hM1,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set fun x hx => lt_trans one_pos hx.1)
        (hint.mono_set (Ioi_subset_Ioi (zero_le_one.trans hM1))), add_assoc]
  have hzero : ∫ x in Ioc 0 (1 : ℝ), f x ≤ 1 / s := by
    have h := setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self)
      (integrableOn_const (μ := volume) (s := Ioc (0 : ℝ) 1) (C := s⁻¹) (by simp)) measurableSet_Ioc
      (fun x hx => by
        have : (0 : ℝ) < x := hx.1
        exact inv_anti₀ hs (by have : 0 ≤ x ^ q := by positivity
                               linarith))
    rw [setIntegral_const] at h
    simpa [Measure.real, Real.volume_Ioc] using h
  have hmid : ∫ x in Ioc (1 : ℝ) M, f x ≤ ∑ j ∈ Finset.Ico 1 M, f j := by
    obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
    rw [← intervalIntegral.integral_of_le hM1]
    exact integral_le_sum_Ico (inv_pow_add_antitoneOn hs) hint N
  have htail : ∫ x in Ioi (M : ℝ), f x ≤ 1 / (M : ℝ) := by
    have hpow : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Ioi (M : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hM0
    calc ∫ x in Ioi (M : ℝ), f x ≤ ∫ x in Ioi (M : ℝ), x ^ (-2 : ℝ) := by
          refine setIntegral_mono_on (hint.mono_set (Ioi_subset_Ioi hM0.le)) hpow measurableSet_Ioi
            fun x hx => ?_
          have hx1 : 1 ≤ x := hM1.trans (le_of_lt hx)
          have hx0 : 0 < x := by linarith
          rw [rpow_neg hx0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
          simp only [hf]
          apply inv_anti₀ (by positivity)
          have : x ^ 2 ≤ x ^ q := pow_le_pow_right₀ hx1 hq
          linarith
      _ = 1 / (M : ℝ) := by
          rw [integral_Ioi_rpow_of_lt (by norm_num) hM0]
          norm_num [rpow_neg_one]
  have hval := integral_inv_pow_add hq hs
  simp only [hf] at hsplit hmid hzero htail
  linarith

/-- **Tilted variance against the mean.** `∑ 1/(j^q + s)² ≤ (1/s)·∑ 1/(j^q + s)`. -/
theorem sumq_f2_le {s : ℝ} (hs : 0 < s) (M : ℕ) :
    ∑ j ∈ Finset.Ico 1 M, (((j : ℝ) ^ q + s) ^ 2)⁻¹
      ≤ (1 / s) * ∑ j ∈ Finset.Ico 1 M, ((j : ℝ) ^ q + s)⁻¹ := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : s ≤ (j : ℝ) ^ q + s := by have : (0 : ℝ) ≤ (j : ℝ) ^ q := by positivity
                                      linarith
  rw [← one_div, ← one_div, div_mul_div_comm, one_mul, sq]
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hj (by positivity))

end ReportFacts.QUpper
