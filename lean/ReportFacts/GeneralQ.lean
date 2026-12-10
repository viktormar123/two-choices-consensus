import ReportFacts.Beta

/-!
# The general-`q` integral of the proof of Proposition `prop:qlower`

For real `q > 1` and `s > 0`,
`∫₀^∞ log(1 + s/x^q) dx = q·I_q·s^{1/q}` with `I_q = π/(q·sin(π/q))`.

The report integrates by parts. Here we write `log(1 + s/x^q) = ∫₀^s dt/(x^q + t)`, swap the integrals
(Tonelli) and use `∫₀^∞ dx/(x^q + t) = t^{1/q - 1}·I_q`, which is the beta integral after `x = t^{1/q}·y`.
-/

open Real MeasureTheory Set

namespace ReportFacts

/-- A nonnegative function on a measurable set with a positive Bochner integral `c` has Lebesgue
integral `c`. -/
lemma lintegral_eq_of_integral' {S : Set ℝ} (hS : MeasurableSet S) {f : ℝ → ℝ} {c : ℝ}
    (hnn : ∀ x ∈ S, 0 ≤ f x) (hval : ∫ x in S, f x = c) (hc : 0 < c) :
    ∫⁻ x in S, ENNReal.ofReal (f x) = ENNReal.ofReal c := by
  have hint : IntegrableOn f S := Integrable.of_integral_ne_zero (by rw [hval]; exact hc.ne')
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem hS hnn)]

/-- `log(1 + s/x^q) = ∫₀^s dt/(x^q + t)` for `x > 0`. -/
lemma log_eq_integral {q s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    ∫ t in Ioc 0 s, 1 / (x ^ q + t) = log (1 + s / x ^ q) := by
  have hxq : 0 < x ^ q := rpow_pos_of_pos hx q
  rw [← intervalIntegral.integral_of_le hs.le]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => log (x ^ q + t))]
  · simp only [add_zero]
    rw [← log_div (by positivity) hxq.ne']
    congr 1
    field_simp
  · intro t ht
    rw [uIcc_of_le hs.le] at ht
    have : 0 < x ^ q + t := by linarith [ht.1]
    exact ((hasDerivAt_id t).const_add (x ^ q)).log this.ne'
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hs.le]
    refine ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id) fun t ht => ?_
    have : 0 < x ^ q + t := by linarith [ht.1]
    exact this.ne'

/-- `∫₀^∞ dx/(x^q + t) = t^{1/q - 1}·I_q` for `q > 1` and `t > 0`. -/
lemma integral_one_div_rpow_add {q t : ℝ} (hq : 1 < q) (ht : 0 < t) :
    ∫ x in Ioi (0 : ℝ), 1 / (x ^ q + t) = t ^ (1 / q - 1) * (π / (q * sin (π / q))) := by
  have hq0 : 0 < q := by linarith
  set b := t ^ (1 / q) with hb
  have hb0 : 0 < b := rpow_pos_of_pos ht _
  have hbq : b ^ q = t := by rw [hb, ← rpow_mul ht.le, one_div_mul_cancel hq0.ne', rpow_one]
  have hsub := integral_comp_mul_left_Ioi (fun x => 1 / (x ^ q + t)) 0 hb0
  simp only [mul_zero, smul_eq_mul] at hsub
  have hcongr : EqOn (fun y => 1 / ((b * y) ^ q + t)) (fun y => t⁻¹ * (1 / (1 + y ^ q))) (Ioi 0) := by
    intro y hy
    have hy : (0 : ℝ) < y := hy
    simp only
    rw [mul_rpow hb0.le hy.le, hbq]
    field_simp
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, beta_integral hq] at hsub
  have hbt : t ^ (1 / q - 1) = b * t⁻¹ := by
    rw [rpow_sub ht, rpow_one, hb, div_eq_mul_inv]
  rw [hbt]
  have : ∫ x in Ioi (0 : ℝ), 1 / (x ^ q + t) = b * (t⁻¹ * (π / (q * sin (π / q)))) := by
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ hb0.ne', one_mul]
  rw [this]; ring

/-- **Proof of Proposition `prop:qlower`.** For real `q > 1` and `s > 0`,
`∫₀^∞ log(1 + s/x^q) dx = q·I_q·s^{1/q}` with `I_q = π/(q·sin(π/q))`. -/
theorem integral_log_one_add_div_rpow {q s : ℝ} (hq : 1 < q) (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), log (1 + s / x ^ q) = q * (π / (q * sin (π / q))) * s ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  set I := π / (q * sin (π / q)) with hI
  have hIpos : 0 < I := by
    have hsin : 0 < sin (π / q) := sin_pos_of_pos_of_lt_pi (by positivity)
      (div_lt_self pi_pos hq)
    positivity
  have hc : 0 < q * I * s ^ (1 / q) := by positivity
  have hnn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ log (1 + s / x ^ q) := fun x hx => by
    have : (0 : ℝ) < x := hx
    exact log_nonneg (by have : 0 ≤ s / x ^ q := by positivity
                         linarith)
  have hmeas : Measurable (Function.uncurry fun (x t : ℝ) => 1 / (x ^ q + t)) := by
    unfold Function.uncurry; fun_prop
  have hlin : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (log (1 + s / x ^ q))
      = ENNReal.ofReal (q * I * s ^ (1 / q)) := by
    calc ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (log (1 + s / x ^ q))
        = ∫⁻ x in Ioi (0 : ℝ), ∫⁻ t in Ioc 0 s, ENNReal.ofReal (1 / (x ^ q + t)) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
          have hx : (0 : ℝ) < x := hx
          have hpos : 0 < log (1 + s / x ^ q) :=
            log_pos (by have : 0 < s / x ^ q := by positivity
                        linarith)
          exact (lintegral_eq_of_integral' measurableSet_Ioc
            (fun t ht => by have := ht.1; positivity) (log_eq_integral hs hx) hpos).symm
      _ = ∫⁻ t in Ioc 0 s, ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (1 / (x ^ q + t)) :=
          lintegral_lintegral_swap (ENNReal.measurable_ofReal.comp hmeas).aemeasurable
      _ = ∫⁻ t in Ioc 0 s, ENNReal.ofReal (t ^ (1 / q - 1) * I) := by
          refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
          have ht : (0 : ℝ) < t := ht.1
          exact lintegral_eq_of_integral' measurableSet_Ioi
            (fun x hx => by have : (0 : ℝ) < x := hx; positivity)
            (integral_one_div_rpow_add hq ht) (by positivity)
      _ = ENNReal.ofReal (q * I * s ^ (1 / q)) := by
          refine lintegral_eq_of_integral' measurableSet_Ioc
            (fun t ht => by have := ht.1; positivity) ?_ hc
          rw [integral_mul_const, ← intervalIntegral.integral_of_le hs.le,
            integral_rpow (Or.inl (by have : 0 < 1 / q := by positivity
                                      linarith))]
          rw [show 1 / q - 1 + 1 = 1 / q by ring, zero_rpow (by positivity : (1 : ℝ) / q ≠ 0),
            sub_zero]
          field_simp
  rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi hnn)
    (by fun_prop : Measurable fun x : ℝ => log (1 + s / x ^ q)).aestronglyMeasurable, hlin,
    ENNReal.toReal_ofReal hc.le]

end ReportFacts
