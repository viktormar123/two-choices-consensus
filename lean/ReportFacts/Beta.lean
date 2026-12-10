import ReportFacts.Constants

/-!
# The beta integral `I_q = ∫₀^∞ dy/(1+y^q) = π/(q·sin(π/q))` (proof of Proposition `prop:qlower`)

Mathlib has Euler's reflection formula `Γ(a)Γ(1-a) = π/sin(πa)` (`Real.Gamma_mul_Gamma_one_sub`)
and the Gamma integral `∫₀^∞ t^{a-1} e^{-rt} dt = r^{-a} Γ(a)` (`Real.integral_rpow_mul_exp_neg_mul_Ioi`),
but not the integral `∫₀^∞ u^{a-1}/(1+u) du`. We derive it:

1. `1/(1+u) = ∫₀^∞ e^{-(1+u)s} ds`, so by Tonelli
   `∫₀^∞ u^{a-1}/(1+u) du = ∫₀^∞ e^{-s} ∫₀^∞ u^{a-1} e^{-su} du ds = Γ(a) ∫₀^∞ e^{-s} s^{-a} ds = Γ(a)Γ(1-a)`.
2. The substitution `u = y^q` with `a = 1/q` turns this into `q·I_q`.
-/

open Real MeasureTheory Set

namespace ReportFacts

/-- A nonnegative function on `(0,∞)` with a positive Bochner integral `c` has Lebesgue integral `c`. -/
lemma lintegral_eq_of_integral {f : ℝ → ℝ} {c : ℝ} (hnn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x)
    (hval : ∫ x in Ioi (0 : ℝ), f x = c) (hc : 0 < c) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (f x) = ENNReal.ofReal c := by
  have hint : IntegrableOn f (Ioi 0) := Integrable.of_integral_ne_zero (by rw [hval]; exact hc.ne')
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioi hnn)]

/-- The kernel `u^{a-1} e^{-(1+u)s}` used for Tonelli. -/
noncomputable def kernel (a u s : ℝ) : ℝ := u ^ (a - 1) * exp (-((1 + u) * s))

lemma kernel_nonneg (a : ℝ) {u : ℝ} (hu : 0 < u) (s : ℝ) : 0 ≤ kernel a u s :=
  mul_nonneg (rpow_nonneg hu.le _) (exp_pos _).le

/-- Integrating the kernel in `s`: `u^{a-1}/(1+u)`. -/
lemma integral_kernel_s (a : ℝ) {u : ℝ} (hu : 0 < u) :
    ∫ s in Ioi (0 : ℝ), kernel a u s = u ^ (a - 1) / (1 + u) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 1) one_pos (by linarith : (0 : ℝ) < 1 + u)
  simp only [sub_self, rpow_zero, one_mul, rpow_one, Gamma_one, mul_one] at h
  simp only [kernel]
  rw [integral_const_mul, h]
  field_simp

/-- Integrating the kernel in `u`: `e^{-s}·s^{-a}·Γ(a)`, written as `Γ(a)·s^{(1-a)-1}·e^{-1·s}`. -/
lemma integral_kernel_u {a : ℝ} (ha : 0 < a) {s : ℝ} (hs : 0 < s) :
    ∫ u in Ioi (0 : ℝ), kernel a u s = Gamma a * (s ^ ((1 - a) - 1) * exp (-(1 * s))) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi ha hs
  have hcongr : EqOn (fun u => kernel a u s) (fun u => exp (-s) * (u ^ (a - 1) * exp (-(s * u))))
      (Ioi 0) := by
    intro u _
    simp only [kernel]
    rw [show -((1 + u) * s) = -s + -(s * u) by ring, exp_add]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, h]
  rw [div_rpow zero_le_one hs.le, one_rpow, show (1 - a) - 1 = -a by ring, rpow_neg hs.le, one_mul]
  ring

/-- `∫₀^∞ u^{a-1}/(1+u) du = Γ(a)·Γ(1-a)` for `0 < a < 1`. -/
theorem integral_rpow_div_one_add {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∫ u in Ioi (0 : ℝ), u ^ (a - 1) / (1 + u) = Gamma a * Gamma (1 - a) := by
  have hc : 0 < Gamma a * Gamma (1 - a) :=
    mul_pos (Gamma_pos_of_pos ha) (Gamma_pos_of_pos (by linarith))
  have hnn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ u ^ (a - 1) / (1 + u) := fun u hu => by
    have : (0 : ℝ) < u := hu
    positivity
  have hmeas : Measurable (Function.uncurry (kernel a)) := by
    unfold kernel Function.uncurry; fun_prop
  -- The Lebesgue integral of `u^{a-1}/(1+u)` equals `Γ(a)Γ(1-a)`.
  have hlin : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (a - 1) / (1 + u))
      = ENNReal.ofReal (Gamma a * Gamma (1 - a)) := by
    calc ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (a - 1) / (1 + u))
        = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (kernel a u s) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
          have hu : (0 : ℝ) < u := hu
          exact (lintegral_eq_of_integral (fun s _ => kernel_nonneg a hu s)
            (integral_kernel_s a hu) (by positivity)).symm
      _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (kernel a u s) :=
          lintegral_lintegral_swap (ENNReal.measurable_ofReal.comp hmeas).aemeasurable
      _ = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Gamma a * (s ^ ((1 - a) - 1) * exp (-(1 * s)))) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
          have hs : (0 : ℝ) < s := hs
          exact lintegral_eq_of_integral (fun u hu => kernel_nonneg a hu s)
            (integral_kernel_u ha hs) (by have := Gamma_pos_of_pos ha; positivity)
      _ = ENNReal.ofReal (Gamma a * Gamma (1 - a)) := by
          refine lintegral_eq_of_integral (fun s hs => ?_) ?_ hc
          · have hs : (0 : ℝ) < s := hs
            have := Gamma_pos_of_pos ha
            positivity
          · rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi (by linarith) one_pos]
            simp
  rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi hnn)
    (by fun_prop : Measurable fun u : ℝ => u ^ (a - 1) / (1 + u)).aestronglyMeasurable, hlin, ENNReal.toReal_ofReal hc.le]

/-- **Proof of Proposition `prop:qlower`.** For real `q > 1`,
`I_q = ∫₀^∞ dy/(1+y^q) = π/(q·sin(π/q))`. -/
theorem beta_integral {q : ℝ} (hq : 1 < q) :
    ∫ y in Ioi (0 : ℝ), 1 / (1 + y ^ q) = π / (q * sin (π / q)) := by
  have hq0 : 0 < q := by linarith
  have ha : 0 < 1 / q := by positivity
  have ha1 : 1 / q < 1 := by rw [div_lt_one hq0]; exact hq
  have hsub := integral_comp_rpow_Ioi (fun u => u ^ (1 / q - 1) / (1 + u)) hq0.ne'
  rw [integral_rpow_div_one_add ha ha1, Gamma_mul_Gamma_one_sub] at hsub
  have hcongr : EqOn (fun x => (|q| * x ^ (q - 1)) • (fun u => u ^ (1 / q - 1) / (1 + u)) (x ^ q))
      (fun x => q * (1 / (1 + x ^ q))) (Ioi 0) := by
    intro x hx
    have hx : (0 : ℝ) < x := hx
    simp only [smul_eq_mul, abs_of_pos hq0]
    rw [← rpow_mul hx.le, mul_sub, mul_one, mul_one_div_cancel hq0.ne', mul_assoc, ← mul_div_assoc,
      ← rpow_add hx, show q - 1 + (1 - q) = 0 by ring, rpow_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul] at hsub
  rw [show π * (1 / q) = π / q by ring] at hsub
  field_simp
  rw [mul_comm] at hsub
  field_simp at hsub ⊢
  linarith

/-- The same for natural `q ≥ 2`, as in the report. -/
theorem beta_integral_nat {q : ℕ} (hq : 2 ≤ q) :
    ∫ y in Ioi (0 : ℝ), 1 / (1 + y ^ q) = π / (q * sin (π / q)) := by
  have h := beta_integral (q := (q : ℝ)) (by exact_mod_cast hq)
  simpa only [rpow_natCast] using h

/-- **Proof of Proposition `prop:qlower`.** `𝒞_q = (q-1)^{q-1}·I_q^q`. -/
theorem C_eq_beta {q : ℕ} (hq : 2 ≤ q) :
    C q = ((q : ℝ) - 1) ^ (q - 1) * (∫ y in Ioi (0 : ℝ), 1 / (1 + y ^ q)) ^ q := by
  rw [beta_integral_nat hq, C]

end ReportFacts
