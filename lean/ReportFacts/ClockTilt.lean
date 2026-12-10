import ReportFacts.ClockTransform

/-!
# The tilted clock

For the finite clock `S = S_{k,L} = ∑_{j=k}^{L-1} E_j/j²` with independent `E_j ~ Exp(1)` and `k ≥ 1`:

* `clock_mgf`: `𝔼[e^{tS}] = ∏_j (1 - t/j²)⁻¹` for `t < 1`;
* `clock_tilt_moments`: under the tilt by `e^{-sS}` the clock has mean `m = ∑_j 1/(j²+s)` and variance
  `V = ∑_j 1/(j²+s)²`, written as weighted integrals: `∫ S e^{-sS} = m·Z` and `∫ (S-m)² e^{-sS} = V·Z`,
  with `Z = 𝔼[e^{-sS}]`;
* `clock_window`: Chebyshev under the tilt and the change of measure back, in one inequality:
  `ℙ(|S - m| < r) ≥ e^{s(m-r)}·Z·(1 - V/r²)`.

These are the probabilistic steps of the proof of Lemma `lem:shortclock`. The report writes them with the tilted
law `ℚ`; here `ℚ` appears only through integrals against `e^{-sS} dℙ`.
-/

open Real MeasureTheory ProbabilityTheory Set Filter Topology

namespace ReportFacts

/-- The moment generating function of `Exp(1)`: `∫ e^{tx} d Exp(1)(x) = 1/(1-t)` for `t < 1`. -/
lemma integral_exp_mul_expMeasure {t : ℝ} (ht : t < 1) :
    ∫ x, exp (t * x) ∂(expMeasure 1) = (1 - t)⁻¹ := by
  have hmeas : Measurable (gammaPDF 1 1) :=
    ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal 1 1)
  rw [expMeasure, gammaMeasure, integral_withDensity_eq_integral_toReal_smul hmeas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hcongr : (fun x : ℝ => (gammaPDF 1 1 x).toReal • exp (t * x))
      = (Ici (0 : ℝ)).indicator (fun x => x ^ ((1 : ℝ) - 1) * exp (-((1 - t) * x))) := by
    funext x
    by_cases hx : 0 ≤ x
    · rw [indicator_of_mem (show x ∈ Ici 0 from hx), gammaPDF_of_nonneg hx,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      simp only [one_rpow, Gamma_one, div_one, sub_self, rpow_zero, mul_one, one_mul]
      rw [← exp_add]; ring_nf
    · rw [indicator_of_notMem (show x ∉ Ici 0 from hx), gammaPDF_of_neg (not_le.mp hx)]
      simp
  rw [hcongr, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_rpow_mul_exp_neg_mul_Ioi one_pos (by linarith), rpow_one, Gamma_one, mul_one,
    one_div]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Moment generating function of the clock.** For `k ≥ 1` and `t < 1`,
`𝔼[e^{t S_{k,L}}] = ∏_{j=k}^{L-1} (1 - t/j²)⁻¹`. -/
theorem clock_mgf (E : ℕ → Ω → ℝ) (hmeas : ∀ j, Measurable (E j))
    (hind : iIndepFun E P) (hlaw : ∀ j, P.map (E j) = expMeasure 1) {k : ℕ} (hk : 1 ≤ k) (L : ℕ)
    {t : ℝ} (ht : t < 1) :
    mgf (clock E k L) P t = ∏ j ∈ Finset.Ico k L, (1 - t / (j : ℝ) ^ 2)⁻¹ := by
  set X : ℕ → Ω → ℝ := fun j => (fun x => x / (j : ℝ) ^ 2) ∘ E j with hX
  have hXind : iIndepFun X P := hind.comp _ fun j => by fun_prop
  have hXmeas : ∀ j, Measurable (X j) := fun j => by simp only [hX]; fun_prop
  have hclock : clock E k L = ∑ j ∈ Finset.Ico k L, X j := by
    funext ω; simp [clock, hX, Finset.sum_apply]
  rw [hclock, hXind.mgf_sum hXmeas (Finset.Ico k L)]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast le_trans hk (Finset.mem_Ico.1 hj).1
  have htj : t / (j : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  rw [← integral_exp_mul_expMeasure htj, ← hlaw j, mgf,
    integral_map (hmeas j).aemeasurable (by fun_prop)]
  congr 1
  funext ω
  simp only [hX, Function.comp_apply]
  ring_nf

/-- The explicit cumulant function `G(t) = ∑_j -log(1 - t/j²)`. -/
noncomputable def clockCgf (k L : ℕ) (t : ℝ) : ℝ := ∑ j ∈ Finset.Ico k L, -log (1 - t / (j : ℝ) ^ 2)

/-- Its first derivative, `G'(t) = ∑_j 1/(j² - t)`. -/
noncomputable def clockCgf1 (k L : ℕ) (t : ℝ) : ℝ := ∑ j ∈ Finset.Ico k L, ((j : ℝ) ^ 2 - t)⁻¹

/-- Its second derivative, `G''(t) = ∑_j 1/(j² - t)²`. -/
noncomputable def clockCgf2 (k L : ℕ) (t : ℝ) : ℝ := ∑ j ∈ Finset.Ico k L, (((j : ℝ) ^ 2 - t) ^ 2)⁻¹

lemma hasDerivAt_clockCgf {k : ℕ} (hk : 1 ≤ k) (L : ℕ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (clockCgf k L) (clockCgf1 k L t) t := by
  unfold clockCgf clockCgf1
  refine HasDerivAt.fun_sum fun j hj => ?_
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast le_trans hk (Finset.mem_Ico.1 hj).1
  have hpos : 0 < (j : ℝ) ^ 2 - t := by nlinarith
  have hpos' : 0 < 1 - t / (j : ℝ) ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]; linarith
  have h : HasDerivAt (fun y => -log (1 - y / (j : ℝ) ^ 2)) _ t :=
    ((((hasDerivAt_id t).div_const ((j : ℝ) ^ 2)).const_sub 1).log hpos'.ne').neg
  refine h.congr_deriv ?_
  simp only [id]
  field_simp

lemma hasDerivAt_clockCgf1 {k : ℕ} (hk : 1 ≤ k) (L : ℕ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (clockCgf1 k L) (clockCgf2 k L t) t := by
  unfold clockCgf1 clockCgf2
  refine HasDerivAt.fun_sum fun j hj => ?_
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast le_trans hk (Finset.mem_Ico.1 hj).1
  have hpos : 0 < (j : ℝ) ^ 2 - t := by nlinarith
  have h : HasDerivAt (fun y => ((j : ℝ) ^ 2 - y)⁻¹) _ t :=
    ((hasDerivAt_id t).const_sub ((j : ℝ) ^ 2)).inv hpos.ne'
  refine h.congr_deriv ?_
  simp only [id]
  field_simp

variable (E : ℕ → Ω → ℝ) (hmeas : ∀ j, Measurable (E j))
    (hind : iIndepFun E P) (hlaw : ∀ j, P.map (E j) = expMeasure 1)

include hmeas hind hlaw in
lemma clock_integrableExp {k : ℕ} (hk : 1 ≤ k) (L : ℕ) {t : ℝ} (ht : t < 1) :
    t ∈ integrableExpSet (clock E k L) P := by
  have hpos : 0 < mgf (clock E k L) P t := by
    rw [clock_mgf E hmeas hind hlaw hk L ht]
    refine Finset.prod_pos fun j hj => ?_
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast le_trans hk (Finset.mem_Ico.1 hj).1
    have : t / (j : ℝ) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
    exact inv_pos.2 (by linarith)
  exact Integrable.of_integral_ne_zero hpos.ne'

include hmeas hind hlaw in
lemma clock_cgf_eq {k : ℕ} (hk : 1 ≤ k) (L : ℕ) {t : ℝ} (ht : t < 1) :
    cgf (clock E k L) P t = clockCgf k L t := by
  rw [cgf, clock_mgf E hmeas hind hlaw hk L ht, log_prod]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [log_inv]
  · intro j hj
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast le_trans hk (Finset.mem_Ico.1 hj).1
    have : t / (j : ℝ) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
    exact inv_ne_zero (by linarith)

include hmeas hind hlaw in
lemma clock_interior {k : ℕ} (hk : 1 ≤ k) (L : ℕ) {t : ℝ} (ht : t < 1) :
    t ∈ interior (integrableExpSet (clock E k L) P) :=
  interior_mono (fun _ hu => clock_integrableExp E hmeas hind hlaw hk L hu)
    (by rw [interior_Iio]; exact ht)

include hmeas hind hlaw in
lemma clock_deriv_cgf {k : ℕ} (hk : 1 ≤ k) (L : ℕ) {t : ℝ} (ht : t < 1) :
    deriv (cgf (clock E k L) P) t = clockCgf1 k L t := by
  have heq : cgf (clock E k L) P =ᶠ[𝓝 t] clockCgf k L := by
    filter_upwards [Iio_mem_nhds ht] with u hu using clock_cgf_eq E hmeas hind hlaw hk L hu
  rw [heq.deriv_eq]
  exact (hasDerivAt_clockCgf hk L ht).deriv

include hmeas hind hlaw in
lemma clock_deriv2_cgf {k : ℕ} (hk : 1 ≤ k) (L : ℕ) {t : ℝ} (ht : t < 1) :
    iteratedDeriv 2 (cgf (clock E k L) P) t = clockCgf2 k L t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have heq : deriv (cgf (clock E k L) P) =ᶠ[𝓝 t] clockCgf1 k L := by
    filter_upwards [Iio_mem_nhds ht] with u hu using clock_deriv_cgf E hmeas hind hlaw hk L hu
  rw [heq.deriv_eq]
  exact (hasDerivAt_clockCgf1 hk L ht).deriv

include hmeas hind hlaw in
/-- **Tilted variance of the clock.** With `Z = 𝔼[e^{-sS}]`, `m = ∑ 1/(j²+s)` and `V = ∑ 1/(j²+s)²`,
`∫ (S - m)² e^{-sS} dℙ = V·Z` for `s ≥ 0`. -/
theorem clock_tilt_variance {k : ℕ} (hk : 1 ≤ k) (L : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ ω, (clock E k L ω - clockCgf1 k L (-s)) ^ 2 * exp (-s * clock E k L ω) ∂P
      = clockCgf2 k L (-s) * mgf (clock E k L) P (-s) := by
  have ht : -s < 1 := by linarith
  have h := iteratedDeriv_two_cgf_eq_integral (clock_interior E hmeas hind hlaw hk L ht)
  rw [clock_deriv2_cgf E hmeas hind hlaw hk L ht, clock_deriv_cgf E hmeas hind hlaw hk L ht] at h
  have hZ : 0 < mgf (clock E k L) P (-s) :=
    mgf_pos' (hind.isProbabilityMeasure.ne_zero) (clock_integrableExp E hmeas hind hlaw hk L ht)
  rw [h, div_mul_cancel₀ _ hZ.ne']

include hmeas hind hlaw in
/-- **Chebyshev under the tilt, and the change of measure back.** With `m`, `V`, `Z` as in
`clock_tilt_variance` and `r > 0`, `ℙ(|S - m| < r) ≥ e^{s(m-r)}·Z·(1 - V/r²)`. -/
theorem clock_window {k : ℕ} (hk : 1 ≤ k) (L : ℕ) {s : ℝ} (hs : 0 ≤ s) {r : ℝ} (hr : 0 < r) :
    exp (s * (clockCgf1 k L (-s) - r)) * mgf (clock E k L) P (-s) * (1 - clockCgf2 k L (-s) / r ^ 2)
      ≤ P.real {ω | |clock E k L ω - clockCgf1 k L (-s)| < r} := by
  have hP : IsProbabilityMeasure P := hind.isProbabilityMeasure
  set S := clock E k L with hSdef
  set m := clockCgf1 k L (-s)
  set V := clockCgf2 k L (-s)
  set Z := mgf S P (-s) with hZdef
  set A := {ω | |S ω - m| < r} with hAdef
  have ht : -s < 1 := by linarith
  have hint := clock_interior E hmeas hind hlaw hk L ht
  have hSmeas : Measurable S := by
    rw [hSdef]; unfold clock; fun_prop
  have hAmeas : MeasurableSet A := measurableSet_lt (by fun_prop) measurable_const
  have hexp : Integrable (fun ω => exp (-s * S ω)) P := clock_integrableExp E hmeas hind hlaw hk L ht
  have hw : Integrable (fun ω => (S ω - m) ^ 2 * exp (-s * S ω)) P := by
    have h2 := integrable_pow_mul_exp_of_mem_interior_integrableExpSet hint 2
    have h1 := integrable_pow_mul_exp_of_mem_interior_integrableExpSet hint 1
    have h0 := integrable_pow_mul_exp_of_mem_interior_integrableExpSet hint 0
    have := (h2.sub (h1.const_mul (2 * m))).add (h0.const_mul (m ^ 2))
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hvar := clock_tilt_variance E hmeas hind hlaw hk L hs
  -- Split `Z` over `A` and its complement.
  have hsplit : Z = ∫ ω in A, exp (-s * S ω) ∂P + ∫ ω in Aᶜ, exp (-s * S ω) ∂P := by
    rw [integral_add_compl hAmeas hexp]; rfl
  -- On `A`, `e^{-sS} ≤ e^{-s(m-r)}`.
  have hin : ∫ ω in A, exp (-s * S ω) ∂P ≤ exp (-s * (m - r)) * P.real A := by
    have : ∫ ω in A, exp (-s * S ω) ∂P ≤ ∫ ω in A, exp (-s * (m - r)) ∂P := by
      refine setIntegral_mono_on hexp.integrableOn (integrable_const _).integrableOn hAmeas
        fun ω hω => exp_le_exp.2 ?_
      have hω' : |S ω - m| < r := hω
      have : m - r < S ω := by
        have := (abs_lt.1 hω').1; linarith
      nlinarith
    rw [setIntegral_const, smul_eq_mul, mul_comm] at this
    exact this
  -- Off `A`, `e^{-sS} ≤ (S-m)²/r²·e^{-sS}`.
  have hout : ∫ ω in Aᶜ, exp (-s * S ω) ∂P ≤ V * Z / r ^ 2 := by
    have h1 : ∫ ω in Aᶜ, exp (-s * S ω) ∂P
        ≤ ∫ ω in Aᶜ, (S ω - m) ^ 2 * exp (-s * S ω) / r ^ 2 ∂P := by
      refine setIntegral_mono_on hexp.integrableOn (hw.div_const _).integrableOn hAmeas.compl
        fun ω hω => ?_
      have hge : r ≤ |S ω - m| := not_lt.1 hω
      have hsq : r ^ 2 ≤ (S ω - m) ^ 2 := by
        rw [← sq_abs (S ω - m)]; exact pow_le_pow_left₀ hr.le hge 2
      rw [le_div_iff₀ (by positivity)]
      nlinarith [exp_pos (-s * S ω)]
    have h2 : ∫ ω in Aᶜ, (S ω - m) ^ 2 * exp (-s * S ω) / r ^ 2 ∂P
        ≤ ∫ ω, (S ω - m) ^ 2 * exp (-s * S ω) / r ^ 2 ∂P :=
      setIntegral_le_integral (hw.div_const _) (Filter.Eventually.of_forall fun ω => by positivity)
    have hvar' : ∫ ω, (S ω - m) ^ 2 * exp (-s * S ω) ∂P = V * Z := hvar
    have h3 : ∫ ω, (S ω - m) ^ 2 * exp (-s * S ω) / r ^ 2 ∂P = V * Z / r ^ 2 := by
      rw [integral_div, hvar']
    exact h1.trans (h2.trans h3.le)
  -- Combine.
  have hZ : 0 < Z := mgf_pos' hP.ne_zero hexp
  have hkey : Z * (1 - V / r ^ 2) ≤ exp (-s * (m - r)) * P.real A := by
    have : Z * (1 - V / r ^ 2) = Z - V * Z / r ^ 2 := by ring
    linarith
  calc exp (s * (m - r)) * Z * (1 - V / r ^ 2)
      = exp (s * (m - r)) * (Z * (1 - V / r ^ 2)) := by ring
    _ ≤ exp (s * (m - r)) * (exp (-s * (m - r)) * P.real A) :=
        mul_le_mul_of_nonneg_left hkey (exp_pos _).le
    _ = P.real A := by
        rw [← mul_assoc, ← exp_add]; simp

end ReportFacts
