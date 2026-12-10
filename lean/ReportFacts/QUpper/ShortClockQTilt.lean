import ReportFacts.ShortClockLower

/-!
# The tilted clock with general weights

For weights `w_j ≥ 1` and independent `E_j ~ Exp(1)`, the weighted clock is `S = ∑_{j=k}^{L-1} E_j/w_j`.
The power-`q` clock `S^{(q)}_{k,L} = ∑_{j=k}^{L-1} E_j/j^q` is the case `w_j = j^q`.

* `wclock_mgf`: `𝔼[e^{tS}] = ∏_j (1 - t/w_j)⁻¹` for `t < 1`;
* `wclock_tilt_variance`: `∫ (S - m)² e^{-sS} = V·Z` with `m = ∑ 1/(w_j+s)`, `V = ∑ 1/(w_j+s)²`;
* `wclock_window`: Chebyshev under the tilt and the change of measure back,
  `ℙ(|S - m| < r) ≥ e^{s(m-r)}·Z·(1 - V/r²)`.

This is `ClockTilt.lean` with `j²` replaced by `w_j`.
-/

open Real MeasureTheory ProbabilityTheory Set Filter Topology

namespace ReportFacts.QUpper

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The weighted clock `∑_{j=k}^{L-1} E_j(ω)/w_j`. -/
noncomputable def wclock (w : ℕ → ℝ) (E : ℕ → Ω → ℝ) (k L : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.Ico k L, E j ω / w j

/-- The power-`q` clock `S^{(q)}_{k,L}(ω) = ∑_{j=k}^{L-1} E_j(ω)/j^q`. -/
noncomputable def clockq (q : ℕ) (E : ℕ → Ω → ℝ) (k L : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.Ico k L, E j ω / (j : ℝ) ^ q

omit [MeasurableSpace Ω] in
lemma clockq_eq_wclock (q : ℕ) (E : ℕ → Ω → ℝ) (k L : ℕ) :
    clockq q E k L = wclock (fun j => (j : ℝ) ^ q) E k L := rfl

/-- **Moment generating function of the weighted clock.** For `w_j ≥ 1` and `t < 1`,
`𝔼[e^{tS}] = ∏_j (1 - t/w_j)⁻¹`. -/
theorem wclock_mgf (w : ℕ → ℝ) (E : ℕ → Ω → ℝ) (hmeas : ∀ j, Measurable (E j))
    (hind : iIndepFun E P) (hlaw : ∀ j, P.map (E j) = expMeasure 1) {k L : ℕ}
    (hw : ∀ j ∈ Finset.Ico k L, 1 ≤ w j) {t : ℝ} (ht : t < 1) :
    mgf (wclock w E k L) P t = ∏ j ∈ Finset.Ico k L, (1 - t / w j)⁻¹ := by
  set X : ℕ → Ω → ℝ := fun j => (fun x => x / w j) ∘ E j with hX
  have hXind : iIndepFun X P := hind.comp _ fun j => by fun_prop
  have hXmeas : ∀ j, Measurable (X j) := fun j => by simp only [hX]; fun_prop
  have hclock : wclock w E k L = ∑ j ∈ Finset.Ico k L, X j := by
    funext ω; simp [wclock, hX, Finset.sum_apply]
  rw [hclock, hXind.mgf_sum hXmeas (Finset.Ico k L)]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hw1 := hw j hj
  have htj : t / w j < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  rw [← integral_exp_mul_expMeasure htj, ← hlaw j, mgf,
    integral_map (hmeas j).aemeasurable (by fun_prop)]
  congr 1
  funext ω
  simp only [hX, Function.comp_apply]
  ring_nf

/-- The cumulant function `G(t) = ∑_j -log(1 - t/w_j)`. -/
noncomputable def wCgf (w : ℕ → ℝ) (k L : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico k L, -log (1 - t / w j)

/-- Its first derivative, `G'(t) = ∑_j 1/(w_j - t)`. -/
noncomputable def wCgf1 (w : ℕ → ℝ) (k L : ℕ) (t : ℝ) : ℝ := ∑ j ∈ Finset.Ico k L, (w j - t)⁻¹

/-- Its second derivative, `G''(t) = ∑_j 1/(w_j - t)²`. -/
noncomputable def wCgf2 (w : ℕ → ℝ) (k L : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico k L, ((w j - t) ^ 2)⁻¹

lemma hasDerivAt_wCgf (w : ℕ → ℝ) {k L : ℕ} (hw : ∀ j ∈ Finset.Ico k L, 1 ≤ w j) {t : ℝ}
    (ht : t < 1) : HasDerivAt (wCgf w k L) (wCgf1 w k L t) t := by
  unfold wCgf wCgf1
  refine HasDerivAt.fun_sum fun j hj => ?_
  have hw1 := hw j hj
  have hw0 : w j ≠ 0 := by linarith
  have hpos : w j - t ≠ 0 := by linarith
  have hpos' : 0 < 1 - t / w j := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have h : HasDerivAt (fun y => -log (1 - y / w j)) _ t :=
    ((((hasDerivAt_id t).div_const (w j)).const_sub 1).log hpos'.ne').neg
  refine h.congr_deriv ?_
  simp only [id]
  field_simp

lemma hasDerivAt_wCgf1 (w : ℕ → ℝ) {k L : ℕ} (hw : ∀ j ∈ Finset.Ico k L, 1 ≤ w j) {t : ℝ}
    (ht : t < 1) : HasDerivAt (wCgf1 w k L) (wCgf2 w k L t) t := by
  unfold wCgf1 wCgf2
  refine HasDerivAt.fun_sum fun j hj => ?_
  have hw1 := hw j hj
  have hpos : w j - t ≠ 0 := by linarith
  have h : HasDerivAt (fun y => (w j - y)⁻¹) _ t :=
    ((hasDerivAt_id t).const_sub (w j)).inv hpos
  refine h.congr_deriv ?_
  simp only [id]
  field_simp

variable (w : ℕ → ℝ) (E : ℕ → Ω → ℝ) (hmeas : ∀ j, Measurable (E j))
    (hind : iIndepFun E P) (hlaw : ∀ j, P.map (E j) = expMeasure 1)

include hmeas hind hlaw in
lemma wclock_integrableExp {k L : ℕ} (hw : ∀ j ∈ Finset.Ico k L, 1 ≤ w j) {t : ℝ} (ht : t < 1) :
    t ∈ integrableExpSet (wclock w E k L) P := by
  have hpos : 0 < mgf (wclock w E k L) P t := by
    rw [wclock_mgf w E hmeas hind hlaw hw ht]
    refine Finset.prod_pos fun j hj => ?_
    have hw1 := hw j hj
    have : t / w j < 1 := by rw [div_lt_one (by linarith)]; linarith
    exact inv_pos.2 (by linarith)
  exact Integrable.of_integral_ne_zero hpos.ne'

include hmeas hind hlaw in
lemma wclock_cgf_eq {k L : ℕ} (hw : ∀ j ∈ Finset.Ico k L, 1 ≤ w j) {t : ℝ} (ht : t < 1) :
    cgf (wclock w E k L) P t = wCgf w k L t := by
  rw [cgf, wclock_mgf w E hmeas hind hlaw hw ht, log_prod]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [log_inv]
  · intro j hj
    have hw1 := hw j hj
    have : t / w j < 1 := by rw [div_lt_one (by linarith)]; linarith
    exact inv_ne_zero (by linarith)

include hmeas hind hlaw in
lemma wclock_interior {k L : ℕ} (hw : ∀ j ∈ Finset.Ico k L, 1 ≤ w j) {t : ℝ} (ht : t < 1) :
    t ∈ interior (integrableExpSet (wclock w E k L) P) :=
  interior_mono (fun _ hu => wclock_integrableExp w E hmeas hind hlaw hw hu)
    (by rw [interior_Iio]; exact ht)

include hmeas hind hlaw in
lemma wclock_deriv_cgf {k L : ℕ} (hw : ∀ j ∈ Finset.Ico k L, 1 ≤ w j) {t : ℝ} (ht : t < 1) :
    deriv (cgf (wclock w E k L) P) t = wCgf1 w k L t := by
  have heq : cgf (wclock w E k L) P =ᶠ[𝓝 t] wCgf w k L := by
    filter_upwards [Iio_mem_nhds ht] with u hu using wclock_cgf_eq w E hmeas hind hlaw hw hu
  rw [heq.deriv_eq]
  exact (hasDerivAt_wCgf w hw ht).deriv

include hmeas hind hlaw in
lemma wclock_deriv2_cgf {k L : ℕ} (hw : ∀ j ∈ Finset.Ico k L, 1 ≤ w j) {t : ℝ} (ht : t < 1) :
    iteratedDeriv 2 (cgf (wclock w E k L) P) t = wCgf2 w k L t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have heq : deriv (cgf (wclock w E k L) P) =ᶠ[𝓝 t] wCgf1 w k L := by
    filter_upwards [Iio_mem_nhds ht] with u hu using wclock_deriv_cgf w E hmeas hind hlaw hw hu
  rw [heq.deriv_eq]
  exact (hasDerivAt_wCgf1 w hw ht).deriv

include hmeas hind hlaw in
/-- **Tilted variance of the weighted clock.** With `Z = 𝔼[e^{-sS}]`, `m = ∑ 1/(w_j+s)` and
`V = ∑ 1/(w_j+s)²`, `∫ (S - m)² e^{-sS} dℙ = V·Z` for `s ≥ 0`. -/
theorem wclock_tilt_variance {k L : ℕ} (hw : ∀ j ∈ Finset.Ico k L, 1 ≤ w j) {s : ℝ} (hs : 0 ≤ s) :
    ∫ ω, (wclock w E k L ω - wCgf1 w k L (-s)) ^ 2 * exp (-s * wclock w E k L ω) ∂P
      = wCgf2 w k L (-s) * mgf (wclock w E k L) P (-s) := by
  have ht : -s < 1 := by linarith
  have h := iteratedDeriv_two_cgf_eq_integral (wclock_interior w E hmeas hind hlaw hw ht)
  rw [wclock_deriv2_cgf w E hmeas hind hlaw hw ht, wclock_deriv_cgf w E hmeas hind hlaw hw ht] at h
  have hZ : 0 < mgf (wclock w E k L) P (-s) :=
    mgf_pos' (hind.isProbabilityMeasure.ne_zero) (wclock_integrableExp w E hmeas hind hlaw hw ht)
  rw [h, div_mul_cancel₀ _ hZ.ne']

include hmeas hind hlaw in
/-- **Chebyshev under the tilt, and the change of measure back.** With `m`, `V`, `Z` as in
`wclock_tilt_variance` and `r > 0`, `ℙ(|S - m| < r) ≥ e^{s(m-r)}·Z·(1 - V/r²)`. -/
theorem wclock_window {k L : ℕ} (hw : ∀ j ∈ Finset.Ico k L, 1 ≤ w j) {s : ℝ} (hs : 0 ≤ s)
    {r : ℝ} (hr : 0 < r) :
    exp (s * (wCgf1 w k L (-s) - r)) * mgf (wclock w E k L) P (-s) * (1 - wCgf2 w k L (-s) / r ^ 2)
      ≤ P.real {ω | |wclock w E k L ω - wCgf1 w k L (-s)| < r} := by
  have hP : IsProbabilityMeasure P := hind.isProbabilityMeasure
  set S := wclock w E k L with hSdef
  set m := wCgf1 w k L (-s)
  set V := wCgf2 w k L (-s)
  set Z := mgf S P (-s) with hZdef
  set A := {ω | |S ω - m| < r} with hAdef
  have ht : -s < 1 := by linarith
  have hint := wclock_interior w E hmeas hind hlaw hw ht
  have hSmeas : Measurable S := by
    rw [hSdef]; unfold wclock; fun_prop
  have hAmeas : MeasurableSet A := measurableSet_lt (by fun_prop) measurable_const
  have hexp : Integrable (fun ω => exp (-s * S ω)) P := wclock_integrableExp w E hmeas hind hlaw hw ht
  have hwi : Integrable (fun ω => (S ω - m) ^ 2 * exp (-s * S ω)) P := by
    have h2 := integrable_pow_mul_exp_of_mem_interior_integrableExpSet hint 2
    have h1 := integrable_pow_mul_exp_of_mem_interior_integrableExpSet hint 1
    have h0 := integrable_pow_mul_exp_of_mem_interior_integrableExpSet hint 0
    have := (h2.sub (h1.const_mul (2 * m))).add (h0.const_mul (m ^ 2))
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hvar := wclock_tilt_variance w E hmeas hind hlaw hw hs
  have hsplit : Z = ∫ ω in A, exp (-s * S ω) ∂P + ∫ ω in Aᶜ, exp (-s * S ω) ∂P := by
    rw [integral_add_compl hAmeas hexp]; rfl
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
  have hout : ∫ ω in Aᶜ, exp (-s * S ω) ∂P ≤ V * Z / r ^ 2 := by
    have h1 : ∫ ω in Aᶜ, exp (-s * S ω) ∂P
        ≤ ∫ ω in Aᶜ, (S ω - m) ^ 2 * exp (-s * S ω) / r ^ 2 ∂P := by
      refine setIntegral_mono_on hexp.integrableOn (hwi.div_const _).integrableOn hAmeas.compl
        fun ω hω => ?_
      have hge : r ≤ |S ω - m| := not_lt.1 hω
      have hsq : r ^ 2 ≤ (S ω - m) ^ 2 := by
        rw [← sq_abs (S ω - m)]; exact pow_le_pow_left₀ hr.le hge 2
      rw [le_div_iff₀ (by positivity)]
      nlinarith [exp_pos (-s * S ω)]
    have h2 : ∫ ω in Aᶜ, (S ω - m) ^ 2 * exp (-s * S ω) / r ^ 2 ∂P
        ≤ ∫ ω, (S ω - m) ^ 2 * exp (-s * S ω) / r ^ 2 ∂P :=
      setIntegral_le_integral (hwi.div_const _) (Filter.Eventually.of_forall fun ω => by positivity)
    have hvar' : ∫ ω, (S ω - m) ^ 2 * exp (-s * S ω) ∂P = V * Z := hvar
    have h3 : ∫ ω, (S ω - m) ^ 2 * exp (-s * S ω) / r ^ 2 ∂P = V * Z / r ^ 2 := by
      rw [integral_div, hvar']
    exact h1.trans (h2.trans h3.le)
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

/-- The power-`q` clock grows with its upper index, almost surely. -/
lemma clockq_mono_ae (q : ℕ) (E : ℕ → Ω → ℝ) (hlaw : ∀ j, P.map (E j) = expMeasure 1)
    (hmeas : ∀ j, Measurable (E j)) {J M : ℕ} (hJM : J ≤ M) :
    ∀ᵐ ω ∂P, clockq q E 1 J ω ≤ clockq q E 1 M ω := by
  have hnn : ∀ j, ∀ᵐ ω ∂P, 0 ≤ E j ω := fun j => by
    have h := ae_nonneg_expMeasure
    rw [← hlaw j] at h
    exact ae_of_ae_map (hmeas j).aemeasurable h
  filter_upwards [ae_all_iff.2 hnn] with ω hω
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hJM)
    fun j _ _ => div_nonneg (hω j) (by positivity)

end ReportFacts.QUpper
