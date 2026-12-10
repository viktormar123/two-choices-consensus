import ReportFacts.Laplace
import ReportFacts.Beta

/-!
# Lemma `lem:laplace` in full, and the Chernoff bound of the overview

The clock is `S_{k,L} = ∑_{j=k}^{L-1} E_j/j²` for independent `E_j ~ Exp(1)`. We prove

* `clock_transform`: `𝔼[e^{-s S_{k,L}}] = ∏_{j=k}^{L-1} (1 + s/j²)⁻¹`;
* `laplace`: **Lemma `lem:laplace`**, `𝔼[e^{-s S_{k,L}}] ≤ exp[-π√s + k·log(1+s/k²) + 2k + s/L]`
  for `1 ≤ k < L` and `s > 0`;
* `clock_chernoff`: the Chernoff bound `ℙ(S_{k,L} ≤ u) ≤ e^{su}·𝔼[e^{-s S_{k,L}}]` used in the overview.

The exponential law is Mathlib's `expMeasure 1`, the gamma law with shape `1` and rate `1`.
-/

open Real MeasureTheory ProbabilityTheory Set

namespace ReportFacts

/-- The Laplace transform of `Exp(1)`: `∫ e^{-rx} d Exp(1)(x) = 1/(1+r)` for `r ≥ 0`. -/
lemma integral_exp_neg_mul_expMeasure {r : ℝ} (hr : 0 ≤ r) :
    ∫ x, exp (-r * x) ∂(expMeasure 1) = (1 + r)⁻¹ := by
  have hmeas : Measurable (gammaPDF 1 1) :=
    ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal 1 1)
  rw [expMeasure, gammaMeasure, integral_withDensity_eq_integral_toReal_smul hmeas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hcongr : (fun x : ℝ => (gammaPDF 1 1 x).toReal • exp (-r * x))
      = (Ici (0 : ℝ)).indicator (fun x => x ^ ((1 : ℝ) - 1) * exp (-((1 + r) * x))) := by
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

/-- The clock `S_{k,L}(ω) = ∑_{j=k}^{L-1} E_j(ω)/j²`. -/
noncomputable def clock (E : ℕ → Ω → ℝ) (k L : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.Ico k L, E j ω / (j : ℝ) ^ 2

/-- **Transform of the clock.** For independent `E_j ~ Exp(1)` and `s ≥ 0`,
`𝔼[e^{-s S_{k,L}}] = ∏_{j=k}^{L-1} (1 + s/j²)⁻¹`. -/
theorem clock_transform (E : ℕ → Ω → ℝ) (hmeas : ∀ j, Measurable (E j))
    (hind : iIndepFun E P) (hlaw : ∀ j, P.map (E j) = expMeasure 1) (k L : ℕ) {s : ℝ}
    (hs : 0 ≤ s) :
    ∫ ω, exp (-s * clock E k L ω) ∂P = ∏ j ∈ Finset.Ico k L, (1 + s / (j : ℝ) ^ 2)⁻¹ := by
  set X : ℕ → Ω → ℝ := fun j => (fun x => x / (j : ℝ) ^ 2) ∘ E j with hX
  have hXind : iIndepFun X P := hind.comp _ fun j => by fun_prop
  have hXmeas : ∀ j, Measurable (X j) := fun j => by simp only [hX]; fun_prop
  have hsum := hXind.mgf_sum hXmeas (Finset.Ico k L) (t := -s)
  have hlhs : ∫ ω, exp (-s * clock E k L ω) ∂P = mgf (∑ j ∈ Finset.Ico k L, X j) P (-s) := by
    simp only [mgf, clock, hX, Finset.sum_apply, Function.comp_apply]
  rw [hlhs, hsum]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hj : 0 ≤ s / (j : ℝ) ^ 2 := by positivity
  rw [← integral_exp_neg_mul_expMeasure hj, ← hlaw j, mgf,
    integral_map (hmeas j).aemeasurable (by fun_prop)]
  congr 1
  funext ω
  simp only [hX, Function.comp_apply]
  ring_nf

/-- **Lemma `lem:laplace` (Finite clock transform).** For independent `E_j ~ Exp(1)`, `1 ≤ k < L` and
`s > 0`, `𝔼[e^{-s S_{k,L}}] ≤ exp[-π√s + k·log(1 + s/k²) + 2k + s/L]`. -/
theorem laplace (E : ℕ → Ω → ℝ) (hmeas : ∀ j, Measurable (E j))
    (hind : iIndepFun E P) (hlaw : ∀ j, P.map (E j) = expMeasure 1) {k L : ℕ} (hk : 1 ≤ k)
    (hkL : k < L) {s : ℝ} (hs : 0 < s) :
    ∫ ω, exp (-s * clock E k L ω) ∂P
      ≤ exp (-(π * √s) + k * log (1 + s / (k : ℝ) ^ 2) + 2 * k + s / L) := by
  rw [clock_transform E hmeas hind hlaw k L hs.le]
  exact laplace_prod s hs k L hk hkL

/-- **Overview (`sec:overview`), Chernoff bound.** `ℙ(S_{k,L} ≤ u) ≤ e^{su}·𝔼[e^{-s S_{k,L}}]` for `s ≥ 0`. -/
theorem clock_chernoff [IsProbabilityMeasure P] (E : ℕ → Ω → ℝ) (hmeas : ∀ j, Measurable (E j))
    (hind : iIndepFun E P) (hlaw : ∀ j, P.map (E j) = expMeasure 1) (k L : ℕ) {s : ℝ}
    (hs : 0 ≤ s) (u : ℝ) :
    P.real {ω | clock E k L ω ≤ u} ≤ exp (s * u) * ∫ ω, exp (-s * clock E k L ω) ∂P := by
  have hpos : 0 < ∫ ω, exp (-s * clock E k L ω) ∂P := by
    rw [clock_transform E hmeas hind hlaw k L hs]
    exact Finset.prod_pos fun j _ => by positivity
  have hint : Integrable (fun ω => exp (-s * clock E k L ω)) P :=
    Integrable.of_integral_ne_zero hpos.ne'
  have := measure_le_le_exp_mul_mgf (X := clock E k L) u (neg_nonpos.mpr hs) hint
  simpa [mgf, neg_neg] using this

end ReportFacts
