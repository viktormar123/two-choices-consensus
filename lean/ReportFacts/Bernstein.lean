import ReportFacts.Supermartingale

/-!
# Lemma `lem:bernstein` (Bernstein's inequality for martingales)

The report quotes this from Shimizu and Shiraga. Here it is proved from scratch, in three steps.

* `exp_le_bernstein`: `eˣ ≤ 1 + x + x²/(2(1-|x|/3))` for `|x| < 3`, from the exponential series and
  `k! ≥ 2·3^{k-2}`.
* `bernstein_mgf`, `bernstein_mgf_pi`: a term with `|ξ| ≤ M` and mean `0` has
  `𝔼[e^{λξ}] ≤ exp(λ²𝔼[ξ²]/(2(1-λM/3)))` for `0 ≤ λ < 3/M`; for a sum of independent such terms (a product
  measure) the second moments add.
* `bernstein_maximal`: if every conditional increment satisfies this moment generating bound with total second
  moment `V`, then `ℙ(X_t ≥ v for some t ≤ H) ≤ exp(-v²/(2(HV + Mv/3)))`. The proof uses the supermartingale
  `exp(λX_t - tVλ²/(2(1-λM/3)))` and the maximal inequality, with `λ = v/(HV + Mv/3)`.

The report's hypothesis ("the increment is at most a sum of terms that are independent given `𝓕_t`, each at
most `M` in absolute value with conditional mean `0`, with second moments summing to at most `V`") gives the
conditional bound of `bernstein_maximal` through `bernstein_mgf_pi`, applied to the conditional law.
-/

open Real MeasureTheory ProbabilityTheory Filter
open scoped Nat

namespace ReportFacts

/-- `(m+2)! ≥ 2·3^m`. -/
lemma two_mul_three_pow_le_factorial (m : ℕ) : 2 * 3 ^ m ≤ (m + 2)! := by
  induction m with
  | zero => simp [Nat.factorial]
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by ring, Nat.factorial_succ, pow_succ]
    nlinarith

/-- **Bernstein's pointwise bound.** `eˣ ≤ 1 + x + x²/(2(1-|x|/3))` for `|x| < 3`. -/
theorem exp_le_bernstein {x : ℝ} (hx : |x| < 3) :
    exp x ≤ 1 + x + x ^ 2 / (2 * (1 - |x| / 3)) := by
  have hr0 : 0 ≤ |x| / 3 := by positivity
  have hr1 : |x| / 3 < 1 := by linarith
  have hexp : HasSum (fun k : ℕ => x ^ k / (k ! : ℝ)) (exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have htail := (hasSum_nat_add_iff' 2).2 hexp
  have hgeom : HasSum (fun m : ℕ => x ^ 2 / 2 * (|x| / 3) ^ m) (x ^ 2 / 2 * (1 - |x| / 3)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left _
  have hle := hasSum_le (fun m => ?_) htail hgeom
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one] at hle
    have : x ^ 2 / 2 * (1 - |x| / 3)⁻¹ = x ^ 2 / (2 * (1 - |x| / 3)) := by
      field_simp
    linarith
  · -- `x^{m+2}/(m+2)! ≤ (x²/2)(|x|/3)^m`.
    have hfac : (2 * 3 ^ m : ℝ) ≤ ((m + 2)! : ℝ) := by exact_mod_cast two_mul_three_pow_le_factorial m
    have hpos : (0 : ℝ) < 2 * 3 ^ m := by positivity
    calc x ^ (m + 2) / ((m + 2)! : ℝ) ≤ |x| ^ (m + 2) / ((m + 2)! : ℝ) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          rw [← abs_pow]; exact le_abs_self _
      _ ≤ |x| ^ (m + 2) / (2 * 3 ^ m) := div_le_div_of_nonneg_left (by positivity) hpos hfac
      _ = x ^ 2 / 2 * (|x| / 3) ^ m := by
          rw [pow_add, div_pow, sq_abs]; field_simp

/-- The Bernstein exponent `λ²/(2(1-λM/3))`. -/
noncomputable def bernsteinG (M l : ℝ) : ℝ := l ^ 2 / (2 * (1 - l * M / 3))

lemma bernsteinG_nonneg {M l : ℝ} (h : l * M < 3) : 0 ≤ bernsteinG M l := by
  unfold bernsteinG
  have : 0 < 1 - l * M / 3 := by linarith
  positivity

/-- **One term.** If `|ξ| ≤ M` almost surely and `𝔼[ξ] = 0`, then for `0 ≤ λ` with `λM < 3`,
`𝔼[e^{λξ}] ≤ exp(𝔼[ξ²]·λ²/(2(1-λM/3)))`. -/
theorem bernstein_mgf {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) {M l : ℝ} (hbd : ∀ᵐ x ∂μ, |f x| ≤ M)
    (hmean : ∫ x, f x ∂μ = 0) (hl : 0 ≤ l) (hlM : l * M < 3) :
    ∫ x, exp (l * f x) ∂μ ≤ exp ((∫ x, f x ^ 2 ∂μ) * bernsteinG M l) := by
  have hd : 0 < 1 - l * M / 3 := by linarith
  have hfi : Integrable f μ := Integrable.of_bound hf M (by simpa [Real.norm_eq_abs] using hbd)
  have hf2 : Integrable (fun x => f x ^ 2) μ := by
    refine Integrable.of_bound (hf.pow 2) (M ^ 2) ?_
    filter_upwards [hbd] with x hx
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hexpi : Integrable (fun x => exp (l * f x)) μ := by
    refine Integrable.of_bound (continuous_exp.comp_aestronglyMeasurable (hf.const_mul l))
      (exp (l * M)) ?_
    filter_upwards [hbd] with x hx
    rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_exp]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hx) hl
  -- Pointwise: `e^{λf} ≤ 1 + λf + f²·g(λ)`.
  have hpt : ∀ᵐ x ∂μ, exp (l * f x) ≤ 1 + l * f x + f x ^ 2 * bernsteinG M l := by
    filter_upwards [hbd] with x hx
    have hlx : |l * f x| ≤ l * M := by
      rw [abs_mul, abs_of_nonneg hl]; exact mul_le_mul_of_nonneg_left hx hl
    have h := exp_le_bernstein (x := l * f x) (by linarith)
    have hden : 2 * (1 - l * M / 3) ≤ 2 * (1 - |l * f x| / 3) := by linarith
    have : (l * f x) ^ 2 / (2 * (1 - |l * f x| / 3)) ≤ f x ^ 2 * bernsteinG M l := by
      unfold bernsteinG
      rw [mul_pow, mul_div_assoc', mul_comm (f x ^ 2)]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    linarith
  have hint : ∫ x, exp (l * f x) ∂μ ≤ ∫ x, (1 + l * f x + f x ^ 2 * bernsteinG M l) ∂μ :=
    integral_mono_ae hexpi (((integrable_const 1).add (hfi.const_mul l)).add
      (hf2.mul_const _)) hpt
  have e1 : ∫ x, (1 + l * f x + f x ^ 2 * bernsteinG M l) ∂μ
      = ∫ x, (1 + l * f x) ∂μ + ∫ x, f x ^ 2 * bernsteinG M l ∂μ :=
    integral_add ((integrable_const 1).add (hfi.const_mul l)) (hf2.mul_const _)
  have e2 : ∫ x, (1 + l * f x) ∂μ = ∫ _x, (1 : ℝ) ∂μ + ∫ x, l * f x ∂μ :=
    integral_add (integrable_const 1) (hfi.const_mul l)
  rw [e1, e2, integral_const_mul, hmean, integral_mul_const] at hint
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, mul_zero, add_zero] at hint
  calc _ ≤ 1 + (∫ x, f x ^ 2 ∂μ) * bernsteinG M l := hint
    _ ≤ _ := by rw [add_comm]; exact add_one_le_exp _

/-- **Independent terms (product measure).** For independent coordinates `x_i ~ μ_i` and functions with
`|f_i| ≤ M` and mean `0`, `𝔼[e^{λ∑_i f_i(x_i)}] ≤ exp((∑_i 𝔼[f_i²])·λ²/(2(1-λM/3)))`. -/
theorem bernstein_mgf_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ∀ i, α i → ℝ) (hf : ∀ i, AEStronglyMeasurable (f i) (μ i)) {M l : ℝ}
    (hbd : ∀ i, ∀ᵐ x ∂(μ i), |f i x| ≤ M) (hmean : ∀ i, ∫ x, f i x ∂(μ i) = 0) (hl : 0 ≤ l)
    (hlM : l * M < 3) :
    ∫ x, exp (l * ∑ i, f i (x i)) ∂(Measure.pi μ)
      ≤ exp ((∑ i, ∫ x, f i x ^ 2 ∂(μ i)) * bernsteinG M l) := by
  have hprod : (fun x : ∀ i, α i => exp (l * ∑ i, f i (x i))) = fun x => ∏ i, exp (l * f i (x i)) := by
    funext x; rw [Finset.mul_sum, exp_sum]
  rw [hprod, integral_fintype_prod_eq_prod (fun i y => exp (l * f i y)), Finset.sum_mul, exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun _ => (exp_pos _).le)
    fun i _ => bernstein_mgf (hf i) (hbd i) (hmean i) hl hlM

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒢 : Filtration ℕ m0}

/-- **Lemma `lem:bernstein` (Bernstein's inequality for martingales).** Let `X` be adapted with `X_0 = 0` and
increments bounded above by some `B`. Suppose that for every `t` and every `0 ≤ λ` with `λM < 3`,
`𝔼[e^{λ(X_{t+1}-X_t)} | 𝓕_t] ≤ exp(V·λ²/(2(1-λM/3)))`. Then for `v > 0` and integers `H ≥ 1`,
`ℙ(X_t ≥ v for some t ≤ H) ≤ exp(-v²/(2(HV + Mv/3)))`. -/
theorem bernstein_maximal {M V B : ℝ} (hM : 0 < M) (hV : 0 < V) (X : ℕ → Ω → ℝ)
    (hadapt : ∀ t, StronglyMeasurable[𝒢 t] (X t)) (h0 : ∀ ω, X 0 ω = 0)
    (hB : ∀ t ω, X (t + 1) ω - X t ω ≤ B)
    (hstep : ∀ t (l : ℝ), 0 ≤ l → l * M < 3 →
      μ[fun ω => exp (l * (X (t + 1) ω - X t ω)) | 𝒢 t] ≤ᵐ[μ] fun _ => exp (V * bernsteinG M l))
    {v : ℝ} (hv : 0 < v) {H : ℕ} (hH : 1 ≤ H) :
    μ.real {ω | ∃ t ≤ H, v ≤ X t ω} ≤ exp (-(v ^ 2 / (2 * (H * V + M * v / 3)))) := by
  have hH0 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  set D := (H : ℝ) * V + M * v / 3 with hD
  have hD0 : 0 < D := by positivity
  set l := v / D with hl
  have hl0 : 0 ≤ l := by positivity
  have hlM : l * M < 3 := by
    rw [hl, div_mul_eq_mul_div, div_lt_iff₀ hD0]; nlinarith
  set g := bernsteinG M l with hg
  have hg0 : 0 ≤ g := bernsteinG_nonneg hlM
  -- Upper bound on `X_t`.
  set B' := max B 0
  have hXle : ∀ t ω, X t ω ≤ t * B' := by
    intro t ω
    induction t with
    | zero => simp [h0]
    | succ t ih =>
      have := hB t ω
      have : B ≤ B' := le_max_left _ _
      push_cast; linarith
  -- The exponential supermartingale.
  set Z : ℕ → Ω → ℝ := fun t ω => exp (l * X t ω - t * V * g) with hZ
  have hZmeas : ∀ t, StronglyMeasurable[𝒢 t] (Z t) := fun t =>
    (continuous_exp.comp_stronglyMeasurable
      (((hadapt t).const_mul l).sub stronglyMeasurable_const))
  have hZnn : ∀ t ω, 0 ≤ Z t ω := fun t ω => (exp_pos _).le
  have hZint : ∀ t, Integrable (Z t) μ := fun t => by
    refine Integrable.of_bound ((hZmeas t).mono (𝒢.le t)).aestronglyMeasurable (exp (l * (t * B')))
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (hZnn t ω), exp_le_exp]
    have := mul_le_mul_of_nonneg_left (hXle t ω) hl0
    have : 0 ≤ (t : ℝ) * V * g := by positivity
    linarith
  have hsuper : Supermartingale Z 𝒢 μ := by
    refine supermartingale_nat hZmeas hZint fun t => ?_
    set A : Ω → ℝ := fun ω => exp (l * X t ω - (t + 1 : ℕ) * V * g)
    set Y : Ω → ℝ := fun ω => exp (l * (X (t + 1) ω - X t ω))
    have hsplit : Z (t + 1) = A * Y := by
      funext ω; simp only [hZ, A, Y, Pi.mul_apply, ← exp_add]; congr 1; ring
    have hAmeas : StronglyMeasurable[𝒢 t] A := continuous_exp.comp_stronglyMeasurable
      (((hadapt t).const_mul l).sub stronglyMeasurable_const)
    have hYmeas : StronglyMeasurable[m0] Y := continuous_exp.comp_stronglyMeasurable
      ((((hadapt (t + 1)).mono (𝒢.le _)).sub ((hadapt t).mono (𝒢.le _))).const_mul l)
    have hYint : Integrable Y μ := by
      refine Integrable.of_bound hYmeas.aestronglyMeasurable (exp (l * B))
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_exp]
      exact mul_le_mul_of_nonneg_left (hB t ω) hl0
    have hAYint : Integrable (A * Y) μ := by rw [← hsplit]; exact hZint (t + 1)
    rw [hsplit]
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hAmeas hAYint hYint,
      hstep t l hl0 hlM] with ω h1 h2
    rw [h1, Pi.mul_apply]
    calc A ω * μ[Y | 𝒢 t] ω ≤ A ω * exp (V * g) := mul_le_mul_of_nonneg_left h2 (exp_pos _).le
      _ = Z t ω := by
          simp only [A, hZ, ← exp_add]; congr 1; push_cast; ring
  -- Maximal inequality at level `ε = exp(λv - HVg)`.
  set ε := exp (l * v - H * V * g) with hε
  have hεpos : 0 < ε := exp_pos _
  have hmax := supermartingale_maximal hsuper hZnn ε H
  have hZ0 : μ[Z 0] = 1 := by simp [hZ, h0]
  rw [hZ0] at hmax
  have hsub : {ω | ∃ t ≤ H, v ≤ X t ω} ⊆ {ω | ∃ t ≤ H, ε ≤ Z t ω} := by
    rintro ω ⟨t, ht, hvX⟩
    refine ⟨t, ht, exp_le_exp.2 ?_⟩
    have ht' : (t : ℝ) ≤ H := by exact_mod_cast ht
    have h1 := mul_le_mul_of_nonneg_left hvX hl0
    have h2 : (t : ℝ) * V * g ≤ H * V * g := by
      have := mul_le_mul_of_nonneg_right ht' (mul_nonneg hV.le hg0)
      linarith [this]
    linarith
  have hP : μ.real {ω | ∃ t ≤ H, v ≤ X t ω} ≤ 1 / ε := by
    rw [le_div_iff₀ hεpos, mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hεpos.le) hmax
  refine hP.trans (le_of_eq ?_)
  -- The exponent: `-(λv - HVg) = -v²/(2D)`.
  rw [hε, one_div, ← exp_neg]
  congr 1
  have h1 : 1 - l * M / 3 = H * V / D := by
    rw [hl, hD]; field_simp; ring
  rw [hg, bernsteinG, h1, hl]
  field_simp
  ring

/-- **Lemma `lem:bernstein` with a stopping time.** As `bernstein_maximal`, but the conditional bound is only
assumed on `{t < τ}`, for a random time `τ` with `{t < τ} ∈ 𝓕_t`; the conclusion is for `t ≤ H ∧ τ`:
`ℙ(X_t ≥ v for some t ≤ H with t ≤ τ) ≤ exp(-v²/(2(HV + Mv/3)))`. -/
theorem bernstein_maximal_stopped {M V B : ℝ} (hM : 0 < M) (hV : 0 < V) (X : ℕ → Ω → ℝ)
    (hadapt : ∀ t, StronglyMeasurable[𝒢 t] (X t)) (h0 : ∀ ω, X 0 ω = 0)
    (hB : ∀ t ω, X (t + 1) ω - X t ω ≤ B) (τ : Ω → ℕ∞)
    (hτ : ∀ t : ℕ, MeasurableSet[𝒢 t] {ω | (t : ℕ∞) < τ ω})
    (hstep : ∀ (t : ℕ) (l : ℝ), 0 ≤ l → l * M < 3 → ∀ᵐ ω ∂μ, (t : ℕ∞) < τ ω →
      μ[fun ω => exp (l * (X (t + 1) ω - X t ω)) | 𝒢 t] ω ≤ exp (V * bernsteinG M l))
    {v : ℝ} (hv : 0 < v) {H : ℕ} (hH : 1 ≤ H) :
    μ.real {ω | ∃ t : ℕ, t ≤ H ∧ (t : ℕ∞) ≤ τ ω ∧ v ≤ X t ω}
      ≤ exp (-(v ^ 2 / (2 * (H * V + M * v / 3)))) := by
  set A : ℕ → Set Ω := fun t : ℕ => {ω | (t : ℕ∞) < τ ω} with hA
  -- The stopped process, built increment by increment.
  let Y : ℕ → Ω → ℝ := fun t => Nat.rec (fun _ => 0)
    (fun t Yt => Yt + (A t).indicator (fun ω => X (t + 1) ω - X t ω)) t
  have hY0 : ∀ ω, Y 0 ω = 0 := fun _ => rfl
  have hYsucc : ∀ t, Y (t + 1) = Y t + (A t).indicator (fun ω => X (t + 1) ω - X t ω) :=
    fun _ => rfl
  have hYmeas : ∀ t, StronglyMeasurable[𝒢 t] (Y t) := by
    intro t
    induction t with
    | zero => exact stronglyMeasurable_const
    | succ t ih =>
      rw [hYsucc]
      exact (ih.mono (𝒢.mono (Nat.le_succ t))).add
        ((((hadapt (t + 1)).sub ((hadapt t).mono (𝒢.mono (Nat.le_succ t)))).indicator
          (𝒢.mono (Nat.le_succ t) _ (hτ t))))
  have hYeq : ∀ (t : ℕ) ω, (t : ℕ∞) ≤ τ ω → Y t ω = X t ω := by
    intro t ω
    induction t with
    | zero => intro _; rw [hY0, h0]
    | succ t ih =>
      intro ht
      have hlt : (t : ℕ∞) < τ ω := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self t) ht
      rw [hYsucc, Pi.add_apply, ih hlt.le, Set.indicator_of_mem (show ω ∈ A t from hlt)]
      ring
  have hYB : ∀ t ω, Y (t + 1) ω - Y t ω ≤ max B 0 := by
    intro t ω
    rw [hYsucc, Pi.add_apply, add_sub_cancel_left]
    by_cases h : ω ∈ A t
    · rw [Set.indicator_of_mem h]; exact (hB t ω).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem h]; exact le_max_right _ _
  have hYstep : ∀ t (l : ℝ), 0 ≤ l → l * M < 3 →
      μ[fun ω => exp (l * (Y (t + 1) ω - Y t ω)) | 𝒢 t] ≤ᵐ[μ] fun _ => exp (V * bernsteinG M l) := by
    intro t l hl hlM
    have hsplit : (fun ω => exp (l * (Y (t + 1) ω - Y t ω)))
        = (A t).indicator (fun ω => exp (l * (X (t + 1) ω - X t ω))) + (A t)ᶜ.indicator 1 := by
      funext ω
      rw [hYsucc, Pi.add_apply, add_sub_cancel_left, Pi.add_apply]
      by_cases h : ω ∈ A t
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h,
          Set.indicator_of_notMem (Set.notMem_compl_iff.2 h), add_zero]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h,
          Set.indicator_of_mem (Set.mem_compl h), mul_zero, exp_zero, zero_add, Pi.one_apply]
    have hl0 : 0 ≤ l := hl
    have hexpi : Integrable (fun ω => exp (l * (X (t + 1) ω - X t ω))) μ := by
      refine Integrable.of_bound ?_ (exp (l * B)) (Filter.Eventually.of_forall fun ω => ?_)
      · exact (continuous_exp.comp_stronglyMeasurable
          ((((hadapt (t + 1)).mono (𝒢.le _)).sub ((hadapt t).mono (𝒢.le _))).const_mul l)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_exp]
        exact mul_le_mul_of_nonneg_left (hB t ω) hl0
    have hAm : MeasurableSet[m0] (A t) := 𝒢.le t _ (hτ t)
    have hi1 : Integrable ((A t).indicator (fun ω => exp (l * (X (t + 1) ω - X t ω)))) μ :=
      hexpi.indicator hAm
    have hi2 : Integrable ((A t)ᶜ.indicator (1 : Ω → ℝ)) μ := (integrable_const 1).indicator hAm.compl
    have hc2 : μ[(A t)ᶜ.indicator (1 : Ω → ℝ) | 𝒢 t] = (A t)ᶜ.indicator 1 :=
      condExp_of_stronglyMeasurable (𝒢.le t)
        (stronglyMeasurable_const.indicator (hτ t).compl) hi2
    rw [hsplit]
    filter_upwards [condExp_add hi1 hi2 (𝒢 t), condExp_indicator hexpi (hτ t),
      hstep t l hl hlM] with ω h1 h2 h3
    rw [h1, Pi.add_apply, h2, hc2]
    have hg : 0 ≤ V * bernsteinG M l := mul_nonneg hV.le (bernsteinG_nonneg hlM)
    by_cases h : ω ∈ A t
    · rw [Set.indicator_of_mem h, Set.indicator_of_notMem (Set.notMem_compl_iff.2 h), add_zero]
      exact h3 h
    · rw [Set.indicator_of_notMem h, Set.indicator_of_mem (Set.mem_compl h), zero_add,
        Pi.one_apply]
      exact one_le_exp hg
  have hmain := bernstein_maximal (μ := μ) (𝒢 := 𝒢) hM hV Y hYmeas hY0 hYB hYstep hv hH
  refine le_trans (measureReal_mono ?_) hmain
  rintro ω ⟨t, ht, hτt, hvX⟩
  exact ⟨t, ht, (hYeq t ω hτt).symm ▸ hvX⟩

end ReportFacts
