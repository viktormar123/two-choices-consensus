import ReportFacts.Completion.Statements
import ReportFacts.Bernstein

/-!
# I2: Bernstein/Freedman maximal inequality with time-dependent variance

A copy of `bernstein_maximal` / `bernstein_maximal_stopped` (`Bernstein.lean`) in which the constant per-step
variance `V` becomes a deterministic sequence `V t`, and `H·V` becomes `∑_{t<H} V t`. The supermartingale is
`exp(λX_t - g(λ)∑_{s<t}V_s)` with `λ = v/(∑V + Mv/3)`.
-/

open Real MeasureTheory ProbabilityTheory Filter

namespace ReportFacts.CompletionProof

section
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒢 : Filtration ℕ m0}

/-- Bernstein maximal inequality with a deterministic time-dependent variance `V t`. -/
theorem varBernstein_maximal {M B : ℝ} {V : ℕ → ℝ} (hM : 0 < M) (hV : ∀ t, 0 < V t) (X : ℕ → Ω → ℝ)
    (hadapt : ∀ t, StronglyMeasurable[𝒢 t] (X t)) (h0 : ∀ ω, X 0 ω = 0)
    (hB : ∀ t ω, X (t + 1) ω - X t ω ≤ B)
    (hstep : ∀ t (l : ℝ), 0 ≤ l → l * M < 3 →
      μ[fun ω => exp (l * (X (t + 1) ω - X t ω)) | 𝒢 t] ≤ᵐ[μ] fun _ => exp (V t * bernsteinG M l))
    {v : ℝ} (hv : 0 < v) {H : ℕ} (hH : 1 ≤ H) :
    μ.real {ω | ∃ t ≤ H, v ≤ X t ω}
      ≤ exp (-(v ^ 2 / (2 * ((∑ t ∈ Finset.range H, V t) + M * v / 3)))) := by
  set S : ℕ → ℝ := fun t => ∑ s ∈ Finset.range t, V s with hS
  have hS0 : ∀ t, 0 ≤ S t := fun t => Finset.sum_nonneg fun s _ => (hV s).le
  have hSsucc : ∀ t, S (t + 1) = S t + V t := fun t => Finset.sum_range_succ _ _
  have hSmono : Monotone S := monotone_nat_of_le_succ fun t => by
    rw [hSsucc]; linarith [hV t]
  have hSH : 0 < S H := by
    have : S H = S (H - 1 + 1) := by rw [Nat.sub_add_cancel hH]
    rw [this, hSsucc]; linarith [hS0 (H - 1), hV (H - 1)]
  set D := S H + M * v / 3 with hD
  have hD0 : 0 < D := by have := hS0 H; positivity
  set l := v / D with hl
  have hl0 : 0 ≤ l := by positivity
  have hlM : l * M < 3 := by
    rw [hl, div_mul_eq_mul_div, div_lt_iff₀ hD0]; nlinarith [hSH]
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
  set Z : ℕ → Ω → ℝ := fun t ω => exp (l * X t ω - S t * g) with hZ
  have hZmeas : ∀ t, StronglyMeasurable[𝒢 t] (Z t) := fun t =>
    (continuous_exp.comp_stronglyMeasurable
      (((hadapt t).const_mul l).sub stronglyMeasurable_const))
  have hZnn : ∀ t ω, 0 ≤ Z t ω := fun t ω => (exp_pos _).le
  have hZint : ∀ t, Integrable (Z t) μ := fun t => by
    refine Integrable.of_bound ((hZmeas t).mono (𝒢.le t)).aestronglyMeasurable (exp (l * (t * B')))
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (hZnn t ω), exp_le_exp]
    have := mul_le_mul_of_nonneg_left (hXle t ω) hl0
    have : 0 ≤ S t * g := mul_nonneg (hS0 t) hg0
    linarith
  have hsuper : Supermartingale Z 𝒢 μ := by
    refine supermartingale_nat hZmeas hZint fun t => ?_
    set A : Ω → ℝ := fun ω => exp (l * X t ω - S (t + 1) * g)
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
    calc A ω * μ[Y | 𝒢 t] ω ≤ A ω * exp (V t * g) := mul_le_mul_of_nonneg_left h2 (exp_pos _).le
      _ = Z t ω := by
          simp only [A, hZ, ← exp_add]; congr 1; rw [hSsucc]; ring
  -- Maximal inequality at level `ε = exp(λv - S_H g)`.
  set ε := exp (l * v - S H * g) with hε
  have hεpos : 0 < ε := exp_pos _
  have hmax := supermartingale_maximal hsuper hZnn ε H
  have hZ0 : μ[Z 0] = 1 := by simp [hZ, h0, hS]
  rw [hZ0] at hmax
  have hsub : {ω | ∃ t ≤ H, v ≤ X t ω} ⊆ {ω | ∃ t ≤ H, ε ≤ Z t ω} := by
    rintro ω ⟨t, ht, hvX⟩
    refine ⟨t, ht, exp_le_exp.2 ?_⟩
    have h1 := mul_le_mul_of_nonneg_left hvX hl0
    have h2 : S t * g ≤ S H * g := mul_le_mul_of_nonneg_right (hSmono ht) hg0
    linarith
  have hP : μ.real {ω | ∃ t ≤ H, v ≤ X t ω} ≤ 1 / ε := by
    rw [le_div_iff₀ hεpos, mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hεpos.le) hmax
  refine hP.trans (le_of_eq ?_)
  rw [hε, one_div, ← exp_neg]
  congr 1
  have h1 : 1 - l * M / 3 = S H / D := by
    rw [hl, div_mul_eq_mul_div, div_div, eq_div_iff hD0.ne']
    have hD3 : D * 3 ≠ 0 := by positivity
    field_simp
    rw [hD]; ring
  rw [hg, bernsteinG, h1, hl]
  have hDne := hD0.ne'
  have hSne := hSH.ne'
  field_simp
  ring

/-- **Lemma `lem:bernstein` with a stopping time.** As `bernstein_maximal`, but the conditional bound is only
assumed on `{t < τ}`, for a random time `τ` with `{t < τ} ∈ 𝓕_t`; the conclusion is for `t ≤ H ∧ τ`:
`ℙ(X_t ≥ v for some t ≤ H with t ≤ τ) ≤ exp(-v²/(2(HV + Mv/3)))`. -/
theorem varBernstein_maximal_stopped {M B : ℝ} {V : ℕ → ℝ} (hM : 0 < M) (hV : ∀ t, 0 < V t) (X : ℕ → Ω → ℝ)
    (hadapt : ∀ t, StronglyMeasurable[𝒢 t] (X t)) (h0 : ∀ ω, X 0 ω = 0)
    (hB : ∀ t ω, X (t + 1) ω - X t ω ≤ B) (τ : Ω → ℕ∞)
    (hτ : ∀ t : ℕ, MeasurableSet[𝒢 t] {ω | (t : ℕ∞) < τ ω})
    (hstep : ∀ (t : ℕ) (l : ℝ), 0 ≤ l → l * M < 3 → ∀ᵐ ω ∂μ, (t : ℕ∞) < τ ω →
      μ[fun ω => exp (l * (X (t + 1) ω - X t ω)) | 𝒢 t] ω ≤ exp (V t * bernsteinG M l))
    {v : ℝ} (hv : 0 < v) {H : ℕ} (hH : 1 ≤ H) :
    μ.real {ω | ∃ t : ℕ, t ≤ H ∧ (t : ℕ∞) ≤ τ ω ∧ v ≤ X t ω}
      ≤ exp (-(v ^ 2 / (2 * ((∑ t ∈ Finset.range H, V t) + M * v / 3)))) := by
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
      μ[fun ω => exp (l * (Y (t + 1) ω - Y t ω)) | 𝒢 t] ≤ᵐ[μ] fun _ => exp (V t * bernsteinG M l) := by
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
    have hg : 0 ≤ V t * bernsteinG M l := mul_nonneg (hV t).le (bernsteinG_nonneg hlM)
    by_cases h : ω ∈ A t
    · rw [Set.indicator_of_mem h, Set.indicator_of_notMem (Set.notMem_compl_iff.2 h), add_zero]
      exact h3 h
    · rw [Set.indicator_of_notMem h, Set.indicator_of_mem (Set.mem_compl h), zero_add,
        Pi.one_apply]
      exact one_le_exp hg
  have hmain := varBernstein_maximal (μ := μ) (𝒢 := 𝒢) hM hV Y hYmeas hY0 hYB hYstep hv hH
  refine le_trans (measureReal_mono ?_) hmain
  rintro ω ⟨t, ht, hτt, hvX⟩
  exact ⟨t, ht, (hYeq t ω hτt).symm ▸ hvX⟩

end

theorem varBernstein_proved : VarBernstein_stmt := by
  intro Ω m0 μ _ 𝒢 M B V hM hV X hadapt h0 hB τ hτ hstep v hv H hH
  exact varBernstein_maximal_stopped (μ := μ) (𝒢 := 𝒢) hM hV X hadapt h0 hB τ hτ hstep hv hH

end ReportFacts.CompletionProof
