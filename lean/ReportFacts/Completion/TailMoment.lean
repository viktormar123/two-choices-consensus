import ReportFacts.Completion.Statements

/-!
# I4: tail second moment from a two-sided Bernstein mgf bound

`𝔼[ξ² 1{|ξ| ≥ a}] ≤ (4/λ²) exp(-λa + V g_M(2λ))`, from `𝔼 e^{±2λξ} ≤ e^{V g_M(2λ)}`.
-/

open Real MeasureTheory ProbabilityTheory Set

namespace ReportFacts.CompletionProof

/-- Pointwise bound: `1{|u| ≥ a} u² ≤ (2/λ²) e^{-λa} (e^{2λu} + e^{-2λu})`. -/
lemma tailMoment_pointwise (l a u : ℝ) (hl : 0 < l) :
    (if a ≤ |u| then u ^ 2 else 0) ≤ 2 / l ^ 2 * exp (-(l * a)) * (exp (2 * l * u) + exp (2 * l * (-u))) := by
  have hR : 0 ≤ 2 / l ^ 2 * exp (-(l * a)) * (exp (2 * l * u) + exp (2 * l * (-u))) := by positivity
  split_ifs with h
  · -- `u² = (l|u|)²/l² ≤ 2 e^{l|u|}/l²`
    have hy : 0 ≤ l * |u| := by positivity
    have h1 : (l * |u|) ^ 2 / 2 ≤ exp (l * |u|) := by
      have := Real.quadratic_le_exp_of_nonneg hy
      nlinarith [sq_nonneg (l * |u|)]
    have h2 : exp (l * |u|) ≤ exp (-(l * a)) * exp (2 * l * |u|) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
    have h3 : exp (2 * l * |u|) ≤ exp (2 * l * u) + exp (2 * l * (-u)) := by
      rcases abs_cases u with ⟨hu, _⟩ | ⟨hu, _⟩
      · rw [hu]; linarith [Real.exp_pos (2 * l * (-u))]
      · rw [hu]; linarith [Real.exp_pos (2 * l * u)]
    have hl2 : 0 < l ^ 2 := by positivity
    have hu2 : u ^ 2 = (l * |u|) ^ 2 / l ^ 2 := by
      rw [mul_pow, sq_abs]; field_simp
    rw [hu2, div_le_iff₀ hl2]
    have : 2 / l ^ 2 * exp (-(l * a)) * (exp (2 * l * u) + exp (2 * l * (-u))) * l ^ 2
        = 2 * (exp (-(l * a)) * (exp (2 * l * u) + exp (2 * l * (-u)))) := by
      field_simp
    rw [this]
    have h4 : exp (-(l * a)) * exp (2 * l * |u|)
        ≤ exp (-(l * a)) * (exp (2 * l * u) + exp (2 * l * (-u))) :=
      mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    linarith
  · exact hR

theorem tailMoment_proved : TailMoment_stmt := by
  intro Ω _ μ _ ξ K M V l a hξ hK hl _ _ hp hm
  set E := exp (V * bernsteinG M (2 * l))
  have hbdd : ∀ c : ℝ, Integrable (fun ω => exp (c * ξ ω)) μ := by
    intro c
    refine Integrable.of_bound (C := exp (|c| * K)) ?_ ?_
    · exact (Real.measurable_exp.comp (hξ.const_mul c)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      calc c * ξ ω ≤ |c * ξ ω| := le_abs_self _
        _ = |c| * |ξ ω| := abs_mul _ _
        _ ≤ |c| * K := mul_le_mul_of_nonneg_left (hK ω) (abs_nonneg _)
  have hp' : Integrable (fun ω => exp (2 * l * ξ ω)) μ := hbdd (2 * l)
  have hm' : Integrable (fun ω => exp (2 * l * (-ξ ω))) μ := by
    simpa [mul_neg, neg_mul] using hbdd (-(2 * l))
  have hsum : Integrable (fun ω => 2 / l ^ 2 * exp (-(l * a)) *
      (exp (2 * l * ξ ω) + exp (2 * l * (-ξ ω)))) μ := (hp'.add hm').const_mul _
  calc ∫ ω, {ω | a ≤ |ξ ω|}.indicator (fun ω => ξ ω ^ 2) ω ∂μ
      ≤ ∫ ω, 2 / l ^ 2 * exp (-(l * a)) * (exp (2 * l * ξ ω) + exp (2 * l * (-ξ ω))) ∂μ := by
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall fun ω => Set.indicator_nonneg (fun _ _ => sq_nonneg _) ω
        · exact hsum
        · refine Filter.Eventually.of_forall fun ω => ?_
          have := tailMoment_pointwise l a (ξ ω) hl
          simp only [Set.indicator, Set.mem_ofPred_eq]
          exact this
    _ = 2 / l ^ 2 * exp (-(l * a)) *
          (∫ ω, exp (2 * l * ξ ω) ∂μ + ∫ ω, exp (2 * l * (-ξ ω)) ∂μ) := by
        rw [integral_const_mul, integral_add hp' hm']
    _ ≤ 2 / l ^ 2 * exp (-(l * a)) * (E + E) := by
        apply mul_le_mul_of_nonneg_left (add_le_add hp hm); positivity
    _ = 4 / l ^ 2 * exp (-(l * a) + V * bernsteinG M (2 * l)) := by
        rw [Real.exp_add]; ring

end ReportFacts.CompletionProof
