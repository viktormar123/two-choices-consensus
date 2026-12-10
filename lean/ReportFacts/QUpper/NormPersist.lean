import ReportFacts.QUpper.GChain
import ReportFacts.QUpper.QLabel

/-!
# Norm persistence for the `q`-sample chain (monograph Lemma `ne:norm`)

`QSample.chain_eq`: the `q`-sample chain is the generic chain of `GChain.lean` with the `q`-sample round.

`QSample.norm_crossing`: for `q ≥ 2`, every start `c₀`, `u ≥ 0` and horizon `H`,
`ℙ(‖N_t‖_q ≤ ‖N_0‖_q - u for some t ≤ H) ≤ e^{-u/4}`. The monograph has `e^{-u/2}`; the constant does not matter
for its use.
-/

open MeasureTheory ProbabilityTheory Real

namespace ReportFacts.QSample

variable (n q : ℕ) [NeZero n] [NeZero q]

lemma chain_eq (c₀ : Config n) : chain n q c₀ = GChain.chain (stepKernel n q) c₀ := rfl

lemma integral_stepKernel (c : Config n) (F : Config n → ℝ) :
    ∫ z, F z ∂(stepKernel n q c) = ∫ σ, F (update n q c σ) ∂(sampleLaw n q) := by
  show ∫ z, F z ∂((sampleLaw n q).map (update n q c)) = _
  rw [integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]

/-- **Norm persistence.** `ℙ(‖N_t‖_q ≤ ‖N_0‖_q - u for some t ≤ H) ≤ e^{-u/4}`. -/
theorem norm_crossing (hq : 2 ≤ q) (c₀ : Config n) (u : ℝ) (H : ℕ) :
    (chain n q c₀).real {ω | ∃ t ≤ H, qnorm n q (ω t) ≤ qnorm n q c₀ - u} ≤ exp (-u / 4) := by
  set F : Config n → ℝ := fun c => exp (-qnorm n q c / 4)
  have hF : ∀ c, ∫ z, F z ∂(stepKernel n q c) ≤ F c := fun c => by
    rw [integral_stepKernel]; exact step_norm n q hq c
  set ε := exp (-(qnorm n q c₀ - u) / 4)
  have h := GChain.crossing_of_step (stepKernel n q) (F := F) (fun c => (exp_pos _).le) hF c₀
    (exp_pos _) H (ε := ε)
  rw [chain_eq]
  have hsub : {ω : ℕ → Config n | ∃ t ≤ H, qnorm n q (ω t) ≤ qnorm n q c₀ - u}
      ⊆ {ω | ∃ t ≤ H, ε ≤ F (ω t)} := by
    rintro ω ⟨t, ht, hle⟩
    exact ⟨t, ht, exp_le_exp.2 (by linarith)⟩
  refine (measureReal_mono hsub).trans (h.trans (le_of_eq ?_))
  rw [← exp_sub]
  ring_nf

end ReportFacts.QSample
