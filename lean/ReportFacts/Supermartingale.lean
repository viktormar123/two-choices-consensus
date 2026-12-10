import Mathlib

/-!
# A maximal inequality for nonnegative supermartingales (used in Lemma `lem:comparison`)

If `X ≥ 0` is a supermartingale, then `ε·ℙ(X_k ≥ ε for some k ≤ n) ≤ 𝔼[X_0]`.
The report gets this by optional stopping at `τ ∧ H` (Mitzenmacher–Upfal, Chapter 12). Here we apply
Mathlib's optional stopping theorem to the submartingale `-X` and the hitting time of `[ε, ∞)`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ReportFacts

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {𝒢 : Filtration ℕ m0} {X : ℕ → Ω → ℝ}

/-- **Maximal inequality for nonnegative supermartingales.** -/
theorem supermartingale_maximal (hX : Supermartingale X 𝒢 μ) (hnn : ∀ k ω, 0 ≤ X k ω)
    (ε : ℝ) (n : ℕ) :
    ε * μ.real {ω | ∃ k ≤ n, ε ≤ X k ω} ≤ μ[X 0] := by
  set s : Set ℝ := Set.Ici ε
  set τ : Ω → WithTop ℕ := fun ω => (hittingBtwn X s 0 n ω : ℕ)
  have hτ : IsStoppingTime 𝒢 τ :=
    hX.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hbdd : ∀ ω, τ ω ≤ n := fun ω => by
    simp only [τ]; exact_mod_cast (hittingBtwn_le (u := X) (s := s) (n := 0) (m := n) ω)
  -- Optional stopping for the submartingale `-X` between the times `0` and `τ`.
  have hos := hX.neg.expected_stoppedValue_mono (isStoppingTime_const 𝒢 0) hτ
    (fun ω => by simp) hbdd
  have hstopτ : stoppedValue (-X) τ = fun ω => -X (hittingBtwn X s 0 n ω) ω := by
    funext ω; rfl
  have hos' : ∫ ω, -X 0 ω ∂μ ≤ ∫ ω, -X (hittingBtwn X s 0 n ω) ω ∂μ := hos
  simp only [integral_neg, neg_le_neg_iff] at hos'
  -- `ε·1_A ≤ X_τ` pointwise.
  set A := {ω | ∃ k ≤ n, ε ≤ X k ω}
  have hpt : ∀ ω, A.indicator (fun _ => ε) ω ≤ X (hittingBtwn X s 0 n ω) ω := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      obtain ⟨k, hk, hεk⟩ := hω
      exact hittingBtwn_mem_set (u := X) (s := s) ⟨k, ⟨Nat.zero_le k, hk⟩, hεk⟩
    · rw [Set.indicator_of_notMem hω]; exact hnn _ _
  have hAmeas : MeasurableSet A := by
    have : A = ⋃ k ∈ Finset.range (n + 1), {ω | ε ≤ X k ω} := by
      ext ω; simp [A]
    rw [this]
    refine Finset.measurableSet_biUnion _ fun k _ => ?_
    exact measurableSet_le measurable_const ((hX.stronglyMeasurable k).measurable.le (𝒢.le k))
  have hintτ : Integrable (fun ω => X (hittingBtwn X s 0 n ω) ω) μ := by
    have := hX.neg.integrable_stoppedValue hτ hbdd
    rw [hstopτ] at this
    simpa using this.neg
  calc ε * μ.real A = ∫ ω, A.indicator (fun _ => ε) ω ∂μ := by
        rw [integral_indicator hAmeas, setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω, X (hittingBtwn X s 0 n ω) ω ∂μ :=
        integral_mono ((integrable_const ε).indicator hAmeas) hintτ hpt
    _ ≤ μ[X 0] := hos'

end ReportFacts
