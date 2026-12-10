import ReportFacts.Diversity
import ReportFacts.Main

/-!
# Corollary `cor:diversity` with only `thm:completion` assumed

`Diversity.lean` proves Corollary `cor:diversity` from the uniform upper bound of Theorem `thm:main`
(hypothesis `hmain`). Here that bound is discharged with `ReportFacts.Main.upper_uniform`, so the only
remaining hypothesis is Theorem `thm:completion` (D'Archivio), stated as `Completion`.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology

namespace ReportFacts

open TwoChoices Main

/-- The uniform upper bound of Theorem `thm:main`, in the form `Diversity.lean` uses, from `thm:completion`. -/
theorem hmain_of_completion (hcomp : ∃ C₀, 0 < C₀ ∧ Completion C₀) :
    ∀ ε : ℝ, 0 < ε → ∃ cε : ℝ, 0 < cε ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ c₀ : Config n,
      (chain n c₀).real {ω | ∀ t : ℕ, (t : ℝ) ≤ (π ^ 2 / 4 + ε) * n / log n → ¬ ∃ i, size n i (ω t) = n}
        ≤ (n : ℝ) ^ (-cε) := by
  intro ε hε
  obtain ⟨c, hc, n₀, h⟩ := upper_uniform hcomp hε
  refine ⟨c, hc, n₀, fun n hn _ c₀ => le_trans (measureReal_mono ?_) (h n hn c₀)⟩
  intro ω hω k hk hcons
  exact hω k hk (size_eq_of_consensus hcons)

/-- **Corollary `cor:diversity`, explicit form, with only `thm:completion` assumed.** See `diversity`. -/
theorem diversity_proved (hcomp : ∃ C₀, 0 < C₀ ∧ Completion C₀) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ κ : ℝ, 0 < κ → ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n],
      ∀ c₀ : Config n, (∀ i, (size n i c₀ : ℝ) ≤ η * log n) →
      (chain n c₀).real {ω | ¬ ∃ T : ℕ, (∃ i, size n i (ω T) = n) ∧ (∀ t < T, ¬ ∃ i, size n i (ω t) = n) ∧
        (1 - κ) * numOpinions n c₀ ≤ numOpinions n (ω ⌊(1 - ε) * T⌋₊) ∧
        numOpinions n (ω ⌊(1 - ε) * T⌋₊) ≤ numOpinions n c₀ ∧
        ∀ i, (size n i (ω ⌊(1 - ε) * T⌋₊) : ℝ) < R * log n + 1} ≤ κ :=
  diversity (hmain_of_completion hcomp) hε0 hε1

end ReportFacts
