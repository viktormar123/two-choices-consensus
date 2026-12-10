import ReportFacts.Main
import ReportFacts.DiversityMain
import ReportFacts.MainMoments
import ReportFacts.Completion.Final

/-!
# The main results without hypotheses

Theorem `thm:completion` is now proved (`CompletionProof.completion_proved`), so the main results hold with no
hypothesis. Each theorem below is the corresponding conditional theorem applied to `completion_proved`.
-/

open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace ReportFacts.Main

open TwoChoices

/-- **Theorem `thm:main`**, with no hypothesis. -/
theorem thm_main_proved {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n],
      (∀ c₀ : Config n,
        (chain n c₀).real {ω | ∀ k : ℕ, (k : ℝ) ≤ (π ^ 2 / 4 + ε) * n / log n → ¬ consensus n (ω k)}
          ≤ (n : ℝ) ^ (-c)) ∧
      (∀ c₀ : Config n, (∀ i, (size n i c₀ : ℝ) ≤ η * log n) →
        (chain n c₀).real {ω | ∃ k : ℕ, (k : ℝ) ≤ (π ^ 2 / 4 - ε) * n / log n ∧ consensus n (ω k)}
          ≤ (n : ℝ) ^ (-c)) ∧
      (∀ c₀ : Config n,
        ∫⁻ ω, consTime n ω ∂(chain n c₀) ≤ ENNReal.ofReal ((π ^ 2 / 4 + ε) * n / log n)) ∧
      (∀ c₀ : Config n, (∀ i, (size n i c₀ : ℝ) ≤ η * log n) →
        ENNReal.ofReal ((π ^ 2 / 4 - ε) * n / log n) ≤ ∫⁻ ω, consTime n ω ∂(chain n c₀)) :=
  thm_main CompletionProof.completion_proved hε

/-- **Theorem `thm:main` for the all-distinct start**, with no hypothesis. -/
theorem thm_main_distinct_proved {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ c₀ : Config n, Function.Injective c₀ →
      (chain n c₀).real {ω | ∃ k : ℕ, (k : ℝ) ≤ (π ^ 2 / 4 - ε) * n / log n ∧ consensus n (ω k)}
          ≤ (n : ℝ) ^ (-c) ∧
      (chain n c₀).real {ω | ∀ k : ℕ, (k : ℝ) ≤ (π ^ 2 / 4 + ε) * n / log n → ¬ consensus n (ω k)}
          ≤ (n : ℝ) ^ (-c) ∧
      ENNReal.ofReal ((π ^ 2 / 4 - ε) * n / log n) ≤ ∫⁻ ω, consTime n ω ∂(chain n c₀) ∧
      ∫⁻ ω, consTime n ω ∂(chain n c₀) ≤ ENNReal.ofReal ((π ^ 2 / 4 + ε) * n / log n) :=
  thm_main_distinct CompletionProof.completion_proved hε

/-- **Corollary `cor:seed`, consensus time**, with no hypothesis. -/
theorem cor_seed_time_proved {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ θ : ℝ, 0 < θ ∧ ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n],
      ∀ (c₀ : Config n) (i_s : Fin n), |(size n i_s c₀ : ℝ) - lam * log n| ≤ θ * log n →
      (∀ i, i ≠ i_s → (size n i c₀ : ℝ) ≤ η * log n) →
      (chain n c₀).real {ω | ∃ k : ℕ, (k : ℝ) ≤ (min (π ^ 2 / 4) (1 / lam) - ε) * n / log n ∧
          consensus n (ω k)} ≤ (n : ℝ) ^ (-c) ∧
      (chain n c₀).real {ω | ∀ k : ℕ, (k : ℝ) ≤ (min (π ^ 2 / 4) (1 / lam) + ε) * n / log n →
          ¬ consensus n (ω k)} ≤ (n : ℝ) ^ (-c) :=
  cor_seed_time CompletionProof.completion_proved hlam hε

/-- **Corollary `cor:seed`, the seed wins**, with no hypothesis. -/
theorem cor_seed_wins_proved {lam : ℝ} (hlam : 4 / π ^ 2 < lam) :
    ∃ c : ℝ, 0 < c ∧ ∃ θ : ℝ, 0 < θ ∧ ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n],
      ∀ (c₀ : Config n) (i_s : Fin n), |(size n i_s c₀ : ℝ) - lam * log n| ≤ θ * log n →
      (∀ i, i ≠ i_s → (size n i c₀ : ℝ) ≤ η * log n) →
      (chain n c₀).real {ω | ¬ SeedWins n i_s ω} ≤ (n : ℝ) ^ (-c) :=
  cor_seed_wins CompletionProof.completion_proved hlam

/-- **Corollary `cor:seed`, the seed loses**, with no hypothesis. -/
theorem cor_seed_loses_proved {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : lam < 4 / π ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ θ : ℝ, 0 < θ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n],
      ∀ (c₀ : Config n) (i_s : Fin n), |(size n i_s c₀ : ℝ) - lam * log n| ≤ θ * log n →
      (chain n c₀).real {ω | SeedWins n i_s ω} ≤ (n : ℝ) ^ (-c) :=
  cor_seed_loses CompletionProof.completion_proved hlam0 hlam

/-- **Corollary `cor:diversity`**, with no hypothesis. -/
theorem diversity_unconditional {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ κ : ℝ, 0 < κ → ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n],
      ∀ c₀ : Config n, (∀ i, (size n i c₀ : ℝ) ≤ η * log n) →
      (chain n c₀).real {ω | ¬ ∃ T : ℕ, (∃ i, size n i (ω T) = n) ∧ (∀ t < T, ¬ ∃ i, size n i (ω t) = n) ∧
        (1 - κ) * numOpinions n c₀ ≤ numOpinions n (ω ⌊(1 - ε) * T⌋₊) ∧
        numOpinions n (ω ⌊(1 - ε) * T⌋₊) ≤ numOpinions n c₀ ∧
        ∀ i, (size n i (ω ⌊(1 - ε) * T⌋₊) : ℝ) < R * log n + 1} ≤ κ :=
  ReportFacts.diversity_proved CompletionProof.completion_proved hε0 hε1

/-- **Theorem `thm:main`, moments**, with no hypothesis. -/
theorem thm_main_moments_proved {p : ℝ} (hp : 0 < p) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n],
      (∀ c₀ : Config n,
        ∫⁻ ω, consTime n ω ^ p ∂(chain n c₀) ≤ ENNReal.ofReal ((π ^ 2 / 4 + ε) * n / log n) ^ p) ∧
      (∀ c₀ : Config n, (∀ i, (size n i c₀ : ℝ) ≤ η * log n) →
        ENNReal.ofReal ((π ^ 2 / 4 - ε) * n / log n) ^ p ≤ ∫⁻ ω, consTime n ω ^ p ∂(chain n c₀)) :=
  thm_main_moments CompletionProof.completion_proved hp hε

/-- **Corollary `cor:seed`, moments**, with no hypothesis. -/
theorem cor_seed_moments_proved {lam ε p : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    (hp : 0 < p) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n],
      ∀ (c₀ : Config n) (i_s : Fin n), |(size n i_s c₀ : ℝ) - lam * log n| ≤ θ * log n →
      (∀ i, i ≠ i_s → (size n i c₀ : ℝ) ≤ η * log n) →
      ENNReal.ofReal ((min (π ^ 2 / 4) (1 / lam) - ε) * n / log n) ^ p
          ≤ ∫⁻ ω, consTime n ω ^ p ∂(chain n c₀) ∧
      ∫⁻ ω, consTime n ω ^ p ∂(chain n c₀)
          ≤ ENNReal.ofReal ((min (π ^ 2 / 4) (1 / lam) + ε) * n / log n) ^ p :=
  cor_seed_moments CompletionProof.completion_proved hlam hε hp

/-- **Corollary `cor:diversity`**, the report's limit form (largest initial group `o(log n)`), with no hypothesis. -/
theorem diversity_tendsto_proved
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ c₀ : ∀ n : ℕ, Config (n + 1),
      (∀ η : ℝ, 0 < η → ∀ᶠ n in Filter.atTop, ∀ i, (size (n + 1) i (c₀ n) : ℝ) ≤ η * log ((n + 1 : ℕ) : ℝ)) →
      ∀ κ : ℝ, 0 < κ → Filter.Tendsto (fun n => (chain (n + 1) (c₀ n)).real {ω | ¬ ∃ T : ℕ,
        (∃ i, size (n + 1) i (ω T) = n + 1) ∧ (∀ t < T, ¬ ∃ i, size (n + 1) i (ω t) = n + 1) ∧
        (1 - κ) * numOpinions (n + 1) (c₀ n) ≤ numOpinions (n + 1) (ω ⌊(1 - ε) * T⌋₊) ∧
        numOpinions (n + 1) (ω ⌊(1 - ε) * T⌋₊) ≤ numOpinions (n + 1) (c₀ n) ∧
        ∀ i, (size (n + 1) i (ω ⌊(1 - ε) * T⌋₊) : ℝ) < R * log ((n + 1 : ℕ) : ℝ) + 1}) Filter.atTop (nhds 0) :=
  ReportFacts.diversity_tendsto (ReportFacts.hmain_of_completion CompletionProof.completion_proved) hε0 hε1

end ReportFacts.Main
