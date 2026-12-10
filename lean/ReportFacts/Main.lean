import ReportFacts.MainAux9

/-!
# Theorem `thm:main` and Corollary `cor:seed`

This file collects the final statements. The proofs are in `MainAux1`–`MainAux9`.

The completion theorem `thm:completion` (D'Archivio) is the only assumed input. It is the explicit hypothesis
`∃ C₀, 0 < C₀ ∧ Completion C₀` (see `MainAux2`): for large `n`, from any start whose largest group has at least
`C₀ log² n` holders, consensus is reached within `C₀ · n log n / max_i N_i(0)` steps except with probability `1/n²`.

The consensus time `T` is the first step `k` with `consensus n (ω k)`. "`T > x`" is written as
"no consensus at any integer step `k ≤ x`", and "`T ≤ x`" as "consensus at some integer step `k ≤ x`".
`consTime n ω` is the hitting time of consensus as an extended nonnegative real.

The moment bounds are in `MainMoments.lean`. Not formalized: the sequence (limit) forms of the statements, which
follow from the explicit forms here.
-/

open Real MeasureTheory ProbabilityTheory Filter Set

namespace ReportFacts.Main

open TwoChoices

/-- **Theorem `thm:main`, explicit form.** Assume the completion theorem `thm:completion`. For every `ε > 0` there are
`c, η > 0` and `n₀` such that for `n ≥ n₀`:

1. from every start, `ℙ(T > (π²/4 + ε)·n/log n) ≤ n^{-c}`;
2. from every start whose groups all have at most `η log n` holders, `ℙ(T ≤ (π²/4 - ε)·n/log n) ≤ n^{-c}`;
3. from every start, `E[T] ≤ (π²/4 + ε)·n/log n`;
4. from every start whose groups all have at most `η log n` holders, `E[T] ≥ (π²/4 - ε)·n/log n`.

The all-distinct start of the report satisfies the condition of parts 2 and 4 (see `thm_main_distinct`). -/
theorem thm_main (hcomp : ∃ C₀, 0 < C₀ ∧ Completion C₀) {ε : ℝ} (hε : 0 < ε) :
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
        ENNReal.ofReal ((π ^ 2 / 4 - ε) * n / log n) ≤ ∫⁻ ω, consTime n ω ∂(chain n c₀)) := by
  obtain ⟨c, hc, η₁, hη₁, n₁, hp⟩ := main_prob hcomp hε
  obtain ⟨n₂, hmu⟩ := mean_upper hcomp hε
  obtain ⟨η₂, hη₂, n₃, hml⟩ := mean_lower hε
  refine ⟨c, hc, min η₁ η₂, lt_min hη₁ hη₂, max n₁ (max n₂ n₃), fun n hn _ => ?_⟩
  have h1 : n₁ ≤ n := le_of_max_le_left hn
  have h2 : n₂ ≤ n := le_of_max_le_left (le_of_max_le_right hn)
  have h3 : n₃ ≤ n := le_of_max_le_right (le_of_max_le_right hn)
  have hlog : 0 ≤ log n := log_natCast_nonneg n
  refine ⟨(hp n h1).1, fun c₀ hc₀ => (hp n h1).2 c₀ fun i => ?_, hmu n h2, fun c₀ hc₀ => hml n h3 c₀ fun i => ?_⟩
  · exact (hc₀ i).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hlog)
  · exact (hc₀ i).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hlog)

/-- In a start where all agents hold distinct opinions, every group has at most one holder. -/
lemma size_le_one_of_injective {n : ℕ} {c₀ : Config n} (h : Function.Injective c₀) (i : Fin n) :
    size n i c₀ ≤ 1 := by
  unfold size
  exact Finset.card_le_one.2 fun a ha b hb => h ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)

/-- **Theorem `thm:main` from the all-distinct start.** Assume `thm:completion`. For every `ε > 0` there are `c > 0`
and `n₀` such that for `n ≥ n₀` and every start in which all agents hold distinct opinions,
`ℙ(T ≤ (π²/4 - ε)·n/log n) ≤ n^{-c}`, `ℙ(T > (π²/4 + ε)·n/log n) ≤ n^{-c}`, and
`(π²/4 - ε)·n/log n ≤ E[T] ≤ (π²/4 + ε)·n/log n`. -/
theorem thm_main_distinct (hcomp : ∃ C₀, 0 < C₀ ∧ Completion C₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ c₀ : Config n, Function.Injective c₀ →
      (chain n c₀).real {ω | ∃ k : ℕ, (k : ℝ) ≤ (π ^ 2 / 4 - ε) * n / log n ∧ consensus n (ω k)}
          ≤ (n : ℝ) ^ (-c) ∧
      (chain n c₀).real {ω | ∀ k : ℕ, (k : ℝ) ≤ (π ^ 2 / 4 + ε) * n / log n → ¬ consensus n (ω k)}
          ≤ (n : ℝ) ^ (-c) ∧
      ENNReal.ofReal ((π ^ 2 / 4 - ε) * n / log n) ≤ ∫⁻ ω, consTime n ω ∂(chain n c₀) ∧
      ∫⁻ ω, consTime n ω ∂(chain n c₀) ≤ ENNReal.ofReal ((π ^ 2 / 4 + ε) * n / log n) := by
  obtain ⟨c, hc, η, hη, n₁, hm⟩ := thm_main hcomp hε
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 (Tilt.ev_le_log (1 / η))
  refine ⟨c, hc, max n₁ n₂, fun n hn _ c₀ hinj => ?_⟩
  obtain ⟨hA, hB, hC, hD⟩ := hm n (le_of_max_le_left hn)
  have hsmall : ∀ i, (size n i c₀ : ℝ) ≤ η * log n := by
    intro i
    have h1 : (size n i c₀ : ℝ) ≤ 1 := by exact_mod_cast size_le_one_of_injective hinj i
    have h2 : 1 / η ≤ log n := hn₂ n (le_of_max_le_right hn)
    have h3 : 1 ≤ η * log n := by rwa [div_le_iff₀ hη, mul_comm] at h2
    linarith
  exact ⟨hB c₀ hsmall, hA c₀, hD c₀ hsmall, hC c₀⟩

/-- **Corollary `cor:seed`, explicit form: the consensus time.** Assume `thm:completion`, let `λ > 0`, `ε > 0` and
`m = min(π²/4, 1/λ)`. There are `c, θ, η > 0` and `n₀` such that for `n ≥ n₀` and every start with a seed group `i_s`
of `|N_{i_s}(0) - λ log n| ≤ θ log n` holders and all other groups of at most `η log n` holders,
`ℙ(T ≤ (m - ε)·n/log n) ≤ n^{-c}` and `ℙ(T > (m + ε)·n/log n) ≤ n^{-c}`. -/
theorem cor_seed_time (hcomp : ∃ C₀, 0 < C₀ ∧ Completion C₀) {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ θ : ℝ, 0 < θ ∧ ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n],
      ∀ (c₀ : Config n) (i_s : Fin n), |(size n i_s c₀ : ℝ) - lam * log n| ≤ θ * log n →
      (∀ i, i ≠ i_s → (size n i c₀ : ℝ) ≤ η * log n) →
      (chain n c₀).real {ω | ∃ k : ℕ, (k : ℝ) ≤ (min (π ^ 2 / 4) (1 / lam) - ε) * n / log n ∧
          consensus n (ω k)} ≤ (n : ℝ) ^ (-c) ∧
      (chain n c₀).real {ω | ∀ k : ℕ, (k : ℝ) ≤ (min (π ^ 2 / 4) (1 / lam) + ε) * n / log n →
          ¬ consensus n (ω k)} ≤ (n : ℝ) ^ (-c) :=
  seed_time hcomp hlam hε

/-- **Corollary `cor:seed`, explicit form: the seed wins for `λ > 4/π²`.** Assume `thm:completion`. There are
`c, θ, η > 0` and `n₀` such that for `n ≥ n₀` and every seed start as in `cor_seed_time`, the first consensus is on
the seed's opinion except with probability `n^{-c}`. -/
theorem cor_seed_wins (hcomp : ∃ C₀, 0 < C₀ ∧ Completion C₀) {lam : ℝ} (hlam : 4 / π ^ 2 < lam) :
    ∃ c : ℝ, 0 < c ∧ ∃ θ : ℝ, 0 < θ ∧ ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n],
      ∀ (c₀ : Config n) (i_s : Fin n), |(size n i_s c₀ : ℝ) - lam * log n| ≤ θ * log n →
      (∀ i, i ≠ i_s → (size n i c₀ : ℝ) ≤ η * log n) →
      (chain n c₀).real {ω | ¬ SeedWins n i_s ω} ≤ (n : ℝ) ^ (-c) :=
  seed_wins hcomp hlam

/-- **Corollary `cor:seed`, explicit form: the seed loses for `0 < λ < 4/π²`.** Assume `thm:completion`. There are
`c, θ > 0` and `n₀` such that for `n ≥ n₀` and every start with a group `i_s` of `|N_{i_s}(0) - λ log n| ≤ θ log n`
holders, the first consensus is on the seed's opinion with probability at most `n^{-c}`. -/
theorem cor_seed_loses (hcomp : ∃ C₀, 0 < C₀ ∧ Completion C₀) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : lam < 4 / π ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ θ : ℝ, 0 < θ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n],
      ∀ (c₀ : Config n) (i_s : Fin n), |(size n i_s c₀ : ℝ) - lam * log n| ≤ θ * log n →
      (chain n c₀).real {ω | SeedWins n i_s ω} ≤ (n : ℝ) ^ (-c) :=
  seed_loses hcomp hlam0 hlam

end ReportFacts.Main
