import ReportFacts.QUpper.AssemblyQ
import ReportFacts.QUpper.LargeFinishQ
import ReportFacts.QUpper.TiltQ

/-!
# The uniform upper bound for the `q`-sample chain, with `lem:largefinish` discharged

`upper_uniform_q_of_tilt`: `upper_uniform_q_of` with `LargeFinishQ` supplied by `largefinish_uniform_q`.
`upper_uniform_q`: Theorem `thm:qupper` (Theorem 4.4), unconditional, with `TiltQStmt` supplied by `TiltQ.tiltQ`.
-/

open Real

namespace ReportFacts.QSample

theorem largeFinishQ_holds (q : ℕ) [NeZero q] (hq : 3 ≤ q) {ε : ℝ} (hε : 0 < ε) : LargeFinishQ q ε :=
  largefinish_uniform_q q hq hε

/-- **The uniform upper bound for the `q`-sample chain, given Lemma `lem:tilt` at power `q`.** -/
theorem upper_uniform_q_of_tilt (q : ℕ) [NeZero q] (hq : 3 ≤ q) (hTilt : TiltQStmt q) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ c₀ : Config n,
      (chain n q c₀).real {ω | ∀ k : ℕ, (k : ℝ) ≤ (ReportFacts.C q + ε) * ((n : ℝ) / log n) ^ (q - 1) →
        ¬ TwoChoices.consensus n (ω k)} ≤ (n : ℝ) ^ (-c) :=
  upper_uniform_q_of q hq hTilt hε (largeFinishQ_holds q hq (by positivity))

theorem tiltQStmt_holds (q : ℕ) [NeZero q] (hq : 3 ≤ q) : TiltQStmt q :=
  fun _K _C₁ _U _ρ hK hC₁ hU hρ => by
    obtain ⟨n₀, h⟩ := TiltQ.tiltQ hq hK hC₁ hU hρ
    exact ⟨n₀, fun n hn _ y i₀ J j₀ => h n hn y i₀ J j₀⟩

/-- **Theorem `thm:qupper` (Theorem 4.4): the uniform upper bound for the `q`-sample chain.** For `q ≥ 3` and `ε > 0` there
are `c > 0` and `n₀` such that for `n ≥ n₀` and every start, the probability that no consensus occurs at any time
`k ≤ (𝒞_q + ε)·(n/log n)^{q-1}` is at most `n^{-c}`. -/
theorem upper_uniform_q (q : ℕ) [NeZero q] (hq : 3 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ c₀ : Config n,
      (chain n q c₀).real {ω | ∀ k : ℕ, (k : ℝ) ≤ (ReportFacts.C q + ε) * ((n : ℝ) / log n) ^ (q - 1) →
        ¬ TwoChoices.consensus n (ω k)} ≤ (n : ℝ) ^ (-c) :=
  upper_uniform_q_of_tilt q hq (tiltQStmt_holds q hq) hε

end ReportFacts.QSample
