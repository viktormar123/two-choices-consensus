import ReportFacts.Completion.Assembly
import ReportFacts.Completion.ConsIff
import ReportFacts.Completion.ConsOfPairs
import ReportFacts.Completion.GmeanEq
import ReportFacts.Completion.Weighted
import ReportFacts.Completion.Tangent
import ReportFacts.Completion.PairVar
import ReportFacts.Completion.TailMoment
import ReportFacts.Completion.VarBernstein
import ReportFacts.Completion.WindowIter
import ReportFacts.Completion.Absorb
import ReportFacts.Completion.PhaseA
import ReportFacts.Completion.DLow
import ReportFacts.Completion.Vanish
import ReportFacts.Completion.BigGroup
import ReportFacts.Completion.PairEscape
import ReportFacts.Completion.PairGrow
import ReportFacts.Completion.PairBreak
import ReportFacts.Completion.Stage

/-!
# Theorem `thm:completion`, proved

D'Archivio's completion theorem for 2-Choices, in the form the report quotes it: there is `C₀ > 0` such that, for all
large `n`, from any start whose largest group has at least `C₀·log² n` holders, consensus is reached within
`C₀·n·log n/M` rounds except with probability at most `n^{-2}`. The proof follows `COMPLETION_BLUEPRINT.md`.
-/

namespace ReportFacts.CompletionProof

/-- **Theorem `thm:completion`.** -/
theorem completion_proved : ∃ C₀ : ℝ, 0 < C₀ ∧ Main.Completion C₀ :=
  completion_of_all consIff_proved consOfPairs_proved gmeanEq_proved weightedMean_proved weightedVar_proved
    weightedMgf_proved tangent_proved pairVar_proved tailMoment_proved varBernstein_proved windowIter_proved
    absorb_proved phaseA_of_proved dLow_of_proved vanish_of_proved bigGroup_of_proved pairEscape_of_proved
    pairGrow_of_proved pairBreak_of_proved stage_of_proved

end ReportFacts.CompletionProof
