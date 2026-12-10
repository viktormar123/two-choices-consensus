import ReportFacts.Completion.Statements

/-!
# D2: if every pair of opinions has an empty member, there is consensus
-/

open Finset

namespace ReportFacts.CompletionProof

open TwoChoices

theorem consOfPairs_proved : ConsOfPairs_stmt := by
  intro n _ c h
  refine ⟨c 0, fun v => ?_⟩
  by_contra hne
  have hpos : ∀ w : Fin n, 0 < size n (c w) c := fun w =>
    Finset.card_pos.2 ⟨w, by simp⟩
  rcases h (c v) (c 0) hne with h1 | h1
  · exact (hpos v).ne' h1
  · exact (hpos 0).ne' h1

end ReportFacts.CompletionProof
