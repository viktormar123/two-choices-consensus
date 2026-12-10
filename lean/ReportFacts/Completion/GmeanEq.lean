import ReportFacts.Completion.Statements

/-!
# F1: the one-round mean of a group size

`gmean_k = N_k (1 + (N_k - D)/n)`, by splitting `∑_v lp n c v k` over holders and outsiders of `k`.
-/

open Real MeasureTheory ProbabilityTheory Finset

namespace ReportFacts.CompletionProof

open TwoChoices

theorem gmeanEq_proved : GmeanEq_stmt := by
  intro n _ k c
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  set N : ℝ := (size n k c : ℝ) with hN
  set D : ℝ := collision n c
  have hterm : ∀ v, lp n c v k = if c v = k then 1 - D / n + (N / n) ^ 2 else (N / n) ^ 2 := by
    intro v
    split_ifs with h
    · exact lab_prob_in n c v k h
    · exact lab_prob_out n c v k h
  have hcard : ((univ.filter fun v => c v = k).card : ℝ) = N := rfl
  have hcard' : ((univ.filter fun v => ¬ c v = k).card : ℝ) = n - N := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun v => c v = k)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    have h' : ((univ.filter fun v => c v = k).card : ℝ) + (univ.filter fun v => ¬ c v = k).card = n := by
      exact_mod_cast h
    rw [hN, size]; linarith
  rw [gmean, Finset.sum_congr rfl fun v _ => hterm v, Finset.sum_ite, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard, hcard']
  field_simp
  ring

end ReportFacts.CompletionProof
