import ReportFacts.Completion.Statements

/-!
# D1: `n ≤ D` iff consensus

If there is no consensus, every group has at most `n - 1` members, so `∑ N_k² ≤ (n-1)∑ N_k = (n-1)n < n²`.
Under consensus on `i`, `N_i = n` and every other group is empty, so `D = n²/n = n`.
-/

open Finset

namespace ReportFacts.CompletionProof

open TwoChoices

theorem consIff_proved : ConsIff_stmt := by
  intro n _ c
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  rw [collision, le_div_iff₀ hn]
  constructor
  · intro hD
    by_contra hnc
    -- every group has at most `n - 1` members
    have hle : ∀ k, (size n k c : ℝ) ≤ n - 1 := by
      intro k
      have hlt : size n k c < n := by
        refine lt_of_le_of_ne ?_ fun heq => hnc ⟨k, fun v => ?_⟩
        · have := Finset.card_filter_le (univ : Finset (Fin n)) (fun v => c v = k)
          rw [Finset.card_univ, Fintype.card_fin] at this
          exact this
        · have h2 : (univ.filter fun v => c v = k).card = (univ : Finset (Fin n)).card := by
            rw [Finset.card_univ, Fintype.card_fin]; exact heq
          exact Finset.card_filter_eq_iff.1 h2 v (mem_univ v)
      have : (size n k c : ℝ) + 1 ≤ n := by exact_mod_cast hlt
      linarith
    have hsum : ∑ k, (size n k c : ℝ) ^ 2 ≤ ∑ k, (n - 1 : ℝ) * size n k c :=
      Finset.sum_le_sum fun k _ => by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hle k) (Nat.cast_nonneg _)
    rw [← Finset.mul_sum, sum_size] at hsum
    nlinarith
  · rintro ⟨i, hi⟩
    have hsz : ∀ k, (size n k c : ℝ) = if k = i then (n : ℝ) else 0 := by
      intro k
      have hf : (univ.filter fun v => c v = k) = if k = i then univ else ∅ := by
        split_ifs with hk
        · ext v; simp [hi v, hk]
        · ext v; simp [hi v, Ne.symm hk]
      rw [size, hf]
      split_ifs <;> simp
    simp_rw [hsz, ite_pow]
    simp [sq]

end ReportFacts.CompletionProof
