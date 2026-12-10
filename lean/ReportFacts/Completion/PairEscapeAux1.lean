import ReportFacts.Completion.Statements

/-!
# Helpers for `PairEscape.lean` (L6): deterministic and one-round facts

* `sum_pairW`, `pe_wsum_pairW`, `pe_wmean_pairW`: the bias as a weighted count and its one-round mean.
* `pair_facts`: on `pairSet`, `x > 0`, `1.8x < n`, and `b² ≤ m² ≤ 4b²` for the bias `b` and its mean `m`.
* `pair_drift`: on `pairSet`, `𝔼 b(c')² - b(c)² ≥ 10⁻⁵x²/n`.
* `pair_overshoot`: on `pairSet` with `b² < 4000x`, `b(c')² ≤ 40000x + 2·ξ²·1{|ξ| ≥ √(4000x)}`, `ξ = b(c') - m`.
-/

open Real MeasureTheory ProbabilityTheory Filter Set

namespace ReportFacts.CompletionProof

open TwoChoices

variable {n : ℕ}

lemma sum_pairW {i j : Fin n} (hij : i ≠ j) (g : Fin n → ℝ) :
    ∑ k, pairW i j k * g k = g i - g j := by
  rw [Fintype.sum_eq_add i j hij (fun k hk => by simp [pairW, hk.1, hk.2])]
  simp [pairW, Ne.symm hij]
  ring

lemma pe_wsum_pairW {i j : Fin n} (hij : i ≠ j) (c : Config n) :
    wsum n c (pairW i j) = bias n i j c := by
  unfold wsum bias
  exact sum_pairW hij _

lemma pe_wmean_pairW [NeZero n] {i j : Fin n} (hij : i ≠ j) (c : Config n) :
    wmean n c (pairW i j) = gmean n i c - gmean n j c := by
  unfold wmean gmean
  rw [Finset.sum_comm]
  have : ∀ k, ∑ v, lp n c v k * pairW i j k = pairW i j k * ∑ v, lp n c v k := fun k => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp_rw [this]
  exact sum_pairW hij _

lemma size_add_size_le {i j : Fin n} (hij : i ≠ j) (c : Config n) :
    (size n i c : ℝ) + size n j c ≤ n := by
  rw [← sum_size n c, ← Finset.sum_pair hij (f := fun k => (size n k c : ℝ))]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => Nat.cast_nonneg _)

/-- On the pair set: `x > 0`, `1.8x < n`, and `b² ≤ m² ≤ 4b²`. -/
lemma pair_facts [NeZero n] (hF1 : GmeanEq_stmt) {x : ℝ} {i j : Fin n} (hij : i ≠ j) {c : Config n}
    (hc : c ∈ pairSet n x i j) :
    0 < x ∧ 1.8 * x < n ∧ bias n i j c ^ 2 ≤ wmean n c (pairW i j) ^ 2 ∧
      wmean n c (pairW i j) ^ 2 ≤ 4 * bias n i j c ^ 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  have hx : 0 < x := by linarith
  have hsum := size_add_size_le hij c
  have hD0 := collision_nonneg n c
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  refine ⟨hx, by linarith, ?_⟩
  set Ni := (size n i c : ℝ)
  set Nj := (size n j c : ℝ)
  set D := collision n c
  have hm : wmean n c (pairW i j) = bias n i j c * (1 + (Ni + Nj - D) / n) := by
    rw [pe_wmean_pairW hij, hF1, hF1]
    unfold bias
    field_simp
    ring
  set ρ := (Ni + Nj - D) / n
  have hρ0 : 0 ≤ ρ := div_nonneg (by linarith) hn.le
  have hρ1 : ρ ≤ 1 := by rw [div_le_one hn]; linarith
  rw [hm, mul_pow]
  constructor
  · nlinarith [mul_nonneg (sq_nonneg (bias n i j c)) (show 0 ≤ (1 + ρ) ^ 2 - 1 by nlinarith)]
  · nlinarith [mul_nonneg (sq_nonneg (bias n i j c)) (show 0 ≤ 4 - (1 + ρ) ^ 2 by nlinarith)]

lemma integrable_samples [NeZero n] (g : Samples n → ℝ) : Integrable g (sampleLaw n) :=
  Integrable.of_finite

/-- **Drift of the squared bias.** -/
lemma pair_drift [NeZero n] (hF1 : GmeanEq_stmt) (hW1 : WeightedMean_stmt) (hW2 : WeightedVar_stmt)
    (hF2 : PairVar_stmt) {x : ℝ} {i j : Fin n} (hij : i ≠ j) {c : Config n}
    (hc : c ∈ pairSet n x i j) :
    1e-5 * x ^ 2 / n ≤ ∫ σ, bias n i j (update n c σ) ^ 2 ∂(sampleLaw n) - bias n i j c ^ 2 := by
  obtain ⟨-, -, hbm, -⟩ := pair_facts hF1 hij hc
  have hv := (hF2 n x i j hij c hc).1
  set m := wmean n c (pairW i j)
  set S : Samples n → ℝ := fun σ => wsum n (update n c σ) (pairW i j)
  have h1 : ∫ σ, S σ ∂(sampleLaw n) = m := hW1 n c _
  have h2 : ∫ σ, (S σ - m) ^ 2 ∂(sampleLaw n) = wvar n c (pairW i j) := hW2 n c _
  have hsq : (fun σ => bias n i j (update n c σ) ^ 2)
      = fun σ => (S σ - m) ^ 2 + (2 * m * S σ - m ^ 2) := by
    funext σ; simp only [S, pe_wsum_pairW hij]; ring
  have hE : ∫ σ, bias n i j (update n c σ) ^ 2 ∂(sampleLaw n) = wvar n c (pairW i j) + m ^ 2 := by
    rw [hsq, integral_add (integrable_samples _) (integrable_samples _),
      integral_sub (integrable_samples _) (integrable_samples _), integral_const_mul, h1, h2]
    simp
    ring
  rw [hE]
  linarith

/-- **Pointwise overshoot bound.** -/
lemma pair_overshoot [NeZero n] (hF1 : GmeanEq_stmt) {x : ℝ} {i j : Fin n} (hij : i ≠ j) {c : Config n}
    (hc : c ∈ pairSet n x i j) (hb : bias n i j c ^ 2 < 4000 * x) (c' : Config n) :
    bias n i j c' ^ 2 ≤ 40000 * x + 2 * ({u : ℝ | √(4000 * x) ≤ |u|}.indicator (fun u => u ^ 2)
      (bias n i j c' - wmean n c (pairW i j))) := by
  obtain ⟨hx, -, -, hm4⟩ := pair_facts hF1 hij hc
  set m := wmean n c (pairW i j)
  set ξ := bias n i j c' - m
  have hsplit : bias n i j c' ^ 2 ≤ 2 * m ^ 2 + 2 * ξ ^ 2 := by
    have : bias n i j c' = m + ξ := by simp [ξ]
    rw [this]; nlinarith [sq_nonneg (m - ξ)]
  by_cases ha : √(4000 * x) ≤ |ξ|
  · rw [indicator_of_mem (show ξ ∈ {u : ℝ | √(4000 * x) ≤ |u|} from ha)]
    linarith
  · rw [indicator_of_notMem (show ξ ∉ {u : ℝ | √(4000 * x) ≤ |u|} from ha)]
    have ha' := abs_lt.1 (lt_of_not_ge ha)
    have h4 : ξ ^ 2 < 4000 * x := by
      have := sq_lt_sq' ha'.1 ha'.2
      rwa [Real.sq_sqrt (by linarith)] at this
    rw [mul_zero, add_zero]
    linarith

end ReportFacts.CompletionProof
