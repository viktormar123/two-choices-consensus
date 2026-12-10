import ReportFacts.Completion.PairEscapeAux1

/-!
# Helpers for `PairEscape.lean` (L6): the tail second moment of one round's bias noise

`pair_tail`: on `pairSet`, with `x ≥ 1600 log² n` and `n ≥ 3`,
`𝔼[ξ²·1{|ξ| ≥ √(4000x)}] ≤ 1.25·10⁻⁶x²/n`, where `ξ = b(c') - m(c)`. Proof: I4 with the two-sided mgf bound
from W3 (`B = 1`), at `λ = min(√(4000x)/(4V'), 3/16)`, `V' = 25x²/n`.
-/

open Real MeasureTheory ProbabilityTheory Filter Set

namespace ReportFacts.CompletionProof

open TwoChoices

lemma bernsteinG_two_le {l : ℝ} (hl0 : 0 < l) (hl : l ≤ 3 / 16) :
    0 ≤ bernsteinG 2 (2 * l) ∧ bernsteinG 2 (2 * l) ≤ 8 / 3 * l ^ 2 := by
  unfold bernsteinG
  have hd : 3 / 2 ≤ 2 * (1 - 2 * l * 2 / 3) := by linarith
  have hd0 : 0 < 2 * (1 - 2 * l * 2 / 3) := by linarith
  constructor
  · positivity
  · rw [div_le_iff₀ hd0]
    nlinarith [sq_nonneg l]

lemma exp_24_ge : (1e10 : ℝ) ≤ exp 24 := by
  have h := Real.exp_one_gt_d9
  have : exp 24 = exp 1 ^ 24 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  calc (1e10 : ℝ) ≤ 2.7182818283 ^ 24 := by norm_num
    _ ≤ exp 1 ^ 24 := pow_le_pow_left₀ (by norm_num) h.le 24

lemma exp_neg_24_le : exp (-24) ≤ (1e-10 : ℝ) := by
  rw [Real.exp_neg]
  calc (exp 24)⁻¹ ≤ (1e10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) exp_24_ge
    _ = 1e-10 := by norm_num

lemma one_le_log_of_three_le {N : ℝ} (hN : 3 ≤ N) : 1 ≤ log N := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

/-- The numerics of the tail bound. -/
lemma tail_numeric {N x V : ℝ} (hN : 3 ≤ N) (hx : 1600 * log N ^ 2 ≤ x) (hxN : 1.8 * x ≤ N)
    (hV0 : 0 ≤ V) (hV : V ≤ 25 * x ^ 2 / N) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 3 / 16 ∧
      4 / l ^ 2 * exp (-(l * √(4000 * x)) + V * bernsteinG 2 (2 * l)) ≤ 1.25e-6 * x ^ 2 / N := by
  have hlog := one_le_log_of_three_le hN
  have hN0 : 0 < N := by linarith
  have hx1 : 1600 ≤ x := by nlinarith
  have hx0 : 0 < x := by linarith
  set a := √(4000 * x) with ha_def
  have ha2 : a ^ 2 = 4000 * x := Real.sq_sqrt (by linarith)
  have ha0 : 0 < a := Real.sqrt_pos.2 (by linarith)
  by_cases hcase : a * N / (100 * x ^ 2) ≤ 3 / 16
  · -- Case A: `l = a/(4V')`.
    set l := a * N / (100 * x ^ 2) with hl_def
    have hl0 : 0 < l := by positivity
    refine ⟨l, hl0, hcase, ?_⟩
    obtain ⟨hg0, hg⟩ := bernsteinG_two_le hl0 hcase
    have hla : l * a = 40 * (N / x) := by
      rw [hl_def]; field_simp; rw [ha2]; ring
    have hl2 : l ^ 2 = 0.4 * N ^ 2 / x ^ 3 := by
      rw [hl_def, div_pow, mul_pow, ha2]; field_simp; ring
    have hVl : V * l ^ 2 ≤ 10 * (N / x) := by
      calc V * l ^ 2 ≤ 25 * x ^ 2 / N * l ^ 2 := mul_le_mul_of_nonneg_right hV (sq_nonneg _)
        _ = 10 * (N / x) := by rw [hl2]; field_simp; ring
    have hu : 1.8 ≤ N / x := by rw [le_div_iff₀ hx0]; linarith
    have hE : -(l * a) + V * bernsteinG 2 (2 * l) ≤ -24 := by
      have : V * bernsteinG 2 (2 * l) ≤ V * (8 / 3 * l ^ 2) := mul_le_mul_of_nonneg_left hg hV0
      nlinarith
    have hexp : exp (-(l * a) + V * bernsteinG 2 (2 * l)) ≤ 1e-10 :=
      (Real.exp_le_exp.2 hE).trans exp_neg_24_le
    have hpre : 4 / l ^ 2 = 10 * x ^ 3 / N ^ 2 := by rw [hl2]; field_simp; ring
    rw [hpre]
    have hxN' : x / N ≤ 1 := by rw [div_le_one hN0]; linarith
    calc 10 * x ^ 3 / N ^ 2 * exp (-(l * a) + V * bernsteinG 2 (2 * l))
        ≤ 10 * x ^ 3 / N ^ 2 * 1e-10 := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 1e-9 * (x ^ 2 / N) * (x / N) := by field_simp; ring
      _ ≤ 1e-9 * (x ^ 2 / N) * 1 := mul_le_mul_of_nonneg_left hxN' (by positivity)
      _ ≤ 1.25e-6 * x ^ 2 / N := by
        rw [mul_one, show 1.25e-6 * x ^ 2 / N = 1.25e-6 * (x ^ 2 / N) by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · -- Case B: `l = 3/16`.
    push Not at hcase
    refine ⟨3 / 16, by norm_num, le_rfl, ?_⟩
    obtain ⟨hg0, hg⟩ := bernsteinG_two_le (l := 3 / 16) (by norm_num) le_rfl
    have hV' : 25 * x ^ 2 / N < 4 / 3 * a := by
      rw [lt_div_iff₀ (by positivity)] at hcase
      rw [div_lt_iff₀ hN0]
      nlinarith
    have hE : -(3 / 16 * a) + V * bernsteinG 2 (2 * (3 / 16)) ≤ -(a / 16) := by
      have h1 : V * bernsteinG 2 (2 * (3 / 16)) ≤ V * (8 / 3 * (3 / 16) ^ 2) :=
        mul_le_mul_of_nonneg_left hg hV0
      nlinarith
    -- `a ≥ 63 √x ≥ 2520 log N`
    have hsx : 40 * log N ≤ √x := Real.le_sqrt_of_sq_le (by nlinarith)
    have ha63 : 63 * √x ≤ a := by
      rw [ha_def, Real.sqrt_mul (by norm_num)]
      exact mul_le_mul_of_nonneg_right
        (Real.le_sqrt_of_sq_le (by norm_num)) (Real.sqrt_nonneg _)
    have hlogN : log N + 24 ≤ a / 16 := by nlinarith
    have hexp : exp (-(3 / 16 * a) + V * bernsteinG 2 (2 * (3 / 16))) ≤ 1e-10 / N := by
      calc exp (-(3 / 16 * a) + V * bernsteinG 2 (2 * (3 / 16))) ≤ exp (-(log N) + -24) :=
            Real.exp_le_exp.2 (by linarith)
        _ = exp (-24) / N := by
            rw [Real.exp_add, Real.exp_neg, Real.exp_log hN0]; field_simp
        _ ≤ 1e-10 / N := div_le_div_of_nonneg_right exp_neg_24_le hN0.le
    calc 4 / (3 / 16) ^ 2 * exp (-(3 / 16 * a) + V * bernsteinG 2 (2 * (3 / 16)))
        ≤ 4 / (3 / 16) ^ 2 * (1e-10 / N) := mul_le_mul_of_nonneg_left hexp (by norm_num)
      _ ≤ 1.25e-6 * x ^ 2 / N := by
        rw [show 4 / (3 / 16 : ℝ) ^ 2 * (1e-10 / N) = (4 / (3 / 16) ^ 2 * 1e-10) / N by ring]
        apply div_le_div_of_nonneg_right _ hN0.le
        nlinarith

variable {n : ℕ} [NeZero n]

/-- **The tail second moment of the bias noise.** -/
lemma pair_tail (hF1 : GmeanEq_stmt) (hW3 : WeightedMgf_stmt) (hF2 : PairVar_stmt) (hI4 : TailMoment_stmt)
    {x : ℝ} {i j : Fin n} (hij : i ≠ j) {c : Config n} (hc : c ∈ pairSet n x i j) (hn : 3 ≤ n)
    (hxC : 1600 * log n ^ 2 ≤ x) :
    ∫ σ, {u : ℝ | √(4000 * x) ≤ |u|}.indicator (fun u => u ^ 2)
        (bias n i j (update n c σ) - wmean n c (pairW i j)) ∂(sampleLaw n)
      ≤ 1.25e-6 * x ^ 2 / n := by
  obtain ⟨hx0, hxn, -, -⟩ := pair_facts hF1 hij hc
  obtain ⟨hv0, hv⟩ := hF2 n x i j hij c hc
  have hvnn : 0 ≤ wvar n c (pairW i j) := le_trans (by positivity) hv0
  obtain ⟨l, hl0, hl, hbound⟩ := tail_numeric (N := (n : ℝ)) (by exact_mod_cast hn) hxC hxn.le hvnn hv
  set m := wmean n c (pairW i j)
  set ξ : Samples n → ℝ := fun σ => bias n i j (update n c σ) - m with hξ
  have hB : ∀ k, |pairW i j k| ≤ 1 := fun k => by
    unfold pairW; split_ifs <;> simp
  have hmgf : ∀ s : ℝ, s ^ 2 = 1 →
      ∫ σ, exp (2 * l * (s * ξ σ)) ∂(sampleLaw n)
        ≤ exp (wvar n c (pairW i j) * bernsteinG 2 (2 * l)) := fun s hs => by
    have h := hW3 n c (pairW i j) 1 hB (2 * l) s (by linarith) (by linarith) hs
    simp only [mul_one] at h
    convert h using 4 with σ
    simp [ξ, pe_wsum_pairW hij, m]
  have hK : ∀ σ, |ξ σ| ≤ ∑ τ, |ξ τ| := fun σ =>
    Finset.single_le_sum (f := fun τ => |ξ τ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ σ)
  have h := hI4 (Samples n) (sampleLaw n) ξ (∑ τ, |ξ τ|) 2 (wvar n c (pairW i j)) l (√(4000 * x))
    (Measurable.of_discrete) hK hl0 (by norm_num) (by linarith)
    (by simpa using hmgf 1 (by norm_num))
    (by simpa using hmgf (-1) (by norm_num))
  refine le_trans (le_of_eq ?_) (h.trans hbound)
  rfl

end ReportFacts.CompletionProof
