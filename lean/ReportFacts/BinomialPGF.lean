import Mathlib

/-!
# The binomial generating function (proof of Lemma `lem:comparison`)

For `Γ ~ Bin(m, p)`: `𝔼[x^Γ] = (1 - p + p·x)^m`, and for `a ≥ 0`, `𝔼[(1+a)^Γ] ≤ e^{m·p·a}`.
The report uses this with `m = n - j`, `p = (j/n)²` and `a = s/j²`, where `(1 + s/n²)^{n-j} ≤ e^{s/n}`.
-/

open Real MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace ReportFacts

/-- `𝔼[x^Γ] = (1 - p + p·x)^m` for `Γ ~ Bin(m, p)`. -/
theorem integral_pow_binomial (m : ℕ) (p : I) (x : ℝ) :
    ∫ k, x ^ k ∂Bin(m, p) = (1 - p + p * x) ^ m := by
  rw [integral_binomial, ← Nat.range_succ_eq_Iic, add_comm (1 - (p : ℝ)), add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul, mul_pow]; ring

/-- `𝔼[(1+a)^Γ] ≤ e^{m·p·a}` for `Γ ~ Bin(m, p)` and `a ≥ 0`. -/
theorem integral_one_add_pow_binomial_le (m : ℕ) (p : I) {a : ℝ} (ha : 0 ≤ a) :
    ∫ k, (1 + a) ^ k ∂Bin(m, p) ≤ exp (m * p * a) := by
  rw [integral_pow_binomial, show 1 - (p : ℝ) + p * (1 + a) = p * a + 1 by ring]
  have hpa : 0 ≤ (p : ℝ) * a := mul_nonneg p.2.1 ha
  calc ((p : ℝ) * a + 1) ^ m ≤ exp ((p : ℝ) * a) ^ m :=
        pow_le_pow_left₀ (by linarith) (add_one_le_exp _) m
    _ = exp (m * p * a) := by rw [← exp_nat_mul]; ring_nf

/-- The step of Lemma `lem:comparison`: for `1 ≤ j ≤ n` and `s ≥ 0`,
`(1 + (j/n)²·(s/j²))^{n-j} ≤ e^{s/n}`. -/
theorem comparison_step {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) {s : ℝ} (hs : 0 ≤ s) :
    (1 + ((j : ℝ) / n) ^ 2 * (s / (j : ℝ) ^ 2)) ^ (n - j) ≤ exp (s / n) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hj hjn)
  have heq : ((j : ℝ) / n) ^ 2 * (s / (j : ℝ) ^ 2) = s / (n : ℝ) ^ 2 := by field_simp
  rw [heq]
  calc (1 + s / (n : ℝ) ^ 2) ^ (n - j) ≤ exp (s / (n : ℝ) ^ 2) ^ (n - j) :=
        pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (s / (n : ℝ) ^ 2)]) _
    _ = exp (((n - j : ℕ) : ℝ) * (s / (n : ℝ) ^ 2)) := by rw [← exp_nat_mul]
    _ ≤ exp (s / n) := by
        apply exp_le_exp.mpr
        have : ((n - j : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n j
        calc ((n - j : ℕ) : ℝ) * (s / (n : ℝ) ^ 2) ≤ n * (s / (n : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ = s / n := by field_simp

end ReportFacts
