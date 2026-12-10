import Mathlib

/-!
# The mean profile of the `q`-sample rule does not increase entropy

Monograph, Appendix B, Lemma `ne:entropy`, first step. Let `x` be the vector of opinion fractions, with
`x_i ≥ 0` and `∑ x_i = 1`, and let `S = ∑ x_i^q`. In one round of the `q`-sample rule an agent of opinion
`a` ends with opinion `i` with probability `x_i^q + (1 - S)·1{i = a}`, so the expected fraction of `i` is
`y_i = x_i·(1 - S + x_i^{q-1})`. We show `∑ x_i log x_i ≤ ∑ y_i log y_i`, that is, `H(y) ≤ H(x)`.

The monograph sorts the labels and sums by parts. Here we use the tangent bound of `z log z` and a
weighted Chebyshev sum inequality, which needs no sorting.
-/

open Real Finset

namespace ReportFacts.QUpper

/-- Tangent bound for `z ↦ z log z` at `x > 0`. -/
lemma mul_log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    x * log x + (1 + log x) * (y - x) ≤ y * log y := by
  rcases hy.eq_or_lt with rfl | hy
  · simp; linarith
  · have h := one_sub_inv_le_log_of_pos (div_pos hy hx)
    rw [log_div hy.ne' hx.ne', inv_div] at h
    have : y * (1 - x / y) = y - x := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h hy.le]

/-- Weighted Chebyshev sum inequality: if `f` and `g` vary together on the support of the weights `w ≥ 0`,
then `(∑ w f)(∑ w g) ≤ (∑ w)(∑ w f g)`. -/
lemma weighted_chebyshev {ι : Type*} (s : Finset ι) (w f g : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hfg : ∀ i ∈ s, ∀ j ∈ s, 0 < w i → 0 < w j → 0 ≤ (f i - f j) * (g i - g j)) :
    (∑ i ∈ s, w i * f i) * (∑ i ∈ s, w i * g i) ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, w i * f i * g i) := by
  have hdouble : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * ((f i - f j) * (g i - g j)) := by
    refine sum_nonneg fun i hi => sum_nonneg fun j hj => ?_
    rcases (hw i hi).eq_or_lt with h | h
    · rw [← h]; simp
    rcases (hw j hj).eq_or_lt with h' | h'
    · rw [← h']; simp
    exact mul_nonneg (mul_nonneg h.le h'.le) (hfg i hi j hj h h')
  have hexp : ∑ i ∈ s, ∑ j ∈ s, w i * w j * ((f i - f j) * (g i - g j))
      = 2 * ((∑ i ∈ s, w i) * (∑ i ∈ s, w i * f i * g i)
        - (∑ i ∈ s, w i * f i) * (∑ i ∈ s, w i * g i)) := by
    have e : ∀ i j, w i * w j * ((f i - f j) * (g i - g j))
        = w j * (w i * f i * g i) + w i * (w j * f j * g j)
          - (w i * f i) * (w j * g j) - (w j * f j) * (w i * g i) := fun i j => by ring
    simp only [e, sum_sub_distrib, sum_add_distrib]
    rw [sum_comm (f := fun i j => w i * (w j * f j * g j)),
      sum_comm (f := fun i j => (w j * f j) * (w i * g i))]
    simp only [← sum_mul, ← mul_sum]
    ring
  linarith

/-- `x ↦ x^k` and `log` vary together on positive reals. -/
lemma pow_log_monovary {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    0 ≤ (a ^ k - b ^ k) * (log a - log b) := by
  rcases le_total a b with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.2 (pow_le_pow_left₀ ha.le h k)) (sub_nonpos.2 (log_le_log ha h))
  · exact mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hb.le h k)) (sub_nonneg.2 (log_le_log hb h))

/-- **The mean profile does not increase entropy.** For `x ≥ 0` with `∑ x = 1` and `q ≥ 1`, with
`S = ∑ x_i^q` and `y_i = x_i·(1 - S + x_i^{q-1})`: `∑ x_i log x_i ≤ ∑ y_i log y_i`. -/
theorem entropy_mean_profile {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hsum : ∑ i ∈ s, x i = 1) {q : ℕ} (hq : 1 ≤ q) :
    ∑ i ∈ s, x i * log (x i)
      ≤ ∑ i ∈ s, (x i * (1 - ∑ k ∈ s, x k ^ q + x i ^ (q - 1)))
          * log (x i * (1 - ∑ k ∈ s, x k ^ q + x i ^ (q - 1))) := by
  set S := ∑ k ∈ s, x k ^ q with hS
  set y : ι → ℝ := fun i => x i * (1 - S + x i ^ (q - 1)) with hy
  have hx1 : ∀ i ∈ s, x i ≤ 1 := fun i hi =>
    hsum ▸ single_le_sum (f := x) (fun k hk => hx k hk) hi
  have hS1 : S ≤ 1 := by
    rw [hS, ← hsum]
    exact sum_le_sum fun i hi => pow_le_of_le_one (hx i hi) (hx1 i hi) (by omega)
  have hy0 : ∀ i ∈ s, 0 ≤ y i := fun i hi =>
    mul_nonneg (hx i hi) (by have := pow_nonneg (hx i hi) (q - 1); linarith)
  have hpow : ∀ i, x i * x i ^ (q - 1) = x i ^ q := fun i => by
    rw [← pow_succ']; congr 1; omega
  have htan : ∀ i ∈ s, x i * log (x i) + (1 + log (x i)) * (y i - x i) ≤ y i * log (y i) := by
    intro i hi
    rcases (hx i hi).eq_or_lt with h | h
    · simp [hy, ← h]
    · exact mul_log_tangent h (hy0 i hi)
  have hylin : ∑ i ∈ s, (y i - x i) = 0 := by
    have e : ∀ i, y i - x i = x i * x i ^ (q - 1) - S * x i := fun i => by simp only [hy]; ring
    simp only [e, sum_sub_distrib, hpow, ← mul_sum, hsum, ← hS]
    ring
  have hcheb := weighted_chebyshev s x (fun i => x i ^ (q - 1)) (fun i => log (x i)) hx
    (fun i _ j _ hi hj => pow_log_monovary hi hj (q - 1))
  have hwf : ∑ i ∈ s, x i * x i ^ (q - 1) = S := by simp only [hpow, hS]
  rw [hwf, hsum, one_mul] at hcheb
  have hlog : 0 ≤ ∑ i ∈ s, log (x i) * (y i - x i) := by
    have e : ∀ i, log (x i) * (y i - x i)
        = x i * x i ^ (q - 1) * log (x i) - S * (x i * log (x i)) :=
      fun i => by simp only [hy]; ring
    simp only [e, sum_sub_distrib, ← mul_sum]
    linarith
  have hsplit : ∑ i ∈ s, (1 + log (x i)) * (y i - x i)
      = ∑ i ∈ s, (y i - x i) + ∑ i ∈ s, log (x i) * (y i - x i) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  calc ∑ i ∈ s, x i * log (x i)
      ≤ ∑ i ∈ s, x i * log (x i) + ∑ i ∈ s, (1 + log (x i)) * (y i - x i) := by
        rw [hsplit, hylin]; linarith
    _ = ∑ i ∈ s, (x i * log (x i) + (1 + log (x i)) * (y i - x i)) := sum_add_distrib.symm
    _ ≤ ∑ i ∈ s, y i * log (y i) := sum_le_sum htan

end ReportFacts.QUpper
