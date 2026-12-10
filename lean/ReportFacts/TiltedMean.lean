import ReportFacts.ShortClock

/-!
# The tilted mean and variance of the clock, as sums

Proof of Lemma `lem:shortclock`: the function `f(x) = 1/(x²+s)` decreases on `[0, ∞)` and has antiderivative
`A(x) = arctan(x/√s)/√s` with `A(0) = 0` and `A(x) → π/(2√s)`. Comparing sums with integrals gives

* `sum_f_le`: `∑_{j=1}^{M-1} 1/(j²+s) ≤ π/(2√s)`;
* `sum_f_ge`: `∑_{j=1}^{M-1} 1/(j²+s) ≥ π/(2√s) - 1/s - 1/M` for `M ≥ 1`;
* `sum_f2_le`: `∑ 1/(j²+s)² ≤ (1/s)·∑ 1/(j²+s)`.

The report uses `∫_1^∞ f ≤ ∑_{j≥1} f(j)` for the full clock. For the finite clock `S_{1,M}` the tail beyond `M`
costs the extra `1/M`.
-/

open Real Set

namespace ReportFacts

/-- The antiderivative `A(x) = arctan(x/√s)/√s` of `1/(x²+s)`. -/
noncomputable def arctanA (s x : ℝ) : ℝ := arctan (x / √s) / √s

lemma hasDerivAt_arctanA {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (arctanA s) ((x ^ 2 + s)⁻¹) x := by
  have hq : 0 < √s := sqrt_pos.2 hs
  have h := ((hasDerivAt_id x).div_const √s).arctan.div_const √s
  refine h.congr_deriv ?_
  simp only [id]
  have hsq : √s ^ 2 = s := sq_sqrt hs.le
  field_simp
  rw [hsq]; ring

lemma arctanA_zero (s : ℝ) : arctanA s 0 = 0 := by simp [arctanA]

lemma arctanA_le {s : ℝ} (hs : 0 < s) (x : ℝ) : arctanA s x ≤ π / (2 * √s) := by
  have hq : 0 < √s := sqrt_pos.2 hs
  unfold arctanA
  rw [div_le_div_iff₀ hq (by positivity)]
  nlinarith [arctan_lt_pi_div_two (x / √s)]

lemma arctanA_ge {s : ℝ} (hs : 0 < s) {x : ℝ} (hx : 0 < x) : π / (2 * √s) - 1 / x ≤ arctanA s x := by
  have hq : 0 < √s := sqrt_pos.2 hs
  have h1 : arctan (x / √s) = π / 2 - arctan (√s / x) := by
    rw [← arctan_inv_of_pos (by positivity), inv_div]
  have h2 : arctan (√s / x) ≤ √s / x := arctan_le_self (by positivity)
  unfold arctanA
  rw [h1]
  have : π / (2 * √s) - 1 / x = (π / 2 - √s / x) / √s := by field_simp
  rw [this]
  exact div_le_div_of_nonneg_right (by linarith) hq.le

lemma arctanA_one_le {s : ℝ} (hs : 0 < s) : arctanA s 1 ≤ 1 / s := by
  have hq : 0 < √s := sqrt_pos.2 hs
  unfold arctanA
  have h := arctan_le_self (x := 1 / √s) (by positivity)
  calc arctan (1 / √s) / √s ≤ (1 / √s) / √s := div_le_div_of_nonneg_right h hq.le
    _ = 1 / s := by rw [div_div, ← sq, sq_sqrt hs.le]

/-- Mean value theorem on `[j, j+1]`: `f(j+1) ≤ A(j+1) - A(j) ≤ f(j)`. -/
lemma arctanA_step {s : ℝ} (hs : 0 < s) {x : ℝ} (hx : 0 ≤ x) :
    ((x + 1) ^ 2 + s)⁻¹ ≤ arctanA s (x + 1) - arctanA s x ∧
      arctanA s (x + 1) - arctanA s x ≤ (x ^ 2 + s)⁻¹ := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (arctanA s) (fun y => (y ^ 2 + s)⁻¹)
    (by linarith : x < x + 1) (fun y _ => (hasDerivAt_arctanA hs y).continuousAt.continuousWithinAt)
    (fun y _ => hasDerivAt_arctanA hs y)
  rw [show x + 1 - x = 1 by ring, div_one] at hslope
  rw [← hslope]
  have hc0 : 0 < c := lt_of_le_of_lt hx hc.1
  constructor
  · apply inv_anti₀ (by positivity)
    have : c ^ 2 ≤ (x + 1) ^ 2 := pow_le_pow_left₀ hc0.le hc.2.le 2
    linarith
  · apply inv_anti₀ (by positivity)
    have : x ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hx hc.1.le 2
    linarith

/-- **Upper bound on the tilted mean.** `∑_{j=1}^{M-1} 1/(j²+s) ≤ π/(2√s)`. -/
theorem sum_f_le {s : ℝ} (hs : 0 < s) (M : ℕ) :
    ∑ j ∈ Finset.Ico 1 M, (((j : ℝ) ^ 2 + s))⁻¹ ≤ π / (2 * √s) := by
  have key : ∀ N : ℕ, ∑ j ∈ Finset.Ico 1 (N + 1), (((j : ℝ) ^ 2 + s))⁻¹ ≤ arctanA s N := by
    intro N
    induction N with
    | zero => simp [arctanA_zero]
    | succ N ih =>
      rw [Finset.sum_Ico_succ_top (by omega)]
      have := (arctanA_step hs (Nat.cast_nonneg N)).1
      push_cast
      linarith
  rcases M with _ | M
  · simp; positivity
  · exact (key M).trans (arctanA_le hs _)

/-- **Lower bound on the tilted mean.** For `M ≥ 1`, `∑_{j=1}^{M-1} 1/(j²+s) ≥ π/(2√s) - 1/s - 1/M`. -/
theorem sum_f_ge {s : ℝ} (hs : 0 < s) {M : ℕ} (hM : 1 ≤ M) :
    π / (2 * √s) - 1 / s - 1 / (M : ℝ) ≤ ∑ j ∈ Finset.Ico 1 M, (((j : ℝ) ^ 2 + s))⁻¹ := by
  have key : ∀ N : ℕ, arctanA s (N + 1) - arctanA s 1 ≤
      ∑ j ∈ Finset.Ico 1 (N + 1), (((j : ℝ) ^ 2 + s))⁻¹ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Ico_succ_top (by omega)]
      have := (arctanA_step hs (by positivity : (0 : ℝ) ≤ N + 1)).2
      push_cast
      linarith
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
  have h1 := arctanA_ge hs (by positivity : (0 : ℝ) < N + 1)
  have h2 := arctanA_one_le hs
  have := key N
  push_cast
  linarith

/-- **Tilted variance against the mean.** `∑ 1/(j²+s)² ≤ (1/s)·∑ 1/(j²+s)`. -/
theorem sum_f2_le {s : ℝ} (hs : 0 < s) (M : ℕ) :
    ∑ j ∈ Finset.Ico 1 M, ((((j : ℝ) ^ 2 + s)) ^ 2)⁻¹
      ≤ (1 / s) * ∑ j ∈ Finset.Ico 1 M, (((j : ℝ) ^ 2 + s))⁻¹ := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : s ≤ (j : ℝ) ^ 2 + s := by nlinarith [sq_nonneg (j : ℝ)]
  rw [← one_div, ← one_div, div_mul_div_comm, one_mul, sq]
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hj (by positivity))

end ReportFacts
