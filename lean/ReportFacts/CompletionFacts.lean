import Mathlib

/-!
# Deterministic steps in the proofs of Lemmas `lem:supportincrement` and `lem:largefinish`

* `many_near_top`: if every group has fewer than `J = m + b` holders and `D ≥ m - 8b`, then the agents in groups
  of size at least `k = m - 16b` make up a fraction `χ ≥ 8/17`, since
  `m - 8b ≤ D ≤ k + χ·(J - k) = m - 16b + 17b·χ`.
* `drift_identity`: `(m-b)² - J·(m-8b) = 5mb + 9b²` for `J = m + b`.
* `second_moment_factor`: one changed Bernoulli trial contributes
  `ψ₁²/ψ₀ + (1-ψ₁)²/(1-ψ₀) = 1 + (ψ₁-ψ₀)²/(ψ₀(1-ψ₀))` to `𝔼_P[(dQ/dP)²]`.
* `prob_ge_of_change`: Cauchy–Schwarz, `P(A) ≥ Q(A)²/𝔼_P[(dQ/dP)²]`, for laws on a finite set.
* `stage_telescope`: `1/√m - 1/√m' ≥ b/(4m^{3/2})` for `m' ≥ m + b`, `0 < b ≤ m`.
-/

open Real

namespace ReportFacts

/-- **The `8/17` count.** Group sizes `N_i < J = m + b` with mass `n > 0` and `D = n⁻¹∑N_i² ≥ m - 8b`, `b > 0`:
the groups of size at least `m - 16b` hold at least `8n/17` agents. -/
theorem many_near_top {ι : Type*} [Fintype ι] (N : ι → ℝ) {n m b : ℝ} (hn : 0 < n) (hb : 0 < b)
    (hN0 : ∀ i, 0 ≤ N i) (hNJ : ∀ i, N i ≤ m + b) (hmass : ∑ i, N i = n)
    (hD : m - 8 * b ≤ (∑ i, N i ^ 2) / n) :
    8 / 17 * n ≤ ∑ i ∈ Finset.univ.filter (fun i => m - 16 * b ≤ N i), N i := by
  classical
  set k := m - 16 * b
  set S := ∑ i ∈ Finset.univ.filter (fun i => k ≤ N i), N i
  have hsplit : ∑ i, N i ^ 2 ≤ k * (n - S) + (m + b) * S := by
    have h1 : ∑ i, N i ^ 2 = ∑ i ∈ Finset.univ.filter (fun i => k ≤ N i), N i ^ 2
        + ∑ i ∈ Finset.univ.filter (fun i => ¬ k ≤ N i), N i ^ 2 := (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have h2 : ∑ i, N i = S + ∑ i ∈ Finset.univ.filter (fun i => ¬ k ≤ N i), N i :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have h3 : ∑ i ∈ Finset.univ.filter (fun i => k ≤ N i), N i ^ 2 ≤ (m + b) * S := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [sq]; exact mul_le_mul_of_nonneg_right (hNJ i) (hN0 i)
    have h4 : ∑ i ∈ Finset.univ.filter (fun i => ¬ k ≤ N i), N i ^ 2
        ≤ k * ∑ i ∈ Finset.univ.filter (fun i => ¬ k ≤ N i), N i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have := (Finset.mem_filter.1 hi).2
      rw [sq]; exact mul_le_mul_of_nonneg_right (le_of_lt (not_le.1 this)) (hN0 i)
    rw [hmass] at h2
    rw [h1]
    have : ∑ i ∈ Finset.univ.filter (fun i => ¬ k ≤ N i), N i = n - S := by linarith
    rw [this] at h4
    linarith
  rw [le_div_iff₀ hn] at hD
  have : (m - 8 * b) * n ≤ k * (n - S) + (m + b) * S := hD.trans hsplit
  simp only [k] at this
  nlinarith

/-- **The drift identity** in the proof of Lemma `lem:supportincrement`: with `J = m + b`,
`(m-b)² - J·(m-8b) = 5mb + 9b²`. -/
theorem drift_identity (m b : ℝ) : (m - b) ^ 2 - (m + b) * (m - 8 * b) = 5 * m * b + 9 * b ^ 2 := by ring

/-- **One changed trial** in `𝔼_P[(dQ/dP)²]`: `ψ₁²/ψ₀ + (1-ψ₁)²/(1-ψ₀) = 1 + (ψ₁-ψ₀)²/(ψ₀(1-ψ₀))`. -/
theorem second_moment_factor {ψ₀ ψ₁ : ℝ} (h0 : 0 < ψ₀) (h1 : ψ₀ < 1) :
    ψ₁ ^ 2 / ψ₀ + (1 - ψ₁) ^ 2 / (1 - ψ₀) = 1 + (ψ₁ - ψ₀) ^ 2 / (ψ₀ * (1 - ψ₀)) := by
  have : 1 - ψ₀ ≠ 0 := by linarith
  field_simp
  ring

/-- **Change of measure by Cauchy–Schwarz.** For laws `p, q` on a finite set with `p > 0`, and an event `A`:
`(∑_{A} q)² ≤ (∑_{A} p)·∑ q²/p`, that is `P(A) ≥ Q(A)²/𝔼_P[(dQ/dP)²]`. -/
theorem prob_ge_of_change {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ) (hp : ∀ ω, 0 < p ω) (A : Finset Ω) :
    (∑ ω ∈ A, q ω) ^ 2 ≤ (∑ ω ∈ A, p ω) * ∑ ω, q ω ^ 2 / p ω := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq A (fun ω => √(p ω)) (fun ω => q ω / √(p ω))
  have e1 : ∀ ω ∈ A, √(p ω) * (q ω / √(p ω)) = q ω := fun ω _ => by
    have : √(p ω) ≠ 0 := (sqrt_pos.2 (hp ω)).ne'
    field_simp
  have e2 : ∀ ω, √(p ω) ^ 2 = p ω := fun ω => sq_sqrt (hp ω).le
  have e3 : ∀ ω, (q ω / √(p ω)) ^ 2 = q ω ^ 2 / p ω := fun ω => by rw [div_pow, e2]
  rw [Finset.sum_congr rfl e1] at hcs
  simp only [e2, e3] at hcs
  refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun ω _ => (hp ω).le))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
    fun ω _ _ => div_nonneg (sq_nonneg _) (hp ω).le

/-- **One stage telescopes.** For `0 < b ≤ m` and `m' ≥ m + b`: `1/√m - 1/√m' ≥ b/(4m^{3/2})`. -/
theorem stage_telescope {m m' b : ℝ} (hb : 0 < b) (hbm : b ≤ m) (hm' : m + b ≤ m') :
    b / (4 * m * √m) ≤ 1 / √m - 1 / √m' := by
  have hm : 0 < m := hb.trans_le hbm
  have hsm : 0 < √m := sqrt_pos.2 hm
  -- It suffices to compare with `m' = m + b`.
  have hmono : 1 / √(m + b) ≥ 1 / √m' :=
    one_div_le_one_div_of_le (sqrt_pos.2 (by linarith)) (sqrt_le_sqrt hm')
  suffices h : b / (4 * m * √m) ≤ 1 / √m - 1 / √(m + b) by linarith
  have hsmb : 0 < √(m + b) := sqrt_pos.2 (by linarith)
  have hsq : √(m + b) ≤ √(2 * m) := sqrt_le_sqrt (by linarith)
  have h2 : √(2 * m) ≤ 2 * √m := by
    rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt hm.le]; nlinarith
  -- `1/√m - 1/√(m+b) = b/(√m√(m+b)(√m+√(m+b)))`.
  have hdiff : 1 / √m - 1 / √(m + b) = b / (√m * √(m + b) * (√m + √(m + b))) := by
    have e : √(m + b) ^ 2 - √m ^ 2 = b := by rw [sq_sqrt (by linarith), sq_sqrt hm.le]; ring
    field_simp
    nlinarith [e]
  rw [hdiff]
  refine div_le_div_of_nonneg_left hb.le (by positivity) ?_
  have hle : √(m + b) ≤ 2 * √m := hsq.trans h2
  have hsm2 : √m * √m = m := mul_self_sqrt hm.le
  have hs2 : √(m + b) * √(m + b) = m + b := mul_self_sqrt (by linarith)
  -- `r·s·(r+s) = r·(rs + s²) ≤ r·(2r² + 2r²) = 4r³`.
  have h1 : √m * √(m + b) ≤ 2 * m := by nlinarith
  have h3 : √m * √(m + b) + √(m + b) * √(m + b) ≤ 4 * m := by nlinarith
  calc √m * √(m + b) * (√m + √(m + b)) = √m * (√m * √(m + b) + √(m + b) * √(m + b)) := by ring
    _ ≤ √m * (4 * m) := mul_le_mul_of_nonneg_left h3 hsm.le
    _ = 4 * m * √m := by ring

/-- **The stages telescope** (proof of Lemma `lem:largefinish`). If each stage from `m_j` ends at
`m_{j+1} ≥ m_j + α·(m_j·ℓ)^{1/2}` with `α·(m_j·ℓ)^{1/2} ≤ m_j` and costs at most `4n/m_j` rounds, then the total cost
of any number of stages is at most `16n/(α·(m_0·ℓ)^{1/2})`. -/
theorem stages_sum {α ℓ n : ℝ} (hα : 0 < α) (hℓ : 0 < ℓ) (hn : 0 ≤ n) (m : ℕ → ℝ) (hm0 : 0 < m 0)
    (hstep : ∀ j, m j + α * √(m j * ℓ) ≤ m (j + 1)) (hb : ∀ j, α * √(m j * ℓ) ≤ m j) (k : ℕ) :
    ∑ j ∈ Finset.range k, 4 * n / m j ≤ 16 * n / (α * √(m 0 * ℓ)) := by
  have hpos : ∀ j, 0 < m j := by
    intro j
    induction j with
    | zero => exact hm0
    | succ j ih =>
      have := hstep j
      have : 0 ≤ α * √(m j * ℓ) := by positivity
      linarith
  set c := 16 * n / (α * √ℓ)
  have hc : 0 ≤ c := by positivity
  have hterm : ∀ j, 4 * n / m j ≤ c * (1 / √(m j) - 1 / √(m (j + 1))) := by
    intro j
    have hbj : 0 < α * √(m j * ℓ) := by have := hpos j; positivity
    have ht := stage_telescope hbj (hb j) (hstep j)
    have hmj := hpos j
    have hs : √(m j * ℓ) = √(m j) * √ℓ := sqrt_mul hmj.le ℓ
    have hsm : 0 < √(m j) := sqrt_pos.2 hmj
    have hsl : 0 < √ℓ := sqrt_pos.2 hℓ
    calc 4 * n / m j = c * (α * √(m j * ℓ) / (4 * m j * √(m j))) := by
          simp only [c, hs]
          have hsm2 : √(m j) * √(m j) = m j := mul_self_sqrt hmj.le
          field_simp
          ring
      _ ≤ c * (1 / √(m j) - 1 / √(m (j + 1))) := mul_le_mul_of_nonneg_left ht hc
  calc ∑ j ∈ Finset.range k, 4 * n / m j
      ≤ ∑ j ∈ Finset.range k, c * (1 / √(m j) - 1 / √(m (j + 1))) := Finset.sum_le_sum fun j _ => hterm j
    _ = c * (1 / √(m 0) - 1 / √(m k)) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub' (fun j => 1 / √(m j))]
    _ ≤ c * (1 / √(m 0)) := by
        have : 0 ≤ 1 / √(m k) := by positivity
        nlinarith
    _ = 16 * n / (α * √(m 0 * ℓ)) := by
        simp only [c]
        rw [sqrt_mul hm0.le ℓ]
        field_simp

end ReportFacts
