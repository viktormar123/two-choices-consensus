import ReportFacts.MainAux5

/-!
# The worst-case mean of Theorem `thm:main` (Appendix `sec:moments`)

The consensus time is `T = hitTime n {consensus}` (`Moments.lean`), the first time all agents agree, in
`ℝ≥0∞`. `mean_upper` restarts the uniform probability bound (`mean_le`): `𝔼_c[T] ≤ (π²/4 + ε)·n/log n` for every
start. `mean_lower` is the matching bound `𝔼_c[T] ≥ (π²/4 - ε)·n/log n` for every start whose groups have at most
`η log n` holders, by Markov's inequality in the form `𝔼[T] ≥ (H+1)·ℙ(T > H)`.
-/

open Real MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal

namespace ReportFacts.Main

open TwoChoices

/-- The consensus time `T`, the first time all agents hold one opinion (`∞` if never). -/
noncomputable abbrev consTime (n : ℕ) (ω : ℕ → Config n) : ℝ≥0∞ := hitTime n {c | consensus n c} ω

/-- `n^{-c} < q` for all large `n`. -/
lemma ev_rpow_lt {c q : ℝ} (hc : 0 < c) (hq : 0 < q) : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-c) < q :=
  ((tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hq)

lemma one_sub_div' {e B : ℝ} (hB : B ≠ 0) : 1 - e / B = (B - e) / B := by field_simp

lemma mul_div_cancel' {A B N L : ℝ} (hB : B ≠ 0) : B * N / L * (A / B) = A * N / L := by
  rw [div_mul_div_comm, mul_comm (B * N) A, mul_comm L B, mul_left_comm A B N,
    mul_div_mul_left _ _ hB]

/-- The mean of `T` as the sum of its tail probabilities. -/
lemma lintegral_consTime (n : ℕ) [NeZero n] (c₀ : Config n) :
    ∫⁻ ω, consTime n ω ∂(chain n c₀) = ∑' t, (chain n c₀) {ω | ∀ k ≤ t, ω k ∉ {c | consensus n c}} := by
  have hmeas : ∀ t, MeasurableSet {ω : ℕ → Config n | ∀ k ≤ t, ω k ∉ {c | consensus n c}} :=
    fun t => measurableSet_avoid n _ t
  unfold consTime hitTime
  rw [lintegral_tsum fun t => (measurable_one.indicator (hmeas t)).aemeasurable]
  simp_rw [lintegral_indicator_one (hmeas _)]

/-- **The worst-case mean, upper bound (Appendix `sec:moments`).** Assume Theorem `thm:completion`. For every
`ε > 0`, for all large `n` and every start, `𝔼[T] ≤ (π²/4 + ε)·n/log n`. -/
theorem mean_upper (hcomp : ∃ C₀, 0 < C₀ ∧ Completion C₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ c₀ : Config n,
      ∫⁻ ω, consTime n ω ∂(chain n c₀) ≤ ENNReal.ofReal ((π ^ 2 / 4 + ε) * n / log n) := by
  obtain ⟨c, hc, n₁, hup⟩ := upper_uniform hcomp (ε := ε / 2) (by positivity)
  have hπ : 0 < π ^ 2 / 4 := by positivity
  set q := ε / 2 / (π ^ 2 / 4 + ε) with hqdef
  have hq0 : 0 < q := by positivity
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((eventually_ge_atTop n₁).and
    ((ev_rpow_lt hc hq0).and (Tilt.ev_log_pow 1 1 one_pos)))
  refine ⟨max n₀ 2, fun n hn _ c₀ => ?_⟩
  obtain ⟨hn1, hβq, hlog⟩ := hn₀ n (le_of_max_le_left hn)
  rw [one_mul, pow_one, rpow_one] at hlog
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hℓ0 : 0 < log (n : ℝ) := log_pos (by linarith)
  set X := (π ^ 2 / 4 + ε / 2) * n / log n with hXdef
  set H := ⌊X⌋₊
  have hX1 : 1 ≤ X := by
    rw [le_div_iff₀ hℓ0]
    have : 1 * log n ≤ 1 * n := by linarith
    nlinarith [pi_sq_div_four_gt_one]
  have hH1 : 1 ≤ H := Nat.le_floor (by exact_mod_cast hX1)
  set β := (n : ℝ) ^ (-c)
  have hβ0 : 0 ≤ β := (rpow_pos_of_pos hnR _).le
  have hq1 : q < 1 := by rw [hqdef, div_lt_one (by positivity)]; linarith
  have hβ1 : β < 1 := hβq.trans hq1
  have hβ : ∀ c', (chain n c').real {ω | ∀ k ≤ H, ω k ∉ {c | consensus n c}} ≤ β := by
    intro c'
    refine le_trans (measureReal_mono ?_) (hup n hn1 c')
    intro ω hω k hk
    exact hω k (Nat.le_floor hk)
  refine (mean_le n _ hH1 hβ0 hβ1 hβ c₀).trans (ENNReal.ofReal_le_ofReal ?_)
  have hHX : (H : ℝ) ≤ X := Nat.floor_le (by linarith)
  have h1q : 0 < 1 - q := by linarith
  calc (H : ℝ) / (1 - β) ≤ X / (1 - q) := by
        apply div_le_div₀ (by linarith) hHX h1q (by linarith)
    _ = (π ^ 2 / 4 + ε) * n / log n := by
        have hA : (π ^ 2 / 4 + ε) ≠ 0 := by positivity
        have hB : (π ^ 2 / 4 + ε / 2) ≠ 0 := by positivity
        have e1 : 1 - q = (π ^ 2 / 4 + ε / 2) / (π ^ 2 / 4 + ε) := by
          rw [hqdef, one_sub_div' hA]; congr 1; ring
        rw [e1, hXdef, div_div_eq_mul_div, div_eq_mul_inv _ (π ^ 2 / 4 + ε / 2)]
        rw [show (π ^ 2 / 4 + ε / 2) * ↑n / log ↑n * (π ^ 2 / 4 + ε) * (π ^ 2 / 4 + ε / 2)⁻¹
            = (π ^ 2 / 4 + ε / 2) * ↑n / log ↑n * ((π ^ 2 / 4 + ε) / (π ^ 2 / 4 + ε / 2)) by ring,
          mul_div_cancel' hB]

/-- **The worst-case mean, lower bound (Appendix `sec:moments`).** For every `ε > 0` there are `η > 0` and `n₀` such
that for `n ≥ n₀` and every start whose groups have at most `η·log n` holders (for example the all-distinct start),
`𝔼[T] ≥ (π²/4 - ε)·n/log n`. -/
theorem mean_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ c₀ : Config n,
      (∀ i, (size n i c₀ : ℝ) ≤ η * log n) →
      ENNReal.ofReal ((π ^ 2 / 4 - ε) * n / log n) ≤ ∫⁻ ω, consTime n ω ∂(chain n c₀) := by
  by_cases hεπ : π ^ 2 / 4 ≤ ε
  · refine ⟨1, one_pos, 0, fun n _ _ c₀ _ => ?_⟩
    have : (π ^ 2 / 4 - ε) * n / log n ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
        (log_natCast_nonneg n)
    rw [ENNReal.ofReal_of_nonpos this]
    exact zero_le
  push Not at hεπ
  obtain ⟨c, hc, η, hη, n₁, hlow⟩ := lower_prob (ε := ε / 2) (by positivity)
  set q := ε / 2 / (π ^ 2 / 4 - ε / 2) with hqdef
  have hq0 : 0 < q := by rw [hqdef]; apply div_pos (by positivity); linarith
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((eventually_ge_atTop n₁).and (ev_rpow_lt hc hq0))
  refine ⟨η, hη, max n₀ 2, fun n hn _ c₀ hc₀ => ?_⟩
  obtain ⟨hn1, hβq⟩ := hn₀ n (le_of_max_le_left hn)
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hℓ0 : 0 < log (n : ℝ) := log_pos (by linarith)
  set μ := chain n c₀
  set G := {c : Config n | consensus n c}
  set X := (π ^ 2 / 4 - ε / 2) * n / log n with hXdef
  have hX0 : 0 ≤ X := div_nonneg (mul_nonneg (by linarith) hnR.le) hℓ0.le
  set H := ⌊X⌋₊
  set A := {ω : ℕ → Config n | ∀ k ≤ H, ω k ∉ G}
  have hA : MeasurableSet A := measurableSet_avoid n G H
  -- `ℙ(T > H) ≥ 1 - n^{-c}`.
  have hPA : 1 - (n : ℝ) ^ (-c) ≤ μ.real A := by
    have hc := hlow n hn1 c₀ hc₀
    have hsub : Aᶜ ⊆ {ω | ∃ k : ℕ, (k : ℝ) ≤ X ∧ consensus n (ω k)} := by
      intro ω hω
      simp only [A, mem_compl_iff, mem_ofPred_eq, not_forall, not_not] at hω
      obtain ⟨k, hk, hkG⟩ := hω
      exact ⟨k, (Nat.cast_le.2 hk).trans (Nat.floor_le hX0), hkG⟩
    have := probReal_compl_eq_one_sub (μ := μ) hA
    have := measureReal_mono (μ := μ) hsub
    linarith
  -- `𝔼[T] ≥ (H+1)·ℙ(T > H)`.
  have hsum : ((H + 1 : ℕ) : ℝ≥0∞) * μ A ≤ ∫⁻ ω, consTime n ω ∂μ := by
    rw [lintegral_consTime]
    refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.range (H + 1)))
    calc ((H + 1 : ℕ) : ℝ≥0∞) * μ A = ∑ t ∈ Finset.range (H + 1), μ A := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := by
          refine Finset.sum_le_sum fun t ht => measure_mono ?_
          intro ω hω k hk
          exact hω k (hk.trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)))
  refine le_trans ?_ hsum
  rw [← ofReal_measureReal (μ := μ) (s := A), show ((H + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((H + 1 : ℕ) : ℝ) by
    rw [ENNReal.ofReal_natCast], ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hXH : X ≤ ((H + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one X).le
  have h1q : 1 - q ≤ μ.real A := by linarith
  have hq1 : 0 ≤ 1 - q := by
    rw [hqdef, sub_nonneg, div_le_one (by linarith)]; linarith
  calc (π ^ 2 / 4 - ε) * n / log n = X * (1 - q) := by
        have hB : π ^ 2 / 4 - ε / 2 ≠ 0 := by linarith
        have e1 : 1 - q = (π ^ 2 / 4 - ε) / (π ^ 2 / 4 - ε / 2) := by
          rw [hqdef, one_sub_div' hB]; congr 1; ring
        rw [e1, hXdef, mul_div_cancel' hB]
    _ ≤ ((H + 1 : ℕ) : ℝ) * μ.real A := mul_le_mul hXH h1q hq1 (Nat.cast_nonneg _)

end ReportFacts.Main
