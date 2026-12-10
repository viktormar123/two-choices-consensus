import ReportFacts.Comparison
import ReportFacts.Laplace

/-!
# Theorem `thm:lower` (Lower bound), explicit form, for processes with the one-step growth property

The report states: for `c > 0` and `δ > 0` there is `η > 0` such that for large `n`, every target
`log n ≤ L ≤ n` and every set of opinions with initial sizes at most `η log n`, the probability that one of them
reaches `L` holders within `c·n/log n` rounds is at most `n^{1 - π²/(4c) + π² log n/(4c²L) + δ}`.
The `o(1)` form follows from this one.

We prove it for any family of group-size processes with the one-step `φ`-growth property of
`growth_bound_of_phi`. `TwoChoices.lean` builds the 2-Choices chain and proves that it has this property.
-/

open Real MeasureTheory ProbabilityTheory Filter Topology

namespace ReportFacts

/-- The small-group term: for `c, δ > 0` there are `η ∈ (0, 1/2]` and `ℓ₀` such that for `ℓ ≥ ℓ₀`, every
integer `k` with `η ℓ ≤ k ≤ η ℓ + 1` and `s = (πℓ/(2c))²` satisfies `k·log(1 + s/k²) + 2k ≤ δ ℓ`. -/
lemma small_group_term {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ ∃ ℓ₀ : ℝ, ∀ ℓ ≥ ℓ₀, ∀ k : ℕ, η * ℓ ≤ k → (k : ℝ) ≤ η * ℓ + 1 →
      k * log (1 + (π * ℓ / (2 * c)) ^ 2 / (k : ℝ) ^ 2) + 2 * k ≤ δ * ℓ := by
  set B := π ^ 2 / (4 * c ^ 2) with hB
  have hB0 : 0 < B := by positivity
  -- `f(η) = η·(log(1+B) + 2) - 2·η·log η` is continuous with `f(0) = 0`.
  set f : ℝ → ℝ := fun η => η * (log (1 + B) + 2) - 2 * (η * log η) with hf
  have hfc : Continuous f := (continuous_id.mul continuous_const).sub
    (continuous_const.mul continuous_mul_log)
  have hf0 : f 0 = 0 := by simp [hf]
  obtain ⟨ε, hε, hball⟩ := Metric.continuous_iff.mp hfc 0 (δ / 2) (by positivity)
  set η := min (ε / 2) (1 / 2) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  have hfη : f η < δ / 2 := by
    have := hball η (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη0]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    rw [hf0, Real.dist_eq, sub_zero] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  set M := log (1 + B / η ^ 2) + 2 with hM
  have hM0 : 0 ≤ M := by
    have : 0 ≤ log (1 + B / η ^ 2) := log_nonneg (by have : 0 ≤ B / η ^ 2 := by positivity
                                                     linarith)
    linarith
  -- `η·M ≤ f(η) < δ/2`.
  have hηM : η * M < δ / 2 := by
    have hlog : log (1 + B / η ^ 2) ≤ log (1 + B) - 2 * log η := by
      have h1 : 1 + B / η ^ 2 ≤ (1 + B) / η ^ 2 := by
        rw [le_div_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
        have : η ^ 2 ≤ 1 := by nlinarith
        linarith
      calc log (1 + B / η ^ 2) ≤ log ((1 + B) / η ^ 2) := log_le_log (by positivity) h1
        _ = log (1 + B) - 2 * log η := by
            rw [log_div (by positivity) (by positivity), log_pow]; push_cast; ring
    have : η * M ≤ f η := by
      simp only [hM, hf]
      nlinarith [mul_le_mul_of_nonneg_left hlog hη0.le]
    linarith
  refine ⟨η, hη0, hη1, 2 * M / δ, fun ℓ hℓ k hk1 hk2 => ?_⟩
  have hMpos : 0 < M := by
    have : 0 ≤ log (1 + B / η ^ 2) := log_nonneg (by
      have : 0 ≤ B / η ^ 2 := by positivity
      linarith)
    rw [hM]; linarith
  have hℓpos : 0 < ℓ := lt_of_lt_of_le (by positivity) hℓ
  have hk0 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk1
  have hs : (π * ℓ / (2 * c)) ^ 2 / (k : ℝ) ^ 2 ≤ B / η ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), hB]
    have : (η * ℓ) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hk1 2
    have hrw : (π * ℓ / (2 * c)) ^ 2 * η ^ 2 = π ^ 2 / (4 * c ^ 2) * (η * ℓ) ^ 2 := by
      field_simp; ring
    rw [hrw]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hlogk : log (1 + (π * ℓ / (2 * c)) ^ 2 / (k : ℝ) ^ 2) ≤ log (1 + B / η ^ 2) :=
    log_le_log (by positivity) (by linarith)
  calc k * log (1 + (π * ℓ / (2 * c)) ^ 2 / (k : ℝ) ^ 2) + 2 * k
      ≤ k * M := by rw [hM]; nlinarith
    _ ≤ (η * ℓ + 1) * M := mul_le_mul_of_nonneg_right hk2 hM0
    _ = η * M * ℓ + M := by ring
    _ ≤ δ / 2 * ℓ + δ / 2 * ℓ := by
        have h2 : M ≤ δ / 2 * ℓ := by
          have := hℓ
          rw [ge_iff_le, div_le_iff₀ hδ] at this
          linarith
        nlinarith
    _ = δ * ℓ := by ring

/-- **Theorem `thm:lower` (Lower bound), explicit form.** For `c, δ > 0` there are `η > 0` and `n₀` such
that for `n ≥ n₀`, every horizon `H ≤ c·n/log n`, every target `log n ≤ L ≤ n` and every family of at most `n`
group-size processes with the one-step `φ`-growth property (the binomial growth property implies it by
`phi_step_of_growth`), each starting with at most `η·log n` holders,
`ℙ(some group reaches L holders within H rounds) ≤ n^{1 - π²/(4c) + π² log n/(4c²L) + δ}`. -/
theorem lower_bound {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (L H : ℕ), log n ≤ L → L ≤ n →
      (H : ℝ) ≤ c * n / log n →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (𝒢 : Filtration ℕ ‹MeasurableSpace Ω›) {ι : Type*} (I : Finset ι), I.card ≤ n →
        ∀ (k : ι → ℕ) (N : ι → ℕ → Ω → ℕ), (∀ i ∈ I, (k i : ℝ) ≤ η * log n) →
        (∀ i t, Measurable[𝒢 t] (N i t)) → (∀ i t ω, N i t ω ≤ n) → (∀ i, ∀ᵐ ω ∂μ, N i 0 ω = k i) →
        (∀ i t (s : ℝ), 0 ≤ s → μ[fun ω => phi (k i) s (N i (t + 1) ω) | 𝒢 t]
          ≤ᵐ[μ] fun ω => phi (k i) s (N i t ω) * exp (s / n)) →
        μ.real {ω | ∃ i ∈ I, ∃ t ≤ H, L ≤ N i t ω}
          ≤ (n : ℝ) ^ (1 - π ^ 2 / (4 * c) + π ^ 2 * log n / (4 * c ^ 2 * L) + δ) := by
  obtain ⟨η, hη0, hη1, ℓ₀, hsmall⟩ := small_group_term hc hδ
  -- Choose `n₀` with `log n₀ ≥ max ℓ₀ 4`.
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, max ℓ₀ 4 ≤ log n₀ := by
    obtain ⟨m, hm⟩ := exists_nat_gt (exp (max ℓ₀ 4))
    exact ⟨m, by rw [← log_exp (max ℓ₀ 4)]; exact log_le_log (exp_pos _) hm.le⟩
  refine ⟨η, hη0, n₀, fun n hn L H hL hLn hH Ω _ μ _ 𝒢 ι I hI k N hk hadapt hbound hstart hstep => ?_⟩
  set ℓ := log n with hℓdef
  have hn0pos : (0 : ℝ) < n₀ := by
    by_contra h
    have : (n₀ : ℝ) = 0 := by have := Nat.cast_nonneg (α := ℝ) n₀; linarith
    rw [this, log_zero] at hn₀
    linarith [le_max_right ℓ₀ 4]
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le hn0pos (by exact_mod_cast hn)
  have hℓ : max ℓ₀ 4 ≤ ℓ := le_trans hn₀ (log_le_log hn0pos (by exact_mod_cast hn))
  have hℓ4 : 4 ≤ ℓ := le_trans (le_max_right _ _) hℓ
  have hℓ0 : ℓ₀ ≤ ℓ := le_trans (le_max_left _ _) hℓ
  have hℓpos : 0 < ℓ := by linarith
  have hn1 : 0 < n := by exact_mod_cast hnpos
  -- The common lower index `K = ⌈η ℓ⌉`.
  set K := ⌈η * ℓ⌉₊ with hK
  have hK1 : η * ℓ ≤ K := Nat.le_ceil _
  have hK2 : (K : ℝ) ≤ η * ℓ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hKpos : 1 ≤ K := by
    have : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK1
    exact_mod_cast this
  have hKL : K < L := by
    have : (K : ℝ) < L := by nlinarith
    exact_mod_cast this
  set s := (π * ℓ / (2 * c)) ^ 2 with hs
  have hs0 : 0 < s := by positivity
  have hsqrt : √s = π * ℓ / (2 * c) := sqrt_sq (by positivity)
  -- Lemma `lem:comparison` for the whole family.
  have hcomp := growth_bound_union (μ := μ) (𝒢 := 𝒢) I hn1 hs0.le k N hadapt hbound hstart
    (fun i t => hstep i t s hs0.le)
    (L := L) (H := H)
  -- Each product is at most the product from `K`, which Lemma `lem:laplace` bounds.
  have hterm : ∀ i ∈ I, ∏ r ∈ Finset.Ico (k i) L, (1 + s / (r : ℝ) ^ 2)⁻¹
      ≤ exp (-(π * √s) + K * log (1 + s / (K : ℝ) ^ 2) + 2 * K + s / L) := by
    intro i hi
    have hki : k i ≤ K := by
      have := hk i hi
      exact_mod_cast (le_trans this hK1 : (k i : ℝ) ≤ K)
    have hsplit := Finset.prod_Ico_consecutive (fun r : ℕ => (1 + s / (r : ℝ) ^ 2)⁻¹) hki hKL.le
    rw [← hsplit]
    have hfac : ∀ r : ℕ, (1 + s / (r : ℝ) ^ 2)⁻¹ ≤ 1 := fun r => by
      have : 0 ≤ s / (r : ℝ) ^ 2 := by positivity
      exact inv_le_one_of_one_le₀ (by linarith)
    have hle1 : ∏ r ∈ Finset.Ico (k i) K, (1 + s / (r : ℝ) ^ 2)⁻¹ ≤ 1 :=
      Finset.prod_le_one₀ (fun r _ => by positivity) fun r _ => hfac r
    have hnn : 0 ≤ ∏ r ∈ Finset.Ico K L, (1 + s / (r : ℝ) ^ 2)⁻¹ :=
      Finset.prod_nonneg fun r _ => by positivity
    calc (∏ r ∈ Finset.Ico (k i) K, (1 + s / (r : ℝ) ^ 2)⁻¹) *
          ∏ r ∈ Finset.Ico K L, (1 + s / (r : ℝ) ^ 2)⁻¹
        ≤ 1 * ∏ r ∈ Finset.Ico K L, (1 + s / (r : ℝ) ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hle1 hnn
      _ ≤ _ := by rw [one_mul]; exact laplace_prod s hs0 K L hKpos hKL
  -- Sum over at most `n` groups.
  have hsum : ∑ i ∈ I, ∏ r ∈ Finset.Ico (k i) L, (1 + s / (r : ℝ) ^ 2)⁻¹
      ≤ n * exp (-(π * √s) + K * log (1 + s / (K : ℝ) ^ 2) + 2 * K + s / L) := by
    calc _ ≤ ∑ i ∈ I, exp (-(π * √s) + K * log (1 + s / (K : ℝ) ^ 2) + 2 * K + s / L) :=
          Finset.sum_le_sum hterm
      _ = I.card * exp (-(π * √s) + K * log (1 + s / (K : ℝ) ^ 2) + 2 * K + s / L) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ n * exp (-(π * √s) + K * log (1 + s / (K : ℝ) ^ 2) + 2 * K + s / L) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hI) (exp_pos _).le
  -- The rent: `sH/n ≤ s·c/ℓ`.
  have hrent : s * H / n ≤ s * c / ℓ := by
    rw [div_le_div_iff₀ hnpos hℓpos]
    have : (H : ℝ) * ℓ ≤ c * n := by rwa [le_div_iff₀ hℓpos] at hH
    nlinarith
  have hsmallK := hsmall ℓ hℓ0 K hK1 hK2
  -- Collect the exponent.
  have hexp : s * c / ℓ - π * √s = -(π ^ 2 / (4 * c)) * ℓ := by
    rw [hsqrt, hs]; field_simp; ring
  have hsL : s / L = π ^ 2 * ℓ / (4 * c ^ 2 * L) * ℓ := by
    rw [hs]; field_simp; ring
  calc μ.real {ω | ∃ i ∈ I, ∃ t ≤ H, L ≤ N i t ω}
      ≤ exp (s * H / n) * ∑ i ∈ I, ∏ r ∈ Finset.Ico (k i) L, (1 + s / (r : ℝ) ^ 2)⁻¹ := hcomp
    _ ≤ exp (s * c / ℓ) *
          (n * exp (-(π * √s) + K * log (1 + s / (K : ℝ) ^ 2) + 2 * K + s / L)) :=
        mul_le_mul (exp_le_exp.mpr hrent) hsum
          (Finset.sum_nonneg fun i _ => Finset.prod_nonneg fun r _ => by positivity) (exp_pos _).le
    _ = exp (ℓ + (s * c / ℓ - π * √s) + (K * log (1 + s / (K : ℝ) ^ 2) + 2 * K) + s / L) := by
        rw [hℓdef, ← exp_log hnpos]
        rw [← exp_add, ← exp_add]
        congr 1; rw [log_exp]; ring
    _ ≤ exp (ℓ + -(π ^ 2 / (4 * c)) * ℓ + δ * ℓ + π ^ 2 * ℓ / (4 * c ^ 2 * L) * ℓ) := by
        apply exp_le_exp.mpr
        rw [hexp, hsL]
        linarith
    _ = (n : ℝ) ^ (1 - π ^ 2 / (4 * c) + π ^ 2 * log n / (4 * c ^ 2 * L) + δ) := by
        rw [rpow_def_of_pos hnpos, ← hℓdef]
        congr 1; ring

end ReportFacts
