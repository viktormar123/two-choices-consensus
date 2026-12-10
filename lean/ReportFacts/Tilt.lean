import ReportFacts.TiltAsymp
import ReportFacts.ShortClockLower

/-!
# Lemma `lem:tilt` (Growing excess)

`tilt` is the statement of the report: for `K ≥ 1`, `C₁ ≥ 0`, `U > π²/4` and `ρ > π²/(4U)`, for all large `n`,
the chain that moves by the kernels of Lemma `lem:witness` with schedule `d_t = D̄_t + log^{3/4} n` and target
`J ≤ K log n`, started at `j₀ = ȳ_{i₀}(0) ∈ [1, J)`, reaches `J` within `H = ⌊U·n/log n⌋` steps with probability
at least `n^{-ρ}`. Reaching `J` within `H` steps is `1 - avoid … H j₀` (`avoid` from `WitnessStep.lean`).

The proof is in discrete time and differs from the report's (which compares with a continuous-time chain,
then splits it). It splits each round of the stated chain into an excess, which gains a holder when an
outsider samples it twice, and a bulk; it charges the excess departures the bulk cannot absorb to a kill
(`TiltSplit.lean`), prices the bulk and the kill by Jensen with the potential `α_t·(y_t - B)₊² + (H-t)·Bc`
(`TiltBulk.lean`, `TiltStep.lean`), and bounds the excess by the clock `S_{1,J}` of Lemma `lem:short_clock`
(`TiltExcess.lean`). The ingredients of the report's proof are the same: bulk plus pure birth excess, the
cross term and charged deaths, the mean-square bound on `(y - B)₊`, Jensen for the kill and Lemma
`lem:short_clock` for the excess.
-/

open Real Filter MeasureTheory ProbabilityTheory

namespace ReportFacts.Tilt

open TwoChoices

/-- `tilt` at one `n`, given the eventual inequalities and the clock bound of Lemma `lem:short_clock`. -/
theorem tilt_at {n : ℕ} [NeZero n] {ι : Type*} [Fintype ι] {K C₁ U c κ δ ρ : ℝ} (hK : 1 ≤ K)
    (hC₁ : 0 ≤ C₁) (hc : 0 < c) (hcU : c < U) (hδ : 0 < δ) (hκρ : κ + 3 * δ ≤ ρ) (hκ1 : κ + 4 * δ ≤ 1)
    (E1 : 1 ≤ log n) (E2 : 100 * (K + 1) ^ 3 * log n ^ 3 ≤ (n : ℝ))
    (E3 : (U * (K + 1) * (exp (12 * U * (K + 1)) * (1 + 31 * (K + 1)) + 2 * (C₁ + 2)) / δ) ^ 4 ≤ log n)
    (E4 : ((2 * c + 1) * K + 1) / (U - c) * log n ^ 2 ≤ n)
    (E5 : 2 * exp (exp (12 * U * (K + 1))) ≤ (n : ℝ) ^ δ) (E6 : 9 * U * (K + 1) ^ 4 * log n ^ 3 ≤ (n : ℝ) ^ δ)
    {J : ℕ}
    (hclock : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (E : ℕ → Ω → ℝ), (∀ j, Measurable (E j)) →
      iIndepFun E P → (∀ j, P.map (E j) = expMeasure 1) →
        (n : ℝ) ^ (-κ - δ) ≤ P.real {ω | clock E 1 J ω ≤ c / log n})
    (y : ι → ℝ → ℝ) (i₀ : ι) (j₀ : ℕ)
    (hy : Centers.IsCenters (n : ℝ) (⌊U * n / log n⌋₊ : ℝ) y) (h0 : ∀ i, 0 ≤ y i 0)
    (hmass : ∑ i, y i 0 = n) (hL : ∀ t ∈ Set.Icc (0 : ℝ) ⌊U * n / log n⌋₊, ∀ i, y i t ≤ K * log n)
    (hJ : (J : ℝ) ≤ K * log n) (hstart : y i₀ 0 = j₀) (hj₁ : 1 ≤ j₀) (hjJ : j₀ < J)
    (hDy : ∀ t : ℕ, t ≤ ⌊U * n / log n⌋₊ → Centers.Dbar (n : ℝ) y t ≤ y i₀ t + C₁) :
    (n : ℝ) ^ (-ρ) ≤ 1 - avoid (n := n) J ⌊U * n / log n⌋₊
      (fun t => Centers.Dbar (n : ℝ) y t + log n ^ ((3 : ℝ) / 4)) ⌊U * n / log n⌋₊ j₀ := by
  have hn : (0 : ℝ) < n := n_pos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = log (n : ℝ) := ⟨_, rfl⟩
  obtain ⟨H, hHdef⟩ : ∃ H, H = ⌊U * n / ℓ⌋₊ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = ℓ ^ ((3 : ℝ) / 4) := ⟨_, rfl⟩
  rw [← hℓ] at E1 E2 E3 E4 E6 hclock hy hL hJ hDy ⊢
  rw [← hHdef] at hy hL hDy ⊢
  rw [← hw]
  set A := exp (12 * U * (K + 1)) with hA
  set Q := U * (K + 1) * (A * (1 + 31 * (K + 1)) + 2 * (C₁ + 2)) with hQ
  have hU0 : 0 < U := hc.trans hcU
  have hℓ0 : 0 < ℓ := by linarith
  -- `w = ℓ^{3/4}` and `r = ℓ^{1/4}`
  obtain ⟨r, hr⟩ : ∃ r, r = ℓ ^ ((1 : ℝ) / 4) := ⟨_, rfl⟩
  have hw1 : 1 ≤ w := by rw [hw]; exact one_le_rpow E1 (by norm_num)
  have hr1 : 1 ≤ r := by rw [hr]; exact one_le_rpow E1 (by norm_num)
  have hℓwr : ℓ = w * r := by
    rw [hw, hr, ← rpow_add hℓ0]; norm_num
  have hr4 : r ^ 4 = ℓ := by
    rw [hr, ← rpow_mul_natCast hℓ0.le]; norm_num
  have hrw : r ≤ w := by rw [hr, hw]; exact rpow_le_rpow_of_exponent_le E1 (by norm_num)
  have hwℓ : w ≤ ℓ := by
    rw [hℓwr]; have := mul_le_mul_of_nonneg_left hr1 (by linarith : (0 : ℝ) ≤ w); linarith
  have hℓw2 : ℓ ≤ w ^ 2 := by
    rw [hℓwr, sq]; exact mul_le_mul_of_nonneg_left hrw (by linarith)
  have hK0 : 0 ≤ K := by linarith
  have hM : K * ℓ + w ≤ (K + 1) * ℓ := by linarith
  have hM0 : 0 ≤ K * ℓ + w := by positivity
  have hKℓ1 : 1 ≤ (K + 1) * ℓ := one_le_mul_of_one_le_of_one_le (by linarith) E1
  have hcube : ((K + 1) * ℓ) ^ 3 = (K + 1) ^ 3 * ℓ ^ 3 := by ring
  have hnM : 100 * (K * ℓ + w) ^ 3 ≤ n := by
    have := pow_le_pow_left₀ hM0 hM 3
    linarith only [this, hcube, E2]
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hJn100 : 100 * (J : ℝ) ≤ n := by
    have h1 : (K + 1) * ℓ ≤ ((K + 1) * ℓ) ^ 3 := by
      have := pow_le_pow_right₀ hKℓ1 (show 1 ≤ 3 by norm_num); simpa using this
    have h2 : (J : ℝ) ≤ (K + 1) * ℓ := by nlinarith
    linarith only [h1, h2, hcube, E2]
  have hJn : J < n := by
    have : (J : ℝ) < n := by linarith [(by exact_mod_cast hjJ : (j₀ : ℝ) < J), (by exact_mod_cast hj₁ : (1 : ℝ) ≤ j₀)]
    exact_mod_cast this
  have hJ1 : 1 ≤ J := by omega
  have hHle : (H : ℝ) ≤ U * n / ℓ := by rw [hHdef]; exact Nat.floor_le (by positivity)
  have hHlt : U * n / ℓ < H + 1 := by rw [hHdef]; exact Nat.lt_floor_add_one _
  -- the explicit form
  have hmain := tilt_explicit (n := n) (J := J) (H := H) (j₀ := j₀) (L := K * ℓ) (w := w) (C₁ := C₁)
    hy h0 hmass hL hw1 hC₁ hJ hnM hstart hj₁ hjJ (fun t ht => hDy t ht.le)
  -- the price of the bulk
  have hprice := price_bound (C₁ := C₁) hn hℓ0 hM0 hw1 hU0.le hK0 hC₁ hHle hM hℓw2
  rw [← hA, ← hQ] at hprice
  have hQr : Q ≤ δ * r := by
    have : Q / δ ≤ r := by
      by_contra hlt
      push_neg at hlt
      have : r ^ 4 < (Q / δ) ^ 4 := pow_lt_pow_left₀ hlt (by linarith) (by norm_num)
      linarith
    rwa [div_le_iff₀ hδ, mul_comm] at this
  have hQw : Q * w ≤ δ * ℓ := by
    rw [hℓwr]
    have := mul_le_mul_of_nonneg_right hQr (by linarith : (0 : ℝ) ≤ w)
    linarith
  have hX : exp (-A) * (n : ℝ) ^ (-δ) ≤ exp (-(alpha n (K * ℓ + w) w H 0 + H * Bc n (K * ℓ + w) w C₁ H)) := by
    rw [rpow_def_of_pos hn, ← hℓ, ← exp_add]
    exact exp_le_exp.mpr (by linarith)
  -- the excess
  have hY : (n : ℝ) ^ (-κ - δ) ≤ exc n J H 1 := by
    haveI := isProbabilityMeasure_expMeasure (r := 1) one_pos
    obtain ⟨Ω, _, P, E, hmeas, hlaw, hind, hP⟩ := exists_iid ℕ (expMeasure 1)
    refine (hclock Ω P E hmeas hind (fun j => (hlaw j).map_eq)).trans ?_
    refine excess_ge_clock hJ1 hJn hmeas hind (fun j => (hlaw j).map_eq) ?_
    rw [Nat.cast_sub hJn.le]
    exact time_bound hn E1 hc hJ0 hJn100 hJ hK0 hHlt (by
      have hUc : 0 < U - c := by linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hUc] at E4
      linarith)
  -- the error terms
  have hZ : (H : ℝ) * (8 * (K * ℓ + w) ^ 4 / (n : ℝ) ^ 2 + (K * ℓ + w) ^ 4 / (n : ℝ) ^ 3)
      ≤ 9 * U * (K + 1) ^ 4 * ℓ ^ 3 / n := by
    have h4 : (K * ℓ + w) ^ 4 ≤ ((K + 1) * ℓ) ^ 4 := pow_le_pow_left₀ hM0 hM 4
    have h3 : (K * ℓ + w) ^ 4 / (n : ℝ) ^ 3 ≤ (K * ℓ + w) ^ 4 / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hn1 (by norm_num))
    have h5 : 8 * (K * ℓ + w) ^ 4 / (n : ℝ) ^ 2 + (K * ℓ + w) ^ 4 / (n : ℝ) ^ 3
        ≤ 9 * ((K + 1) * ℓ) ^ 4 / (n : ℝ) ^ 2 := by
      have : 9 * (K * ℓ + w) ^ 4 / (n : ℝ) ^ 2 ≤ 9 * ((K + 1) * ℓ) ^ 4 / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have e : 8 * (K * ℓ + w) ^ 4 / (n : ℝ) ^ 2 + (K * ℓ + w) ^ 4 / (n : ℝ) ^ 2
          = 9 * (K * ℓ + w) ^ 4 / (n : ℝ) ^ 2 := by ring
      linarith
    calc (H : ℝ) * (8 * (K * ℓ + w) ^ 4 / (n : ℝ) ^ 2 + (K * ℓ + w) ^ 4 / (n : ℝ) ^ 3)
        ≤ U * n / ℓ * (9 * ((K + 1) * ℓ) ^ 4 / (n : ℝ) ^ 2) :=
          mul_le_mul hHle h5 (by positivity) (by positivity)
      _ = 9 * U * (K + 1) ^ 4 * ℓ ^ 3 / n := by field_simp
  exact combine hn1 hδ hκρ hκ1 hX hY hZ E6 E5 hmain

/-- **Lemma `lem:tilt` (Growing excess).** Fix `K ≥ 1`, `C₁ ≥ 0`, `U > π²/4` and `ρ > π²/(4U)`, and put
`H = ⌊U·n/log n⌋`. For all large `n` (depending only on `K`, `C₁`, `U`, `ρ`) the following holds. Let `y` be
centers on `[0, H]` (the center equations, nonnegative start, total mass `n`) that stay below `K log n`, let
`J ≤ K log n`, and let `i₀` be a group with `j₀ = y_{i₀}(0)`, `1 ≤ j₀ < J` and `D̄_t ≤ y_{i₀}(t) + C₁` at all
integers `0 ≤ t ≤ H`. Then the chain that moves by the kernels of Lemma `lem:witness` with target `J` and
schedule `d_t = D̄_t + log^{3/4} n`, started at `j₀`, reaches `J` within `H` steps with probability at least
`n^{-ρ}`. -/
theorem tilt {K C₁ U ρ : ℝ} (hK : 1 ≤ K) (hC₁ : 0 ≤ C₁) (hU : π ^ 2 / 4 < U) (hρ : π ^ 2 / (4 * U) < ρ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n] {ι : Type*} [Fintype ι] (y : ι → ℝ → ℝ) (i₀ : ι) (J j₀ : ℕ),
      Centers.IsCenters (n : ℝ) (⌊U * n / log n⌋₊ : ℝ) y → (∀ i, 0 ≤ y i 0) → ∑ i, y i 0 = n →
      (∀ t ∈ Set.Icc (0 : ℝ) ⌊U * n / log n⌋₊, ∀ i, y i t ≤ K * log n) → (J : ℝ) ≤ K * log n →
      y i₀ 0 = j₀ → 1 ≤ j₀ → j₀ < J →
      (∀ t : ℕ, t ≤ ⌊U * n / log n⌋₊ → Centers.Dbar (n : ℝ) y t ≤ y i₀ t + C₁) →
      (n : ℝ) ^ (-ρ) ≤ 1 - avoid (n := n) J ⌊U * n / log n⌋₊
        (fun t => Centers.Dbar (n : ℝ) y t + log n ^ ((3 : ℝ) / 4)) ⌊U * n / log n⌋₊ j₀ := by
  have hπ : 0 < π ^ 2 / 4 := by positivity
  have hU0 : 0 < U := hπ.trans hU
  have hρ0 : 0 < ρ := lt_trans (by positivity) hρ
  have hρU : π ^ 2 / (4 * ρ) < U := by
    rw [div_lt_iff₀ (by positivity)] at hρ ⊢
    nlinarith
  obtain ⟨c, hc⟩ : ∃ c, c = (max (π ^ 2 / 4) (π ^ 2 / (4 * ρ)) + U) / 2 := ⟨_, rfl⟩
  have hm1 : π ^ 2 / 4 < c := by rw [hc]; linarith [le_max_left (π ^ 2 / 4) (π ^ 2 / (4 * ρ))]
  have hm2 : π ^ 2 / (4 * ρ) < c := by rw [hc]; linarith [le_max_right (π ^ 2 / 4) (π ^ 2 / (4 * ρ))]
  have hcU : c < U := by rw [hc]; linarith [max_lt hU hρU]
  have hc0 : 0 < c := hπ.trans hm1
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = π ^ 2 / (4 * c) := ⟨_, rfl⟩
  have hκ1 : κ < 1 := by
    rw [hκ, div_lt_one (by positivity)]; rw [div_lt_iff₀ (by norm_num)] at hm1; linarith
  have hκρ : κ < ρ := by
    rw [hκ, div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ (by positivity)] at hm2; linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (min 1 ρ - κ) / 4 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; have := lt_min hκ1 hκρ; linarith
  have hδ1 : κ + 4 * δ ≤ 1 := by rw [hδ]; linarith [min_le_left 1 ρ]
  have hδρ : κ + 3 * δ ≤ ρ := by rw [hδ]; linarith [min_le_right 1 ρ]
  obtain ⟨n₁, hn₁⟩ := short_clock hc0 hδ0
  have ev : ∀ᶠ n : ℕ in atTop, n₁ ≤ n ∧ 1 ≤ log n ∧ 100 * (K + 1) ^ 3 * log n ^ 3 ≤ (n : ℝ) ^ (1 : ℝ) ∧
      (U * (K + 1) * (exp (12 * U * (K + 1)) * (1 + 31 * (K + 1)) + 2 * (C₁ + 2)) / δ) ^ 4 ≤ log n ∧
      ((2 * c + 1) * K + 1) / (U - c) * log n ^ 2 ≤ (n : ℝ) ^ (1 : ℝ) ∧
      2 * exp (exp (12 * U * (K + 1))) * log n ^ 0 ≤ (n : ℝ) ^ δ ∧
      9 * U * (K + 1) ^ 4 * log n ^ 3 ≤ (n : ℝ) ^ δ :=
    (eventually_ge_atTop n₁).and <| (ev_le_log 1).and <| (ev_log_pow _ 3 one_pos).and <| (ev_le_log _).and <|
      (ev_log_pow _ 2 one_pos).and <| (ev_log_pow _ 0 hδ0).and (ev_log_pow _ 3 hδ0)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ev
  refine ⟨n₀, fun n hn _ ι _ y i₀ J j₀ hy h0 hmass hL hJ hstart hj₁ hjJ hDy => ?_⟩
  obtain ⟨E0, E1, E2, E3, E4, E5, E6⟩ := hn₀ n hn
  rw [rpow_one] at E2 E4
  rw [pow_zero, mul_one] at E5
  refine tilt_at (κ := κ) hK hC₁ hc0 hcU hδ0 hδρ hδ1 E1 E2 E3 E4 E5 E6 ?_ y i₀ j₀ hy h0 hmass hL hJ hstart
    hj₁ hjJ hDy
  intro Ω _ P E hmeas hind hlaw
  have := hn₁ n E0 P E hmeas hind hlaw J
  rwa [← hκ] at this

end ReportFacts.Tilt
