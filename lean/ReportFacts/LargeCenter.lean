import ReportFacts.GroupNoise
import ReportFacts.LargeCenterPath
import ReportFacts.Restart

/-!
# Lemma `lem:largecenter` (A large center), explicit form

Follow a label `i₀` whose center `y_{i₀}` is large at time `H`. Write `X_r = N_{i₀}(r)`.
Before the first hit of `J`, and as long as `D` tracks `D̄`:
* the noise `Z` of `X` has one-round variance at most `2b²/n` (`gvar_le`), so Bernstein (`group_noise`) bounds
  `max_{r≤H}|Z_r|` by `ζ` except with probability `2exp(-ζ²/(2(2Hb²/n + ζ/3)))`;
* `|D - D̄| ≤ w := √(8b·G^H)` except with probability `H(4b/n)²b` (Lemma `lem:energy`, `tracking`);
* the pathwise Gronwall bound (`largecenter_pathwise`) then gives `|X_H - y_{i₀}(H)| < y_{i₀}(H) - J`, so
  `X_H > J`, a contradiction.

`largecenter_hit` states: if the Gronwall error at `H` is below the margin `y_{i₀}(H) - J`, then
`ℙ(T_J > H) ≤ H(4b/n)²b + 2exp(-ζ²/(2(2Hb²/n + ζ/3)))`. Lemma `lem:largefinish` (`largefinish_restart`) then
finishes from the hit.
-/

open MeasureTheory ProbabilityTheory Real Finset ReportFacts.Centers

namespace ReportFacts.TwoChoices

variable (n : ℕ) [NeZero n]

/-- The bad event that stops the noise: some group has reached `J`, or `D > b`. -/
def lcBad (J : ℕ) (b : ℝ) (c : Config n) : Prop := (∃ i, J ≤ size n i c) ∨ b < collision n c

/-- The first bad time (`⊤` if none). -/
noncomputable def lcTau (J : ℕ) (b : ℝ) (ω : ℕ → Config n) : ℕ∞ := by
  classical
  exact if h : ∃ t, lcBad n J b (ω t) then (Nat.find h : ℕ∞) else ⊤

omit [NeZero n] in
lemma lt_lcTau_iff (J : ℕ) (b : ℝ) (ω : ℕ → Config n) (t : ℕ) :
    (t : ℕ∞) < lcTau n J b ω ↔ ∀ s ≤ t, ¬ lcBad n J b (ω s) := by
  classical
  unfold lcTau
  split_ifs with h
  · rw [ENat.natCast_lt_natCast, Nat.lt_find_iff]
  · push Not at h
    exact ⟨fun _ s _ => h s, fun _ => ENat.natCast_lt_top t⟩

omit [NeZero n] in
lemma lcTau_adapted (J : ℕ) (b : ℝ) (t : ℕ) :
    MeasurableSet[hist n t] {ω | (t : ℕ∞) < lcTau n J b ω} := by
  have hset : {ω | (t : ℕ∞) < lcTau n J b ω}
      = ⋂ s, ⋂ (_ : s ≤ t), {ω | ω s ∈ {c | ¬ lcBad n J b c}} := by
    ext ω; simp [lt_lcTau_iff]
  rw [hset]
  exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun hs => coord_mem_adapted_le n _ hs

/-- **Lemma `lem:largecenter`, explicit form.** Let `y` solve the center equations on `[0,H]` from the sizes of
`c₀`, with all centers in `[0,b]`. Let `w = √(8b·G^H)`, `G = 1 + 14b/n`, with `D̄ + w ≤ b`, `J ≤ b`,
`4b/n ≤ 1` and `25b⁴ ≤ n²`. If for a label `i₀` the Gronwall error is below the margin,
`(ζ + H(bw/n + 5b³/n²))(1 + 2b/n)^H < y_{i₀}(H) - J`, then
`ℙ(T_J > H) ≤ H(4b/n)²b + 2exp(-ζ²/(2(2Hb²/n + ζ/3)))`. -/
theorem largecenter_hit (c₀ : Config n) (y : Fin n → ℝ → ℝ) {H J : ℕ} (hH : 1 ≤ H) {b ζ : ℝ}
    (hb : 0 < b) (hζ : 0 < ζ) (hy : IsCenters (n : ℝ) (H : ℝ) y)
    (hy0 : ∀ i, y i 0 = size n i c₀) (hyb : ∀ t ∈ Set.Icc (0 : ℝ) H, ∀ i, y i t ≤ b)
    (hJb : (J : ℝ) ≤ b) (ha : 4 * b / n ≤ 1) (h25 : 25 * b ^ 4 ≤ (n : ℝ) ^ 2)
    (hwb : ∀ t : ℕ, t ≤ H → Dbar (n : ℝ) y t + √(8 * b * growth (n := n) b ^ H) ≤ b) (i₀ : Fin n)
    (hgap : (ζ + H * (b * √(8 * b * growth (n := n) b ^ H) / n + 5 * b ^ 3 / n ^ 2))
        * (1 + 2 * b / n) ^ H < y i₀ H - J) :
    (chain n c₀).real {ω | ∀ t ≤ H, ∀ i, size n i (ω t) < J}
      ≤ H * ((4 * b / n) ^ 2 * b) + 2 * exp (-(ζ ^ 2 / (2 * (H * (2 * b ^ 2 / n) + 1 * ζ / 3)))) := by
  set μ := chain n c₀
  set w := √(8 * b * growth (n := n) b ^ H)
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hHr : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  -- Facts about the centers.
  have hnn : ∀ t ∈ Set.Icc (0 : ℝ) H, ∀ i, 0 ≤ y i t := fun t ht i =>
    centers_nonneg hy i (by rw [hy0]; exact Nat.cast_nonneg _) t ht
  have hmass0 : ∑ i, y i 0 = n := by simp_rw [hy0]; exact sum_size n c₀
  have hmass : ∀ t ∈ Set.Icc (0 : ℝ) H, ∑ i, y i t = n := centers_mass hy hn.ne' hmass0
  have hIcc : ∀ r : ℕ, r ≤ H → (r : ℝ) ∈ Set.Icc (0 : ℝ) H := fun r hr =>
    ⟨Nat.cast_nonneg r, by exact_mod_cast hr⟩
  have hstep : ∀ r : ℕ, r < H → ∀ i,
      |y i (r + 1) - y i r - y i r * (y i r - Dbar (n : ℝ) y r) / n| ≤ 5 * b ^ 3 / n ^ 2 := by
    intro r hr i
    have hr1 : (r : ℝ) + 1 ≤ H := by exact_mod_cast hr
    have hsub : ∀ s ∈ Set.Icc (r : ℝ) (r + 1), s ∈ Set.Icc (0 : ℝ) H := fun s hs =>
      ⟨(Nat.cast_nonneg r).trans hs.1, hs.2.trans hr1⟩
    exact centers_step hy hn (Nat.cast_nonneg r) hr1
      (fun s hs j => ⟨hnn s (hsub s hs) j, hyb s (hsub s hs) j⟩) (fun s hs => hmass s (hsub s hs)) i
  -- The centers satisfy the hypotheses of the tracking lemma.
  set Y : ℕ → Fin n → ℝ := fun t k => y k t
  have hdx : ∀ t : ℕ, dx (n : ℝ) (Y t) = Dbar (n : ℝ) y t := fun t => rfl
  have hOK : CentersOK c₀ Y b H := by
    refine ⟨fun k => hy0 k, fun t ht => ⟨fun k => hnn t (hIcc t ht) k, fun k => hyb t (hIcc t ht) k,
      hmass t (hIcc t ht)⟩, fun t ht => ?_⟩
    have hcomp : ∀ k, |Y (t + 1) k - Y t k - fx (n : ℝ) (Y t) k / n| ≤ 5 * b ^ 3 / n ^ 2 := fun k => by
      have := hstep t ht k
      simp only [Y, fx, hdx]
      push_cast at this ⊢
      exact this
    rw [l2, sq_sqrt (sum_nonneg fun k _ => sq_nonneg _)]
    calc ∑ k, (Y (t + 1) k - Y t k - fx (n : ℝ) (Y t) k / n) ^ 2
        ≤ ∑ _k : Fin n, (5 * b ^ 3 / n ^ 2) ^ 2 := sum_le_sum fun k _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcomp k) 2
      _ = n * (5 * b ^ 3 / n ^ 2) ^ 2 := by simp
      _ ≤ b ^ 2 / n := by
          rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) hn]
          have : n * (5 * b ^ 3) ^ 2 * n = 25 * b ^ 4 * b ^ 2 * n ^ 2 := by ring
          nlinarith [pow_pos hn 4, sq_nonneg b, mul_le_mul_of_nonneg_left h25 (by positivity :
            (0 : ℝ) ≤ b ^ 2 * n ^ 2)]
  have htrack := tracking c₀ (J := J) hb hJb hOK ha
  -- The noise, for both signs.
  set τ := lcTau n J b
  have hV : ∀ (ω : ℕ → Config n) (t : ℕ), (t : ℕ∞) < τ ω → gvar n i₀ (ω t) ≤ 2 * b ^ 2 / n := by
    intro ω t ht
    have hgood := ((lt_lcTau_iff n J b ω t).1 ht) t le_rfl
    unfold lcBad at hgood
    push Not at hgood
    have hx : (size n i₀ (ω t) : ℝ) ≤ b := (by exact_mod_cast (hgood.1 i₀).le : (size n i₀ (ω t) : ℝ) ≤ J).trans hJb
    have hx0 : (0 : ℝ) ≤ size n i₀ (ω t) := Nat.cast_nonneg _
    refine (gvar_le n (ω t) i₀).trans ?_
    rw [div_le_div_iff_of_pos_right hn]
    nlinarith [collision_nonneg n (ω t), hgood.2]
  have hV0 : 0 < 2 * b ^ 2 / n := by positivity
  have hplus := group_noise n c₀ i₀ (s := 1) (by norm_num) hV0 τ (lcTau_adapted n J b) hV hζ hH
  have hminus := group_noise n c₀ i₀ (s := -1) (by norm_num) hV0 τ (lcTau_adapted n J b) hV hζ hH
  -- The pathwise inclusion.
  set E1 := {ω : ℕ → Config n | ∃ t ≤ H, (∀ s ≤ t, ∀ i, size n i (ω s) < J) ∧
      √(8 * b * growth (n := n) b ^ H) < |collision n (ω t) - dx n (Y t)|}
  set E2 := {ω : ℕ → Config n | ∃ t : ℕ, t ≤ H ∧ (t : ℕ∞) ≤ τ ω ∧ ζ ≤ gnoise n i₀ 1 t ω}
  set E3 := {ω : ℕ → Config n | ∃ t : ℕ, t ≤ H ∧ (t : ℕ∞) ≤ τ ω ∧ ζ ≤ gnoise n i₀ (-1) t ω}
  have hincl : {ω | ∀ t ≤ H, ∀ i, size n i (ω t) < J} ≤ᵐ[μ] (E1 ∪ E2 ∪ E3 : Set _) := by
    filter_upwards [chain_start n c₀] with ω hω0 (hω : ∀ t ≤ H, ∀ i, size n i (ω t) < J)
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨h1, h2⟩, h3⟩ := hnot
    simp only [E1, E2, E3, Set.mem_ofPred_eq, not_exists, not_and, not_lt, not_le] at h1 h2 h3
    -- Tracking holds up to `H`.
    have htr : ∀ r ≤ H, |collision n (ω r) - Dbar (n : ℝ) y r| ≤ w := fun r hr =>
      h1 r hr fun s hs => hω s (hs.trans hr)
    -- So `τ > H`.
    have hτ : ∀ r ≤ H, (r : ℕ∞) ≤ τ ω := fun r hr => by
      refine le_of_lt ((lt_lcTau_iff n J b ω r).2 fun s hs => ?_)
      unfold lcBad
      push Not
      refine ⟨hω s (hs.trans hr), ?_⟩
      have := htr s (hs.trans hr)
      have := hwb s (hs.trans hr)
      linarith [(abs_le.1 (htr s (hs.trans hr))).2]
    have hZ : ∀ r ≤ H, |gnoise n i₀ 1 r ω| ≤ ζ := fun r hr => by
      have hp := h2 r hr (hτ r hr)
      have hm := h3 r hr (hτ r hr)
      have e : gnoise n i₀ (-1) r ω = -gnoise n i₀ 1 r ω := by simp [gnoise]
      rw [e] at hm
      exact abs_le.2 ⟨by linarith, hp.le⟩
    -- The pathwise bound.
    have hpath := largecenter_pathwise (X := fun r => (size n i₀ (ω r) : ℝ)) (y := fun r => y i₀ r)
      (D := fun r => collision n (ω r)) (Dbar := fun r => Dbar (n : ℝ) y r) (Z := fun r => gnoise n i₀ 1 r ω)
      (n := n) (b := b) (w := w) (ε := 5 * b ^ 3 / n ^ 2) (ζ := ζ) (R := H) hn hb.le (sqrt_nonneg _)
      (by positivity)
      (fun r hr => by
        simp only [gnoise, sum_range_succ, one_mul]
        rw [gmean, lp_sum_agents]
        field_simp
        ring)
      (fun r hr => by push_cast; exact hstep r hr i₀)
      (fun r hr => htr r hr.le)
      (fun r hr => by
        have hx0 : (0 : ℝ) ≤ size n i₀ (ω r) := Nat.cast_nonneg _
        have hx : (size n i₀ (ω r) : ℝ) ≤ b :=
          (by exact_mod_cast (hω r hr.le i₀).le : (size n i₀ (ω r) : ℝ) ≤ J).trans hJb
        have hy0' := hnn r (hIcc r hr.le) i₀
        have hy1 := hyb r (hIcc r hr.le) i₀
        have hD0 := collision_nonneg n (ω r)
        have hD1 : collision n (ω r) ≤ b := by
          linarith [(abs_le.1 (htr r hr.le)).2, hwb r hr.le]
        exact abs_le.2 ⟨by linarith, by linarith⟩)
      (fun r hr => abs_le.2 ⟨by linarith [hnn r (hIcc r hr.le) i₀], hyb r (hIcc r hr.le) i₀⟩)
      (by simp only [hω0, hy0, Nat.cast_zero])
      (by simp [gnoise]) hZ H le_rfl
    have hXH : (size n i₀ (ω H) : ℝ) < J := by exact_mod_cast hω H le_rfl i₀
    linarith [(abs_le.1 hpath).1]
  calc μ.real {ω | ∀ t ≤ H, ∀ i, size n i (ω t) < J}
      ≤ μ.real (E1 ∪ E2 ∪ E3) := by
        rw [measureReal_def, measureReal_def]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hincl)
    _ ≤ μ.real E1 + μ.real E2 + μ.real E3 :=
        (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
    _ ≤ H * ((4 * b / n) ^ 2 * b) + exp (-(ζ ^ 2 / (2 * (H * (2 * b ^ 2 / n) + 1 * ζ / 3))))
          + exp (-(ζ ^ 2 / (2 * (H * (2 * b ^ 2 / n) + 1 * ζ / 3)))) := add_le_add (add_le_add htrack hplus) hminus
    _ = _ := by ring

section Asymptotic

open Filter

set_option maxHeartbeats 2000000 in
/-- **Lemma `lem:largecenter`, asymptotic form.** Fix `V, C ≥ 1` and put `β = 3V + 2`,
`δ = V/(4e^{2βC})`, `κ = δ²/(2(2Cβ² + δ/3))`. There is `n₀` such that for `n ≥ n₀` the following holds. Let
`1 ≤ H ≤ C·n/log n` and let `y` solve the center equations on `[0,H]` from the initial sizes, with every center at
most `3V log n` on `[0,H]` and `y_{i₀}(H) ≥ 3V log n - 1`. Then some group reaches `⌈2V log n⌉` by time `H`
except with probability at most `16Cβ³ log² n/n + 2n^{-κ}`. -/
theorem largecenter_asymptotic (V C : ℝ) (hV : 1 ≤ V) (hC : 1 ≤ C) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ [NeZero n] (c₀ : Config n) (y : Fin n → ℝ → ℝ) (H : ℕ) (i₀ : Fin n),
      1 ≤ H → (H : ℝ) ≤ C * n / log n → IsCenters (n : ℝ) (H : ℝ) y →
      (∀ i, y i 0 = size n i c₀) → (∀ t ∈ Set.Icc (0 : ℝ) H, ∀ i, y i t ≤ 3 * V * log n) →
      3 * V * log n - 1 ≤ y i₀ H →
      (chain n c₀).real {ω | ∀ t ≤ H, ∀ i, size n i (ω t) < ⌈2 * V * log n⌉₊}
        ≤ 16 * C * (3 * V + 2) ^ 3 * log n ^ 2 / n
          + 2 * (n : ℝ) ^ (-((V / (4 * exp (2 * (3 * V + 2) * C))) ^ 2
              / (2 * (2 * C * (3 * V + 2) ^ 2 + V / (4 * exp (2 * (3 * V + 2) * C)) / 3)))) := by
  set β := 3 * V + 2 with hβdef
  set E := exp (14 * β * C)
  set K := exp (2 * β * C)
  set δ := V / (4 * K)
  set A2 := 8 * β * E
  have hβ : 0 < β := by positivity
  have hK0 : 0 < K := exp_pos _
  have hδ : 0 < δ := by positivity
  have hA2 : 0 < A2 := by positivity
  set M := max (max 1 (A2 / 4)) (max ((4 * K * C * β * √A2 / V) ^ 2) (2 * (K + 2) / V + 1))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((eventually_log_sq_le (4 * β + 5 * β ^ 2 + 5 * C * β ^ 3)).and
    (eventually_le_log M))
  refine ⟨n₀, fun n hn _ c₀ y H i₀ hH1 hH hy hy0 hyb hyH => ?_⟩
  obtain ⟨hA, hM⟩ := hn₀ n hn
  set ℓ := log n
  have hM1 : 1 ≤ ℓ := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hM2 : A2 / 4 ≤ ℓ := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hM3 : (4 * K * C * β * √A2 / V) ^ 2 ≤ ℓ := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hM4 : 2 * (K + 2) / V + 1 ≤ ℓ := (le_max_right _ _).trans ((le_max_right _ _).trans hM)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hM1
  have hℓsq : ℓ ≤ ℓ ^ 2 := by nlinarith
  set sl := √ℓ
  have hsl : sl ^ 2 = ℓ := sq_sqrt hℓ0.le
  have hsl0 : 0 ≤ sl := sqrt_nonneg _
  have hH' : (H : ℝ) * ℓ ≤ C * n := by rwa [le_div_iff₀ hℓ0] at hH
  set b := β * ℓ
  have hb : 0 < b := by positivity
  have hHb : (H : ℝ) * b / n ≤ β * C := by
    rw [div_le_iff₀ hnpos]; simp only [b]; nlinarith
  -- Large-`n` inequalities.
  have hβ2 : 0 ≤ 5 * β ^ 2 := by positivity
  have hβ3 : 0 ≤ 5 * C * β ^ 3 := by positivity
  have ha : 4 * b / n ≤ 1 := by
    rw [div_le_one hnpos]; simp only [b]; nlinarith [sq_nonneg ℓ]
  have h25 : 25 * b ^ 4 ≤ (n : ℝ) ^ 2 := by
    have h1 : 5 * β ^ 2 * ℓ ^ 2 ≤ n := by nlinarith [sq_nonneg ℓ, mul_nonneg hβ3 (sq_nonneg ℓ)]
    have : 25 * b ^ 4 = (5 * β ^ 2 * ℓ ^ 2) ^ 2 := by simp only [b]; ring
    rw [this]; exact pow_le_pow_left₀ (by positivity) h1 2
  have h5 : (H : ℝ) * (5 * b ^ 3 / n ^ 2) ≤ 1 := by
    have h1 : 5 * C * β ^ 3 * ℓ ^ 2 ≤ n := by
      nlinarith [sq_nonneg ℓ, mul_nonneg hβ2 (sq_nonneg ℓ)]
    rw [show (H : ℝ) * (5 * b ^ 3 / n ^ 2) = 5 * β ^ 3 * ℓ ^ 2 * ((H * ℓ) / n ^ 2) by
      simp only [b]; field_simp]
    calc 5 * β ^ 3 * ℓ ^ 2 * ((H * ℓ) / n ^ 2) ≤ 5 * β ^ 3 * ℓ ^ 2 * ((C * n) / n ^ 2) := by gcongr
      _ = 5 * C * β ^ 3 * ℓ ^ 2 / n := by field_simp
      _ ≤ 1 := by rw [div_le_one hnpos]; exact h1
  -- The threshold `w`.
  have hGH : growth (n := n) b ^ H ≤ E := by
    have h1 : growth (n := n) b ≤ exp (14 * b / n) := by
      rw [growth]; linarith [add_one_le_exp (14 * b / n)]
    calc growth (n := n) b ^ H ≤ exp (14 * b / n) ^ H :=
          pow_le_pow_left₀ (zero_le_one.trans (growth_ge_one hb.le)) h1 H
      _ = exp (14 * (H * b / n)) := by rw [← exp_nat_mul]; ring_nf
      _ ≤ E := exp_le_exp.2 (by linarith [hHb])
  set w := √(8 * b * growth (n := n) b ^ H)
  have hw : w ≤ √A2 * sl := by
    rw [← sqrt_mul hA2.le]
    refine sqrt_le_sqrt ?_
    simp only [A2, b]
    have := mul_le_mul_of_nonneg_left hGH (by positivity : (0 : ℝ) ≤ 8 * (β * ℓ))
    nlinarith
  have hsA : √A2 / 2 ≤ sl := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have : A2 ≤ (2 * sl) ^ 2 := by rw [mul_pow, hsl]; linarith
    calc √A2 ≤ √((2 * sl) ^ 2) := sqrt_le_sqrt this
      _ = sl * 2 := by rw [sqrt_sq (by positivity)]; ring
  have hw2 : w ≤ 2 * ℓ := by
    calc w ≤ √A2 * sl := hw
      _ ≤ 2 * sl * sl := mul_le_mul_of_nonneg_right (by linarith) hsl0
      _ = 2 * ℓ := by rw [← hsl]; ring
  -- Facts about the centers.
  have hnn : ∀ t ∈ Set.Icc (0 : ℝ) H, ∀ i, 0 ≤ y i t := fun t ht i =>
    centers_nonneg hy i (by rw [hy0]; exact Nat.cast_nonneg _) t ht
  have hmass0 : ∑ i, y i 0 = n := by simp_rw [hy0]; exact sum_size n c₀
  have hmass : ∀ t ∈ Set.Icc (0 : ℝ) H, ∑ i, y i t = n := centers_mass hy hnpos.ne' hmass0
  have hDbar : ∀ t : ℕ, t ≤ H → Dbar (n : ℝ) y t ≤ 3 * V * ℓ := fun t ht => by
    have htI : (t : ℝ) ∈ Set.Icc (0 : ℝ) H := ⟨Nat.cast_nonneg t, by exact_mod_cast ht⟩
    rw [Dbar, div_le_iff₀ hnpos]
    calc ∑ i, y i t ^ 2 ≤ ∑ i, 3 * V * ℓ * y i t := sum_le_sum fun i _ => by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hyb t htI i) (hnn t htI i)
      _ = 3 * V * ℓ * n := by rw [← mul_sum, hmass t htI]
  set J := ⌈2 * V * ℓ⌉₊
  have hJ : (J : ℝ) ≤ 2 * V * ℓ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  -- The gap.
  set ζ := δ * ℓ
  have hfac : (1 + 2 * b / n) ^ H ≤ K := by
    calc (1 + 2 * b / n) ^ H ≤ exp (2 * b / n) ^ H := pow_le_pow_left₀ (by positivity)
          (by linarith [add_one_le_exp (2 * b / n)]) H
      _ = exp (2 * (H * b / n)) := by rw [← exp_nat_mul]; ring_nf
      _ ≤ K := exp_le_exp.2 (by linarith [hHb])
  have hinner : ζ + H * (b * w / n + 5 * b ^ 3 / n ^ 2) ≤ δ * ℓ + β * C * √A2 * sl + 1 := by
    have h1 : (H : ℝ) * (b * w / n) ≤ β * C * (√A2 * sl) := by
      rw [show (H : ℝ) * (b * w / n) = H * b / n * w by ring]
      exact mul_le_mul hHb hw (sqrt_nonneg _) (by positivity)
    rw [mul_add]; nlinarith
  have hsK : K * (β * C * √A2 * sl) ≤ V / 4 * ℓ := by
    have hs : 4 * K * C * β * √A2 / V ≤ sl := by
      calc 4 * K * C * β * √A2 / V ≤ √((4 * K * C * β * √A2 / V) ^ 2) := by
            rw [Real.sqrt_sq_eq_abs]; exact le_abs_self _
        _ ≤ sl := sqrt_le_sqrt hM3
    rw [div_le_iff₀ (by positivity)] at hs
    have : K * (β * C * √A2 * sl) * 4 ≤ V * sl * sl := by nlinarith [sqrt_nonneg A2]
    rw [← hsl]; nlinarith
  have hK2 : K + 2 < V / 2 * ℓ := by
    have h : 2 * (K + 2) / V ≤ ℓ - 1 := by linarith
    rw [div_le_iff₀ (by linarith)] at h; linarith
  have hgap : (ζ + H * (b * w / n + 5 * b ^ 3 / n ^ 2)) * (1 + 2 * b / n) ^ H < y i₀ H - J := by
    have hin0 : 0 ≤ ζ + H * (b * w / n + 5 * b ^ 3 / n ^ 2) := by positivity
    calc (ζ + H * (b * w / n + 5 * b ^ 3 / n ^ 2)) * (1 + 2 * b / n) ^ H
        ≤ (δ * ℓ + β * C * √A2 * sl + 1) * K :=
          mul_le_mul hinner hfac (by positivity) (by positivity)
      _ = V / 4 * ℓ + K * (β * C * √A2 * sl) + K := by
          simp only [δ]; field_simp
      _ < V * ℓ - 2 := by linarith [hsK, hK2]
      _ ≤ y i₀ H - J := by linarith
  have hit := largecenter_hit n c₀ y hH1 hb (by positivity : 0 < ζ) hy hy0
    (fun t ht i => (hyb t ht i).trans (by simp only [b, β]; nlinarith))
    (by simp only [b, β]; nlinarith) ha h25
    (fun t ht => by have := hDbar t ht; simp only [b, β]; linarith) i₀ hgap
  refine hit.trans (add_le_add ?_ ?_)
  · rw [show (H : ℝ) * ((4 * b / n) ^ 2 * b) = 16 * β ^ 3 * ℓ ^ 2 * ((H * ℓ) / n ^ 2) by
      simp only [b]; field_simp; ring]
    rw [show 16 * C * β ^ 3 * ℓ ^ 2 / n = 16 * β ^ 3 * ℓ ^ 2 * ((C * n) / n ^ 2) by field_simp]
    gcongr
  · rw [rpow_def_of_pos hnpos]
    gcongr 2 * exp ?_
    set D0 := 2 * (2 * C * β ^ 2 + δ / 3)
    have hD0 : 0 < D0 := by positivity
    have hden : 2 * (H * (2 * b ^ 2 / n) + 1 * ζ / 3) ≤ ℓ * D0 := by
      have : (H : ℝ) * (2 * b ^ 2 / n) ≤ 2 * C * β ^ 2 * ℓ := by
        rw [show (H : ℝ) * (2 * b ^ 2 / n) = 2 * β ^ 2 * ℓ * (H * ℓ / n) by
          simp only [b]; field_simp]
        calc 2 * β ^ 2 * ℓ * (H * ℓ / n) ≤ 2 * β ^ 2 * ℓ * (C * n / n) := by gcongr
          _ = 2 * C * β ^ 2 * ℓ := by field_simp
      simp only [D0, ζ]; nlinarith
    have hden0 : 0 < 2 * (H * (2 * b ^ 2 / n) + 1 * ζ / 3) := by positivity
    rw [mul_neg, neg_le_neg_iff]
    calc ℓ * (δ ^ 2 / D0) = ζ ^ 2 / (ℓ * D0) := by simp only [ζ]; field_simp
      _ ≤ ζ ^ 2 / (2 * (H * (2 * b ^ 2 / n) + 1 * ζ / 3)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hden0 hden

end Asymptotic

end ReportFacts.TwoChoices
