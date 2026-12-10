import ReportFacts.MainAux7

/-!
# Corollary `cor:seed`: the upper bound from the seed's center

The report's proof of Corollary `cor:seed`: while the seed's center `y` is below `3V log n`, the rival centers stay
small, so `D̄ ≤ σ·y` and `-(1/y)' = (1 - D̄/y)/n ≥ (1-σ)/n`. Integrating, `y` must reach `3V log n` before
`(1/λ + ε/2)·n/log n`. Lemma `lem:largecenter` then gives a group of `⌈2V log n⌉` holders by then, and Lemma
`lem:largefinish` finishes. The report bounds the rival centers by the Riccati comparison `ỹ ≤ b/(1 - bt/n)`; here
we use the growth bound `ỹ(t) ≤ ỹ(0)·e^{3V log n·t/n}` of the centers (Section `sec:concentration`), which gives the
same conclusion, `ỹ = O(η log n)`, for rivals of at most `η log n` initial holders.
-/

open Real MeasureTheory ProbabilityTheory Filter Set

namespace ReportFacts.Main

open TwoChoices Centers

variable {n : ℕ}

/-- A center at least `D̄` is nondecreasing. -/
lemma center_monotone {H : ℝ} {y : Fin n → ℝ → ℝ} (hy : IsCenters (n : ℝ) H y) (hn : 0 < (n : ℝ)) (s : Fin n)
    (hnn : ∀ t ∈ Icc 0 H, 0 ≤ y s t) (hD : ∀ t ∈ Icc 0 H, Dbar (n : ℝ) y t ≤ y s t) :
    MonotoneOn (y s) (Icc 0 H) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 H) (hy.continuousOn s)
    (fun t ht => (hy s t (interior_subset ht)).mono interior_subset) fun t ht => ?_
  have h1 := hnn t (interior_subset ht)
  have h2 := hD t (interior_subset ht)
  have : 0 ≤ y s t * (y s t - Dbar (n : ℝ) y t) := mul_nonneg h1 (by linarith)
  positivity

/-- **Integrating `-(1/y)' ≥ (1-σ)/n`.** If the center `y_s` stays positive and `D̄ ≤ σ·y_s` on `[0,H]`, then
`1/y_s(H) + (1-σ)·H/n ≤ 1/y_s(0)`. -/
lemma inv_center_le {H σ : ℝ} (hH : 0 ≤ H) {y : Fin n → ℝ → ℝ} (hy : IsCenters (n : ℝ) H y) (hn : 0 < (n : ℝ))
    (s : Fin n) (hpos : ∀ t ∈ Icc 0 H, 0 < y s t) (hD : ∀ t ∈ Icc 0 H, Dbar (n : ℝ) y t ≤ σ * y s t) :
    (y s H)⁻¹ + (1 - σ) * H / n ≤ (y s 0)⁻¹ := by
  set g : ℝ → ℝ := fun t => (y s t)⁻¹ + (1 - σ) * t / n
  have hcont : ContinuousOn g (Icc 0 H) :=
    ((hy.continuousOn s).inv₀ fun t ht => (hpos t ht).ne').add (by fun_prop)
  have hanti : AntitoneOn g (Icc 0 H) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t =>
        -(y s t * (y s t - Dbar (n : ℝ) y t) / n) / y s t ^ 2 + (1 - σ) / n)
      (convex_Icc 0 H) hcont (fun t ht => ?_) fun t ht => ?_
    · have h1 := ((hy s t (interior_subset ht)).mono interior_subset).inv (hpos t (interior_subset ht)).ne'
      have h2 : HasDerivWithinAt (fun t : ℝ => (1 - σ) * t / n) ((1 - σ) / n) (interior (Icc 0 H)) t := by
        have := ((hasDerivWithinAt_id t (interior (Icc 0 H))).const_mul (1 - σ)).div_const (n : ℝ)
        simpa using this
      exact h1.add h2
    · have hp := hpos t (interior_subset ht)
      have hd := hD t (interior_subset ht)
      have e : -(y s t * (y s t - Dbar (n : ℝ) y t) / n) / y s t ^ 2 + (1 - σ) / n
          = (Dbar (n : ℝ) y t - σ * y s t) / (n * y s t) := by
        field_simp; ring
      rw [e]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have := hanti ⟨le_rfl, hH⟩ ⟨hH, le_rfl⟩ hH
  simpa [g] using this

/-- `D̄ ≤ b²/n + R` when the seed's center is at most `b` and every other center is at most `R`. -/
lemma dbar_seed_bound (hnR : (0 : ℝ) < n) (y : Fin n → ℝ → ℝ) (t : ℝ) (s : Fin n) {b R : ℝ}
    (hb : y s t ≤ b) (hnn : ∀ i, 0 ≤ y i t) (hR : 0 ≤ R) (hriv : ∀ i, i ≠ s → y i t ≤ R)
    (hmass : ∑ i, y i t = n) : Dbar (n : ℝ) y t ≤ b ^ 2 / n + R := by
  have hpt : ∀ i, y i t ^ 2 ≤ (if i = s then b ^ 2 else 0) + R * y i t := by
    intro i
    by_cases hi : i = s
    · subst hi
      simp only [ite_true]
      have h1 := hnn i
      have : y i t ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ h1 hb 2
      have : 0 ≤ R * y i t := mul_nonneg hR h1
      linarith
    · simp only [hi, ite_false, zero_add]
      have h1 := hriv i hi
      have h2 := hnn i
      rw [sq]
      exact mul_le_mul_of_nonneg_right h1 h2
  have hsum : ∑ i, y i t ^ 2 ≤ b ^ 2 + R * n := by
    calc ∑ i, y i t ^ 2 ≤ ∑ i, ((if i = s then b ^ 2 else 0) + R * y i t) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = b ^ 2 + R * n := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hmass, Finset.sum_ite_eq']
          simp
  unfold Dbar
  rw [div_le_iff₀ hnR, add_mul, div_mul_cancel₀ _ hnR.ne']
  exact hsum

/-- The numbers behind the contradiction in `seed_upper`: integrating `-(1/y)' ≥ (1-σ)/n` over
`[0, ⌊(1/λ + ε/2)·n/ℓ⌋]` would push `1/y` below `0`. -/
lemma seed_contra {lam θ ε σ ℓ N H M Y : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (hℓ : 0 < ℓ) (hN : 0 < N)
    (hθ2 : θ ≤ lam / 2) (hθ3 : θ ≤ lam ^ 2 * ε / 16) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1 / 2)
    (hσ2 : σ ≤ ε / 8 / (1 / lam + ε / 2)) (hℓN : ℓ / N ≤ ε / 4)
    (hH : (1 / lam + ε / 2) * N / ℓ - 1 ≤ H) (hM : (lam - θ) * ℓ ≤ M) (hY : 0 < Y)
    (hint : Y⁻¹ + (1 - σ) * H / N ≤ M⁻¹) : False := by
  set a := 1 / lam with hadef
  have ha : 0 < a := by positivity
  have hθlam : 0 < lam - θ := by linarith
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hlt : (1 - σ) * H / N < M⁻¹ := by have := inv_pos.2 hY; linarith
  have hMinv : M⁻¹ ≤ 1 / ((lam - θ) * ℓ) := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) hM
  have hinvθ : 1 / (lam - θ) ≤ a + ε / 8 := by
    rw [hadef, div_le_iff₀ hθlam]
    have h2 : 1 / lam * (lam - θ) = 1 - θ / lam := by field_simp
    have h3 : θ / lam ≤ lam * ε / 16 := by
      rw [div_le_iff₀ hlam]; nlinarith
    nlinarith
  have hHn : (a + ε / 2) / ℓ - 1 / N ≤ H / N := by
    have := div_le_div_of_nonneg_right hH hN.le
    have e : ((a + ε / 2) * N / ℓ - 1) / N = (a + ε / 2) / ℓ - 1 / N := by field_simp
    linarith
  have hσa : σ * (a + ε / 4) ≤ ε / 8 := by
    have := mul_le_mul_of_nonneg_right hσ2 (by positivity : (0 : ℝ) ≤ a + ε / 4)
    have h4 : ε / 8 / (a + ε / 2) * (a + ε / 4) ≤ ε / 8 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hU' : (a + ε / 4) / ℓ ≤ (a + ε / 2) / ℓ - 1 / N := by
    have e : (a + ε / 2) / ℓ - 1 / N = ((a + ε / 2) - ℓ / N) / ℓ := by field_simp
    rw [e]
    apply div_le_div_of_nonneg_right _ hℓ.le
    linarith
  have h5 : (1 - σ) * ((a + ε / 4) / ℓ) ≤ (1 - σ) * H / N := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (hU'.trans hHn) (by linarith)
  have h6 : (a + ε / 8) / ℓ ≤ (1 - σ) * ((a + ε / 4) / ℓ) := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hℓ.le
    nlinarith
  have h7 : 1 / ((lam - θ) * ℓ) ≤ (a + ε / 8) / ℓ := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right hinvθ hℓ.le
  linarith

set_option maxHeartbeats 2000000 in
/-- **Corollary `cor:seed`, the seed's upper bound.** Assume Theorem `thm:completion`. Fix `λ > 0` and `ε > 0`. There
are `c, θ, η > 0` and `n₀` such that for `n ≥ n₀` and every start with a group `i_s` of
`|N_{i_s}(0) - λ log n| ≤ θ log n` holders and all other groups of at most `η log n` holders, the probability that no
consensus occurs at any time `k ≤ (1/λ + ε)·n/log n` is at most `n^{-c}`. -/
theorem seed_upper (hcomp : ∃ C₀, 0 < C₀ ∧ Completion C₀) {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ θ : ℝ, 0 < θ ∧ ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n],
      ∀ (c₀ : Config n) (i_s : Fin n), |(size n i_s c₀ : ℝ) - lam * log n| ≤ θ * log n →
      (∀ i, i ≠ i_s → (size n i c₀ : ℝ) ≤ η * log n) →
      (chain n c₀).real {ω | ∀ k : ℕ, (k : ℝ) ≤ (1 / lam + ε) * n / log n → ¬ consensus n (ω k)}
        ≤ (n : ℝ) ^ (-c) := by
  obtain ⟨V₀, hV₀, nLF, hLF₀⟩ := largefinish_uniform hcomp (ε := ε / 4) (by positivity)
  set V := max V₀ (lam + 1) with hVdef
  have hV1 : 1 ≤ V := hV₀.trans (le_max_left _ _)
  have hVlam : lam + 1 ≤ V := le_max_right _ _
  have hLF : ∀ n ≥ nLF, ∀ [NeZero n] (c : Config n), (∃ i, V * log n ≤ size n i c) →
      (chain n c).real {ω | ∀ k ≤ ⌊ε / 4 * n / log n⌋₊, ¬ consensus n (ω k)} ≤ (n : ℝ) ^ (-aLF) := by
    intro n hn _ c ⟨i, hi⟩
    refine hLF₀ n hn c ⟨i, le_trans ?_ hi⟩
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (log_natCast_nonneg n)
  set a := 1 / lam with hadef
  have ha : 0 < a := by positivity
  set U := a + ε / 2 with hUdef
  set C := max U 1
  have hC1 : 1 ≤ C := le_max_right _ _
  obtain ⟨nLC, hLC⟩ := largecenter_asymptotic V C hV1 hC1
  set κ := (V / (4 * exp (2 * (3 * V + 2) * C))) ^ 2
    / (2 * (2 * C * (3 * V + 2) ^ 2 + V / (4 * exp (2 * (3 * V + 2) * C)) / 3)) with hκdef
  have hκ : 0 < κ := by rw [hκdef]; positivity
  set θ := min (lam / 2) (lam ^ 2 * ε / 16) with hθdef
  have hθ : 0 < θ := lt_min (by positivity) (by positivity)
  have hθ2 : θ ≤ lam / 2 := min_le_left _ _
  have hθ3 : θ ≤ lam ^ 2 * ε / 16 := min_le_right _ _
  set σ := min (1 / 2) (ε / 8 / (a + ε / 2)) with hσdef
  have hσ : 0 < σ := lt_min (by norm_num) (by positivity)
  have hσ1 : σ ≤ 1 / 2 := min_le_left _ _
  have hσ2 : σ ≤ ε / 8 / (a + ε / 2) := min_le_right _ _
  set E := exp (3 * V * U)
  have hE : 0 < E := exp_pos _
  set η := min (lam / 4) (σ * lam / (4 * E)) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : η ≤ lam / 4 := min_le_left _ _
  have hη2 : η ≤ σ * lam / (4 * E) := min_le_right _ _
  set c := min aLF (min κ 1) / 2 with hcdef
  have hc : 0 < c := by have := aLF_pos; rw [hcdef]; positivity
  have hm : 0 < min aLF (min κ 1) := by have := aLF_pos; positivity
  have hca : c < aLF := by have := min_le_left aLF (min κ 1); rw [hcdef]; linarith
  have hcκ : c < κ := by
    have := min_le_left κ 1; have := min_le_right aLF (min κ 1); rw [hcdef]; linarith
  have hc1 : c < 1 := by
    have := min_le_right κ 1; have := min_le_right aLF (min κ 1); rw [hcdef]; linarith
  have ev : ∀ᶠ n : ℕ in atTop, nLF ≤ n ∧ nLC ≤ n ∧ 1 ≤ log n ∧
      (4 / ε) * log n ^ 1 ≤ (n : ℝ) ^ (1 : ℝ) ∧
      (36 * V ^ 2 / (σ * lam)) * log n ^ 1 ≤ (n : ℝ) ^ (1 : ℝ) ∧
      9 * V ^ 2 * log n ^ 2 ≤ (n : ℝ) ^ (1 : ℝ) ∧
      16 * C * (3 * V + 2) ^ 3 * log n ^ 2 * (n : ℝ) ^ (-(1 : ℝ)) ≤ (n : ℝ) ^ (-c) / 4 ∧
      2 * log n ^ 0 * (n : ℝ) ^ (-κ) ≤ (n : ℝ) ^ (-c) / 4 ∧
      1 * log n ^ 0 * (n : ℝ) ^ (-aLF) ≤ (n : ℝ) ^ (-c) / 4 :=
    (eventually_ge_atTop nLF).and <| (eventually_ge_atTop nLC).and <| (Tilt.ev_le_log 1).and <|
      (Tilt.ev_log_pow _ 1 one_pos).and <| (Tilt.ev_log_pow _ 1 one_pos).and <|
      (Tilt.ev_log_pow _ 2 one_pos).and <| (ev_small _ 2 hc1).and <| (ev_small 2 0 hcκ).and (ev_small 1 0 hca)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ev
  refine ⟨c, hc, θ, hθ, η, hη, n₀, fun n hn _ c₀ i_s hseed hrival => ?_⟩
  obtain ⟨hnLF, hnLC, hℓ, e1, e2, e3, s3, s4, s5⟩ := hn₀ n hn
  simp only [pow_one, rpow_one, pow_zero, mul_one, one_mul] at e1 e2 e3 s4 s5
  have hnpos : 0 < n := Nat.pos_of_neZero n
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  set ℓ := log (n : ℝ)
  have hℓ0 : 0 < ℓ := by linarith
  have hinv : (n : ℝ) ^ (-(1 : ℝ)) = 1 / n := by rw [rpow_neg_one, one_div]
  rw [hinv] at s3
  set M := size n i_s c₀
  have hMlo : (lam - θ) * ℓ ≤ M := by have := (abs_le.1 hseed).1; linarith
  have hMhi : (M : ℝ) ≤ (lam + θ) * ℓ := by have := (abs_le.1 hseed).2; linarith
  have hMlo' : lam / 2 * ℓ ≤ M := le_trans (by nlinarith) hMlo
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hMlo'
  set H := ⌊U * n / ℓ⌋₊
  have hU0 : 0 < U := by positivity
  have hHle : (H : ℝ) ≤ U * n / ℓ := Nat.floor_le (by positivity)
  have hHge : U * n / ℓ - 1 ≤ H := by have := Nat.lt_floor_add_one (U * n / ℓ); linarith
  set h := ⌊ε / 4 * n / ℓ⌋₊
  have hhle : (h : ℝ) ≤ ε / 4 * n / ℓ := Nat.floor_le (by positivity)
  set J := ⌈2 * V * ℓ⌉₊
  have hJ1 : V * ℓ ≤ J := le_trans (by nlinarith) (Nat.le_ceil _)
  -- The centers.
  obtain ⟨y, hy, hy0, hmem⟩ := centers_exist_mem (ι := Fin n) hnR (H := (H : ℝ)) (Nat.cast_nonneg _)
    (fun i => (size n i c₀ : ℝ)) (fun i => Nat.cast_nonneg _) (sum_size n c₀)
  have hpos : ∀ i, 0 ≤ y i 0 := fun i => by rw [hy0]; exact Nat.cast_nonneg _
  have hmass0 : ∑ i, y i 0 = n := by simp_rw [hy0]; exact sum_size n c₀
  have hlarg : ∀ i, y i 0 ≤ y i_s 0 := by
    intro i
    by_cases hi : i = i_s
    · rw [hi]
    · rw [hy0, hy0]
      have := hrival i hi
      have : η * ℓ ≤ M := le_trans (by nlinarith) hMlo'
      linarith
  -- Some center reaches `3V log n` by `H`.
  have hex : ∃ t ∈ Icc (0 : ℝ) H, ∃ i, 3 * V * ℓ ≤ y i t := by
    by_contra hno
    push Not at hno
    have hb : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, y i t ≤ 3 * V * ℓ := fun t ht i => (hno t ht i).le
    have hnn : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, 0 ≤ y i t := fun t ht i => centers_nonneg hy i (hpos i) t ht
    have hmass : ∀ t ∈ Icc (0 : ℝ) H, ∑ i, y i t = n := fun t ht => centers_mass hy hnR.ne' hmass0 t ht
    have hsl : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, y i t ≤ y i_s t := fun t ht i => centers_mono hy (hlarg i) t ht
    have hDs : ∀ t ∈ Icc (0 : ℝ) H, Dbar (n : ℝ) y t ≤ y i_s t := fun t ht =>
      dbar_le_of_le hnR (hnn t ht) (hsl t ht) (hmass t ht)
    have hmono := center_monotone hy hnR i_s (fun t ht => hnn t ht i_s) hDs
    have hH0 : (0 : ℝ) ∈ Icc (0 : ℝ) H := ⟨le_rfl, Nat.cast_nonneg _⟩
    have hys : ∀ t ∈ Icc (0 : ℝ) H, (M : ℝ) ≤ y i_s t := fun t ht => by
      have := hmono hH0 ht ht.1; rwa [hy0] at this
    -- The rivals stay below `η log n·e^{3VU}`.
    have hriv : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, i ≠ i_s → y i t ≤ η * ℓ * E := by
      intro t ht i hi
      have hg := centers_growth hy hnR hpos hmass0 le_rfl hb i t ht
      rw [hy0] at hg
      have hexp : exp (3 * V * ℓ * t / n) ≤ E := by
        apply exp_le_exp.2
        rw [div_le_iff₀ hnR]
        have h1 : t * ℓ ≤ U * n := by
          have := ht.2.trans hHle; rwa [le_div_iff₀ hℓ0] at this
        nlinarith
      exact hg.trans (mul_le_mul (hrival i hi) hexp (exp_pos _).le (by positivity))
    -- `D̄ ≤ σ·y_s`.
    have hDσ : ∀ t ∈ Icc (0 : ℝ) H, Dbar (n : ℝ) y t ≤ σ * y i_s t := by
      intro t ht
      have hDb := dbar_seed_bound hnR y t i_s (hb t ht i_s) (hnn t ht) (by positivity) (hriv t ht)
        (hmass t ht)
      have hA : (3 * V * ℓ) ^ 2 / n ≤ σ * lam / 4 * ℓ := by
        rw [div_le_iff₀ hnR]
        have e : 36 * V ^ 2 / (σ * lam) * ℓ = 36 * V ^ 2 * ℓ / (σ * lam) := by ring
        rw [e, div_le_iff₀ (by positivity)] at e2
        have : 0 ≤ σ * lam * ℓ := by positivity
        nlinarith
      have hB : η * ℓ * E ≤ σ * lam / 4 * ℓ := by
        have : η * E ≤ σ * lam / 4 := by
          have := mul_le_mul_of_nonneg_right hη2 hE.le
          rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ hE.ne'] at this
        have e : η * ℓ * E = η * E * ℓ := by ring
        rw [e]; exact mul_le_mul_of_nonneg_right this hℓ0.le
      have hC : σ * (lam / 2 * ℓ) ≤ σ * y i_s t := mul_le_mul_of_nonneg_left (hMlo'.trans (hys t ht)) hσ.le
      have e : σ * (lam / 2 * ℓ) = σ * lam / 4 * ℓ + σ * lam / 4 * ℓ := by ring
      linarith
    have hpos_s : ∀ t ∈ Icc (0 : ℝ) H, 0 < y i_s t := fun t ht => hM0.trans_le (hys t ht)
    have hint := inv_center_le (Nat.cast_nonneg H) hy hnR i_s hpos_s hDσ
    have hHH : (H : ℝ) ∈ Icc (0 : ℝ) H := ⟨Nat.cast_nonneg _, le_rfl⟩
    rw [hy0] at hint
    have hℓn : ℓ / n ≤ ε / 4 := by
      rw [div_le_iff₀ hnR]
      have e : 4 / ε * ℓ = 4 * ℓ / ε := by ring
      rw [e, div_le_iff₀ hε] at e1
      linarith
    exact seed_contra hlam hε hℓ0 hnR hθ2 hθ3 hσ.le hσ1 hσ2 hℓn hHge hMlo (hpos_s _ hHH) hint
  -- The first hit at an integer time, then Lemmas `lem:largecenter` and `lem:largefinish`.
  obtain ⟨H', hH'1, hH'H, hH'b, i₀, hi₀⟩ := first_hit hnpos y hy hpos hmass0 (b := 3 * V * ℓ)
    (fun i => by
      rw [hy0]
      by_cases hi : i = i_s
      · rw [hi]; nlinarith
      · have := hrival i hi; nlinarith)
    (by nlinarith) hex
  have hH'n : (H' : ℝ) ≤ C * n / ℓ :=
    hH'H.trans (hHle.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      hnR.le) hℓ0.le))
  have hbr := hLC n hnLC c₀ y H' i₀ hH'1 hH'n (isCenters_mono hy hH'H) hy0 hH'b hi₀
  have hr := largefinish_restart n c₀ hJ1 H' h (rpow_pos_of_pos hnR _).le (fun c hc => hLF n hnLF c hc)
  refine le_trans (measureReal_mono ?_) (hr.trans ?_)
  · intro ω hω k hk
    refine hω k ?_
    have h1 : (k : ℝ) ≤ H' + h := by exact_mod_cast hk
    have e : (1 / lam + ε) * n / ℓ = U * n / ℓ + ε / 4 * n / ℓ + ε / 4 * n / ℓ := by
      rw [hUdef, hadef]; ring
    have : 0 ≤ ε / 4 * n / ℓ := by positivity
    linarith
  · have e : 16 * C * (3 * V + 2) ^ 3 * ℓ ^ 2 / n = 16 * C * (3 * V + 2) ^ 3 * ℓ ^ 2 * (1 / n) := by ring
    have hpc : 0 < (n : ℝ) ^ (-c) := rpow_pos_of_pos hnR _
    linarith

end ReportFacts.Main
