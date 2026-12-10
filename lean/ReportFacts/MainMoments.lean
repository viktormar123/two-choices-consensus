import ReportFacts.Main

/-!
# Every fixed positive moment in Theorem `thm:main` and Corollary `cor:seed` (Appendix `sec:moments`)

The report claims `T log n/n → π²/4` (Theorem `thm:main`, starts with small groups) and
`T log n/n → min(π²/4, 1/λ)` (Corollary `cor:seed`) "in every fixed positive moment". Appendix `sec:moments` proves
this from the uniform geometric tail: with `ε = 1` the restart gives `sup_c ℙ_c(T > r·H_n) ≤ 2^{-r}`, so every fixed
power of `T log n/n` has a bounded mean, and convergence in probability then gives convergence of the moments.

Here this is proved in explicit form. For every fixed real `p > 0` and `ε > 0`, for all large `n`:

* `thm_main_moments`: from every start `𝔼[T^p] ≤ ((π²/4 + ε)·n/log n)^p`; from every start whose groups have at most
  `η log n` holders, `𝔼[T^p] ≥ ((π²/4 - ε)·n/log n)^p`.
* `cor_seed_moments`: from every seed start, `((m - ε)·n/log n)^p ≤ 𝔼[T^p] ≤ ((m + ε)·n/log n)^p` with
  `m = min(π²/4, 1/λ)`.

These two-sided bounds for every `ε > 0` are the same statement as `𝔼[(T log n/n)^p] → (π²/4)^p` (resp. `m^p`).
The proof does not go through uniform integrability: the upper bound restarts the tail directly.
After the first `H₀ = ⌊(m + ε/2)·n/log n⌋` rounds the remaining time is cut in blocks of length
`H = ⌊(π²/4 + 1)·n/log n⌋`, and `ℙ_c(T > H₀ + r·H) ≤ ℙ_c(T > H₀)·2^{-r}` (`tail_after`, the Markov property at
`H₀` and `geometric_tail`). The lower bound is Markov's inequality, `𝔼[T^p] ≥ (H+1)^p·ℙ(T > H)`.

Powers are taken in `ℝ≥0∞`: `T^p` is `consTime n ω ^ p`, and the bounds are `ENNReal.ofReal(x)^p`, which is `x^p`
for `x ≥ 0` and `0` for `x ≤ 0`.
-/

open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace ReportFacts.TwoChoices

variable (n : ℕ) [NeZero n]

/-- **Tail after a first stretch.** If `ℙ_c(T > H) ≤ β` for every start `c`, then
`ℙ_c(T > H₀ + r·H) ≤ ℙ_c(T > H₀)·β^r` (Markov property at `H₀`, then `geometric_tail`). -/
theorem tail_after (G : Set (Config n)) (H₀ H : ℕ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ∀ c, (chain n c).real {ω | ∀ k ≤ H, ω k ∉ G} ≤ β) (r : ℕ) (c : Config n) :
    (chain n c).real {ω | ∀ k ≤ H₀ + r * H, ω k ∉ G}
      ≤ (chain n c).real {ω | ∀ k ≤ H₀, ω k ∉ G} * β ^ r := by
  set μ := chain n c
  have hA := avoid_adapted n G H₀
  have hB := measurableSet_avoid n G (r * H)
  have hint : Integrable (fun ω : ℕ → Config n => (chain n (ω H₀)).real {ω | ∀ k ≤ r * H, ω k ∉ G}) μ :=
    Integrable.of_bound (C := 1)
      ((Measurable.of_discrete (f := fun c : Config n => (chain n c).real
        {ω | ∀ k ≤ r * H, ω k ∉ G})).comp (measurable_pi_apply H₀)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hsub : {ω : ℕ → Config n | ∀ k ≤ H₀ + r * H, ω k ∉ G}
      ⊆ {ω | ∀ k ≤ H₀, ω k ∉ G} ∩ shift n H₀ ⁻¹' {ω | ∀ k ≤ r * H, ω k ∉ G} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, shift] at hω ⊢
    exact ⟨fun k hk => hω k (by omega), fun k hk => hω (H₀ + k) (by omega)⟩
  calc μ.real {ω | ∀ k ≤ H₀ + r * H, ω k ∉ G}
      ≤ μ.real ({ω | ∀ k ≤ H₀, ω k ∉ G} ∩ shift n H₀ ⁻¹' {ω | ∀ k ≤ r * H, ω k ∉ G}) :=
        measureReal_mono hsub
    _ = ∫ ω in {ω | ∀ k ≤ H₀, ω k ∉ G}, (chain n (ω H₀)).real {ω | ∀ k ≤ r * H, ω k ∉ G} ∂μ :=
        markov_set n c H₀ hA hB
    _ ≤ ∫ ω in {ω | ∀ k ≤ H₀, ω k ∉ G}, β ^ r ∂μ :=
        setIntegral_mono_on hint.integrableOn (integrable_const _).integrableOn
          ((hist n).le H₀ _ hA) fun ω _ => geometric_tail n G H hβ0 hβ r (ω H₀)
    _ = μ.real {ω | ∀ k ≤ H₀, ω k ∉ G} * β ^ r := by rw [setIntegral_const, smul_eq_mul, mul_comm]

omit [NeZero n] in
/-- **Pathwise block bound.** With `1 ≤ H`, `H₀ ≤ M` and `H ≤ M`:
`T^p ≤ H₀^p + ∑_r 𝟙{T > H₀ + r·H}·((r+2)·M)^p`. If `T` lies in the block `(H₀ + r·H, H₀ + (r+1)·H]`, then
`T ≤ (r+2)·M`. -/
lemma hitTime_rpow_le (G : Set (Config n)) {H₀ H M : ℕ} (hH : 1 ≤ H) (hM₀ : H₀ ≤ M) (hMH : H ≤ M)
    {p : ℝ} (hp : 0 < p) (ω : ℕ → Config n) :
    hitTime n G ω ^ p ≤ ENNReal.ofReal ((H₀ : ℝ) ^ p) + ∑' r : ℕ,
      {ω : ℕ → Config n | ∀ k ≤ H₀ + r * H, ω k ∉ G}.indicator
        (fun _ => ENNReal.ofReal ((((r : ℝ) + 2) * M) ^ p)) ω := by
  by_cases hex : ∃ K, ω K ∈ G
  · classical
    set K := Nat.find hex
    have hK : ω K ∈ G := Nat.find_spec hex
    have hbefore : ∀ k < K, ω k ∉ G := fun k hk => Nat.find_min hex hk
    rw [hitTime_eq n G ω hK hbefore, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hp.le]
    by_cases hKH : K ≤ H₀
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_self_add
      exact rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hKH) hp.le
    · push Not at hKH
      set r := (K - H₀ - 1) / H
      have h1 : r * H ≤ K - H₀ - 1 := Nat.div_mul_le_self _ _
      have h2 : K - H₀ - 1 < r * H + H := Nat.lt_div_mul_add (by omega)
      have hmem : ω ∈ {ω : ℕ → Config n | ∀ k ≤ H₀ + r * H, ω k ∉ G} :=
        fun k hk => hbefore k (by omega)
      refine le_trans ?_ le_add_self
      refine le_trans ?_ (le_tsum _ r)
      rw [Set.indicator_of_mem hmem]
      refine ENNReal.ofReal_le_ofReal (rpow_le_rpow (Nat.cast_nonneg _) ?_ hp.le)
      have hKle : K ≤ (r + 2) * M := by
        have h3 : r * H ≤ r * M := Nat.mul_le_mul_left r hMH
        have e : (r + 2) * M = r * M + M + M := by ring
        omega
      have : ((K : ℕ) : ℝ) ≤ (((r + 2) * M : ℕ) : ℝ) := by exact_mod_cast hKle
      push_cast at this
      exact this
  · push Not at hex
    have htop : hitTime n G ω = ⊤ := by
      unfold hitTime
      rw [tsum_congr (fun t => Set.indicator_of_mem (fun k _ => hex k) _)]
      exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
    rw [htop, ENNReal.top_rpow_of_pos hp, top_le_iff]
    refine top_le_iff.1 (le_trans ?_ le_add_self)
    rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) one_ne_zero]
    refine tsum_le_tsum fun r => ?_
    rw [Set.indicator_of_mem (fun k _ => hex k), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (one_le_rpow ?_ hp.le)
    have : (1 : ℝ) ≤ M := by exact_mod_cast hH.trans hMH
    nlinarith

/-- The constant `S_p = ∑_r 2^{-r}·(r+2)^p`. -/
noncomputable def blockSum (p : ℝ) : ℝ := ∑' r : ℕ, (1 / 2 : ℝ) ^ r * ((r : ℝ) + 2) ^ p

omit [NeZero n] in
lemma summable_block (p : ℝ) :
    Summable fun r : ℕ => (1 / 2 : ℝ) ^ r * ((r : ℝ) + 2) ^ p := by
  set k := ⌈p⌉₊
  have hg : Summable fun s : ℕ => (s : ℝ) ^ k * (1 / 2 : ℝ) ^ s :=
    summable_pow_mul_geometric_of_norm_lt_one k (by norm_num)
  have hg2 := ((summable_nat_add_iff 2).2 hg).mul_left 4
  refine Summable.of_nonneg_of_le (fun r => by positivity) (fun r => ?_) hg2
  have h1 : ((r : ℝ) + 2) ^ p ≤ ((r : ℝ) + 2) ^ (k : ℝ) :=
    rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]) (Nat.le_ceil p)
  rw [rpow_natCast] at h1
  have e : 4 * (((r + 2 : ℕ) : ℝ) ^ k * (1 / 2 : ℝ) ^ (r + 2)) = ((r : ℝ) + 2) ^ k * (1 / 2 : ℝ) ^ r := by
    push_cast; ring
  rw [e, mul_comm]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-- **Moment bound from the uniform tail.** Let `1 ≤ H`, `H₀ ≤ M`, `H ≤ M`, `p > 0`. If
`ℙ_{c'}(T > H) ≤ 1/2` for every start `c'` and `ℙ_c(T > H₀) ≤ δ`, then
`𝔼_c[T^p] ≤ H₀^p + δ·M^p·S_p` with `S_p = ∑_r 2^{-r}(r+2)^p`. -/
theorem moment_le (G : Set (Config n)) {H₀ H M : ℕ} (hH : 1 ≤ H) (hM₀ : H₀ ≤ M) (hMH : H ≤ M)
    {p : ℝ} (hp : 0 < p) (hβ : ∀ c, (chain n c).real {ω | ∀ k ≤ H, ω k ∉ G} ≤ 1 / 2)
    (c : Config n) {δ : ℝ} (hδ : (chain n c).real {ω | ∀ k ≤ H₀, ω k ∉ G} ≤ δ) :
    ∫⁻ ω, hitTime n G ω ^ p ∂(chain n c)
      ≤ ENNReal.ofReal ((H₀ : ℝ) ^ p) + ENNReal.ofReal (δ * (M : ℝ) ^ p * blockSum p) := by
  set μ := chain n c
  have hmeas : ∀ r : ℕ, MeasurableSet {ω : ℕ → Config n | ∀ k ≤ H₀ + r * H, ω k ∉ G} :=
    fun r => measurableSet_avoid n G _
  have hδ0 : 0 ≤ δ := measureReal_nonneg.trans hδ
  set f : ℕ → ℝ := fun r => δ * (M : ℝ) ^ p * ((1 / 2 : ℝ) ^ r * ((r : ℝ) + 2) ^ p)
  have hf0 : ∀ r, 0 ≤ f r := fun r => by positivity
  have hfs : Summable f := (summable_block p).mul_left _
  calc ∫⁻ ω, hitTime n G ω ^ p ∂μ
      ≤ ∫⁻ ω, (ENNReal.ofReal ((H₀ : ℝ) ^ p) + ∑' r : ℕ,
          {ω : ℕ → Config n | ∀ k ≤ H₀ + r * H, ω k ∉ G}.indicator
            (fun _ => ENNReal.ofReal ((((r : ℝ) + 2) * M) ^ p)) ω) ∂μ :=
        lintegral_mono fun ω => hitTime_rpow_le n G hH hM₀ hMH hp ω
    _ = ENNReal.ofReal ((H₀ : ℝ) ^ p) + ∑' r : ℕ,
          ENNReal.ofReal ((((r : ℝ) + 2) * M) ^ p) * μ {ω | ∀ k ≤ H₀ + r * H, ω k ∉ G} := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_tsum fun r => (measurable_const.indicator (hmeas r)).aemeasurable]
        simp_rw [lintegral_indicator_const (hmeas _)]
    _ ≤ ENNReal.ofReal ((H₀ : ℝ) ^ p) + ∑' r : ℕ, ENNReal.ofReal (f r) := by
        refine add_le_add le_rfl (tsum_le_tsum fun r => ?_)
        rw [← ofReal_measureReal, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have ht := (tail_after n G H₀ H (by norm_num) hβ r c).trans
          (mul_le_mul_of_nonneg_right hδ (by positivity))
        have hpos : 0 ≤ (((r : ℝ) + 2) * M) ^ p := by positivity
        calc (((r : ℝ) + 2) * M) ^ p * μ.real {ω | ∀ k ≤ H₀ + r * H, ω k ∉ G}
            ≤ (((r : ℝ) + 2) * M) ^ p * (δ * (1 / 2) ^ r) := mul_le_mul_of_nonneg_left ht hpos
          _ = f r := by
              simp only [f]
              rw [mul_rpow (by positivity) (Nat.cast_nonneg _)]; ring
    _ = ENNReal.ofReal ((H₀ : ℝ) ^ p) + ENNReal.ofReal (δ * (M : ℝ) ^ p * blockSum p) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hfs, blockSum, ← tsum_mul_left]

end ReportFacts.TwoChoices

namespace ReportFacts.Main

open TwoChoices

/-- **The upper moment bound from a probability bound.** Assume `thm:completion`. Fix `p > 0`, `a ≥ 0`, `ε > 0` and
a class `S` of starts. If for all large `n` every start in `S` has `ℙ(T > (a + ε/2)·n/log n) ≤ n^{-c}`, then for all
large `n` every start in `S` has `𝔼[T^p] ≤ ((a + ε)·n/log n)^p`. The restart uses the uniform tail of Theorem
`thm:main` with `ε = 1` (`upper_uniform`), as in Appendix `sec:moments`. -/
theorem moment_upper_of_prob (hcomp : ∃ C₀, 0 < C₀ ∧ Completion C₀) {p : ℝ} (hp : 0 < p) {a ε : ℝ}
    (ha : 0 ≤ a) (hε : 0 < ε) (S : ∀ n : ℕ, Config n → Prop)
    (hprob : ∃ c : ℝ, 0 < c ∧ ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ [NeZero n], ∀ c₀ : Config n, S n c₀ →
      (chain n c₀).real {ω | ∀ k : ℕ, (k : ℝ) ≤ (a + ε / 2) * n / log n → ¬ consensus n (ω k)}
        ≤ (n : ℝ) ^ (-c)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ c₀ : Config n, S n c₀ →
      ∫⁻ ω, consTime n ω ^ p ∂(chain n c₀) ≤ ENNReal.ofReal ((a + ε) * n / log n) ^ p := by
  obtain ⟨c, hc, n₁, hpr⟩ := hprob
  obtain ⟨c₁, hc₁, n₂, hup⟩ := upper_uniform hcomp (ε := 1) one_pos
  set K := a + ε / 2 + (π ^ 2 / 4 + 1) with hKdef
  have hK : 0 ≤ K := by positivity
  set gap := (a + ε) ^ p - (a + ε / 2) ^ p with hgapdef
  have hgap : 0 < gap := sub_pos.2 (rpow_lt_rpow (by linarith) (by linarith) hp)
  set B := K ^ p * blockSum p with hBdef
  have hB : 0 ≤ B := mul_nonneg (by positivity) (tsum_nonneg fun r => by positivity)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (max n₁ n₂)).and
    ((ev_rpow_lt hc (q := gap / (B + 1)) (by positivity)).and (ev_rpow_lt hc₁ (q := 1 / 2) (by norm_num))))
  refine ⟨max n₀ 2, fun n hn _ c₀ hS => ?_⟩
  obtain ⟨hn12, hδq, hβq⟩ := hn₀ n (le_of_max_le_left hn)
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hℓ0 : 0 < log (n : ℝ) := log_pos (by linarith)
  set Y := (n : ℝ) / log n with hYdef
  have hY1 : 1 ≤ Y := by
    rw [hYdef, le_div_iff₀ hℓ0, one_mul]; exact (log_le_sub_one_of_pos hnR).trans (by linarith)
  have hY0 : 0 ≤ Y := by linarith
  have hπ : 0 ≤ π ^ 2 / 4 := by positivity
  set H₀ := ⌊(a + ε / 2) * n / log n⌋₊
  set H := ⌊(π ^ 2 / 4 + 1) * n / log n⌋₊
  have eH₀ : (a + ε / 2) * n / log n = (a + ε / 2) * Y := mul_div_assoc _ _ _
  have eH : (π ^ 2 / 4 + 1) * n / log n = (π ^ 2 / 4 + 1) * Y := mul_div_assoc _ _ _
  have hH₀le : (H₀ : ℝ) ≤ (a + ε / 2) * Y := eH₀ ▸ Nat.floor_le (by rw [eH₀]; positivity)
  have hHle : (H : ℝ) ≤ (π ^ 2 / 4 + 1) * Y := eH ▸ Nat.floor_le (by rw [eH]; positivity)
  have hH1 : 1 ≤ H := Nat.le_floor (by rw [eH]; push_cast; nlinarith)
  have hβ : ∀ c', (chain n c').real {ω | ∀ k ≤ H, ω k ∉ {c | consensus n c}} ≤ 1 / 2 := by
    intro c'
    refine le_trans (measureReal_mono ?_) ((hup n (le_of_max_le_right hn12) c').trans hβq.le)
    intro ω hω k hk
    exact hω k (Nat.le_floor hk)
  have hδ : (chain n c₀).real {ω | ∀ k ≤ H₀, ω k ∉ {c | consensus n c}} ≤ (n : ℝ) ^ (-c) := by
    refine le_trans (measureReal_mono ?_) (hpr n (le_of_max_le_left hn12) c₀ hS)
    intro ω hω k hk
    exact hω k (Nat.le_floor hk)
  refine (moment_le n _ hH1 (M := H₀ + H) (Nat.le_add_right _ _) (Nat.le_add_left _ _) hp hβ c₀ hδ).trans ?_
  have hX0 : 0 ≤ (a + ε) * n / log n := by positivity
  have hS0 : 0 ≤ blockSum p := tsum_nonneg fun r => by positivity
  have hnc : 0 ≤ (n : ℝ) ^ (-c) := (rpow_pos_of_pos hnR _).le
  rw [ENNReal.ofReal_rpow_of_nonneg hX0 hp.le, ← ENNReal.ofReal_add (by positivity)
    (mul_nonneg (mul_nonneg hnc (by positivity)) hS0)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hMle : ((H₀ + H : ℕ) : ℝ) ≤ K * Y := by push_cast; rw [hKdef]; nlinarith
  have h1 : (H₀ : ℝ) ^ p ≤ (a + ε / 2) ^ p * Y ^ p := by
    rw [← mul_rpow (by positivity) hY0]; exact rpow_le_rpow (Nat.cast_nonneg _) hH₀le hp.le
  have h2 : ((H₀ + H : ℕ) : ℝ) ^ p ≤ K ^ p * Y ^ p := by
    rw [← mul_rpow hK hY0]; exact rpow_le_rpow (Nat.cast_nonneg _) hMle hp.le
  have hYp : 0 ≤ Y ^ p := by positivity
  have h3 : (n : ℝ) ^ (-c) * B ≤ gap := by
    calc (n : ℝ) ^ (-c) * B ≤ gap / (B + 1) * B := mul_le_mul_of_nonneg_right hδq.le hB
      _ ≤ gap := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  have e : (a + ε) * n / log n = (a + ε) * Y := mul_div_assoc _ _ _
  rw [e, mul_rpow (by linarith) hY0]
  calc (H₀ : ℝ) ^ p + (n : ℝ) ^ (-c) * ((H₀ + H : ℕ) : ℝ) ^ p * blockSum p
      ≤ (a + ε / 2) ^ p * Y ^ p + (n : ℝ) ^ (-c) * (K ^ p * Y ^ p) * blockSum p := by
        gcongr
    _ = (a + ε / 2) ^ p * Y ^ p + ((n : ℝ) ^ (-c) * B) * Y ^ p := by rw [hBdef]; ring
    _ ≤ (a + ε / 2) ^ p * Y ^ p + gap * Y ^ p := by gcongr
    _ = (a + ε) ^ p * Y ^ p := by rw [hgapdef]; ring

/-- **The lower moment bound from a probability bound.** Fix `p > 0`, `ε > 0`, `a` and a class `S` of starts. If for
all large `n` every start in `S` has `ℙ(T ≤ (a - ε/2)·n/log n) ≤ n^{-c}`, then for all large `n` every start in `S`
has `𝔼[T^p] ≥ ((a - ε)·n/log n)^p` (Markov's inequality, `𝔼[T^p] ≥ (H+1)^p·ℙ(T > H)`). -/
theorem moment_lower_of_prob {p : ℝ} (hp : 0 < p) {a ε : ℝ} (hε : 0 < ε) (S : ∀ n : ℕ, Config n → Prop)
    (hprob : ∃ c : ℝ, 0 < c ∧ ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ [NeZero n], ∀ c₀ : Config n, S n c₀ →
      (chain n c₀).real {ω | ∃ k : ℕ, (k : ℝ) ≤ (a - ε / 2) * n / log n ∧ consensus n (ω k)}
        ≤ (n : ℝ) ^ (-c)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ c₀ : Config n, S n c₀ →
      ENNReal.ofReal ((a - ε) * n / log n) ^ p ≤ ∫⁻ ω, consTime n ω ^ p ∂(chain n c₀) := by
  by_cases haε : a - ε ≤ 0
  · refine ⟨0, fun n _ _ c₀ _ => ?_⟩
    have : (a - ε) * n / log n ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg haε (Nat.cast_nonneg _))
        (log_natCast_nonneg n)
    rw [ENNReal.ofReal_of_nonpos this, ENNReal.zero_rpow_of_pos hp]
    exact zero_le
  push Not at haε
  obtain ⟨c, hc, n₁, hpr⟩ := hprob
  have ha2 : 0 < a - ε / 2 := by linarith
  set ρ := (a - ε) / (a - ε / 2) with hρdef
  have hρ0 : 0 ≤ ρ := (div_pos haε ha2).le
  have hρ1 : ρ < 1 := by rw [hρdef, div_lt_one ha2]; linarith
  have hq : 0 < 1 - ρ ^ p := sub_pos.2 (rpow_lt_one hρ0 hρ1 hp)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((eventually_ge_atTop n₁).and (ev_rpow_lt hc hq))
  refine ⟨max n₀ 2, fun n hn _ c₀ hS => ?_⟩
  obtain ⟨hn1, hβq⟩ := hn₀ n (le_of_max_le_left hn)
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hℓ0 : 0 < log (n : ℝ) := log_pos (by linarith)
  set μ := chain n c₀
  set G := {c : Config n | consensus n c}
  set X := (a - ε / 2) * n / log n with hXdef
  have hX0 : 0 ≤ X := by positivity
  set H := ⌊X⌋₊
  set A := {ω : ℕ → Config n | ∀ k ≤ H, ω k ∉ G}
  have hA : MeasurableSet A := measurableSet_avoid n G H
  have hPA : 1 - (n : ℝ) ^ (-c) ≤ μ.real A := by
    have hc := hpr n hn1 c₀ hS
    have hsub : Aᶜ ⊆ {ω | ∃ k : ℕ, (k : ℝ) ≤ X ∧ consensus n (ω k)} := by
      intro ω hω
      simp only [A, mem_compl_iff, mem_ofPred_eq, not_forall, not_not] at hω
      obtain ⟨k, hk, hkG⟩ := hω
      exact ⟨k, (Nat.cast_le.2 hk).trans (Nat.floor_le hX0), hkG⟩
    have := probReal_compl_eq_one_sub (μ := μ) hA
    have := measureReal_mono (μ := μ) hsub
    linarith
  -- On `A`, `T ≥ H + 1 ≥ X`.
  have hpath : ∀ ω, A.indicator (fun _ => ENNReal.ofReal X ^ p) ω ≤ consTime n ω ^ p := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      refine ENNReal.rpow_le_rpow ?_ hp.le
      have h1 : ENNReal.ofReal X ≤ ((H + 1 : ℕ) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_natCast]
        refine ENNReal.ofReal_le_ofReal ?_
        push_cast; exact (Nat.lt_floor_add_one X).le
      refine h1.trans ?_
      unfold consTime hitTime
      refine le_trans ?_ (sum_le_tsum (Finset.range (H + 1)))
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞)) fun t ht => ?_]
      · simp
      · rw [Set.indicator_of_mem, Pi.one_apply]
        exact fun k hk => hω k (hk.trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)))
    · rw [Set.indicator_of_notMem hω]; exact zero_le
  refine le_trans ?_ (lintegral_mono hpath)
  rw [lintegral_indicator_const hA, ← ofReal_measureReal (μ := μ) (s := A),
    ENNReal.ofReal_rpow_of_nonneg hX0 hp.le, ← ENNReal.ofReal_mul (by positivity)]
  have hn0 : 0 ≤ (n : ℝ) / log n := by positivity
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : (a - ε) * n / log n = ρ * X := by
    rw [hXdef, hρdef, mul_div_assoc, mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ ha2.ne']
  rw [e, mul_rpow hρ0 hX0, mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **Theorem `thm:main`, every fixed positive moment, explicit form.** Assume `thm:completion`. For every fixed
real `p > 0` and `ε > 0` there are `η > 0` and `n₀` such that for `n ≥ n₀`:

1. from every start, `𝔼[T^p] ≤ ((π²/4 + ε)·n/log n)^p`;
2. from every start whose groups all have at most `η log n` holders, `𝔼[T^p] ≥ ((π²/4 - ε)·n/log n)^p`.

As `ε > 0` is arbitrary, from starts with `o(log n)` holders per group `𝔼[(T log n/n)^p] → (π²/4)^p`, the report's
"in every fixed positive moment". -/
theorem thm_main_moments (hcomp : ∃ C₀, 0 < C₀ ∧ Completion C₀) {p : ℝ} (hp : 0 < p) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n],
      (∀ c₀ : Config n,
        ∫⁻ ω, consTime n ω ^ p ∂(chain n c₀) ≤ ENNReal.ofReal ((π ^ 2 / 4 + ε) * n / log n) ^ p) ∧
      (∀ c₀ : Config n, (∀ i, (size n i c₀ : ℝ) ≤ η * log n) →
        ENNReal.ofReal ((π ^ 2 / 4 - ε) * n / log n) ^ p ≤ ∫⁻ ω, consTime n ω ^ p ∂(chain n c₀)) := by
  obtain ⟨c₁, hc₁, n₁, hup⟩ := upper_uniform hcomp (ε := ε / 2) (by positivity)
  obtain ⟨n₂, hU⟩ := moment_upper_of_prob hcomp hp (a := π ^ 2 / 4) (by positivity) hε (fun _ _ => True)
    ⟨c₁, hc₁, n₁, fun n hn _ c₀ _ => hup n hn c₀⟩
  obtain ⟨c₂, hc₂, η, hη, n₃, hlow⟩ := lower_prob (ε := ε / 2) (by positivity)
  obtain ⟨n₄, hL⟩ := moment_lower_of_prob hp (a := π ^ 2 / 4) hε
    (fun n c₀ => ∀ i, (size n i c₀ : ℝ) ≤ η * log n) ⟨c₂, hc₂, n₃, hlow⟩
  exact ⟨η, hη, max n₂ n₄, fun n hn _ => ⟨fun c₀ => hU n (le_of_max_le_left hn) c₀ trivial,
    fun c₀ hc₀ => hL n (le_of_max_le_right hn) c₀ hc₀⟩⟩

/-- **Corollary `cor:seed`, every fixed positive moment, explicit form.** Assume `thm:completion`, let `λ > 0`,
`ε > 0`, `p > 0` and `m = min(π²/4, 1/λ)`. There are `θ, η > 0` and `n₀` such that for `n ≥ n₀` and every start with a
seed group `i_s` of `|N_{i_s}(0) - λ log n| ≤ θ log n` holders and all other groups of at most `η log n` holders,
`((m - ε)·n/log n)^p ≤ 𝔼[T^p] ≤ ((m + ε)·n/log n)^p`.

As `ε > 0` is arbitrary, `𝔼[(T log n/n)^p] → m^p` when `M/log n → λ` and the other groups have `o(log n)` holders. -/
theorem cor_seed_moments (hcomp : ∃ C₀, 0 < C₀ ∧ Completion C₀) {lam ε p : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    (hp : 0 < p) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n],
      ∀ (c₀ : Config n) (i_s : Fin n), |(size n i_s c₀ : ℝ) - lam * log n| ≤ θ * log n →
      (∀ i, i ≠ i_s → (size n i c₀ : ℝ) ≤ η * log n) →
      ENNReal.ofReal ((min (π ^ 2 / 4) (1 / lam) - ε) * n / log n) ^ p
          ≤ ∫⁻ ω, consTime n ω ^ p ∂(chain n c₀) ∧
      ∫⁻ ω, consTime n ω ^ p ∂(chain n c₀)
          ≤ ENNReal.ofReal ((min (π ^ 2 / 4) (1 / lam) + ε) * n / log n) ^ p := by
  obtain ⟨c, hc, θ, hθ, η, hη, n₁, hs⟩ := seed_time hcomp hlam (ε := ε / 2) (by positivity)
  set S : ∀ n : ℕ, Config n → Prop := fun n c₀ => ∃ i_s : Fin n,
    |(size n i_s c₀ : ℝ) - lam * log n| ≤ θ * log n ∧ ∀ i, i ≠ i_s → (size n i c₀ : ℝ) ≤ η * log n
  have hm : 0 ≤ min (π ^ 2 / 4) (1 / lam) := le_min (by positivity) (by positivity)
  obtain ⟨n₂, hU⟩ := moment_upper_of_prob hcomp hp hm hε S
    ⟨c, hc, n₁, fun n hn _ c₀ ⟨i_s, h1, h2⟩ => (hs n hn c₀ i_s h1 h2).2⟩
  obtain ⟨n₃, hL⟩ := moment_lower_of_prob hp (a := min (π ^ 2 / 4) (1 / lam)) hε S
    ⟨c, hc, n₁, fun n hn _ c₀ ⟨i_s, h1, h2⟩ => (hs n hn c₀ i_s h1 h2).1⟩
  exact ⟨θ, hθ, η, hη, max n₂ n₃, fun n hn _ c₀ i_s h1 h2 =>
    ⟨hL n (le_of_max_le_right hn) c₀ ⟨i_s, h1, h2⟩, hU n (le_of_max_le_left hn) c₀ ⟨i_s, h1, h2⟩⟩⟩

end ReportFacts.Main
