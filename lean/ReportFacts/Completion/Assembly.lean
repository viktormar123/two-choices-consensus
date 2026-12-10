import ReportFacts.Completion.Statements

/-!
# Assembly: `Completion C₀` from the statements of `Statements.lean`

* `phaseA_total`: Phase A over `K_A = ⌊log₂ n⌋ + 1` doublings (`stages_le` with `PhaseA_stmt`).
* `phaseB_total`: Phase B over `K` stages `x_q = min(1.01^q·M₀/4, n)` (`stages_le` with `Stage_stmt`).
* `completion_of_lemmas`: the two phases joined by `restart_le`, plus the time and probability arithmetic.
* `completion_of_all`: the same from the leaf statements and the combination steps.
-/

open Real MeasureTheory ProbabilityTheory Filter

namespace ReportFacts.CompletionProof

open TwoChoices

variable {n : ℕ}

lemma maxSize_le_n [NeZero n] (c : Config n) : (maxSize n c : ℝ) ≤ n := by
  obtain ⟨i, hi⟩ := exists_size_eq_maxSize n c
  rw [← hi]; exact_mod_cast size_le n i c

/-- **Phase A.** From a start whose largest group has at least `M₀ ≥ 1` holders, `D ≥ M₀/4` is reached within
`∑_{q<K_A} ⌈16n/(2^q M₀)⌉` rounds except with probability `K_A·n^{-7}`, `K_A = ⌊log₂ n⌋ + 1`. -/
lemma phaseA_total [NeZero n] {CA M₀ : ℝ}
    (hA : ∀ M₀ x : ℝ, CA * log n ^ 2 ≤ M₀ → M₀ ≤ x → ∀ c : Config n,
      (x ≤ maxSize n c ∨ M₀ / 4 ≤ collision n c) →
      (chain n c).real {ω | ∀ k ≤ ⌈16 * n / x⌉₊,
        (maxSize n (ω k) : ℝ) < 2 * x ∧ collision n (ω k) < M₀ / 4} ≤ ((n : ℝ) ^ 7)⁻¹)
    (hM₀ : CA * log n ^ 2 ≤ M₀) (h1 : 1 ≤ M₀) (c : Config n) (hc : M₀ ≤ maxSize n c) :
    (chain n c).real {ω | ∀ k ≤ ∑ q ∈ Finset.range (Nat.log 2 n + 1), ⌈16 * n / (2 ^ q * M₀)⌉₊,
        ω k ∉ {c' : Config n | M₀ / 4 ≤ collision n c'}}
      ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 7)⁻¹ := by
  set G : ℕ → Set (Config n) := fun q =>
    {c' | 2 ^ q * M₀ ≤ (maxSize n c' : ℝ)} ∪ {c' | M₀ / 4 ≤ collision n c'} with hG
  have hst := stages_le n c G (fun q => ⌈16 * n / (2 ^ q * M₀)⌉₊) (δ := ((n : ℝ) ^ 7)⁻¹) (by positivity)
    (Nat.log 2 n + 1) ?_ ?_
  · refine le_trans (measureReal_mono ?_) hst
    intro ω hω k hk hGk
    apply hω k hk
    rcases hGk with h | h
    · exfalso
      have h2 : (n : ℝ) < 2 ^ (Nat.log 2 n + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n
      have h3 := maxSize_le_n (ω k)
      have h4 : (2 : ℝ) ^ (Nat.log 2 n + 1) ≤ 2 ^ (Nat.log 2 n + 1) * M₀ :=
        le_mul_of_one_le_right (by positivity) h1
      have h5 : 2 ^ (Nat.log 2 n + 1) * M₀ ≤ (maxSize n (ω k) : ℝ) := h
      linarith
    · exact h
  · intro j _ c' hc'
    have hx : M₀ ≤ 2 ^ j * M₀ := le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
    refine le_trans (measureReal_mono ?_) (hA M₀ (2 ^ j * M₀) hM₀ hx c' ?_)
    · intro ω hω k hk
      have h := hω k hk
      simp only [hG, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at h
      refine ⟨?_, h.2⟩
      have e : (2 : ℝ) ^ (j + 1) * M₀ = 2 * (2 ^ j * M₀) := by rw [pow_succ]; ring
      rw [e] at h
      exact h.1
    · rcases hc' with h | h
      · exact Or.inl h
      · exact Or.inr h
  · left
    show 2 ^ 0 * M₀ ≤ (maxSize n c : ℝ)
    simpa using hc

/-- The stage levels `x_q = min(1.01^q·M₀/4, n)`. -/
noncomputable def xq (n : ℕ) (M₀ : ℝ) (q : ℕ) : ℝ := min ((1.01 : ℝ) ^ q * (M₀ / 4)) n

lemma xq_succ_le (M₀ : ℝ) (q : ℕ) : xq n M₀ (q + 1) ≤ min (1.01 * xq n M₀ q) n := by
  unfold xq
  refine le_min ?_ (min_le_right _ _)
  rcases le_total ((1.01 : ℝ) ^ q * (M₀ / 4)) n with h | h
  · rw [min_eq_left h, pow_succ]
    refine (min_le_left _ _).trans (le_of_eq ?_)
    ring
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)

/-- **Phase B.** From `D ≥ M₀/4`, consensus is reached within `∑_{q<K} ⌈A n log n/x_q⌉` rounds except with
probability `K·n^{-4}`, for any `K` with `n ≤ 1.01^K·M₀/4`. -/
lemma phaseB_total [NeZero n] {AS CS M₀ : ℝ} (hD1 : ConsIff_stmt)
    (hS : ∀ x : ℝ, CS * log n ^ 2 ≤ x → ∀ c : Config n, x ≤ collision n c →
      (chain n c).real {ω | ∀ k ≤ ⌈AS * n * log n / x⌉₊, collision n (ω k) < min (1.01 * x) n}
        ≤ ((n : ℝ) ^ 4)⁻¹)
    (hCS : 0 ≤ CS) (hM : 4 * CS * log n ^ 2 ≤ M₀) (hMn : M₀ ≤ n) (K : ℕ)
    (hK : (n : ℝ) ≤ 1.01 ^ K * (M₀ / 4)) (c : Config n) (hc : M₀ / 4 ≤ collision n c) :
    (chain n c).real {ω | ∀ k ≤ ∑ q ∈ Finset.range K, ⌈AS * n * log n / xq n M₀ q⌉₊,
        ω k ∉ {c' : Config n | consensus n c'}} ≤ (K : ℝ) * ((n : ℝ) ^ 4)⁻¹ := by
  have hthr : CS * log n ^ 2 ≤ M₀ / 4 := by nlinarith [sq_nonneg (log (n : ℝ))]
  have hM0 : 0 ≤ M₀ / 4 := le_trans (by positivity) hthr
  set G : ℕ → Set (Config n) := fun q => {c' | xq n M₀ q ≤ collision n c'} with hG
  have hst := stages_le n c G (fun q => ⌈AS * n * log n / xq n M₀ q⌉₊) (δ := ((n : ℝ) ^ 4)⁻¹)
    (by positivity) K ?_ ?_
  · refine le_trans (measureReal_mono ?_) hst
    intro ω hω k hk hGk
    apply hω k hk
    have e : xq n M₀ K = n := by unfold xq; exact min_eq_right hK
    have h : xq n M₀ K ≤ collision n (ω k) := hGk
    rw [e] at h
    exact (hD1 n (ω k)).1 h
  · intro j _ c' hc'
    have hx : CS * log n ^ 2 ≤ xq n M₀ j := by
      unfold xq
      refine le_min ?_ ?_
      · exact hthr.trans (le_mul_of_one_le_left hM0 (one_le_pow₀ (by norm_num)))
      · linarith
    refine le_trans (measureReal_mono ?_) (hS (xq n M₀ j) hx c' hc')
    intro ω hω k hk
    have h := hω k hk
    simp only [hG, Set.mem_ofPred_eq, not_le] at h
    exact h.trans_le (xq_succ_le M₀ j)
  · show xq n M₀ 0 ≤ collision n c
    unfold xq
    exact (min_le_left _ _).trans (by simpa using hc)

/-- Time of Phase A: `∑_{q<K} ⌈16n/(2^q M₀)⌉ ≤ 32n/M₀ + K`. -/
lemma phaseA_time {M₀ : ℝ} (hM : 0 < M₀) (K : ℕ) :
    ((∑ q ∈ Finset.range K, ⌈16 * n / (2 ^ q * M₀)⌉₊ : ℕ) : ℝ) ≤ 32 * n / M₀ + K := by
  push_cast
  have hterm : ∀ q ∈ Finset.range K, (⌈16 * (n : ℝ) / (2 ^ q * M₀)⌉₊ : ℝ)
      ≤ 16 * n / M₀ * (1 / 2) ^ q + 1 := fun q _ => by
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans (le_of_eq ?_)
    rw [one_div_pow]; field_simp
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have h2 := sum_geometric_two_le K
  have h3 : 0 ≤ 16 * (n : ℝ) / M₀ := by positivity
  have : 16 * (n : ℝ) / M₀ * ∑ i ∈ Finset.range K, (1 / 2 : ℝ) ^ i ≤ 16 * n / M₀ * 2 :=
    mul_le_mul_of_nonneg_left h2 h3
  have e : 16 * (n : ℝ) / M₀ * 2 = 32 * n / M₀ := by ring
  linarith

/-- Time of Phase B: if `1.01^q·M₀/4 < n` for every `q < K`, then
`∑_{q<K} ⌈A n log n/x_q⌉ ≤ 404·A n log n/M₀ + K`. -/
lemma phaseB_time {AS M₀ : ℝ} (hAS : 0 ≤ AS) (hM : 0 < M₀) (K : ℕ)
    (hK : ∀ q < K, (1.01 : ℝ) ^ q * (M₀ / 4) < n) :
    ((∑ q ∈ Finset.range K, ⌈AS * n * log n / xq n M₀ q⌉₊ : ℕ) : ℝ)
      ≤ 404 * AS * n * log n / M₀ + K := by
  push_cast
  set r : ℝ := (1.01 : ℝ)⁻¹
  have hterm : ∀ q ∈ Finset.range K, (⌈AS * (n : ℝ) * log n / xq n M₀ q⌉₊ : ℝ)
      ≤ 4 * AS * n * log n / M₀ * r ^ q + 1 := fun q hq => by
    have hx : xq n M₀ q = (1.01 : ℝ) ^ q * (M₀ / 4) := by
      unfold xq; exact min_eq_left (hK q (Finset.mem_range.1 hq)).le
    rw [hx]
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans (le_of_eq ?_)
    rw [inv_pow]; field_simp
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hg : ∑ i ∈ Finset.range K, r ^ i ≤ 101 := by
    rw [Finset.range_eq_Ico]
    refine (geom_sum_Ico_le_of_lt_one (by positivity) (by norm_num [r])).trans (le_of_eq ?_)
    norm_num [r]
  have h3 : 0 ≤ 4 * AS * (n : ℝ) * log n / M₀ := by positivity
  have := mul_le_mul_of_nonneg_left hg h3
  have e : 4 * AS * (n : ℝ) * log n / M₀ * 101 = 404 * AS * n * log n / M₀ := by ring
  linarith

/-- `log 1.01 ≥ 1/101`. -/
lemma log_101 : (1 / 101 : ℝ) ≤ log 1.01 := by
  have h := Real.one_sub_inv_le_log_of_pos (x := (1.01 : ℝ)) (by norm_num)
  norm_num at h ⊢
  linarith

/-- The number of Phase B stages: if `1.01^(K-1) < n`, then `K ≤ 101 log n + 1`. -/
lemma stages_count {K : ℕ} (hK : (1.01 : ℝ) ^ (K - 1) < n) :
    (K : ℝ) ≤ 101 * log n + 1 := by
  have hpos : (0 : ℝ) < 1.01 ^ (K - 1) := by positivity
  have hlog := Real.log_lt_log hpos hK
  rw [Real.log_pow] at hlog
  have h1 := log_101
  have hK1 : (K : ℝ) ≤ ((K - 1 : ℕ) : ℝ) + 1 := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h; simp
    · rw [Nat.cast_sub h]; simp
  have hc : 0 ≤ ((K - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- `log n ≥ 1` for `n ≥ 3`. -/
lemma one_le_log {m : ℕ} (hm : 3 ≤ m) : (1 : ℝ) ≤ log m := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have : (3 : ℝ) ≤ m := by exact_mod_cast hm
  linarith [Real.exp_one_lt_d9]

/-- `⌊log₂ n⌋ ≤ 2 log n`. -/
lemma natlog_le {m : ℕ} (hm : 1 ≤ m) : ((Nat.log 2 m : ℕ) : ℝ) ≤ 2 * log m := by
  have h := Nat.pow_log_le_self 2 (by omega : m ≠ 0)
  have h' : (2 : ℝ) ^ (Nat.log 2 m) ≤ m := by exact_mod_cast h
  have hl := Real.log_le_log (by positivity) h'
  rw [Real.log_pow] at hl
  have h2 : (1 / 2 : ℝ) < log 2 := by linarith [Real.log_two_gt_d9]
  have hc : 0 ≤ ((Nat.log 2 m : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- `3n·n^{-7} + 102n·n^{-4} ≤ n^{-2}` for `n ≥ 200`. -/
lemma prob_arith {y : ℝ} (hy : 200 ≤ y) :
    3 * y * (y ^ 7)⁻¹ + 102 * y * (y ^ 4)⁻¹ ≤ (y ^ 2)⁻¹ := by
  have hy0 : 0 < y := by linarith
  have e1 : 3 * y * (y ^ 7)⁻¹ = 3 / y ^ 4 * (y ^ 2)⁻¹ := by field_simp
  have e2 : 102 * y * (y ^ 4)⁻¹ = 102 / y * (y ^ 2)⁻¹ := by field_simp
  rw [e1, e2, ← add_mul]
  refine mul_le_of_le_one_left (by positivity) ?_
  have h4 : 3 / y ^ 4 ≤ 3 / 200 := by
    refine div_le_div_of_nonneg_left (by norm_num) (by norm_num) ?_
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 200) hy 4]
  have h1 : 102 / y ≤ 102 / 200 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy
  linarith

/-- **Assembly.** Phase A (`PhaseA_stmt`), Phase B (`Stage_stmt`) and `D ≥ n ⇒ consensus` give `Completion`. -/
theorem completion_of_lemmas (hD1 : ConsIff_stmt) (hPA : PhaseA_stmt) (hSt : Stage_stmt) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ Main.Completion C₀ := by
  obtain ⟨CA, hCA, nA, hA⟩ := hPA
  obtain ⟨AS, hAS, CS, hCS, nS, hS⟩ := hSt
  set C₀ : ℝ := max (max (max CA (4 * CS)) (137 + 404 * AS)) 4 with hC₀
  have hC4 : 4 ≤ C₀ := le_max_right _ _
  have hCCA : CA ≤ C₀ := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hCCS : 4 * CS ≤ C₀ := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hCAS : 137 + 404 * AS ≤ C₀ := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨C₀, by linarith, max (max nA nS) 200, ?_⟩
  intro n hn _ c hM
  have hnA : nA ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hnS : nS ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn200 : 200 ≤ n := (le_max_right _ _).trans hn
  have hnR : (200 : ℝ) ≤ n := by exact_mod_cast hn200
  have hnpos : (0 : ℝ) < n := by linarith
  set ℓ := log (n : ℝ) with hℓ
  have hℓ1 : 1 ≤ ℓ := one_le_log (by omega)
  have hℓn : ℓ ≤ n := (Real.log_le_sub_one_of_pos hnpos).trans (by linarith)
  set M₀ : ℝ := (maxSize n c : ℝ) with hM₀
  have hℓ2 : 1 ≤ ℓ ^ 2 := one_le_pow₀ hℓ1
  have hM4 : 4 ≤ M₀ := by nlinarith
  have hMpos : 0 < M₀ := by linarith
  have hMn : M₀ ≤ n := maxSize_le_n c
  -- Phase A
  set KA := Nat.log 2 n + 1 with hKA
  set HA := ∑ q ∈ Finset.range KA, ⌈16 * n / (2 ^ q * M₀)⌉₊ with hHA
  have hPhA := phaseA_total (hA n hnA) (by nlinarith) (by linarith) c le_rfl
  -- Phase B
  have hex : ∃ q : ℕ, (n : ℝ) ≤ 1.01 ^ q * (M₀ / 4) := by
    obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt ((n : ℝ) / (M₀ / 4)) (by norm_num : (1 : ℝ) < 1.01)
    refine ⟨q, ?_⟩
    rw [div_lt_iff₀ (by linarith)] at hq
    exact hq.le
  classical
  set KB := Nat.find hex with hKB
  have hKBspec : (n : ℝ) ≤ 1.01 ^ KB * (M₀ / 4) := Nat.find_spec hex
  have hKBmin : ∀ q < KB, (1.01 : ℝ) ^ q * (M₀ / 4) < n := fun q hq => by
    have := Nat.find_min hex hq
    push Not at this
    exact this
  set HB := ∑ q ∈ Finset.range KB, ⌈AS * n * log n / xq n M₀ q⌉₊ with hHB
  have hPhB : ∀ c' ∈ {c' : Config n | M₀ / 4 ≤ collision n c'},
      (chain n c').real {ω | ∀ k ≤ HB, ω k ∉ {c' : Config n | consensus n c'}}
        ≤ (KB : ℝ) * ((n : ℝ) ^ 4)⁻¹ := fun c' hc' =>
    phaseB_total hD1 (hS n hnS) hCS.le (by nlinarith) hMn KB hKBspec c' hc'
  have hR := restart_le n c (Big := {c' : Config n | M₀ / 4 ≤ collision n c'})
    (Good := {c' : Config n | consensus n c'}) (S := {c' : Config n | M₀ / 4 ≤ collision n c'})
    le_rfl HA HB (by positivity) hPhB
  -- counts
  have hKA_le : (KA : ℝ) ≤ 2 * ℓ + 1 := by
    rw [hKA]; push_cast; linarith [natlog_le (m := n) (by omega)]
  have hKB_le : (KB : ℝ) ≤ 101 * ℓ + 1 := by
    rcases Nat.eq_zero_or_pos KB with h | h
    · rw [h]; simp; linarith
    · have h1 : (1.01 : ℝ) ^ (KB - 1) < n := by
        have := hKBmin (KB - 1) (by omega)
        have h4 : (1.01 : ℝ) ^ (KB - 1) ≤ (1.01 : ℝ) ^ (KB - 1) * (M₀ / 4) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
        linarith
      exact stages_count h1
  -- time
  have hTA := phaseA_time (n := n) hMpos KA
  have hTB := phaseB_time (n := n) hAS.le hMpos KB hKBmin
  have hR1 : ℓ ≤ n * ℓ / M₀ := by
    rw [le_div_iff₀ hMpos]; nlinarith
  have hR2 : (n : ℝ) / M₀ ≤ n * ℓ / M₀ := by
    rw [div_le_div_iff_of_pos_right hMpos]; nlinarith
  have htime : ((HA + HB : ℕ) : ℝ) ≤ C₀ * n * log n / M₀ := by
    push_cast
    have e1 : 32 * (n : ℝ) / M₀ = 32 * (n / M₀) := by ring
    have e2 : 404 * AS * (n : ℝ) * ℓ / M₀ = 404 * AS * (n * ℓ / M₀) := by ring
    have e3 : C₀ * (n : ℝ) * ℓ / M₀ = C₀ * (n * ℓ / M₀) := by ring
    have hpos : 0 ≤ n * ℓ / M₀ := by positivity
    have : (137 + 404 * AS) * (n * ℓ / M₀) ≤ C₀ * (n * ℓ / M₀) := mul_le_mul_of_nonneg_right hCAS hpos
    have hTA' : (HA : ℝ) ≤ 32 * n / M₀ + KA := hTA
    have hTB' : (HB : ℝ) ≤ 404 * AS * n * log n / M₀ + KB := hTB
    rw [e1] at hTA'
    rw [e2] at hTB'
    rw [e3]
    linarith
  -- events
  have hsub : {ω : ℕ → Config n | ∀ k : ℕ, (k : ℝ) ≤ C₀ * n * log n / maxSize n c → ¬ consensus n (ω k)}
      ⊆ {ω | ∀ k ≤ HA + HB, ω k ∉ {c' : Config n | consensus n c'}} := by
    intro ω hω k hk
    exact hω k ((by exact_mod_cast hk : (k : ℝ) ≤ ((HA + HB : ℕ) : ℝ)).trans htime)
  refine (measureReal_mono hsub).trans (hR.trans ?_)
  refine (add_le_add hPhA le_rfl).trans ?_
  have hKA' : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 3 * n := by
    rw [← hKA]; linarith
  have hKB' : (KB : ℝ) ≤ 102 * n := by linarith
  have hi7 : 0 ≤ ((n : ℝ) ^ 7)⁻¹ := by positivity
  have hi4 : 0 ≤ ((n : ℝ) ^ 4)⁻¹ := by positivity
  calc ((Nat.log 2 n + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 7)⁻¹ + (KB : ℝ) * ((n : ℝ) ^ 4)⁻¹
      ≤ 3 * n * ((n : ℝ) ^ 7)⁻¹ + 102 * n * ((n : ℝ) ^ 4)⁻¹ :=
        add_le_add (mul_le_mul_of_nonneg_right hKA' hi7) (mul_le_mul_of_nonneg_right hKB' hi4)
    _ ≤ ((n : ℝ) ^ 2)⁻¹ := prob_arith hnR

/-- **Assembly from the whole lemma tree.** -/
theorem completion_of_all (hD1 : ConsIff_stmt) (hD2 : ConsOfPairs_stmt) (hF1 : GmeanEq_stmt)
    (hW1 : WeightedMean_stmt) (hW2 : WeightedVar_stmt) (hW3 : WeightedMgf_stmt) (hF3 : Tangent_stmt)
    (hF2 : PairVar_stmt) (hI4 : TailMoment_stmt) (hI2 : VarBernstein_stmt) (hI3b : WindowIter_stmt)
    (hI3c : Absorb_stmt)
    (hPA : PhaseA_of_stmt) (hDL : DLow_of_stmt) (hVa : Vanish_of_stmt) (hBG : BigGroup_of_stmt)
    (hPE : PairEscape_of_stmt) (hPG : PairGrow_of_stmt) (hPB : PairBreak_of_stmt) (hSt : Stage_of_stmt) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ Main.Completion C₀ :=
  completion_of_lemmas hD1 (hPA hF1)
    (hSt hD1 hD2 hI3c (hDL hW3 hF3) (hVa hF1) (hBG hF1)
      (hPB (hPE hF1 hW1 hW2 hW3 hF2 hI4) (hPG hF1 hW1 hW3 hF2 hI2) hI3b))

end ReportFacts.CompletionProof
