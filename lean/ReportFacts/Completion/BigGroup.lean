import ReportFacts.Completion.VanishAux1

/-!
# L5: a group of size `≥ 2x` pushes `D` out of the window (`BigGroup_of_stmt`)

Blueprint L5. One block: from `N_0 = N_i ≥ 2x`, within `H = ⌈6n/x⌉` rounds either `D` leaves the window
`[0.99x, 1.01x)` or `N_i` doubles, except with probability `n^{-8}`. Inside the window `D < 1.01x ≤ 0.505 N_0`, so
while the noise stays below `N_0/4` the count stays above `0.75 N_0` and its drift `N(N - D)/n` is at least
`0.18 N_0²/n`. The noise is bounded with `group_noise` (sign `-1`, `V = 6N_0²/n`). The blocks are chained with
`stages_le` over `G_q = {N_i ≥ 2^{q+1} x} ∪ {¬ inRange}`, `K = ⌊log₂ n⌋ + 1` blocks.
-/

open Real MeasureTheory ProbabilityTheory Filter Set

namespace ReportFacts.CompletionProof.L45

open TwoChoices

/-- The Bernstein exponent of one block is at least `8 log n`. -/
lemma big_exponent {ℓ x N₀ n H : ℝ} (hℓ : 1 ≤ ℓ) (hx : 12000 * ℓ ≤ x) (hN : 2 * x ≤ N₀) (hn : 0 < n)
    (hH : H ≤ 7 * n / x) :
    8 * ℓ * (2 * (H * (6 * N₀ ^ 2 / n) + 1 * (N₀ / 4) / 3)) ≤ (N₀ / 4) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hN0 : 0 < N₀ := by linarith
  have hHV : H * (6 * N₀ ^ 2 / n) ≤ 42 * N₀ ^ 2 / x := by
    calc H * (6 * N₀ ^ 2 / n) ≤ 7 * n / x * (6 * N₀ ^ 2 / n) :=
          mul_le_mul_of_nonneg_right hH (by positivity)
      _ = 42 * N₀ ^ 2 / x := by field_simp; ring
  have hv : 1 * (N₀ / 4) / 3 ≤ N₀ ^ 2 / (24 * x) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hsum : H * (6 * N₀ ^ 2 / n) + 1 * (N₀ / 4) / 3 ≤ (1009 / 24) * (N₀ ^ 2 / x) := by
    have : 42 * N₀ ^ 2 / x + N₀ ^ 2 / (24 * x) = (1009 / 24) * (N₀ ^ 2 / x) := by field_simp; ring
    linarith
  have hkey : 8 * ℓ * (2 * ((1009 / 24) * (N₀ ^ 2 / x))) ≤ (N₀ / 4) ^ 2 := by
    have : 8 * ℓ * (2 * ((1009 / 24) * (N₀ ^ 2 / x))) = (8 * ℓ * 2 * (1009 / 24) / x) * N₀ ^ 2 := by
      ring
    rw [this]
    have h1 : 8 * ℓ * 2 * (1009 / 24) / x ≤ 1 / 16 := by
      rw [div_le_iff₀ hx0]; linarith
    nlinarith [sq_nonneg N₀]
  have hℓ0 : 0 ≤ 8 * ℓ := by linarith
  calc 8 * ℓ * (2 * (H * (6 * N₀ ^ 2 / n) + 1 * (N₀ / 4) / 3))
      ≤ 8 * ℓ * (2 * ((1009 / 24) * (N₀ ^ 2 / x))) := by
        apply mul_le_mul_of_nonneg_left _ hℓ0; linarith
    _ ≤ (N₀ / 4) ^ 2 := hkey

/-- The drift `N(N - D)/n` is at least `0.18 N_0²/n` when `N ≥ 0.75 N_0` and `D < 0.505 N_0`. -/
lemma big_drift {N D N₀ n : ℝ} (hn : 0 < n) (hN0 : 0 ≤ N₀) (hN : 0.75 * N₀ ≤ N) (hD : D < 0.505 * N₀) :
    0.18 * N₀ ^ 2 / n ≤ N * (N - D) / n := by
  apply div_le_div_of_nonneg_right _ hn.le
  have h1 : 0.245 * N₀ ≤ N - D := by linarith
  have h2 : 0.75 * N₀ * (0.245 * N₀) ≤ N * (N - D) :=
    mul_le_mul hN h1 (by positivity) (by linarith)
  nlinarith [sq_nonneg N₀]

/-- **One block.** From `N_0 = N_i ≥ 2x`, staying in the window with `N_i < 2N_0` for `⌈6n/x⌉` rounds has
probability at most `n^{-8}`. -/
theorem big_block (hG : GmeanEq_stmt) {n : ℕ} [NeZero n] (hn : 3 ≤ n) {x : ℝ} (hx : 12000 * log n ≤ x)
    (i : Fin n) (c : Config n) (hN : 2 * x ≤ (size n i c : ℝ)) :
    (chain n c).real {ω | ∀ k ≤ ⌈6 * n / x⌉₊, inRange n x (ω k) ∧
      (size n i (ω k) : ℝ) < 2 * size n i c} ≤ ((n : ℝ) ^ 8)⁻¹ := by
  set N₀ : ℝ := (size n i c : ℝ) with hN₀
  set ℓ := log n with hℓdef
  set H := ⌈6 * n / x⌉₊ with hHdef
  have hℓ : 1 ≤ ℓ := one_le_log_of hn
  have hx0 : 0 < x := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hNn : N₀ ≤ n := by rw [hN₀]; exact_mod_cast size_le n i c
  have hN00 : 0 < N₀ := by linarith
  have hxn : 2 * x ≤ n := by linarith
  have hH1 : 1 ≤ H := Nat.one_le_iff_ne_zero.2 (by
    rw [hHdef, Ne, Nat.ceil_eq_zero, not_le]; positivity)
  have hHle : (H : ℝ) ≤ 7 * n / x := by
    have h1 : (H : ℝ) < 6 * n / x + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 1 ≤ (n : ℝ) / x := by rw [le_div_iff₀ hx0]; linarith
    have : 6 * (n : ℝ) / x + 1 ≤ 7 * n / x := by
      have : 7 * (n : ℝ) / x = 6 * n / x + n / x := by ring
      linarith
    linarith
  have hHge : 6 * (n : ℝ) / x ≤ H := Nat.le_ceil _
  set S : Set (Config n) := {c' | inRange n x c' ∧ (size n i c' : ℝ) < 2 * N₀} with hSdef
  set V : ℝ := 6 * N₀ ^ 2 / n with hVdef
  have hV0 : 0 < V := by positivity
  have hVb : ∀ (ω : ℕ → Config n) (t : ℕ), (t : ℕ∞) < exitT S ω → gvar n i (ω t) ≤ V := by
    intro ω t ht
    have hS : ω t ∈ S := (lt_exitT_iff S ω t).1 ht t le_rfl
    obtain ⟨⟨-, hD⟩, hNt⟩ := hS
    refine (gvar_le n (ω t) i).trans (div_le_div_of_nonneg_right ?_ hn0.le)
    have hD0 := collision_nonneg n (ω t)
    have hNt0 : (0 : ℝ) ≤ size n i (ω t) := Nat.cast_nonneg _
    have hDx : collision n (ω t) ≤ 0.505 * N₀ := by linarith
    have h1 : (size n i (ω t) : ℝ) * collision n (ω t) ≤ (2 * N₀) * (0.505 * N₀) :=
      mul_le_mul hNt.le hDx hD0 (by linarith)
    have h2 : (size n i (ω t) : ℝ) ^ 2 ≤ (2 * N₀) ^ 2 := pow_le_pow_left₀ hNt0 hNt.le 2
    nlinarith
  have hnoise := group_noise n c i (s := -1) (by norm_num) hV0 (exitT S) (exitT_adapted S) hVb
    (v := N₀ / 4) (by positivity) hH1
  have hexp : exp (-((N₀ / 4) ^ 2 / (2 * (H * V + 1 * (N₀ / 4) / 3)))) ≤ ((n : ℝ) ^ 8)⁻¹ := by
    rw [← exp_neg_mul_log (by omega : 1 ≤ n) 8]
    refine exp_neg_div_le (by positivity) ?_
    have := big_exponent hℓ hx hN hn0 hHle
    push_cast
    linarith
  -- The block event lies in the noise event, up to the null set `ω 0 ≠ c`.
  have hsub : {ω | ∀ k ≤ H, inRange n x (ω k) ∧ (size n i (ω k) : ℝ) < 2 * N₀}
      ⊆ {ω | ∃ t ≤ H, (t : ℕ∞) ≤ exitT S ω ∧ N₀ / 4 ≤ gnoise n i (-1) t ω} ∪ {ω | ω 0 ≠ c} := by
    intro ω hω
    by_cases h0 : ω 0 = c
    swap
    · exact Or.inr h0
    left
    by_contra hR
    simp only [mem_ofPred_eq, not_exists, not_and, not_le] at hR
    have hSk : ∀ k ≤ H, ω k ∈ S := fun k hk => hω k hk
    have hZ : ∀ t ≤ H, gnoise n i (-1) t ω < N₀ / 4 := fun t ht =>
      hR t ht (le_exitT_of S ω t fun r hr => hSk r (by omega))
    -- `N_t = N_0 - Z_t + ∑ drift`
    have htel : ∀ t, (size n i (ω t) : ℝ) = N₀ - gnoise n i (-1) t ω
        + ∑ r ∈ Finset.range t, (gmean n i (ω r) - size n i (ω r)) := fun t => by
      rw [size_telescope i ω t, h0, gnoise]; ring
    set d : ℝ := 0.18 * N₀ ^ 2 / n with hd
    have hd0 : 0 ≤ d := by positivity
    have hdrift : ∀ t ≤ H, ∀ r < t, d ≤ gmean n i (ω r) - size n i (ω r) := by
      intro t
      induction t with
      | zero => intro _ r hr; omega
      | succ t ih =>
        intro ht r hr
        rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | hr
        · exact ih (by omega) r hr
        subst hr
        have hsum : 0 ≤ ∑ r ∈ Finset.range r, (gmean n i (ω r) - size n i (ω r)) :=
          Finset.sum_nonneg fun q hq => hd0.trans (ih (by omega) q (Finset.mem_range.1 hq))
        have hNt : 0.75 * N₀ ≤ size n i (ω r) := by
          have := hZ r (by omega); rw [htel r]; linarith
        have hDt : collision n (ω r) < 0.505 * N₀ := by
          have := (hSk r (by omega)).1.2; linarith
        rw [drift_eq hG]
        exact big_drift hn0 hN00.le hNt hDt
    have hsumH : (H : ℝ) * d ≤ ∑ r ∈ Finset.range H, (gmean n i (ω r) - size n i (ω r)) := by
      have := Finset.card_nsmul_le_sum (Finset.range H) (fun r => gmean n i (ω r) - size n i (ω r)) d
        fun r hr => hdrift H le_rfl r (Finset.mem_range.1 hr)
      simpa [nsmul_eq_mul] using this
    have hHd : 2.16 * N₀ ≤ (H : ℝ) * d := by
      have h1 : 6 * (n : ℝ) / x * d ≤ (H : ℝ) * d := mul_le_mul_of_nonneg_right hHge hd0
      have h2 : 6 * (n : ℝ) / x * d = 1.08 * N₀ ^ 2 / x := by rw [hd]; field_simp; ring
      have h3 : 2.16 * N₀ ≤ 1.08 * N₀ ^ 2 / x := by rw [le_div_iff₀ hx0]; nlinarith
      linarith
    have hNH := (hSk H le_rfl).2
    have := hZ H le_rfl
    rw [htel H] at hNH
    linarith
  calc (chain n c).real {ω | ∀ k ≤ H, inRange n x (ω k) ∧ (size n i (ω k) : ℝ) < 2 * N₀}
      ≤ (chain n c).real ({ω | ∃ t ≤ H, (t : ℕ∞) ≤ exitT S ω ∧ N₀ / 4 ≤ gnoise n i (-1) t ω}
          ∪ {ω | ω 0 ≠ c}) := measureReal_mono hsub
    _ ≤ (chain n c).real {ω | ∃ t ≤ H, (t : ℕ∞) ≤ exitT S ω ∧ N₀ / 4 ≤ gnoise n i (-1) t ω}
          + (chain n c).real {ω | ω 0 ≠ c} := measureReal_union_le _ _
    _ ≤ ((n : ℝ) ^ 8)⁻¹ := by rw [chain_ne_start_null, add_zero]; exact hnoise.trans hexp

/-- `⌊log₂ m⌋ ≤ 2 log m`. -/
lemma natlog_le' {m : ℕ} (hm : 1 ≤ m) : ((Nat.log 2 m : ℕ) : ℝ) ≤ 2 * log m := by
  have h := Nat.pow_log_le_self 2 (by omega : m ≠ 0)
  have h' : (2 : ℝ) ^ (Nat.log 2 m) ≤ m := by exact_mod_cast h
  have hl := Real.log_le_log (by positivity) h'
  rw [Real.log_pow] at hl
  have h2 : (1 / 2 : ℝ) < log 2 := by linarith [Real.log_two_gt_d9]
  have hc : 0 ≤ ((Nat.log 2 m : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

end ReportFacts.CompletionProof.L45

namespace ReportFacts.CompletionProof

open TwoChoices L45

/-- **L5.** -/
theorem bigGroup_of_proved : BigGroup_of_stmt := by
  intro hG
  refine ⟨21, by norm_num, 12000, by norm_num, 3, ?_⟩
  intro n hn _ x hx i c hc
  have hn3 : 3 ≤ n := hn
  set ℓ := log n with hℓdef
  have hℓ : 1 ≤ ℓ := one_le_log_of hn3
  have hx' : 12000 * ℓ ≤ x := by nlinarith
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hNn : (size n i c : ℝ) ≤ n := by exact_mod_cast size_le n i c
  have hxn : 2 * x ≤ n := by linarith
  set H := ⌈6 * n / x⌉₊ with hHdef
  set K := Nat.log 2 n + 1 with hKdef
  set G : ℕ → Set (Config n) := fun q =>
    {c' | 2 ^ (q + 1) * x ≤ (size n i c' : ℝ)} ∪ {c' | ¬ inRange n x c'} with hGdef
  have hst := stages_le n c G (fun _ => H) (δ := ((n : ℝ) ^ 8)⁻¹) (by positivity) K ?_ ?_
  rotate_left
  · intro q _ c' hc'
    rcases hc' with hbig | hout
    · have hbig' : 2 ^ (q + 1) * x ≤ (size n i c' : ℝ) := hbig
      have h2 : 2 * x ≤ (size n i c' : ℝ) := by
        have : (2 : ℝ) ≤ 2 ^ (q + 1) := by
          calc (2 : ℝ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (q + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith
      have hsub : {ω : ℕ → Config n | ∀ k ≤ H, ω k ∉ G (q + 1)} ⊆ {ω | ∀ k ≤ ⌈6 * n / x⌉₊,
          inRange n x (ω k) ∧ (size n i (ω k) : ℝ) < 2 * size n i c'} := by
        intro ω hω k hk
        have hk := hω k hk
        simp only [hGdef, mem_union, mem_ofPred_eq, not_or, not_le, not_not] at hk
        refine ⟨hk.2, ?_⟩
        have : (2 : ℝ) ^ (q + 1 + 1) * x = 2 * (2 ^ (q + 1) * x) := by ring
        linarith [hk.1]
      exact le_trans (measureReal_mono hsub) (big_block hG hn3 hx' i c' h2)
    · rw [avoid_null n c' (Or.inr hout) H]; positivity
  · simp only [hGdef, mem_union, mem_ofPred_eq]
    left; simpa using hc
  -- Time: `K·H ≤ ⌈21 n log n / x⌉`.
  have hKH : K * H ≤ ⌈21 * n * log n / x⌉₊ := by
    have hK : (K : ℝ) ≤ 3 * ℓ := by
      have := natlog_le' (m := n) (by omega)
      rw [hKdef]; push_cast; linarith
    have hH : (H : ℝ) ≤ 7 * n / x := by
      have h1 : (H : ℝ) < 6 * n / x + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : 1 ≤ (n : ℝ) / x := by rw [le_div_iff₀ hx0]; linarith
      have : 7 * (n : ℝ) / x = 6 * n / x + n / x := by ring
      linarith
    have hreal : ((K * H : ℕ) : ℝ) ≤ 21 * n * log n / x := by
      push_cast
      calc (K : ℝ) * H ≤ 3 * ℓ * (7 * n / x) :=
            mul_le_mul hK hH (Nat.cast_nonneg _) (by linarith)
        _ = 21 * n * log n / x := by rw [hℓdef]; ring
    exact_mod_cast hreal.trans (Nat.le_ceil _)
  have hsub : {ω : ℕ → Config n | ∀ k ≤ ⌈21 * n * log n / x⌉₊, inRange n x (ω k)}
      ⊆ {ω | ∀ k ≤ ∑ j ∈ Finset.range K, (fun _ => H) j, ω k ∉ G K} := by
    intro ω hω k hk
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hk
    have hin := hω k (hk.trans hKH)
    simp only [hGdef, mem_union, mem_ofPred_eq, not_or, not_le, not_not]
    refine ⟨?_, hin⟩
    have h1 : (size n i (ω k) : ℝ) ≤ n := by exact_mod_cast size_le n i _
    have h2 : (n : ℝ) < 2 ^ K := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n
    have h3 : (2 : ℝ) ^ K ≤ 2 ^ (K + 1) * x := by
      have : (2 : ℝ) ^ (K + 1) = 2 * 2 ^ K := by ring
      rw [this]
      have : (0 : ℝ) < 2 ^ K := by positivity
      nlinarith
    linarith
  have hKn : (K : ℝ) ≤ n := by
    have := Nat.log_lt_self 2 (by omega : n ≠ 0)
    exact_mod_cast (show K ≤ n by omega)
  calc (chain n c).real {ω | ∀ k ≤ ⌈21 * n * log n / x⌉₊, inRange n x (ω k)}
      ≤ (chain n c).real {ω | ∀ k ≤ ∑ j ∈ Finset.range K, (fun _ => H) j, ω k ∉ G K} :=
        measureReal_mono hsub
    _ ≤ K * ((n : ℝ) ^ 8)⁻¹ := hst
    _ ≤ n * ((n : ℝ) ^ 8)⁻¹ := mul_le_mul_of_nonneg_right hKn (by positivity)
    _ = ((n : ℝ) ^ 7)⁻¹ := by field_simp

end ReportFacts.CompletionProof
