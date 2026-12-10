import ReportFacts.Completion.VanishAux1

/-!
# L4: a weak opinion vanishes while `D` stays in the window (`Vanish_of_stmt`)

Blueprint L4. Gate `S = {inRange x, N_j ≤ 0.95x}`.

* **Rise.** While in `S`, the drift `N(N - D)/n` of `N_j` is `≤ 0` (`N ≤ 0.95x < 0.99x ≤ D`). So leaving `S` through
  `N_j > 0.95x` from `N_j(0) ≤ 0.9x` needs noise `≥ 0.05x`: `group_noise` with sign `+1`, `V = 2x²/n`.
* **Decay.** While in `S`, `m_j ≤ (1 - 0.04x/n) N_j`, so by `chain_tower`
  `𝔼[𝟙{stayed in S up to T} N_j(T)] ≤ (1 - 0.04x/n)^T n ≤ n^{-8}`, and Markov's inequality.

Constants: `A = 225`, `C = 3·10⁶`, `n₀ = 3`.
-/

open Real MeasureTheory ProbabilityTheory Filter Set

namespace ReportFacts.CompletionProof.L45

open TwoChoices

/-- The gate of L4. -/
def vS (n : ℕ) (x : ℝ) (j : Fin n) : Set (Config n) :=
  {c | inRange n x c ∧ (size n j c : ℝ) ≤ 0.95 * x}

/-- The Bernstein exponent of the rise is at least `8 log n`. -/
lemma vanish_exponent {ℓ x n T : ℝ} (hℓ : 1 ≤ ℓ) (hx : 3000000 * ℓ ^ 2 ≤ x) (hn : 0 < n)
    (hxn : 0.99 * x ≤ n) (hT : T ≤ 225 * n * ℓ / x + 1) :
    8 * ℓ * (2 * (T * (2 * x ^ 2 / n) + 1 * (0.05 * x) / 3)) ≤ (0.05 * x) ^ 2 := by
  have hx0 : 0 < x := by nlinarith
  have hV0 : 0 ≤ 2 * x ^ 2 / n := by positivity
  have h1 : T * (2 * x ^ 2 / n) ≤ (225 * n * ℓ / x + 1) * (2 * x ^ 2 / n) :=
    mul_le_mul_of_nonneg_right hT hV0
  have h2 : (225 * n * ℓ / x + 1) * (2 * x ^ 2 / n) = 450 * ℓ * x + 2 * x ^ 2 / n := by
    field_simp; ring
  have h3 : 2 * x ^ 2 / n ≤ 3 * x := by
    rw [div_le_iff₀ hn]; nlinarith
  have h4 : 1 * (0.05 * x) / 3 ≤ ℓ * x := by nlinarith
  have h5 : T * (2 * x ^ 2 / n) + 1 * (0.05 * x) / 3 ≤ 454 * ℓ * x := by nlinarith
  have hℓ0 : 0 ≤ 16 * ℓ := by linarith
  calc 8 * ℓ * (2 * (T * (2 * x ^ 2 / n) + 1 * (0.05 * x) / 3))
      = 16 * ℓ * (T * (2 * x ^ 2 / n) + 1 * (0.05 * x) / 3) := by ring
    _ ≤ 16 * ℓ * (454 * ℓ * x) := mul_le_mul_of_nonneg_left h5 hℓ0
    _ = (7264 * ℓ ^ 2) * x := by ring
    _ ≤ (0.0025 * x) * x := mul_le_mul_of_nonneg_right (by nlinarith) hx0.le
    _ = (0.05 * x) ^ 2 := by ring

/-- **Decay.** `𝔼[𝟙{C_s ∈ S, s ≤ t} N_j(t)] ≤ (1 - 0.04x/n)^t n`. -/
lemma vanish_decay (hG : GmeanEq_stmt) {n : ℕ} [NeZero n] {x : ℝ} (hxn : 0.99 * x ≤ n)
    (j : Fin n) (c : Config n) (t : ℕ) :
    ∫ ω, gate (vS n x j) t ω * (size n j (ω t) : ℝ) ∂(chain n c) ≤ (1 - 0.04 * x / n) ^ t * n := by
  set μ := chain n c
  set S := vS n x j
  set ρ : ℝ := 1 - 0.04 * x / n with hρ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hρ0 : 0 ≤ ρ := by
    have : 0.04 * x / n ≤ 1 := by rw [div_le_one hn0]; linarith
    linarith
  have hgm : ∀ t, StronglyMeasurable (gate S t) := fun t => (gate_adapted S t).mono ((hist n).le t)
  have hint : ∀ t s, Integrable (fun ω => gate S t ω * (size n j (ω s) : ℝ)) μ := fun t s =>
    integrable_mul_coord (hgm t) (gate_abs_le S t) (fun c => (size n j c : ℝ)) s μ
  induction t with
  | zero =>
    calc ∫ ω, gate S 0 ω * (size n j (ω 0) : ℝ) ∂μ ≤ ∫ _ω, (n : ℝ) ∂μ := by
          refine integral_mono (hint 0 0) (integrable_const _) fun ω => ?_
          have h1 : (size n j (ω 0) : ℝ) ≤ n := by exact_mod_cast size_le n j _
          have h2 := gate_nonneg S 0 ω
          have h3 : gate S 0 ω ≤ 1 := (le_abs_self _).trans (gate_abs_le S 0 ω)
          have h4 : (0 : ℝ) ≤ size n j (ω 0) := Nat.cast_nonneg _
          calc gate S 0 ω * (size n j (ω 0) : ℝ) ≤ 1 * n := mul_le_mul h3 h1 h4 zero_le_one
            _ = n := one_mul _
      _ = ρ ^ 0 * n := by simp
  | succ t ih =>
    have hle1 : ∫ ω, gate S (t + 1) ω * (size n j (ω (t + 1)) : ℝ) ∂μ
        ≤ ∫ ω, gate S t ω * (size n j (ω (t + 1)) : ℝ) ∂μ :=
      integral_mono (hint _ _) (hint _ _) fun ω =>
        mul_le_mul_of_nonneg_right (gate_succ_le S t ω) (Nat.cast_nonneg _)
    have htower := chain_tower c (gate_adapted S t) (gate_abs_le S t) (fun c => (size n j c : ℝ))
    simp only [integral_size_update] at htower
    have hpt : ∀ ω : ℕ → Config n, gate S t ω * ∑ v, lp n (ω t) v j
        ≤ ρ * (gate S t ω * (size n j (ω t) : ℝ)) := by
      intro ω
      unfold gate
      split_ifs with h
      · have hS : ω t ∈ S := h t le_rfl
        obtain ⟨⟨hD, -⟩, hN⟩ := hS
        have hgm : ∑ v, lp n (ω t) v j = gmean n j (ω t) := rfl
        rw [hgm]
        have hdr := drift_eq hG j (ω t)
        have hN0 : (0 : ℝ) ≤ size n j (ω t) := Nat.cast_nonneg _
        have hneg : (size n j (ω t) : ℝ) * ((size n j (ω t) : ℝ) - collision n (ω t))
            ≤ (size n j (ω t) : ℝ) * (-(0.04 * x)) :=
          mul_le_mul_of_nonneg_left (by linarith) hN0
        have : (size n j (ω t) : ℝ) * ((size n j (ω t) : ℝ) - collision n (ω t)) / n
            ≤ (size n j (ω t) : ℝ) * (-(0.04 * x)) / n := div_le_div_of_nonneg_right hneg hn0.le
        have heq : ρ * (1 * (size n j (ω t) : ℝ))
            = (size n j (ω t) : ℝ) + (size n j (ω t) : ℝ) * (-(0.04 * x)) / n := by
          rw [hρ]; ring
        rw [heq]
        linarith
      · simp
    calc ∫ ω, gate S (t + 1) ω * (size n j (ω (t + 1)) : ℝ) ∂μ
        ≤ ∫ ω, gate S t ω * (size n j (ω (t + 1)) : ℝ) ∂μ := hle1
      _ = ∫ ω, gate S t ω * ∑ v, lp n (ω t) v j ∂μ := htower
      _ ≤ ∫ ω, ρ * (gate S t ω * (size n j (ω t) : ℝ)) ∂μ :=
          integral_mono (integrable_mul_coord (hgm t) (gate_abs_le S t)
            (fun c => ∑ v, lp n c v j) t μ) ((hint t t).const_mul ρ) hpt
      _ = ρ * ∫ ω, gate S t ω * (size n j (ω t) : ℝ) ∂μ := integral_const_mul _ _
      _ ≤ ρ * (ρ ^ t * n) := mul_le_mul_of_nonneg_left ih hρ0
      _ = ρ ^ (t + 1) * n := by ring

end ReportFacts.CompletionProof.L45

namespace ReportFacts.CompletionProof

open TwoChoices L45

/-- **L4.** -/
theorem vanish_of_proved : Vanish_of_stmt := by
  intro hG
  refine ⟨225, by norm_num, 3000000, by norm_num, 3, ?_⟩
  intro n hn _ x hx j c hc
  have hn3 : 3 ≤ n := hn
  set ℓ := log n with hℓdef
  have hℓ : 1 ≤ ℓ := one_le_log_of hn3
  have hx0 : 0 < x := by nlinarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  set T := ⌈225 * n * log n / x⌉₊ with hTdef
  by_cases hbig : (n : ℝ) < 0.99 * x
  · have hempty : {ω : ℕ → Config n | 0 < size n j (ω T) ∧ ∀ k ≤ T, inRange n x (ω k)} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro _ h
      have h0 := (h 0 (Nat.zero_le _)).1
      linarith [collision_le_n (ω 0)]
    rw [hempty, measureReal_empty]; positivity
  push Not at hbig
  set S := vS n x j with hSdef
  have hT1 : 1 ≤ T := Nat.one_le_iff_ne_zero.2 (by
    rw [hTdef, Ne, Nat.ceil_eq_zero, not_le]
    have : 0 < log n := by linarith
    positivity)
  have hTle : (T : ℝ) ≤ 225 * n * ℓ / x + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hTge : 225 * n * ℓ / x ≤ (T : ℝ) := Nat.le_ceil _
  -- The rise.
  set V : ℝ := 2 * x ^ 2 / n with hVdef
  have hV0 : 0 < V := by positivity
  have hVb : ∀ (ω : ℕ → Config n) (t : ℕ), (t : ℕ∞) < exitT S ω → gvar n j (ω t) ≤ V := by
    intro ω t ht
    have hS : ω t ∈ S := (lt_exitT_iff S ω t).1 ht t le_rfl
    obtain ⟨⟨-, hD⟩, hNt⟩ := hS
    refine (gvar_le n (ω t) j).trans (div_le_div_of_nonneg_right ?_ hn0.le)
    have hD0 := collision_nonneg n (ω t)
    have hNt0 : (0 : ℝ) ≤ size n j (ω t) := Nat.cast_nonneg _
    have h1 : (size n j (ω t) : ℝ) * collision n (ω t) ≤ (0.95 * x) * (1.01 * x) :=
      mul_le_mul hNt hD.le hD0 (by linarith)
    have h2 : (size n j (ω t) : ℝ) ^ 2 ≤ (0.95 * x) ^ 2 := pow_le_pow_left₀ hNt0 hNt 2
    nlinarith
  have hnoise := group_noise n c j (s := 1) (by norm_num) hV0 (exitT S) (exitT_adapted S) hVb
    (v := 0.05 * x) (by positivity) hT1
  have hrise : exp (-((0.05 * x) ^ 2 / (2 * (T * V + 1 * (0.05 * x) / 3)))) ≤ ((n : ℝ) ^ 8)⁻¹ := by
    rw [← exp_neg_mul_log (by omega : 1 ≤ n) 8]
    refine exp_neg_div_le (by positivity) ?_
    have := vanish_exponent hℓ hx hn0 hbig hTle
    push_cast
    linarith
  -- The decay.
  set ρ : ℝ := 1 - 0.04 * x / n with hρ
  have hρ0 : 0 ≤ ρ := by
    have : 0.04 * x / n ≤ 1 := by rw [div_le_one hn0]; linarith
    linarith
  have hdecay : ρ ^ T * n ≤ ((n : ℝ) ^ 8)⁻¹ := by
    have h1 : ρ ≤ exp (-(0.04 * x / n)) := by
      have := Real.add_one_le_exp (-(0.04 * x / n)); rw [hρ]; linarith
    have h2 : ρ ^ T ≤ exp (-(0.04 * x / n)) ^ T := pow_le_pow_left₀ hρ0 h1 T
    rw [← Real.exp_nat_mul] at h2
    have h3 : (T : ℝ) * -(0.04 * x / n) ≤ -(9 * ℓ) := by
      have : 225 * n * ℓ / x * (0.04 * x / n) = 9 * ℓ := by field_simp; ring
      have h4 : 225 * n * ℓ / x * (0.04 * x / n) ≤ (T : ℝ) * (0.04 * x / n) :=
        mul_le_mul_of_nonneg_right hTge (by positivity)
      linarith
    have h5 : ρ ^ T ≤ exp (-(9 * ℓ)) := h2.trans (exp_le_exp.2 h3)
    have h6 : exp (-(9 * ℓ)) = ((n : ℝ) ^ 9)⁻¹ := by
      have := exp_neg_mul_log (m := n) (by omega) 9; push_cast at this; exact this
    calc ρ ^ T * n ≤ ((n : ℝ) ^ 9)⁻¹ * n := mul_le_mul_of_nonneg_right (h6 ▸ h5) hn0.le
      _ = ((n : ℝ) ^ 8)⁻¹ := by field_simp
  have hgT : StronglyMeasurable (gate S T) := (gate_adapted S T).mono ((hist n).le T)
  have hintT : Integrable (fun ω => gate S T ω * (size n j (ω T) : ℝ)) (chain n c) :=
    integrable_mul_coord hgT (gate_abs_le S T) (fun c => (size n j c : ℝ)) T _
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := chain n c)
    (Filter.Eventually.of_forall fun ω => mul_nonneg (gate_nonneg S T ω) (Nat.cast_nonneg _)) hintT 1
  rw [one_mul] at hmarkov
  have hM : (chain n c).real {ω | 1 ≤ gate S T ω * (size n j (ω T) : ℝ)} ≤ ((n : ℝ) ^ 8)⁻¹ :=
    hmarkov.trans ((vanish_decay hG hbig j c T).trans hdecay)
  -- The inclusion.
  have hsub : {ω : ℕ → Config n | 0 < size n j (ω T) ∧ ∀ k ≤ T, inRange n x (ω k)}
      ⊆ ({ω | ∃ t ≤ T, (t : ℕ∞) ≤ exitT S ω ∧ 0.05 * x ≤ gnoise n j 1 t ω}
        ∪ {ω | 1 ≤ gate S T ω * (size n j (ω T) : ℝ)}) ∪ {ω | ω 0 ≠ c} := by
    intro ω ⟨hpos, hin⟩
    by_cases h0 : ω 0 = c
    swap
    · exact Or.inr h0
    left
    by_cases hall : ∀ s ≤ T, (size n j (ω s) : ℝ) ≤ 0.95 * x
    · right
      have hg : gate S T ω = 1 := gate_eq_one fun s hs => ⟨hin s hs, hall s hs⟩
      show 1 ≤ gate S T ω * (size n j (ω T) : ℝ)
      rw [hg, one_mul]
      exact_mod_cast hpos
    · left
      push Not at hall
      have hex : ∃ s, 0.95 * x < (size n j (ω s) : ℝ) := by
        obtain ⟨s, -, hs⟩ := hall; exact ⟨s, hs⟩
      obtain ⟨s, hsT, hs⟩ := hall
      set t := Nat.find hex with htdef
      have htT : t ≤ T := (Nat.find_min' hex hs).trans hsT
      have hbefore : ∀ r < t, ω r ∈ S := fun r hr =>
        ⟨hin r (by omega), not_lt.1 (Nat.find_min hex hr)⟩
      refine ⟨t, htT, le_exitT_of S ω t hbefore, ?_⟩
      have htel := size_telescope j ω t
      have hdrift : ∑ r ∈ Finset.range t, (gmean n j (ω r) - size n j (ω r)) ≤ 0 := by
        refine Finset.sum_nonpos fun r hr => ?_
        obtain ⟨⟨hD, -⟩, hN⟩ := hbefore r (Finset.mem_range.1 hr)
        rw [drift_eq hG]
        apply div_nonpos_of_nonpos_of_nonneg _ hn0.le
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
      have ht : 0.95 * x < (size n j (ω t) : ℝ) := Nat.find_spec hex
      rw [h0] at htel
      simp only [gnoise, one_mul]
      linarith
  calc (chain n c).real {ω : ℕ → Config n | 0 < size n j (ω T) ∧ ∀ k ≤ T, inRange n x (ω k)}
      ≤ (chain n c).real (({ω | ∃ t ≤ T, (t : ℕ∞) ≤ exitT S ω ∧ 0.05 * x ≤ gnoise n j 1 t ω}
        ∪ {ω | 1 ≤ gate S T ω * (size n j (ω T) : ℝ)}) ∪ {ω | ω 0 ≠ c}) := measureReal_mono hsub
    _ ≤ ((chain n c).real {ω | ∃ t ≤ T, (t : ℕ∞) ≤ exitT S ω ∧ 0.05 * x ≤ gnoise n j 1 t ω}
        + (chain n c).real {ω | 1 ≤ gate S T ω * (size n j (ω T) : ℝ)})
        + (chain n c).real {ω | ω 0 ≠ c} :=
        (measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _)
    _ ≤ (((n : ℝ) ^ 8)⁻¹ + ((n : ℝ) ^ 8)⁻¹) + 0 := by
        rw [chain_ne_start_null]
        exact add_le_add_left (add_le_add (hnoise.trans hrise) hM) _
    _ ≤ ((n : ℝ) ^ 7)⁻¹ := by
        rw [add_zero, show ((n : ℝ) ^ 8)⁻¹ = ((n : ℝ) ^ 7)⁻¹ * (n : ℝ)⁻¹ by rw [pow_succ, mul_inv]]
        have h7 : 0 ≤ ((n : ℝ) ^ 7)⁻¹ := by positivity
        have hinv : (n : ℝ)⁻¹ ≤ 1 / 2 := by
          rw [inv_le_comm₀ hn0 (by norm_num)]; linarith
        nlinarith

end ReportFacts.CompletionProof
