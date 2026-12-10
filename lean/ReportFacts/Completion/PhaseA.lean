import ReportFacts.Completion.Statements
import ReportFacts.GroupNoise
import ReportFacts.LargeFinish
import ReportFacts.Restart

/-!
# L1: Phase A (D'Archivio's quick balance for one fixed largest group)

`phaseA_of_proved : PhaseA_of_stmt`, i.e. `GmeanEq_stmt → PhaseA_stmt`, with `C = 5000`, `n₀ = 3`.

Fix a group `i` with `N_i ≥ x`. While `N_i < 2x` and `D < M₀/4 ≤ x/4`, the one-round variance of `N_i` is at most
`5x²/n` (`gvar_le`), and, as long as `N_i > x/2`, the drift `N_i(N_i - D)/n` (F1) is at least `x²/(8n)`.
If the downward noise stays below `x/2` (Bernstein, `group_noise` with `s = -1`), then by induction
`N_i(t) - S_t ≥ x + t·x²/(8n)`, so at `H = ⌈16n/x⌉` we get `N_i(H) > 2x`, leaving the gate.
-/

open Real MeasureTheory ProbabilityTheory Filter Set

namespace ReportFacts.CompletionProof

open TwoChoices

/-- The deterministic induction of Phase A. -/
lemma phaseA_path (n x : ℝ) (hn : 0 < n) (hx : 0 < x) (N g D : ℕ → ℝ) (H : ℕ)
    (hg : ∀ r, g r = N r * (1 + (N r - D r) / n)) (hN0 : x ≤ N 0)
    (hS : ∀ t ≤ H, -(∑ r ∈ Finset.range t, (N (r + 1) - g r)) < x / 2)
    (hD : ∀ r < H, D r < x / 4) :
    ∀ t ≤ H, x + t * (x ^ 2 / (8 * n)) ≤ N t - ∑ r ∈ Finset.range t, (N (r + 1) - g r) := by
  intro t
  induction t with
  | zero => intro _; simpa using hN0
  | succ t ih =>
    intro ht
    have ih' := ih (by omega)
    have hSt := hS t (by omega)
    have hDt := hD t (by omega)
    set S := ∑ r ∈ Finset.range t, (N (r + 1) - g r)
    have hq : 0 ≤ (t : ℝ) * (x ^ 2 / (8 * n)) := by positivity
    have hNt : x / 2 < N t := by linarith
    have hprod : x ^ 2 / 8 ≤ N t * (N t - D t) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ N t - x / 2) (by linarith : (0 : ℝ) ≤ N t - D t),
        mul_nonneg (by linarith : (0 : ℝ) ≤ x / 2) (by linarith : (0 : ℝ) ≤ N t - D t - x / 4)]
    have hdrift : x ^ 2 / (8 * n) ≤ g t - N t := by
      rw [hg t, show N t * (1 + (N t - D t) / n) - N t = N t * (N t - D t) / n by field_simp; ring,
        div_le_div_iff₀ (by positivity) hn]
      nlinarith
    rw [Finset.sum_range_succ]
    push_cast
    linarith

/-- The numeric step: the Bernstein exponent is at least `7 log n`. -/
lemma phaseA_exponent (n x : ℝ) (hn : 0 < n) (hx : 0 < x) (hxn : x ≤ n) (H : ℕ)
    (hH : (H : ℝ) ≤ 16 * n / x + 1) (hL : 4900 * log n ≤ x) :
    7 * log n ≤ (x / 2) ^ 2 / (2 * (H * (5 * x ^ 2 / n) + 1 * (x / 2) / 3)) := by
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have h1 : (H : ℝ) * (5 * x ^ 2 / n) ≤ 85 * x := by
    calc (H : ℝ) * (5 * x ^ 2 / n) ≤ (16 * n / x + 1) * (5 * x ^ 2 / n) :=
          mul_le_mul_of_nonneg_right hH (by positivity)
      _ = 80 * x + 5 * x * (x / n) := by field_simp; ring
      _ ≤ 80 * x + 5 * x * 1 := by
          gcongr; exact (div_le_one hn).2 hxn
      _ = 85 * x := by ring
  have hden0 : 0 < 2 * (H * (5 * x ^ 2 / n) + 1 * (x / 2) / 3) := by positivity
  have hden : 2 * (H * (5 * x ^ 2 / n) + 1 * (x / 2) / 3) ≤ 171 * x := by linarith
  rw [le_div_iff₀ hden0]
  have h7 : 7 * log n ≤ x / 700 := by linarith
  calc 7 * log n * (2 * (H * (5 * x ^ 2 / n) + 1 * (x / 2) / 3)) ≤ x / 700 * (171 * x) :=
        mul_le_mul h7 hden hden0.le (by positivity)
    _ ≤ (x / 2) ^ 2 := by nlinarith [sq_nonneg x]

/-- The gate of Phase A for the group `i`: `N_i < 2x` and `D < M₀/4`. -/
def gateA (n : ℕ) (i : Fin n) (x M₀ : ℝ) : Set (Config n) :=
  {c | (size n i c : ℝ) < 2 * x ∧ collision n c < M₀ / 4}

/-- The first exit from the gate (`⊤` if none). -/
noncomputable def tauA (n : ℕ) (i : Fin n) (x M₀ : ℝ) (ω : ℕ → Config n) : ℕ∞ := by
  classical
  exact if h : ∃ t, ω t ∉ gateA n i x M₀ then (Nat.find h : ℕ∞) else ⊤

lemma lt_tauA_iff (n : ℕ) (i : Fin n) (x M₀ : ℝ) (ω : ℕ → Config n) (t : ℕ) :
    (t : ℕ∞) < tauA n i x M₀ ω ↔ ∀ s ≤ t, ω s ∈ gateA n i x M₀ := by
  classical
  unfold tauA
  split_ifs with h
  · rw [ENat.natCast_lt_natCast, Nat.lt_find_iff]
    simp
  · push Not at h
    exact ⟨fun _ s _ => h s, fun _ => ENat.natCast_lt_top t⟩

lemma tauA_adapted (n : ℕ) (i : Fin n) (x M₀ : ℝ) (t : ℕ) :
    MeasurableSet[hist n t] {ω | (t : ℕ∞) < tauA n i x M₀ ω} := by
  have hset : {ω | (t : ℕ∞) < tauA n i x M₀ ω}
      = ⋂ s, ⋂ (_ : s ≤ t), {ω : ℕ → Config n | ω s ∈ gateA n i x M₀} := by
    ext ω; simp [lt_tauA_iff]
  rw [hset]
  exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun hs => coord_mem_adapted_le n _ hs

/-- **L1.** `GmeanEq_stmt → PhaseA_stmt`. -/
theorem phaseA_of_proved : PhaseA_of_stmt := by
  intro hG
  refine ⟨5000, by norm_num, 3, ?_⟩
  intro n hn3 _ M₀ x hM₀ hMx c hc
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hl1 : 1 ≤ log n := (Real.le_log_iff_exp_le hn).2 (by linarith [Real.exp_one_lt_d9])
  have hx : 0 < x := by nlinarith
  have hpos : (0 : ℝ) < ((n : ℝ) ^ 7)⁻¹ := by positivity
  set E := {ω : ℕ → Config n | ∀ k ≤ ⌈16 * n / x⌉₊,
    (maxSize n (ω k) : ℝ) < 2 * x ∧ collision n (ω k) < M₀ / 4} with hE
  by_cases hD : M₀ / 4 ≤ collision n c
  · -- The event fails at time `0`.
    have h0 : (chain n c) E = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [chain_start n c] with ω hω0 hω
      have := (hω 0 (Nat.zero_le _)).2
      rw [hω0] at this
      linarith
    rw [measureReal_def, h0]
    exact hpos.le
  have hxc : x ≤ maxSize n c := hc.resolve_right hD
  obtain ⟨i, hi⟩ := exists_size_eq_maxSize n c
  have hxn : x ≤ n := hxc.trans (by rw [← hi]; exact_mod_cast size_le n i c)
  set H := ⌈16 * (n : ℝ) / x⌉₊ with hHdef
  have hH1 : 1 ≤ H := Nat.one_le_ceil_iff.2 (by positivity)
  have hHle : (H : ℝ) ≤ 16 * n / x + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hHge : 16 * (n : ℝ) / x ≤ H := Nat.le_ceil _
  set τ := tauA n i x M₀
  set V : ℝ := 5 * x ^ 2 / n
  have hV0 : 0 < V := by positivity
  have hV : ∀ (ω : ℕ → Config n) (t : ℕ), (t : ℕ∞) < τ ω → gvar n i (ω t) ≤ V := by
    intro ω t ht
    obtain ⟨hN, hDt⟩ := (lt_tauA_iff n i x M₀ ω t).1 ht t le_rfl
    have hN0 : (0 : ℝ) ≤ size n i (ω t) := Nat.cast_nonneg _
    have hD0 := collision_nonneg n (ω t)
    refine (gvar_le n (ω t) i).trans ?_
    rw [div_le_div_iff_of_pos_right hn]
    have hDx : collision n (ω t) ≤ x / 4 := by linarith
    nlinarith [mul_le_mul hN.le hDx hD0 (by positivity), mul_le_mul hN.le hN.le hN0 (by positivity)]
  have hnoise := group_noise n c i (s := -1) (by norm_num) hV0 τ (tauA_adapted n i x M₀) hV
    (v := x / 2) (by positivity) hH1
  set E2 := {ω : ℕ → Config n | ∃ t : ℕ, t ≤ H ∧ (t : ℕ∞) ≤ τ ω ∧ x / 2 ≤ gnoise n i (-1) t ω}
  have hincl : E ≤ᵐ[chain n c] E2 := by
    filter_upwards [chain_start n c] with ω hω0 (hω : ω ∈ E)
    by_contra hnot
    simp only [E2, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hnot
    have hgate : ∀ s ≤ H, ω s ∈ gateA n i x M₀ := fun s hs =>
      ⟨lt_of_le_of_lt (by exact_mod_cast size_le_maxSize n (ω s) i) (hω s hs).1, (hω s hs).2⟩
    have hS : ∀ t ≤ H, -(∑ r ∈ Finset.range t, ((size n i (ω (r + 1)) : ℝ) - gmean n i (ω r))) < x / 2 :=
      fun t ht => by
        have h := hnot t ht ((lt_tauA_iff n i x M₀ ω t).2 fun s hs => hgate s (hs.trans ht)).le
        simpa [gnoise] using h
    have hpath := phaseA_path n x hn hx (fun r => (size n i (ω r) : ℝ)) (fun r => gmean n i (ω r))
      (fun r => collision n (ω r)) H (fun r => hG n i (ω r)) (by simp only [hω0, hi]; exact hxc) hS
      (fun r hr => by have := (hω r hr.le).2; linarith) H le_rfl
    have hHq : 2 * x ≤ (H : ℝ) * (x ^ 2 / (8 * n)) := by
      calc 2 * x = 16 * n / x * (x ^ 2 / (8 * n)) := by field_simp; ring
        _ ≤ (H : ℝ) * (x ^ 2 / (8 * n)) := mul_le_mul_of_nonneg_right hHge (by positivity)
    have hSH := hS H le_rfl
    have hNH := (hgate H le_rfl).1
    linarith
  have hexp := phaseA_exponent n x hn hx hxn H hHle (by nlinarith)
  calc (chain n c).real E ≤ (chain n c).real E2 := by
        rw [measureReal_def, measureReal_def]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hincl)
    _ ≤ exp (-((x / 2) ^ 2 / (2 * (H * V + 1 * (x / 2) / 3)))) := hnoise
    _ ≤ exp (-(7 * log n)) := exp_le_exp.2 (neg_le_neg hexp)
    _ = ((n : ℝ) ^ 7)⁻¹ := by
        rw [exp_neg, show (7 : ℝ) * log n = ((7 : ℕ) : ℝ) * log n by norm_num, Real.exp_nat_mul,
          exp_log hn]

end ReportFacts.CompletionProof
