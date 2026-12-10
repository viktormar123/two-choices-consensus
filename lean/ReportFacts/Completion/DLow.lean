import ReportFacts.Completion.Statements
import ReportFacts.Restart

/-!
# L3: `D` does not fall below `0.99x` before reaching `1.01x`

Blueprint L3 (`COMPLETION_BLUEPRINT.md`). With the tangent weights `tw = 2·gmean/n`, the collision statistic
satisfies `D_{u+1} - D_u ≥ -(X_{u+1} - X_u)` with `X_t = ∑_{u<t}(wmean_u(tw) - S_{tw}(C_{u+1}))`. Before the first
time `τ` with `D ≥ 1.01x`, the one-round variance of the tangent count is at most `16(1.01x)²/n` (F3(c)), and its
moment generating function satisfies Bernstein's bound (W3 with `s = -1`, `B = 4`). So
`bernstein_maximal_stopped` with `v = 0.01x` gives the bound.

The pointwise tangent inequality F3(a) is reproved here for an arbitrary next configuration (not only for those
of the form `update c σ`): `D(c') - S_{tw(c)}(c') + tconst(c) = ∑_k (N_k(c') - gmean_k(c))²/n ≥ 0`.
-/

open Real MeasureTheory ProbabilityTheory Filter Set

namespace ReportFacts.CompletionProof

open TwoChoices

section

variable (n : ℕ) [NeZero n]

/-- F3(a) for an arbitrary next configuration. -/
lemma dl_tangent_pt (c c' : Config n) : wsum n c' (tw n c) - tconst n c ≤ collision n c' := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  unfold wsum tw tconst collision
  have h1 : ∀ k, 2 * gmean n k c / n * (size n k c' : ℝ) = (2 * gmean n k c * size n k c') / n :=
    fun k => by ring
  simp_rw [h1]
  rw [← Finset.sum_div, ← sub_div, div_le_div_iff_of_pos_right hn, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  nlinarith [sq_nonneg ((size n k c' : ℝ) - gmean n k c)]

omit [NeZero n] in
lemma dl_collision_le (c : Config n) : collision n c ≤ n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [collision]
  have hn : (0 : ℝ) < n := by exact_mod_cast h
  unfold collision
  rw [div_le_iff₀ hn]
  calc ∑ k, (size n k c : ℝ) ^ 2 ≤ ∑ k, (size n k c : ℝ) * n := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast size_le n k c) (Nat.cast_nonneg _)
    _ = n * n := by rw [← Finset.sum_mul, sum_size n c]

/-- One increment of the noise. -/
noncomputable def dlF (a b : Config n) : ℝ := wmean n a (tw n a) - wsum n b (tw n a)

/-- The noise process `X_t = ∑_{u<t}(wmean_u(tw) - S_{tw}(C_{u+1}))`. -/
noncomputable def dlX (t : ℕ) (ω : ℕ → Config n) : ℝ :=
  ∑ r ∈ Finset.range t, dlF n (ω r) (ω (r + 1))

omit [NeZero n] in
lemma dlX_adapted (t : ℕ) : Measurable[hist n t] (dlX n t) := by
  unfold dlX
  refine Finset.measurable_sum (Finset.range t) fun r hr => ?_
  have hr := Finset.mem_range.1 hr
  have hp : Measurable[hist n t] fun ω : ℕ → Config n => (ω r, ω (r + 1)) :=
    (coord_meas_le n hr.le).prodMk (coord_meas_le n (by omega : r + 1 ≤ t))
  have hF : Measurable fun p : Config n × Config n => dlF n p.1 p.2 := Measurable.of_discrete
  have h := hF.comp hp
  rw [Function.comp_def] at h
  exact h

/-- The first time with `D ≥ 1.01x` (`⊤` if none). -/
noncomputable def dlTau (x : ℝ) (ω : ℕ → Config n) : ℕ∞ := by
  classical
  exact if h : ∃ t, 1.01 * x ≤ collision n (ω t) then (Nat.find h : ℕ∞) else ⊤

omit [NeZero n] in
lemma lt_dlTau_iff (x : ℝ) (ω : ℕ → Config n) (t : ℕ) :
    (t : ℕ∞) < dlTau n x ω ↔ ∀ s ≤ t, ¬ 1.01 * x ≤ collision n (ω s) := by
  classical
  unfold dlTau
  split_ifs with h
  · rw [ENat.natCast_lt_natCast, Nat.lt_find_iff]
  · push Not at h
    exact ⟨fun _ s _ => not_le.2 (h s), fun _ => ENat.natCast_lt_top t⟩

omit [NeZero n] in
lemma le_dlTau_of (x : ℝ) (ω : ℕ → Config n) (t : ℕ)
    (h : ∀ s < t, collision n (ω s) < 1.01 * x) : (t : ℕ∞) ≤ dlTau n x ω := by
  classical
  unfold dlTau
  split_ifs with hh
  · rw [ENat.natCast_le_natCast, Nat.le_find_iff]
    intro s hs
    exact not_le.2 (h s hs)
  · exact le_top

omit [NeZero n] in
lemma dlTau_adapted (x : ℝ) (t : ℕ) :
    MeasurableSet[hist n t] {ω | (t : ℕ∞) < dlTau n x ω} := by
  have hset : {ω | (t : ℕ∞) < dlTau n x ω}
      = ⋂ s, ⋂ (_ : s ≤ t), {ω | ω s ∈ {c | ¬ 1.01 * x ≤ collision n c}} := by
    ext ω; simp only [mem_ofPred_eq, lt_dlTau_iff, mem_iInter]
  rw [hset]
  exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun hs => coord_mem_adapted_le n _ hs

/-- Pathwise: `X_t ≥ D_0 - D_t`. -/
lemma dlX_ge (hT : Tangent_stmt) (ω : ℕ → Config n) (t : ℕ) :
    collision n (ω 0) - collision n (ω t) ≤ dlX n t ω := by
  induction t with
  | zero => simp [dlX]
  | succ t ih =>
    have hs : dlX n (t + 1) ω = dlX n t ω + dlF n (ω t) (ω (t + 1)) := by
      simp only [dlX, Finset.sum_range_succ]
    have h1 := dl_tangent_pt n (ω t) (ω (t + 1))
    have h2 := (hT n (ω t)).2.1
    rw [hs]
    unfold dlF
    linarith

/-- **L3, explicit form.** -/
theorem dlow_explicit (hW3 : WeightedMgf_stmt) (hT : Tangent_stmt) (c : Config n) {x : ℝ} (hx : 0 < x)
    (hxD : x ≤ collision n c) {H : ℕ} (hH : 1 ≤ H) :
    (chain n c).real {ω | ∃ t ≤ H,
        collision n (ω t) < 0.99 * x ∧ ∀ s < t, collision n (ω s) < 1.01 * x}
      ≤ exp (-((0.01 * x) ^ 2 / (2 * (H * (16 * (1.01 * x) ^ 2 / n) + 8 * (0.01 * x) / 3)))) := by
  set μ := chain n c
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  set τ := dlTau n x
  set Bd : ℝ := ∑ p : Config n × Config n, |dlF n p.1 p.2|
  have hV0 : 0 < 16 * (1.01 * x) ^ 2 / n := by positivity
  have hinc : ∀ t ω, dlX n (t + 1) ω - dlX n t ω = dlF n (ω t) (ω (t + 1)) := fun t ω => by
    simp only [dlX, Finset.sum_range_succ]; ring
  have hB := bernstein_maximal_stopped (μ := μ) (𝒢 := hist n) (M := 8) (V := 16 * (1.01 * x) ^ 2 / n)
    (B := Bd) (by norm_num) hV0 (dlX n) (fun t => (dlX_adapted n t).stronglyMeasurable)
    (fun ω => by simp [dlX]) ?_ τ (dlTau_adapted n x) ?_ (v := 0.01 * x) (by positivity) hH
  rotate_left
  · intro t ω
    rw [hinc]
    have h1 : dlF n (ω t) (ω (t + 1)) ≤ |dlF n (ω t) (ω (t + 1))| := le_abs_self _
    have h2 := Finset.single_le_sum (f := fun p : Config n × Config n => |dlF n p.1 p.2|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ (ω t, ω (t + 1)))
    simp only at h2
    exact h1.trans h2
  · intro t l hl hl3
    have hfun : (fun ω : ℕ → Config n => exp (l * (dlX n (t + 1) ω - dlX n t ω)))
        = fun ω => (fun a b : Config n => exp (l * dlF n a b)) (ω t) (ω (t + 1)) := by
      funext ω; rw [hinc]
    rw [hfun]
    filter_upwards [chain_condExp_pair n c (fun a b : Config n => exp (l * dlF n a b)) t] with ω hω hτω
    rw [hω]
    have hT' := hT n (ω t)
    have hmgf := hW3 n (ω t) (tw n (ω t)) 4 hT'.2.2.2 l (-1) hl (by linarith) (by norm_num)
    have heq : (fun σ => exp (l * dlF n (ω t) (update n (ω t) σ)))
        = fun σ => exp (l * (-1 * (wsum n (update n (ω t) σ) (tw n (ω t)) - wmean n (ω t) (tw n (ω t))))) := by
      funext σ; unfold dlF; ring_nf
    rw [heq]
    refine hmgf.trans (exp_le_exp.2 ?_)
    rw [show (2 * (4 : ℝ)) = 8 by norm_num]
    refine mul_le_mul_of_nonneg_right ?_ (bernsteinG_nonneg hl3)
    have hlt := (lt_dlTau_iff n x ω t).1 hτω t le_rfl
    have hD0 := collision_nonneg n (ω t)
    have hDx : collision n (ω t) < 1.01 * x := lt_of_not_ge hlt
    refine hT'.2.2.1.trans ?_
    rw [div_le_div_iff_of_pos_right hn]
    have : collision n (ω t) ^ 2 ≤ (1.01 * x) ^ 2 := pow_le_pow_left₀ hD0 hDx.le 2
    linarith
  refine le_trans ?_ hB
  rw [measureReal_def, measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [chain_start n c] with ω hω0 hω
  obtain ⟨t, htH, hlow, hbefore⟩ := hω
  refine ⟨t, htH, le_dlTau_of n x ω t hbefore, ?_⟩
  have := dlX_ge n hT ω t
  rw [hω0] at this
  show 0.01 * x ≤ dlX n t ω
  linarith

end

/-- The arithmetic of the exponent. -/
lemma dl_exponent {A x L N : ℝ} (hA : 0 < A) (hx : 0 < x) (hL : 1 ≤ L) (hN : 0 < N) (hxN : x ≤ N)
    (hC : 2310000 * (A + 1) * L ^ 2 ≤ x) {H : ℝ} (hH0 : 0 ≤ H) (hH : H ≤ A * N * L / x + 1) :
    7 * L ≤ (0.01 * x) ^ 2 / (2 * (H * (16 * (1.01 * x) ^ 2 / N) + 8 * (0.01 * x) / 3)) := by
  have hV : 16 * (1.01 * x) ^ 2 / N = 16.3216 * x * (x / N) := by field_simp; ring
  have hxN' : x / N ≤ 1 := (div_le_one hN).2 hxN
  have hxN0 : 0 ≤ x / N := by positivity
  have hHV : H * (16 * (1.01 * x) ^ 2 / N) ≤ 16.3216 * x * (A * L + 1) := by
    rw [hV]
    calc H * (16.3216 * x * (x / N)) ≤ (A * N * L / x + 1) * (16.3216 * x * (x / N)) :=
          mul_le_mul_of_nonneg_right hH (by positivity)
      _ = 16.3216 * x * (A * L) + 16.3216 * x * (x / N) := by field_simp
      _ ≤ 16.3216 * x * (A * L) + 16.3216 * x * 1 := by gcongr
      _ = 16.3216 * x * (A * L + 1) := by ring
  have hden_pos : 0 < 2 * (H * (16 * (1.01 * x) ^ 2 / N) + 8 * (0.01 * x) / 3) := by
    have : 0 ≤ H * (16 * (1.01 * x) ^ 2 / N) := by positivity
    have : 0 < 8 * (0.01 * x) / 3 := by positivity
    linarith
  rw [le_div_iff₀ hden_pos]
  have hden : 2 * (H * (16 * (1.01 * x) ^ 2 / N) + 8 * (0.01 * x) / 3) ≤ 33 * (A + 1) * L * x := by
    have hAL : A * L + 1 ≤ (A + 1) * L := by nlinarith
    have : 16.3216 * x * (A * L + 1) ≤ 16.3216 * x * ((A + 1) * L) := by gcongr
    nlinarith
  have hL0 : 0 ≤ 7 * L := by linarith
  calc 7 * L * (2 * (H * (16 * (1.01 * x) ^ 2 / N) + 8 * (0.01 * x) / 3))
      ≤ 7 * L * (33 * (A + 1) * L * x) := mul_le_mul_of_nonneg_left hden hL0
    _ = (231 * (A + 1) * L ^ 2) * x := by ring
    _ ≤ (0.0001 * x) * x := by
        refine mul_le_mul_of_nonneg_right ?_ hx.le
        linarith
    _ = (0.01 * x) ^ 2 := by ring

/-- **L3.** -/
theorem dLow_of_proved : DLow_of_stmt := by
  intro hW3 hT A hA
  refine ⟨2310000 * (A + 1), by positivity, 3, ?_⟩
  intro n hn3 _ x hCx c hxD
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hL : 1 ≤ log n := by
    rw [le_log_iff_exp_le hn]
    have := Real.exp_one_lt_d9
    linarith
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hCx
  have hxN : x ≤ n := hxD.trans (dl_collision_le n c)
  set T := ⌈A * n * log n / x⌉₊
  have hpos : 0 < A * n * log n / x := by positivity
  have hT1 : 1 ≤ T := Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 hpos))
  refine (dlow_explicit n hW3 hT c hx hxD hT1).trans ?_
  have hTle : (T : ℝ) ≤ A * n * log n / x + 1 := (Nat.ceil_lt_add_one hpos.le).le
  have hexp := dl_exponent hA hx hL hn hxN (by linarith) (Nat.cast_nonneg T) hTle
  calc exp (-((0.01 * x) ^ 2 / (2 * (T * (16 * (1.01 * x) ^ 2 / n) + 8 * (0.01 * x) / 3))))
      ≤ exp (-(7 * log n)) := exp_le_exp.2 (neg_le_neg hexp)
    _ = ((n : ℝ) ^ 7)⁻¹ := by
        rw [exp_neg, show (7 : ℝ) * log n = (7 : ℕ) * log n by norm_num, exp_nat_mul, exp_log hn]

end ReportFacts.CompletionProof
