import ReportFacts.Completion.Statements

/-!
# Helpers for L4 (`Vanish.lean`) and L5 (`BigGroup.lean`)

* `exitT S`: the first exit time from a set of configurations, as an `ℕ∞`-valued stopping time;
* `gate S t`: the indicator that the chain stayed in `S` up to time `t`;
* `size_telescope`: `N_t = N_0 + ∑_{r<t}(N_{r+1} - m_r) + ∑_{r<t}(m_r - N_r)`;
* small facts about `log n` and `n^{-k}`.
-/

open Real MeasureTheory ProbabilityTheory Filter Set

namespace ReportFacts.CompletionProof.L45

open TwoChoices

variable {n : ℕ}

/-- The first time the path is outside `S` (`⊤` if never). -/
noncomputable def exitT (S : Set (Config n)) (ω : ℕ → Config n) : ℕ∞ := by
  classical
  exact if h : ∃ t, ω t ∉ S then (Nat.find h : ℕ∞) else ⊤

lemma lt_exitT_iff (S : Set (Config n)) (ω : ℕ → Config n) (t : ℕ) :
    (t : ℕ∞) < exitT S ω ↔ ∀ s ≤ t, ω s ∈ S := by
  classical
  unfold exitT
  split_ifs with h
  · rw [ENat.natCast_lt_natCast, Nat.lt_find_iff]
    simp
  · push Not at h
    exact ⟨fun _ s _ => h s, fun _ => ENat.natCast_lt_top t⟩

lemma le_exitT_of (S : Set (Config n)) (ω : ℕ → Config n) (t : ℕ) (h : ∀ r < t, ω r ∈ S) :
    (t : ℕ∞) ≤ exitT S ω := by
  rcases t with _ | k
  · simp
  · have hk : (k : ℕ∞) < exitT S ω := (lt_exitT_iff S ω k).2 fun s hs => h s (by omega)
    have := Order.add_one_le_of_lt hk
    simpa using this

lemma exitT_adapted (S : Set (Config n)) (t : ℕ) :
    MeasurableSet[hist n t] {ω | (t : ℕ∞) < exitT S ω} := by
  have hset : {ω | (t : ℕ∞) < exitT S ω} = ⋂ s, ⋂ (_ : s ≤ t), {ω : ℕ → Config n | ω s ∈ S} := by
    ext ω; simp [lt_exitT_iff]
  rw [hset]
  exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun hs => coord_mem_adapted_le n _ hs

/-- `𝟙{C_s ∈ S for all s ≤ t}`. -/
noncomputable def gate (S : Set (Config n)) (t : ℕ) (ω : ℕ → Config n) : ℝ := by
  classical
  exact if ∀ s ≤ t, ω s ∈ S then 1 else 0

lemma gate_adapted (S : Set (Config n)) (t : ℕ) : StronglyMeasurable[hist n t] (gate S t) := by
  classical
  have hset : MeasurableSet[hist n t] {ω : ℕ → Config n | ∀ s ≤ t, ω s ∈ S} := by
    have := exitT_adapted S t
    simpa [lt_exitT_iff] using this
  have : Measurable[hist n t] (gate S t) := by
    unfold gate
    exact Measurable.ite hset measurable_const measurable_const
  exact this.stronglyMeasurable

lemma gate_abs_le (S : Set (Config n)) (t : ℕ) (ω : ℕ → Config n) : |gate S t ω| ≤ 1 := by
  unfold gate; split_ifs <;> simp

lemma gate_nonneg (S : Set (Config n)) (t : ℕ) (ω : ℕ → Config n) : 0 ≤ gate S t ω := by
  unfold gate; split_ifs <;> simp

lemma gate_succ_le (S : Set (Config n)) (t : ℕ) (ω : ℕ → Config n) : gate S (t + 1) ω ≤ gate S t ω := by
  unfold gate
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (fun s hs => h1 s (by omega)) h2
  · norm_num
  · exact le_rfl

lemma gate_eq_one {S : Set (Config n)} {t : ℕ} {ω : ℕ → Config n} (h : ∀ s ≤ t, ω s ∈ S) :
    gate S t ω = 1 := by
  unfold gate; simpa using h

lemma mem_of_gate_ne_zero {S : Set (Config n)} {t : ℕ} {ω : ℕ → Config n} (h : gate S t ω ≠ 0) :
    ω t ∈ S := by
  unfold gate at h
  split_ifs at h with h'
  · exact h' t le_rfl
  · exact absurd rfl h

/-- Telescoping of a group count into noise and drift. -/
lemma size_telescope [NeZero n] (i : Fin n) (ω : ℕ → Config n) (t : ℕ) :
    (size n i (ω t) : ℝ) = size n i (ω 0)
      + ∑ r ∈ Finset.range t, ((size n i (ω (r + 1)) : ℝ) - gmean n i (ω r))
      + ∑ r ∈ Finset.range t, (gmean n i (ω r) - size n i (ω r)) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith

/-- The drift of a group count: `m_i - N_i = N_i (N_i - D)/n`. -/
lemma drift_eq [NeZero n] (hG : GmeanEq_stmt) (i : Fin n) (c : Config n) :
    gmean n i c - size n i c = (size n i c : ℝ) * ((size n i c : ℝ) - collision n c) / n := by
  rw [hG n i c]; ring

lemma one_le_log_of {m : ℕ} (hm : 3 ≤ m) : (1 : ℝ) ≤ log m := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have : (3 : ℝ) ≤ m := by exact_mod_cast hm
  linarith [Real.exp_one_lt_d9]

lemma exp_neg_mul_log {m : ℕ} (hm : 1 ≤ m) (k : ℕ) : exp (-(k * log m)) = ((m : ℝ) ^ k)⁻¹ := by
  rw [exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]

lemma collision_le_n [NeZero n] (c : Config n) : collision n c ≤ n :=
  collision_le_of_lt fun i => by exact_mod_cast size_le n i c

lemma chain_ne_start_null [NeZero n] (c : Config n) :
    (chain n c).real {ω | ω 0 ≠ c} = 0 := by
  have h : (chain n c) {ω | ω 0 ≠ c} = 0 := ae_iff.1 (chain_start n c)
  rw [measureReal_def, h, ENNReal.toReal_zero]

/-- `exp(-a/b) ≤ exp(-L)` from `L·b ≤ a`. -/
lemma exp_neg_div_le {a b L : ℝ} (hb : 0 < b) (h : L * b ≤ a) : exp (-(a / b)) ≤ exp (-L) := by
  apply exp_le_exp.2
  have : L ≤ a / b := (le_div_iff₀ hb).2 h
  linarith

end ReportFacts.CompletionProof.L45
