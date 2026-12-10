import ReportFacts.QUpper.LabelMgf
import ReportFacts.QUpper.Killed
import ReportFacts.LargeFinish

/-!
# The maximum-to-norm gate (monograph Proposition `fin:gate`)

`J = maxSize`, `S = ∑_j (N_j/n)^q`. The *gate* is `{(J/n)^{q-1} ≤ 2S}` (the monograph's `D ≥ J^{q-1}/2`).
Outside it the largest label drifts up (`max_mgf`), so `exp(-θ(J - x) + v_x t)` is a supermartingale while
the maximum stays in `[x/2, 2x)` (`gate_step`, θ = log(3/2), `v_x = (x/2)^q/(12n^{q-1})`).

* `gate_stage`: from a maximum in `[x, ∞)`, within `h_x = ⌈x/v_x⌉` rounds the chain enters the gate with
  maximum `≥ x/2`, or reaches maximum `≥ 2x`, except with probability `e^{-θx/2}`.
* `gate_levels`: iterating over the levels `x, 2x, 4x, …` (strong Markov restart, `GChain.restart_le`),
  from maximum `≥ M` the chain enters `{gate, J ≥ M/2}` within `gT j M` rounds except with probability
  `gE j M`, once `2^j M > n/2`.
* `gT_le`, `gE_le`: `gT j M ≤ 2·12·2^q·n^{q-1}/M^{q-1} + 2j` and `gE j M ≤ j e^{-θM/2}`.
-/

open MeasureTheory ProbabilityTheory Real Finset

namespace ReportFacts.QSample

open ReportFacts.QUpper

variable (n q : ℕ) [NeZero n] [NeZero q]

/-- The largest group size. -/
abbrev mx (c : Config n) : ℕ := TwoChoices.maxSize n c

/-- The norm gate `(J/n)^{q-1} ≤ 2S`. -/
def gate : Set (Config n) := {c | ((mx n c : ℝ) / n) ^ (q - 1) ≤ 2 * ssum n q c}

/-- The gate with maximum at least `M/2`. -/
def gateM (M : ℝ) : Set (Config n) := {c | c ∈ gate n q ∧ M / 2 ≤ mx n c}

/-- `v_x = (x/2)^q/(12n^{q-1})`. -/
noncomputable def gv (x : ℝ) : ℝ := (x / 2) ^ q / (12 * (n : ℝ) ^ (q - 1))

/-- The stage length `h_x = ⌈x/v_x⌉`. -/
noncomputable def gh (x : ℝ) : ℕ := ⌈x / gv n q x⌉₊

/-- The stage region. -/
def gR (x : ℝ) : Set (Config n) := {c | c ∉ gate n q ∧ x / 2 ≤ mx n c ∧ (mx n c : ℝ) < 2 * x}

/-- The stage supermartingale. -/
noncomputable def gF (x : ℝ) (t : ℕ) (c : Config n) : ℝ :=
  exp (-log (3 / 2) * ((mx n c : ℝ) - x) + gv n q x * t)

/-- Stage success. -/
def gBig (x : ℝ) : Set (Config n) := {c | (c ∈ gate n q ∧ x / 2 ≤ mx n c) ∨ 2 * x ≤ mx n c}

lemma log32_pos : 0 < log (3 / 2 : ℝ) := log_pos (by norm_num)

lemma log32_le : log (3 / 2 : ℝ) ≤ 2 / 3 := by
  rw [log_le_iff_le_exp (by norm_num)]
  linarith [add_one_le_exp (2 / 3 : ℝ)]

/-- One round of the stage supermartingale. -/
theorem gate_step (x : ℝ) (hx : 0 < x) (t : ℕ) (c : Config n) (hc : c ∈ gR n q x) :
    ∫ z, gF n q x (t + 1) z ∂(stepKernel n q c) ≤ gF n q x t c := by
  obtain ⟨hng, hlo, -⟩ := hc
  rw [integral_stepKernel]
  obtain ⟨k, hk⟩ := TwoChoices.exists_size_eq_maxSize n c
  have hk' : (size n k c : ℝ) = mx n c := by exact_mod_cast hk
  have hS : 2 * ssum n q c ≤ ((size n k c : ℝ) / n) ^ (q - 1) := by
    simp only [gate, Set.mem_setOf_eq, not_le] at hng
    rw [hk']; exact hng.le
  have hm := max_mgf n q c k hS
  set θ := log (3 / 2 : ℝ)
  have hθ : 0 < θ := log32_pos
  set v := gv n q x
  -- `mx(c') ≥ N'_k`
  have hpt : ∀ σ, gF n q x (t + 1) (update n q c σ)
      ≤ exp (θ * x + v * (t + 1)) * exp (-θ * size n k (update n q c σ)) := by
    intro σ
    unfold gF
    rw [← exp_add]
    refine exp_le_exp.2 ?_
    have : (size n k (update n q c σ) : ℝ) ≤ mx n (update n q c σ) := by
      exact_mod_cast TwoChoices.size_le_maxSize n _ k
    push_cast
    nlinarith
  calc ∫ σ, gF n q x (t + 1) (update n q c σ) ∂(sampleLaw n q)
      ≤ ∫ σ, exp (θ * x + v * (t + 1)) * exp (-θ * size n k (update n q c σ)) ∂(sampleLaw n q) :=
        integral_mono Integrable.of_finite Integrable.of_finite hpt
    _ = exp (θ * x + v * (t + 1)) * ∫ σ, exp (-θ * size n k (update n q c σ)) ∂(sampleLaw n q) :=
        integral_const_mul _ _
    _ ≤ exp (θ * x + v * (t + 1)) * exp (-θ * size n k c - size n k c * ((size n k c : ℝ) / n) ^ (q - 1) / 12) :=
        mul_le_mul_of_nonneg_left hm (exp_pos _).le
    _ ≤ gF n q x t c := by
        unfold gF
        rw [← exp_add]
        refine exp_le_exp.2 ?_
        rw [← hk']
        have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
        have hJ : x / 2 ≤ (size n k c : ℝ) := by rw [hk']; exact hlo
        have hv : v ≤ size n k c * ((size n k c : ℝ) / n) ^ (q - 1) / 12 := by
          simp only [v, gv]
          have e : (size n k c : ℝ) * ((size n k c : ℝ) / n) ^ (q - 1) = (size n k c : ℝ) ^ q / (n : ℝ) ^ (q - 1) := by
            obtain ⟨m, hm⟩ : ∃ m, q = m + 1 := ⟨q - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne q)).symm⟩
            rw [hm, Nat.add_sub_cancel, div_pow, pow_succ]
            ring
          rw [e, div_div, mul_comm (12 : ℝ)]
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hJ q) (by positivity)
        nlinarith

/-- **One gate stage.** From a maximum `≥ x`, within `h_x` rounds the chain enters the gate with maximum
`≥ x/2` or reaches maximum `≥ 2x`, except with probability `e^{-θx/2}`. -/
theorem gate_stage (x : ℝ) (hx : 0 < x) (c₀ : Config n) (hc₀ : x ≤ mx n c₀) :
    (chain n q c₀).real {ω | ∀ k ≤ gh n q x, ω k ∉ gBig n q x} ≤ exp (-(log (3 / 2) * x / 2)) := by
  classical
  set θ := log (3 / 2 : ℝ)
  have hθ : 0 < θ := log32_pos
  have hθ2 : θ ≤ 2 / 3 := log32_le
  set ε := exp (θ * x / 2)
  have hcross := GChain.killed_crossing (stepKernel n q) (R := gR n q x) (F := gF n q x)
    (fun t c => (exp_pos _).le) (fun t c hc => gate_step n q x hx t c hc) c₀ (exp_pos (θ * x / 2))
    (gh n q x)
  rw [← chain_eq] at hcross
  have hF0 : gF n q x 0 c₀ ≤ 1 := by
    unfold gF
    rw [← exp_zero]
    refine exp_le_exp.2 ?_
    simp only [CharP.cast_eq_zero, mul_zero, add_zero]
    nlinarith
  have hv0 : 0 ≤ gv n q x := by unfold gv; positivity
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hvh : x ≤ gv n q x * gh n q x := by
    have hvpos : 0 < gv n q x := div_pos (pow_pos (by linarith) _) (by positivity)
    have := Nat.le_ceil (x / gv n q x)
    rw [div_le_iff₀ hvpos] at this
    unfold gh; linarith
  refine le_trans (measureReal_mono fun ω hω => ?_) (hcross.trans ?_)
  · simp only [Set.mem_setOf_eq] at hω ⊢
    by_cases hex : ∃ t ≤ gh n q x, ω t ∉ gR n q x
    · let t := Nat.find hex
      have ht : t ≤ gh n q x ∧ ω t ∉ gR n q x := Nat.find_spec hex
      have hbefore : ∀ s < t, ω s ∈ gR n q x := fun s hs => by
        by_contra h
        exact Nat.find_min hex hs ⟨(le_of_lt hs).trans ht.1, h⟩
      refine ⟨t, ht.1, hbefore, ?_⟩
      have hnb := hω t ht.1
      have hlow : (mx n (ω t) : ℝ) < x / 2 := by
        simp only [gBig, Set.mem_setOf_eq, not_or, not_and, not_le] at hnb
        simp only [gR, Set.mem_setOf_eq, not_and, not_lt] at ht
        by_contra hge
        push Not at hge
        by_cases hg : ω t ∈ gate n q
        · exact absurd (hnb.1 hg) (not_lt.2 hge)
        · exact absurd (ht.2 hg hge) (not_le.2 hnb.2)
      unfold gF
      refine exp_le_exp.2 ?_
      have : 0 ≤ gv n q x * t := by positivity
      nlinarith
    · push Not at hex
      refine ⟨gh n q x, le_rfl, fun s hs => hex s hs.le, ?_⟩
      have hR := hex (gh n q x) le_rfl
      unfold gF
      refine exp_le_exp.2 ?_
      have h2x := hR.2.2
      nlinarith
  · rw [div_le_iff₀ (exp_pos _), ← exp_add]
    calc gF n q x 0 c₀ ≤ 1 := hF0
      _ = exp (-(θ * x / 2) + θ * x / 2) := by rw [neg_add_cancel, exp_zero]

/-- Total stage length over `j` doubling levels from `x`. -/
noncomputable def gT : ℕ → ℝ → ℕ
  | 0, _ => 0
  | j + 1, x => gh n q x + gT j (2 * x)

/-- Total stage failure over `j` doubling levels from `x`. -/
noncomputable def gE : ℕ → ℝ → ℝ
  | 0, _ => 0
  | j + 1, x => exp (-(log (3 / 2) * x / 2)) + gE j (2 * x)

omit [NeZero n] [NeZero q] in
lemma gT_succ (j : ℕ) (x : ℝ) : gT n q (j + 1) x = gh n q x + gT n q j (2 * x) := rfl

lemma gE_succ (j : ℕ) (x : ℝ) : gE (j + 1) x = exp (-(log (3 / 2) * x / 2)) + gE j (2 * x) := rfl

lemma gE_nonneg (j : ℕ) : ∀ x : ℝ, 0 ≤ gE j x := by
  induction j with
  | zero => intro x; rfl
  | succ j ih => intro x; rw [gE_succ]; exact add_nonneg (exp_pos _).le (ih _)

/-- Above `n/2` the maximum alone puts a state in the gate. -/
lemma mem_gate_of_large (c : Config n) (h : (n : ℝ) / 2 < mx n c) : c ∈ gate n q := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  obtain ⟨k, hk⟩ := TwoChoices.exists_size_eq_maxSize n c
  unfold gate
  simp only [Set.mem_setOf_eq]
  have hx : 1 / 2 < (mx n c : ℝ) / n := by rw [lt_div_iff₀ hn]; linarith
  have hk' := pk_le_ssum n q c k
  have hk'' : (size n k c : ℝ) = mx n c := by exact_mod_cast hk
  rw [pk_eq, hk''] at hk'
  have e : ((mx n c : ℝ) / n) ^ q = ((mx n c : ℝ) / n) * ((mx n c : ℝ) / n) ^ (q - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (NeZero.ne q))]
  have : 0 ≤ ((mx n c : ℝ) / n) ^ (q - 1) := by positivity
  nlinarith

/-- **The gate over all levels.** If `2^j x > n/2`, `M ≤ x` and the maximum is `≥ x`, the chain enters
`{gate, J ≥ M/2}` within `gT j x` rounds except with probability `gE j x`. -/
theorem gate_levels (M : ℝ) (hM : 0 < M) (j : ℕ) :
    ∀ x : ℝ, M ≤ x → (n : ℝ) / 2 < 2 ^ j * x → ∀ c₀ : Config n, x ≤ mx n c₀ →
      (chain n q c₀).real {ω | ∀ k ≤ gT n q j x, ω k ∉ gateM n q M} ≤ gE j x := by
  induction j with
  | zero =>
    intro x hMx hjx c₀ hc₀
    simp only [gT, gE]
    have h0 : (chain n q c₀).real {ω | ∀ k ≤ 0, ω k ∉ gateM n q M} = 0 := by
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (chain_start n q c₀))
      simp only [Set.mem_setOf_eq] at hω ⊢
      intro h0
      refine hω 0 le_rfl ?_
      rw [h0]
      simp only [pow_zero, one_mul] at hjx
      exact ⟨mem_gate_of_large n q c₀ (lt_of_lt_of_le hjx hc₀), by linarith⟩
    rw [h0]
  | succ j ih =>
    intro x hMx hjx c₀ hc₀
    have hx : 0 < x := lt_of_lt_of_le hM hMx
    have hjx' : (n : ℝ) / 2 < 2 ^ j * (2 * x) := by rw [pow_succ] at hjx; linarith
    have ih' := ih (2 * x) (by linarith) hjx'
    have hE0 : 0 ≤ gE j (2 * x) := gE_nonneg j _
    by_cases hbig : 2 * x ≤ mx n c₀
    · -- already at the next level
      have hle : gT n q j (2 * x) ≤ gT n q (j + 1) x := by rw [gT_succ]; exact Nat.le_add_left _ _
      have hsub : {ω : ℕ → Config n | ∀ k ≤ gT n q (j + 1) x, ω k ∉ gateM n q M}
          ⊆ {ω | ∀ k ≤ gT n q j (2 * x), ω k ∉ gateM n q M} := by
        intro ω hω
        simp only [Set.mem_setOf_eq] at hω ⊢
        intro k hk
        exact hω k (hk.trans hle)
      refine le_trans (measureReal_mono hsub) ((ih' c₀ hbig).trans ?_)
      rw [gE_succ]; linarith [exp_pos (-(log (3 / 2) * x / 2))]
    · -- one stage, then restart
      have hrest := GChain.restart_le (stepKernel n q) c₀ (Big := gBig n q x) (Good := gateM n q M)
        (S := gBig n q x) subset_rfl (gh n q x) (gT n q j (2 * x)) hE0 (fun c hc => by
          rw [← chain_eq]
          rcases hc with ⟨hg, hlo⟩ | hhi
          · have h0 : (chain n q c).real {ω | ∀ k ≤ gT n q j (2 * x), ω k ∉ gateM n q M} = 0 := by
              rw [measureReal_eq_zero_iff]
              refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (chain_start n q c))
              simp only [Set.mem_setOf_eq] at hω ⊢
              intro h0
              exact hω 0 (Nat.zero_le _) (by rw [h0]; exact ⟨hg, by linarith⟩)
            rw [h0]; exact hE0
          · exact ih' c hhi)
      rw [← chain_eq] at hrest
      rw [gT_succ, gE_succ]
      have hst := gate_stage n q x hx c₀ hc₀
      linarith

/-- `gT j x ≤ 2·12·2^q·n^{q-1}/x^{q-1} + 2j` for `q ≥ 2`. -/
lemma gT_le (hq : 2 ≤ q) (j : ℕ) : ∀ x : ℝ, 0 < x →
    (gT n q j x : ℝ) ≤ 2 * (12 * 2 ^ q * (n : ℝ) ^ (q - 1)) / x ^ (q - 1) + 2 * j := by
  induction j with
  | zero => intro x hx; simp only [gT, CharP.cast_eq_zero, mul_zero, add_zero]; positivity
  | succ j ih =>
    intro x hx
    rw [gT_succ]
    push_cast
    have h1 := ih (2 * x) (by linarith)
    have hgh : (gh n q x : ℝ) ≤ 12 * 2 ^ q * (n : ℝ) ^ (q - 1) / x ^ (q - 1) + 1 := by
      unfold gh
      refine (Nat.ceil_lt_add_one (by unfold gv; positivity)).le.trans (le_of_eq ?_)
      unfold gv
      have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
      obtain ⟨m, hm⟩ : ∃ m, q = m + 1 := ⟨q - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne q)).symm⟩
      rw [hm, Nat.add_sub_cancel, div_pow, pow_succ, pow_succ]
      field_simp
    have h2 : 2 * (12 * 2 ^ q * (n : ℝ) ^ (q - 1)) / (2 * x) ^ (q - 1)
        ≤ 12 * 2 ^ q * (n : ℝ) ^ (q - 1) / x ^ (q - 1) := by
      rw [mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have h2q : (2 : ℝ) ≤ 2 ^ (q - 1) := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (q - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hA : 0 ≤ 12 * 2 ^ q * (n : ℝ) ^ (q - 1) * x ^ (q - 1) := by positivity
      nlinarith
    have e : 2 * (12 * 2 ^ q * (n : ℝ) ^ (q - 1)) / x ^ (q - 1) = 2 * (12 * 2 ^ q * (n : ℝ) ^ (q - 1) / x ^ (q - 1)) := by
      ring
    linarith

/-- `gE j x ≤ j·e^{-θx/2}`. -/
lemma gE_le (j : ℕ) : ∀ x : ℝ, 0 < x → gE j x ≤ j * exp (-(log (3 / 2) * x / 2)) := by
  induction j with
  | zero => intro x _; simp [gE]
  | succ j ih =>
    intro x hx
    rw [gE_succ]
    have h1 := ih (2 * x) (by linarith)
    have h2 : exp (-(log (3 / 2) * (2 * x) / 2)) ≤ exp (-(log (3 / 2) * x / 2)) :=
      exp_le_exp.2 (by nlinarith [log32_pos])
    have hj : (0 : ℝ) ≤ j := by positivity
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 hj]

end ReportFacts.QSample
