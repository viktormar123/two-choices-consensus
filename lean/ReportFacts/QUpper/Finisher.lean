import ReportFacts.QUpper.Gate

/-!
# Eliminating weak labels after the norm gate (monograph Proposition `fin:normfinisher`), `q ≥ 3`

Entry: a state `c₁` in the gate, `(J/n)^{q-1} ≤ 2S`, with maximum `J ≥ m₀`. Put `s₋ = (m₀/n)^{q-1}/8`
(so `S(c₁) ≥ 4s₋`), `B = m₀/4`, `δ = (m₀/n)^{q-1}/16`, and call a label *weak* if it has at most `m₀/16`
holders at entry (absent labels included).

* `weak_range`: while `S ≥ s₋`, a label with fewer than `B` holders has `2x^{q-1} ≤ S` (uses `q ≥ 3`).
* `weak_escape`: a weak label reaches `B` before `S` drops below `s₋` with probability `≤ e^{-3θm₀/16}`.
* `weak_mass`: the weak mass, killed when the region is left, decays in mean by `(1 - δ)` per round.
* `weak_gone`: at time `h`, some weak label is present with probability at most
  `e^{-u/4} + n e^{-3θm₀/16} + n(1-δ)^h`, where `u = ‖N(c₁)‖_q - (n^q s₋)^{1/q}` (norm persistence).
* `finisher`: then at most `⌊16n/m₀⌋` labels remain, and the entropy restart finishes:
  `ℙ(no consensus by h + jb) ≤ e^{-u/4} + n e^{-3θm₀/16} + n(1-δ)^h + 2^{-j}`.
-/

open MeasureTheory ProbabilityTheory Real Finset

namespace ReportFacts.QSample

open ReportFacts.QUpper

variable (n q : ℕ) [NeZero n] [NeZero q]

/-- `s₋ = (m₀/n)^{q-1}/8`. -/
noncomputable def sLow (m₀ : ℝ) : ℝ := (m₀ / n) ^ (q - 1) / 8

omit [NeZero q] in
/-- `∑_k N_k^q = n^q S`. -/
lemma sum_pow_eq (c : Config n) : ∑ k, (size n k c : ℝ) ^ q = (n : ℝ) ^ q * ssum n q c := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  unfold ssum pk
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [div_pow]
  field_simp

omit [NeZero q] in
/-- **The weak range.** If `S ≥ s₋` and `N_k < m₀/4`, then `2(N_k/n)^{q-1} ≤ S`. -/
lemma weak_range (hq : 3 ≤ q) {m₀ : ℝ} (hm₀ : 0 < m₀) (c : Config n) (k : Fin n)
    (hS : sLow n q m₀ ≤ ssum n q c) (hk : (size n k c : ℝ) < m₀ / 4) :
    2 * ((size n k c : ℝ) / n) ^ (q - 1) ≤ ssum n q c := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have h1 : ((size n k c : ℝ) / n) ^ (q - 1) ≤ (m₀ / n) ^ (q - 1) / 4 ^ (q - 1) := by
    rw [← div_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [div_div, div_le_div_iff₀ hn (by positivity)]
    nlinarith
  have h16 : (16 : ℝ) ≤ 4 ^ (q - 1) := by
    calc (16 : ℝ) = 4 ^ 2 := by norm_num
      _ ≤ 4 ^ (q - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (m₀ / n) ^ (q - 1) / 4 ^ (q - 1) ≤ (m₀ / n) ^ (q - 1) / 16 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) h16
  unfold sLow at hS
  linarith

/-- The escape region of one label. -/
def escR (m₀ : ℝ) (k : Fin n) : Set (Config n) :=
  {c | sLow n q m₀ ≤ ssum n q c ∧ (size n k c : ℝ) < m₀ / 4}

/-- **Escape of one weak label.** -/
theorem weak_escape (hq : 3 ≤ q) {m₀ : ℝ} (hm₀ : 0 < m₀) (c₁ : Config n) (k : Fin n) (H : ℕ) :
    (chain n q c₁).real {ω | ∃ t ≤ H, (∀ s < t, ω s ∈ escR n q m₀ k) ∧ m₀ / 4 ≤ size n k (ω t)}
      ≤ exp (log (3 / 2) * (size n k c₁ - m₀ / 4)) := by
  set θ := log (3 / 2 : ℝ)
  have hθ : 0 < θ := log32_pos
  have hcross := GChain.killed_crossing (stepKernel n q) (R := escR n q m₀ k)
    (F := fun _ c => exp (θ * size n k c)) (fun t c => (exp_pos _).le) (fun t c hc => by
      rw [integral_stepKernel]
      exact weak_mgf n q c k (weak_range n q hq hm₀ c k hc.1 hc.2)) c₁ (exp_pos (θ * (m₀ / 4))) H
  rw [← chain_eq] at hcross
  refine le_trans (measureReal_mono fun ω hω => ?_) (hcross.trans (le_of_eq ?_))
  · obtain ⟨t, ht, hR, hB⟩ := hω
    exact ⟨t, ht, hR, exp_le_exp.2 (by nlinarith)⟩
  · rw [← exp_sub]; ring_nf

/-- The weak mass. -/
noncomputable def wmass (W : Finset (Fin n)) (c : Config n) : ℝ := ∑ k ∈ W, (size n k c : ℝ)

/-- The weak region. -/
def wR (m₀ : ℝ) (W : Finset (Fin n)) : Set (Config n) :=
  {c | sLow n q m₀ ≤ ssum n q c ∧ ∀ k ∈ W, (size n k c : ℝ) < m₀ / 4}

/-- `δ = (m₀/n)^{q-1}/16`. -/
noncomputable def wδ (m₀ : ℝ) : ℝ := (m₀ / n) ^ (q - 1) / 16

omit [NeZero q] in
lemma wδ_lt_one {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀n : m₀ ≤ n) : wδ n q m₀ < 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have : (m₀ / n) ^ (q - 1) ≤ 1 := pow_le_one₀ (by positivity) (by rwa [div_le_one hn])
  unfold wδ; linarith

/-- **The killed weak mass decays.** `𝔼[live·W_h] ≤ (1-δ)^h W_0`. -/
theorem weak_mass (hq : 3 ≤ q) {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀n : m₀ ≤ n) (c₁ : Config n)
    (W : Finset (Fin n)) (h : ℕ) :
    ∫ ω, GChain.live (wR n q m₀ W) h ω * wmass n W (ω h) ∂(chain n q c₁)
      ≤ (1 - wδ n q m₀) ^ h * wmass n W c₁ := by
  set δ := wδ n q m₀
  have hδ1 : δ < 1 := wδ_lt_one n q hm₀ hm₀n
  have hδ0 : 0 ≤ δ := by unfold δ wδ; positivity
  have hpos : 0 < 1 - δ := by linarith
  have hW0 : ∀ c, 0 ≤ wmass n W c := fun c => sum_nonneg fun k _ => by positivity
  have hexp := GChain.killed_expect (stepKernel n q) (R := wR n q m₀ W)
    (F := fun t c => wmass n W c / (1 - δ) ^ t) (fun t c => div_nonneg (hW0 c) (by positivity))
    (fun t c hc => by
      rw [integral_stepKernel]
      have hmean : ∫ σ, wmass n W (update n q c σ) ∂(sampleLaw n q) ≤ (1 - δ) * wmass n W c := by
        unfold wmass
        rw [integral_finsetSum _ fun k _ => Integrable.of_finite, mul_sum]
        refine sum_le_sum fun k hk => ?_
        refine (weak_mean n q c k (weak_range n q hq hm₀ c k hc.1 (hc.2 k hk))).trans ?_
        have : δ ≤ ssum n q c / 2 := by
          have := hc.1; unfold sLow at this; unfold δ wδ; linarith
        have hz : (0 : ℝ) ≤ size n k c := by positivity
        nlinarith
      calc ∫ σ, wmass n W (update n q c σ) / (1 - δ) ^ (t + 1) ∂(sampleLaw n q)
          = (∫ σ, wmass n W (update n q c σ) ∂(sampleLaw n q)) / (1 - δ) ^ (t + 1) := integral_div _ _
        _ ≤ (1 - δ) * wmass n W c / (1 - δ) ^ (t + 1) :=
          div_le_div_of_nonneg_right hmean (by positivity)
        _ = wmass n W c / (1 - δ) ^ t := by rw [pow_succ]; field_simp) c₁ h
  rw [← chain_eq] at hexp
  simp only [pow_zero, div_one] at hexp
  have e : ∀ ω : ℕ → Config n, GChain.live (wR n q m₀ W) h ω * wmass n W (ω h)
      = (1 - δ) ^ h * (GChain.live (wR n q m₀ W) h ω * (wmass n W (ω h) / (1 - δ) ^ h)) := fun ω => by
    field_simp
  simp_rw [e]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hexp (by positivity)

/-- Weak labels: at most `m₀/16` holders at entry (absent labels included). -/
noncomputable def weakSet (m₀ : ℝ) (c₁ : Config n) : Finset (Fin n) :=
  univ.filter fun k => (size n k c₁ : ℝ) ≤ m₀ / 16

/-- **All weak labels are gone at time `h`**, except with the stated probability. -/
theorem weak_gone (hq : 3 ≤ q) {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀n : m₀ ≤ n) (c₁ : Config n) (h : ℕ) :
    (chain n q c₁).real {ω | ∃ k ∈ weakSet n m₀ c₁, 0 < size n k (ω h)}
      ≤ exp (-(qnorm n q c₁ - ((n : ℝ) ^ q * sLow n q m₀) ^ (1 / (q : ℝ))) / 4)
        + n * exp (-(3 * log (3 / 2) * m₀ / 16)) + n * (1 - wδ n q m₀) ^ h := by
  classical
  set W := weakSet n m₀ c₁
  set u := qnorm n q c₁ - ((n : ℝ) ^ q * sLow n q m₀) ^ (1 / (q : ℝ))
  set R' := wR n q m₀ W
  set E1 := {ω : ℕ → Config n | ∃ t ≤ h, qnorm n q (ω t) ≤ qnorm n q c₁ - u}
  set E2 := fun k => {ω : ℕ → Config n | ∃ t ≤ h, (∀ s < t, ω s ∈ escR n q m₀ k) ∧ m₀ / 4 ≤ size n k (ω t)}
  set E3 := {ω : ℕ → Config n | 1 ≤ GChain.live R' h ω * wmass n W (ω h)}
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  -- the inclusion
  have hsub : {ω : ℕ → Config n | ∃ k ∈ W, 0 < size n k (ω h)} ⊆ (E1 ∪ ⋃ k ∈ W, E2 k) ∪ E3 := by
    intro ω ⟨k, hkW, hk⟩
    by_cases hex : ∃ s < h, ω s ∉ R'
    · let s := Nat.find hex
      have hs : s < h ∧ ω s ∉ R' := Nat.find_spec hex
      have hbefore : ∀ s' < s, ω s' ∈ R' := fun s' hs' => by
        by_contra hc
        exact Nat.find_min hex hs' ⟨hs'.trans hs.1, hc⟩
      by_cases hlow : ssum n q (ω s) < sLow n q m₀
      · refine Or.inl (Or.inl ⟨s, hs.1.le, ?_⟩)
        simp only [u, sub_sub_cancel]
        unfold qnorm
        rw [sum_pow_eq]
        exact rpow_le_rpow (by have : 0 ≤ ssum n q (ω s) := sum_nonneg fun j _ => pk_nonneg n q _ j; positivity)
          (mul_le_mul_of_nonneg_left hlow.le (by positivity)) (by positivity)
      · have : ¬ ∀ k ∈ W, (size n k (ω s) : ℝ) < m₀ / 4 := fun hall => hs.2 ⟨not_lt.1 hlow, hall⟩
        push Not at this
        obtain ⟨k', hk'W, hk'⟩ := this
        refine Or.inl (Or.inr (Set.mem_biUnion hk'W ⟨s, hs.1.le, fun s' hs' => ?_, hk'⟩))
        exact ⟨(hbefore s' hs').1, (hbefore s' hs').2 k' hk'W⟩
    · push Not at hex
      refine Or.inr ?_
      show 1 ≤ GChain.live R' h ω * wmass n W (ω h)
      rw [GChain.live_eq_one fun s hs => hex s hs, one_mul]
      have h1 : (1 : ℝ) ≤ size n k (ω h) := by exact_mod_cast hk
      exact h1.trans (single_le_sum (f := fun k => (size n k (ω h) : ℝ)) (fun j _ => by positivity) hkW)
  refine (measureReal_mono hsub).trans ?_
  refine (measureReal_union_le _ _).trans ?_
  refine add_le_add ((measureReal_union_le _ _).trans (add_le_add ?_ ?_)) ?_
  · exact norm_crossing n q (by omega) c₁ u h
  · refine (measureReal_biUnion_finset_le W E2).trans ?_
    calc ∑ k ∈ W, (chain n q c₁).real (E2 k)
        ≤ ∑ k ∈ W, exp (-(3 * log (3 / 2) * m₀ / 16)) := sum_le_sum fun k hk => by
          refine (weak_escape n q hq hm₀ c₁ k h).trans (exp_le_exp.2 ?_)
          have := (mem_filter.1 hk).2
          nlinarith [log32_pos]
      _ = #W * exp (-(3 * log (3 / 2) * m₀ / 16)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ n * exp (-(3 * log (3 / 2) * m₀ / 16)) := by
          refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
          have : #W ≤ n := (card_filter_le _ _).trans (by simp)
          exact_mod_cast this
  · have hint := GChain.killed_integrable (stepKernel n q) R' (fun _ c => wmass n W c) c₁ h
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := chain n q c₁)
      (Filter.Eventually.of_forall fun ω => mul_nonneg (GChain.live_mem R' h ω).1
        (sum_nonneg fun k _ => by positivity)) hint 1
    rw [one_mul] at hmk
    refine hmk.trans ((weak_mass n q hq hm₀ hm₀n c₁ W h).trans ?_)
    have hW : wmass n W c₁ ≤ n := by
      unfold wmass
      rw [← TwoChoices.sum_size n c₁]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    have hδ : 0 ≤ 1 - wδ n q m₀ := by linarith [wδ_lt_one n q hm₀ hm₀n]
    rw [mul_comm (n : ℝ)]
    exact mul_le_mul_of_nonneg_left hW (by positivity)

omit [NeZero n] in
/-- At most `⌊16n/m₀⌋` labels hold more than `m₀/16` agents. -/
lemma strong_card (c₁ : Config n) {m₀ : ℝ} (hm₀ : 0 < m₀) :
    #(univ.filter fun k => m₀ / 16 < (size n k c₁ : ℝ)) ≤ ⌊16 * n / m₀⌋₊ := by
  refine Nat.le_floor ?_
  set T := univ.filter fun k => m₀ / 16 < (size n k c₁ : ℝ)
  have h1 : (#T : ℝ) * (m₀ / 16) ≤ n := by
    calc (#T : ℝ) * (m₀ / 16) = ∑ k ∈ T, m₀ / 16 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ T, (size n k c₁ : ℝ) := sum_le_sum fun k hk => (mem_filter.1 hk).2.le
      _ ≤ ∑ k, (size n k c₁ : ℝ) := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
      _ = n := TwoChoices.sum_size n c₁
  rw [le_div_iff₀ hm₀]
  linarith

/-- **The conditional norm-gate finisher** (monograph eq. `fin:normtail`). From any `c₁`, with
`K = ⌊16n/m₀⌋` and `48K^{q-2}·n·log K ≤ b + 1`:
`ℙ(no consensus by h + jb) ≤ e^{-u/4} + n e^{-3θm₀/16} + n(1-δ)^h + 2^{-j}`. -/
theorem finisher (hq : 3 ≤ q) {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀n : m₀ ≤ n) (c₁ : Config n) (h j b : ℕ)
    (hb : 48 * ((⌊16 * n / m₀⌋₊ : ℕ) : ℝ) ^ (q - 2) * n * log (⌊16 * n / m₀⌋₊ : ℕ) ≤ b + 1) :
    (chain n q c₁).real {ω | ∀ k ≤ h + j * b, ¬ TwoChoices.consensus n (ω k)}
      ≤ exp (-(qnorm n q c₁ - ((n : ℝ) ^ q * sLow n q m₀) ^ (1 / (q : ℝ))) / 4)
        + n * exp (-(3 * log (3 / 2) * m₀ / 16)) + n * (1 - wδ n q m₀) ^ h + (1 / 2) ^ j := by
  classical
  set K := ⌊16 * n / m₀⌋₊
  have hrest := GChain.restart_le (stepKernel n q) c₁ (Big := {c | present n c ≤ K})
    (Good := {c | TwoChoices.consensus n c}) (S := {c | present n c ≤ K}) subset_rfl h (j * b)
    (δ := (1 / 2) ^ j) (by positivity) (fun c hc => by
      rw [← chain_eq]
      exact entropy_tail n q (by omega) K b hb j c hc)
  rw [← chain_eq] at hrest
  refine hrest.trans (add_le_add ?_ le_rfl)
  refine (measureReal_mono ?_).trans (weak_gone n q hq hm₀ hm₀n c₁ h)
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  have hωh := hω h le_rfl
  by_contra hnone
  push Not at hnone
  refine hωh ?_
  show present n (ω h) ≤ K
  refine le_trans (card_le_card fun k hk => ?_) (strong_card n c₁ hm₀)
  have hk' := (mem_filter.1 hk).2
  simp only [mem_filter, mem_univ, true_and]
  by_contra hw
  have := hnone k (mem_filter.2 ⟨mem_univ _, not_lt.1 hw⟩)
  omega

end ReportFacts.QSample
