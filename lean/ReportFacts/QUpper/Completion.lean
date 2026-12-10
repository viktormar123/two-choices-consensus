import ReportFacts.QUpper.Finisher

/-!
# Completion for the q-sample chain, `q ≥ 3` (monograph `fin:gate` + `fin:normfinisher`)

* `gate_margin`: in the gate with maximum `≥ m₀`, the norm margin of the finisher is `≥ (4^{1/q}-1)m₀/8`.
* `completion_bound`: from maximum `≥ 2m₀`, the gate (`gate_levels`) then the finisher (`finisher`), joined by
  a restart at the gate entry.
-/

open MeasureTheory ProbabilityTheory Real Finset

namespace ReportFacts.QSample

open ReportFacts.QUpper

variable (n q : ℕ) [NeZero n] [NeZero q]

/-- **Norm margin at the gate.** If `c` is in the gate with maximum `≥ m₀ ≤ n`, then
`‖N(c)‖_q - (n^q s₋)^{1/q} ≥ (4^{1/q} - 1)·m₀/8`. -/
lemma gate_margin {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀n : m₀ ≤ n) (c : Config n) (hc : c ∈ gateM n q (2 * m₀)) :
    ((4 : ℝ) ^ (1 / (q : ℝ)) - 1) * (m₀ / 8)
      ≤ qnorm n q c - ((n : ℝ) ^ q * sLow n q m₀) ^ (1 / (q : ℝ)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  obtain ⟨hg, hmx⟩ := hc
  have hmx' : m₀ ≤ mx n c := by linarith
  -- `S(c) ≥ 4 s₋`
  have hS : 4 * sLow n q m₀ ≤ ssum n q c := by
    have h1 : (m₀ / n) ^ (q - 1) ≤ ((mx n c : ℝ) / n) ^ (q - 1) :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hmx' hn.le) _
    have h2 : ((mx n c : ℝ) / n) ^ (q - 1) ≤ 2 * ssum n q c := hg
    unfold sLow; linarith
  set A := (n : ℝ) ^ q * sLow n q m₀
  have hA0 : 0 ≤ A := by unfold A sLow; positivity
  have hnorm : (4 : ℝ) ^ (1 / (q : ℝ)) * A ^ (1 / (q : ℝ)) ≤ qnorm n q c := by
    rw [← mul_rpow (by norm_num) hA0]
    unfold qnorm
    rw [sum_pow_eq]
    refine rpow_le_rpow (by positivity) ?_ (by positivity)
    have : (0 : ℝ) ≤ (n : ℝ) ^ q := by positivity
    unfold A; nlinarith
  -- `A^{1/q} ≥ m₀/8`
  have hAm : m₀ / 8 ≤ A ^ (1 / (q : ℝ)) := by
    have hpow : (m₀ / 8) ^ q ≤ A := by
      obtain ⟨m, hm⟩ : ∃ m, q = m + 1 := ⟨q - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne q)).symm⟩
      unfold A sLow
      rw [hm, Nat.add_sub_cancel, div_pow, div_pow, pow_succ, pow_succ]
      have h8 : (8 : ℝ) ≤ 8 ^ m * 8 := le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num))
      have hmm : m₀ ^ m ≤ (n : ℝ) ^ m := pow_le_pow_left₀ hm₀.le hm₀n m
      rw [div_le_iff₀ (by positivity)]
      have e : (n : ℝ) ^ (m + 1) * (m₀ ^ m / n ^ m / 8) = n * m₀ ^ m / 8 := by
        rw [pow_succ]; field_simp
      rw [e]
      have : m₀ ^ m * m₀ * 8 ≤ m₀ ^ m * n * (8 ^ m * 8) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hm₀n (by positivity)) h8 (by norm_num) (by positivity)
      nlinarith [pow_nonneg hm₀.le m]
    calc m₀ / 8 = ((m₀ / 8) ^ q) ^ (1 / (q : ℝ)) := by
          rw [one_div, pow_rpow_inv_natCast (by positivity) (NeZero.ne q)]
      _ ≤ A ^ (1 / (q : ℝ)) := rpow_le_rpow (by positivity) hpow (by positivity)
  have h41 : 1 ≤ (4 : ℝ) ^ (1 / (q : ℝ)) := one_le_rpow (by norm_num) (by positivity)
  nlinarith

/-- **Completion bound.** From maximum `≥ 2m₀` (with `n/2 < 2^j·2m₀`), with `K = ⌊16n/m₀⌋` and
`48K^{q-2}n log K ≤ b + 1`, the chain fails to reach consensus by `gT j (2m₀) + h + Jb` with probability
at most `gE j (2m₀) + e^{-(4^{1/q}-1)m₀/32} + n e^{-3θm₀/16} + n(1-δ)^h + 2^{-J}`. -/
theorem completion_bound (hq : 3 ≤ q) {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀n : m₀ ≤ n) (j : ℕ)
    (hj : (n : ℝ) / 2 < 2 ^ j * (2 * m₀)) (c₀ : Config n) (hc₀ : 2 * m₀ ≤ mx n c₀) (h J b : ℕ)
    (hb : 48 * ((⌊16 * n / m₀⌋₊ : ℕ) : ℝ) ^ (q - 2) * n * log (⌊16 * n / m₀⌋₊ : ℕ) ≤ b + 1) :
    (chain n q c₀).real {ω | ∀ k ≤ gT n q j (2 * m₀) + (h + J * b), ¬ TwoChoices.consensus n (ω k)}
      ≤ gE j (2 * m₀) + (exp (-(((4 : ℝ) ^ (1 / (q : ℝ)) - 1) * (m₀ / 8)) / 4)
        + n * exp (-(3 * log (3 / 2) * m₀ / 16)) + n * (1 - wδ n q m₀) ^ h + (1 / 2) ^ J) := by
  have hrest := GChain.restart_le (stepKernel n q) c₀ (Big := gateM n q (2 * m₀))
    (Good := {c | TwoChoices.consensus n c}) (S := gateM n q (2 * m₀)) subset_rfl (gT n q j (2 * m₀))
    (h + J * b) (δ := exp (-(((4 : ℝ) ^ (1 / (q : ℝ)) - 1) * (m₀ / 8)) / 4)
        + n * exp (-(3 * log (3 / 2) * m₀ / 16)) + n * (1 - wδ n q m₀) ^ h + (1 / 2) ^ J)
    (by have := wδ_lt_one n q hm₀ hm₀n; have : 0 ≤ 1 - wδ n q m₀ := by linarith
        positivity) (fun c hc => by
      rw [← chain_eq]
      refine (finisher n q hq hm₀ hm₀n c h J b hb).trans ?_
      have hmar := gate_margin n q hm₀ hm₀n c hc
      gcongr)
  rw [← chain_eq] at hrest
  refine le_trans ?_ (hrest.trans (add_le_add (gate_levels n q (2 * m₀) (by linarith) j (2 * m₀) le_rfl hj c₀ hc₀) le_rfl))
  exact le_of_eq (by congr 1)

/-- The constant of the time budget: `88·2^q + 288·32^q`. -/
noncomputable def cT : ℝ := 88 * 2 ^ q + 288 * 32 ^ q

/-- The threshold for `log n`: `max(4, 192/(4^{1/q}-1), 2cT/ε)`. -/
noncomputable def cL (ε : ℝ) : ℝ := max 4 (max (192 / ((4 : ℝ) ^ (1 / (q : ℝ)) - 1)) (2 * cT q / ε))

lemma log32_ge : (1 / 3 : ℝ) ≤ log (3 / 2) := by
  have := one_sub_inv_le_log_of_pos (x := (3 / 2 : ℝ)) (by norm_num)
  norm_num at this ⊢; linarith

lemma exp_neg_three_log : exp (-(3 * log n)) = ((n : ℝ) ^ 3)⁻¹ := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  rw [exp_neg, show (3 : ℝ) * log n = ((3 : ℕ) : ℝ) * log n by norm_num, exp_nat_mul, exp_log hn]

set_option maxHeartbeats 2000000 in
/-- **Explicit completion.** For `q ≥ 3`, `log n ≥ cL ε`, `18(log n)^{q-1} ≤ εn`, `(log n)^5 ≤ n` and `n ≥ 5`:
from any start with maximum `≥ (log n)^5`, no consensus by time `ε(n/log n)^{q-1}` has probability `≤ n^{-2}`. -/
theorem completion_explicit (hq : 3 ≤ q) {ε : ℝ} (hε : 0 < ε) (hℓ : cL q ε ≤ log n)
    (hn1 : 18 * log n ^ (q - 1) ≤ ε * n) (hn2 : log n ^ 5 ≤ n) (hn5 : 5 ≤ n) (c₀ : Config n)
    (hc₀ : log n ^ 5 ≤ mx n c₀) :
    (chain n q c₀).real {ω | ∀ k : ℕ, (k : ℝ) ≤ ε * (n / log n) ^ (q - 1) → ¬ TwoChoices.consensus n (ω k)}
      ≤ ((n : ℝ) ^ 2)⁻¹ := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  set ℓ := log n with hℓdef
  have hℓ4 : 4 ≤ ℓ := le_trans (le_max_left _ _) hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hc4 : 0 < (4 : ℝ) ^ (1 / (q : ℝ)) - 1 := by
    have : 1 < (4 : ℝ) ^ (1 / (q : ℝ)) :=
      one_lt_rpow (by norm_num) (by have : (0 : ℝ) < q := (by exact_mod_cast Nat.pos_of_neZero q); positivity)
    linarith
  have hℓc : 192 / ((4 : ℝ) ^ (1 / (q : ℝ)) - 1) ≤ ℓ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hℓ
  have hℓε : 2 * cT q / ε ≤ ℓ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hℓ
  have hexpℓ : exp ℓ = n := exp_log hn
  set p := q - 1 with hp
  have hp2 : 2 ≤ p := by omega
  have hqp : q = p + 1 := by omega
  have hq2 : q - 2 = p - 1 := by omega
  -- parameters
  set m₀ : ℝ := ℓ ^ 5 / 2 with hm₀def
  have hM : 2 * m₀ = ℓ ^ 5 := by rw [hm₀def]; ring
  have hℓ5 : (1024 : ℝ) ≤ ℓ ^ 5 := by
    calc (1024 : ℝ) = 4 ^ 5 := by norm_num
      _ ≤ ℓ ^ 5 := pow_le_pow_left₀ (by norm_num) hℓ4 5
  have hm₀ : 0 < m₀ := by rw [hm₀def]; positivity
  have hm₀n : m₀ ≤ n := by rw [hm₀def]; linarith
  set Y : ℝ := ((n : ℝ) / ℓ ^ 5) ^ p with hYdef
  have hY0 : 0 ≤ Y := by positivity
  -- the norm-finisher rate
  set δ := wδ n q m₀ with hδdef
  have hδY : δ * (16 * 2 ^ p * Y) = 1 := by
    rw [hδdef, wδ, hYdef, ← hp]
    have : (m₀ / n) ^ p / 16 * (16 * 2 ^ p * ((n : ℝ) / ℓ ^ 5) ^ p) = (m₀ / n * 2 * (n / ℓ ^ 5)) ^ p := by
      rw [mul_pow, mul_pow]; ring
    rw [this, show m₀ / n * 2 * (n / ℓ ^ 5) = 1 by rw [hm₀def]; field_simp, one_pow]
  have hδ0 : 0 < δ := by rw [hδdef, wδ]; positivity
  set h : ℕ := ⌈4 * ℓ / δ⌉₊ with hhdef
  have hh1 : 4 * ℓ ≤ δ * h := by
    have := Nat.le_ceil (4 * ℓ / δ); rw [← hhdef] at this
    rw [div_le_iff₀ hδ0] at this; linarith
  have hh2 : (h : ℝ) ≤ 64 * 2 ^ p * ℓ * Y + 1 := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * ℓ / δ)).le; rw [← hhdef] at this
    have e : 4 * ℓ / δ = 64 * 2 ^ p * ℓ * Y := by
      rw [div_eq_iff hδ0.ne']; linear_combination (-(4 * ℓ)) * hδY
    linarith
  -- the entropy restart
  set K : ℕ := ⌊16 * n / m₀⌋₊ with hKdef
  have hK1 : (K : ℝ) ≤ 32 * n / ℓ ^ 5 := by
    have := Nat.floor_le (by positivity : 0 ≤ 16 * (n : ℝ) / m₀); rw [← hKdef] at this
    refine this.trans (le_of_eq ?_); rw [hm₀def]; field_simp; ring
  have hKn : (K : ℝ) ≤ n := hK1.trans (by rw [div_le_iff₀ (by positivity)]; nlinarith)
  have hlogK : log K ≤ ℓ := by
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · rw [h0]; simp; linarith
    · exact log_le_log (by exact_mod_cast h0) hKn
  have hlogK0 : 0 ≤ log K := log_natCast_nonneg K
  have hKpow : (K : ℝ) ^ (q - 2) * n ≤ 32 ^ (p - 1) * Y * ℓ ^ 5 := by
    rw [hq2]
    have h1 : (K : ℝ) ^ (p - 1) ≤ (32 * n / ℓ ^ 5) ^ (p - 1) := pow_le_pow_left₀ (by positivity) hK1 _
    have h2 : (32 * (n : ℝ) / ℓ ^ 5) ^ (p - 1) * n = 32 ^ (p - 1) * Y * ℓ ^ 5 := by
      rw [hYdef, mul_div_assoc, mul_pow]
      obtain ⟨r, hr⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
      rw [hr, Nat.add_sub_cancel]
      have e5 : ℓ ^ 5 * ((n : ℝ) / ℓ ^ 5) = n := by field_simp
      rw [pow_succ]
      linear_combination (-(32 ^ r * ((n : ℝ) / ℓ ^ 5) ^ r)) * e5
    calc (K : ℝ) ^ (p - 1) * n ≤ (32 * n / ℓ ^ 5) ^ (p - 1) * n := mul_le_mul_of_nonneg_right h1 hn.le
      _ = _ := h2
  set b : ℕ := ⌈48 * (K : ℝ) ^ (q - 2) * n * log K⌉₊ with hbdef
  have hb : 48 * (K : ℝ) ^ (q - 2) * n * log K ≤ b + 1 := by
    have := Nat.le_ceil (48 * (K : ℝ) ^ (q - 2) * n * log K); rw [← hbdef] at this; linarith
  have hb2 : (b : ℝ) ≤ 48 * 32 ^ (p - 1) * Y * ℓ ^ 6 + 1 := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 48 * (K : ℝ) ^ (q - 2) * n * log K)).le
    rw [← hbdef] at this
    have : 48 * (K : ℝ) ^ (q - 2) * n * log K ≤ 48 * (32 ^ (p - 1) * Y * ℓ ^ 5) * ℓ := by
      rw [mul_assoc 48 _ (n : ℝ)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hKpow (by norm_num)) hlogK hlogK0 (by positivity)
    nlinarith
  have hlog2 : (3 / 5 : ℝ) < log 2 := by have := log_two_gt_d9; norm_num at this ⊢; linarith
  set J : ℕ := ⌈3 * ℓ / log 2⌉₊ with hJdef
  have hJ1 : 3 * ℓ ≤ J * log 2 := by
    have := Nat.le_ceil (3 * ℓ / log 2); rw [← hJdef] at this
    rwa [div_le_iff₀ (by linarith)] at this
  have hJ2 : (J : ℝ) ≤ 6 * ℓ := by
    have := (Nat.ceil_lt_add_one (by have : 0 < log 2 := (by linarith); positivity : 0 ≤ 3 * ℓ / log 2)).le
    rw [← hJdef] at this
    have : 3 * ℓ / log 2 ≤ 5 * ℓ := by rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  -- the gate
  have hj : (n : ℝ) / 2 < 2 ^ n * (2 * m₀) := by
    have : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have h1 : (1 : ℝ) ≤ 2 * m₀ := by linarith
    have h2 : (2 : ℝ) ^ n ≤ 2 ^ n * (2 * m₀) := le_mul_of_one_le_right (by positivity) h1
    linarith
  have hc₀' : 2 * m₀ ≤ mx n c₀ := by linarith
  have hmain := completion_bound n q hq hm₀ hm₀n n hj c₀ hc₀' h J b (by rw [← hKdef]; exact hb)
  -- time budget
  set T := gT n q n (2 * m₀) + (h + J * b) with hTdef
  have hgT : (gT n q n (2 * m₀) : ℝ) ≤ 24 * 2 ^ q * Y + 2 * n := by
    have := gT_le n q (by omega) n (2 * m₀) (by positivity)
    rw [hM] at this ⊢
    refine this.trans (le_of_eq ?_)
    rw [hYdef, ← hp, div_pow, ← pow_mul]; ring_nf
  have hR : Y * ℓ ^ 8 ≤ ((n : ℝ) / ℓ) ^ p := by
    have e : ((n : ℝ) / ℓ) ^ p = Y * (ℓ ^ 4) ^ p := by
      rw [hYdef, ← mul_pow]; congr 1; field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hY0
    calc ℓ ^ 8 = (ℓ ^ 4) ^ 2 := by ring
      _ ≤ (ℓ ^ 4) ^ p := pow_le_pow_right₀ (one_le_pow₀ hℓ1) hp2
  have hR2 : 18 * n ≤ ε * ((n : ℝ) / ℓ) ^ p := by
    have e : ((n : ℝ) / ℓ) ^ p * ℓ ^ p = (n : ℝ) ^ p := by rw [← mul_pow]; field_simp
    have hnp : (n : ℝ) * n ≤ (n : ℝ) ^ p := by
      calc (n : ℝ) * n = (n : ℝ) ^ 2 := by ring
        _ ≤ (n : ℝ) ^ p := pow_le_pow_right₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)) hp2
    have hℓp : 0 < ℓ ^ p := by positivity
    have : (18 * n) * ℓ ^ p ≤ (ε * ((n : ℝ) / ℓ) ^ p) * ℓ ^ p := by
      rw [mul_assoc ε, e]
      calc (18 * (n : ℝ)) * ℓ ^ p = (18 * ℓ ^ p) * n := by ring
        _ ≤ (ε * n) * n := mul_le_mul_of_nonneg_right hn1 hn.le
        _ = ε * (n * n) := by ring
        _ ≤ ε * (n : ℝ) ^ p := mul_le_mul_of_nonneg_left hnp hε.le
    exact le_of_mul_le_mul_right this hℓp
  have hT : (T : ℝ) ≤ ε * ((n : ℝ) / ℓ) ^ p := by
    have hJb : ((J * b : ℕ) : ℝ) ≤ 6 * ℓ * (48 * 32 ^ (p - 1) * Y * ℓ ^ 6 + 1) := by
      push_cast; exact mul_le_mul hJ2 hb2 (by positivity) (by positivity)
    have hTle : (T : ℝ) ≤ 24 * 2 ^ q * Y + 2 * n + (64 * 2 ^ p * ℓ * Y + 1)
        + 6 * ℓ * (48 * 32 ^ (p - 1) * Y * ℓ ^ 6 + 1) := by
      rw [hTdef]; push_cast at hJb ⊢; linarith
    have h2p : (2 : ℝ) ^ p ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) (by omega)
    have h32p : (32 : ℝ) ^ (p - 1) ≤ 32 ^ q := pow_le_pow_right₀ (by norm_num) (by omega)
    have hℓ7 : ℓ ≤ ℓ ^ 7 := le_self_pow₀ hℓ1 (by norm_num)
    have hℓ71 : 1 ≤ ℓ ^ 7 := one_le_pow₀ hℓ1
    have hℓn : ℓ ≤ n := by
      have : ℓ ≤ ℓ ^ 5 := le_self_pow₀ hℓ1 (by norm_num)
      linarith
    have hC : (24 * 2 ^ q * Y + 64 * 2 ^ p * ℓ * Y + 288 * 32 ^ (p - 1) * Y * ℓ ^ 7)
        ≤ cT q * Y * ℓ ^ 7 := by
      unfold cT
      have a1 : 24 * 2 ^ q * Y ≤ 24 * 2 ^ q * Y * ℓ ^ 7 := le_mul_of_one_le_right (by positivity) hℓ71
      have a2 : 64 * 2 ^ p * ℓ * Y ≤ 64 * 2 ^ q * Y * ℓ ^ 7 := by
        have := mul_le_mul h2p hℓ7 hℓ0.le (by positivity)
        nlinarith
      have a3 : 288 * 32 ^ (p - 1) * Y * ℓ ^ 7 ≤ 288 * 32 ^ q * Y * ℓ ^ 7 := by
        have : 0 ≤ Y * ℓ ^ 7 := by positivity
        nlinarith
      nlinarith
    have hCε : cT q * Y * ℓ ^ 7 ≤ ε / 2 * (Y * ℓ ^ 8) := by
      have : cT q ≤ ε / 2 * ℓ := by
        rw [div_le_iff₀ hε] at hℓε; linarith
      have : 0 ≤ Y * ℓ ^ 7 := by positivity
      calc cT q * Y * ℓ ^ 7 = cT q * (Y * ℓ ^ 7) := by ring
        _ ≤ ε / 2 * ℓ * (Y * ℓ ^ 7) := mul_le_mul_of_nonneg_right ‹_› this
        _ = ε / 2 * (Y * ℓ ^ 8) := by ring
    have e6 : 6 * ℓ * (48 * 32 ^ (p - 1) * Y * ℓ ^ 6 + 1) = 288 * 32 ^ (p - 1) * Y * ℓ ^ 7 + 6 * ℓ := by ring
    nlinarith [mul_le_mul_of_nonneg_left hR (by linarith : 0 ≤ ε / 2)]
  -- the event
  have hsub : {ω : ℕ → Config n | ∀ k : ℕ, (k : ℝ) ≤ ε * (n / ℓ) ^ p → ¬ TwoChoices.consensus n (ω k)}
      ⊆ {ω | ∀ k ≤ T, ¬ TwoChoices.consensus n (ω k)} := fun ω hω k hk =>
    hω k (le_trans (by exact_mod_cast hk) hT)
  refine (measureReal_mono hsub).trans (hmain.trans ?_)
  -- failure terms, each `≤ n^{-3}`
  have hθ := log32_ge
  have hn3 : exp (-(3 * ℓ)) = ((n : ℝ) ^ 3)⁻¹ := exp_neg_three_log n
  have hnexp : ∀ x : ℝ, 4 * ℓ ≤ x → (n : ℝ) * exp (-x) ≤ exp (-(3 * ℓ)) := fun x hx => by
    rw [← hexpℓ, ← exp_add]; exact exp_le_exp.2 (by linarith)
  have hℓ4' : 256 ≤ ℓ ^ 4 := by
    calc (256 : ℝ) = 4 ^ 4 := by norm_num
      _ ≤ ℓ ^ 4 := pow_le_pow_left₀ (by norm_num) hℓ4 4
  have t0 : gE n (2 * m₀) ≤ exp (-(3 * ℓ)) := by
    refine (gE_le n (2 * m₀) (by positivity)).trans (hnexp _ ?_)
    have := mul_le_mul_of_nonneg_left hθ (by positivity : 0 ≤ ℓ ^ 5)
    have h4 : 4 * ℓ ≤ ℓ ^ 5 / 6 := by nlinarith
    have e : log (3 / 2) * (2 * m₀) / 2 = log (3 / 2) * ℓ ^ 5 / 2 := by rw [hM]
    rw [e]; nlinarith
  have t1 : exp (-(((4 : ℝ) ^ (1 / (q : ℝ)) - 1) * (m₀ / 8)) / 4) ≤ exp (-(3 * ℓ)) := by
    refine exp_le_exp.2 ?_
    have : 192 ≤ ((4 : ℝ) ^ (1 / (q : ℝ)) - 1) * ℓ := by rwa [div_le_iff₀ hc4, mul_comm] at hℓc
    have : 192 * ℓ ≤ ((4 : ℝ) ^ (1 / (q : ℝ)) - 1) * ℓ ^ 5 := by
      have h1 : ℓ ≤ ℓ ^ 4 := le_self_pow₀ hℓ1 (by norm_num)
      have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ ((4 : ℝ) ^ (1 / (q : ℝ)) - 1) * ℓ)
      nlinarith
    rw [hm₀def]; nlinarith
  have t2 : (n : ℝ) * exp (-(3 * log (3 / 2) * m₀ / 16)) ≤ exp (-(3 * ℓ)) := by
    refine hnexp _ ?_
    rw [hm₀def]; nlinarith [mul_le_mul_of_nonneg_left hθ (by positivity : 0 ≤ ℓ ^ 5)]
  have t3 : (n : ℝ) * (1 - δ) ^ h ≤ exp (-(3 * ℓ)) := by
    have hδ1 : δ < 1 := wδ_lt_one n q hm₀ hm₀n
    have : (1 - δ) ^ h ≤ exp (-(δ * h)) := by
      calc (1 - δ) ^ h ≤ exp (-δ) ^ h := pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg δ) h
        _ = exp (-(δ * h)) := by rw [← exp_nat_mul]; ring_nf
    exact (mul_le_mul_of_nonneg_left this hn.le).trans (hnexp _ hh1)
  have t4 : ((1 : ℝ) / 2) ^ J ≤ exp (-(3 * ℓ)) := by
    have : ((1 : ℝ) / 2) ^ J = exp (-(J * log 2)) := by
      rw [exp_neg, exp_nat_mul, exp_log (by norm_num), one_div, inv_pow]
    rw [this]; exact exp_le_exp.2 (by linarith)
  have hfin : 5 * exp (-(3 * ℓ)) ≤ ((n : ℝ) ^ 2)⁻¹ := by
    rw [hn3]
    have h5 : (5 : ℝ) ≤ n := by exact_mod_cast hn5
    rw [show (5 : ℝ) * ((n : ℝ) ^ 3)⁻¹ = 5 / n * ((n : ℝ) ^ 2)⁻¹ by field_simp]
    exact mul_le_of_le_one_left (by positivity) (by rw [div_le_one hn]; exact h5)
  linarith

omit [NeZero q] in
lemma eventually_log_pow_le (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop, log n ^ k ≤ c * n := by
  have ht := (tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp tendsto_natCast_atTop_atTop
  filter_upwards [(ht.eventually (gt_mem_nhds hc)), Filter.eventually_gt_atTop 0] with n hn hn0
  simp only [Function.comp, one_mul, add_zero] at hn
  have : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [div_lt_iff₀ this] at hn
  exact hn.le

end ReportFacts.QSample

namespace ReportFacts.QSample

open ReportFacts.QUpper

/-- **Completion for the q-sample chain, `q ≥ 3`.** For every `ε > 0`, for all large `n`, from any start whose
largest label has at least `(log n)^5` holders, the probability of no consensus by time `ε·(n/log n)^{q-1}` is at
most `n^{-2}`. -/
theorem completionQ (q : ℕ) [NeZero q] (hq : 3 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ c₀ : Config n, log n ^ 5 ≤ mx n c₀ →
      (chain n q c₀).real {ω | ∀ k : ℕ, (k : ℝ) ≤ ε * (n / log n) ^ (q - 1) → ¬ TwoChoices.consensus n (ω k)}
        ≤ ((n : ℝ) ^ 2)⁻¹ := by
  have hlog : ∀ᶠ n : ℕ in Filter.atTop, cL q ε ≤ log n :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop _)
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 (hlog.and ((eventually_log_pow_le (q - 1)
    (by positivity : 0 < ε / 18)).and ((eventually_log_pow_le 5 one_pos).and (Filter.eventually_ge_atTop 5))))
  refine ⟨n₀, fun n hn _ c₀ hc₀ => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hn₀ n hn
  exact completion_explicit n q hq hε h1 (by linarith) (by linarith) h4 c₀ hc₀

end ReportFacts.QSample
