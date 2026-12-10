import ReportFacts.QUpper.SupportQScalar
import ReportFacts.QUpper.SupportStepQ
import ReportFacts.QUpper.Gate

/-!
# Lemma `lem:supportincrement` (Growth of the largest label) for the `q`-sample chain

Constants: `q ≥ 3`, `α = 1/(10⁴q)`, `ℓ = log n`, largest label `m`, `b = ⌈α√(mℓ)⌉`, `J = m + b`, low-`S` threshold
`s = ((m-8b)/n)^{q-1}`, stage length `h = ⌈(n/m)^{q-1}⌉` (twice).

* **Drift phase** (`drift_phase_q`): while `S_t ≤ s`, the largest label drifts up. `support_hit_q` with
  `m̲ = m - b` and `λ = b/(2m)`; the exponent comes from `KPn`. Failure `≤ 2e^{-b²/(2m)}`.
* **High phase** (`high_phase_q`): if `S > s` and every label is below `J`, the labels of size `≥ m - 16b` hold
  `≥ n/3` agents (`many_near_top_q`); Lemma `lem:witness` (`witness_q`) with the schedule `d_t = J^{q-1}` gives each
  a separate chance `≥ n^{-1/4}` (`scalar_hit_lower_q`). Failure `≤ exp(-n^{3/4}/(3J))`.
* **Assembly**: `supportincrement_explicit_q` (strong Markov restart at the first round with `S_t > s`),
  `supportincrement_q` (uniform over starts with `log n ≤ m < A`, `2A⁴ ≤ n`).
-/

open MeasureTheory ProbabilityTheory Real

namespace ReportFacts.QSample

open ReportFacts.SupportQ ReportFacts.QUpper

variable {n q : ℕ} [NeZero n] [NeZero q]

omit [NeZero n] [NeZero q] in
/-- The normalized constants of a stage. -/
lemma stage_norm (hq : 3 ≤ q) {m b N : ℝ} (hb1 : 1 ≤ b) (hbm : 200 * q * b ≤ m) (hmn : 2 * m ^ 4 ≤ N) :
    600 * b ≤ m ∧ 0 < N ∧ m ^ 2 ≤ N ∧ 4 * m ≤ N ∧ m + b ≤ N ∧
      200 * q * (b / N) ≤ m / N ∧ (m / N) ^ 2 ≤ b / N ∧ 4 * (m / N) ≤ 1 := by
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hbm' : 600 * b ≤ m := by nlinarith
  have hM1 : 1 ≤ m := by linarith
  have hM2 : m ^ 2 ≤ N := by
    have : m ^ 2 ≤ m ^ 4 := pow_le_pow_right₀ hM1 (by norm_num)
    nlinarith
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hM2
  have hM4 : 4 * m ≤ N := by nlinarith
  refine ⟨hbm', hN0, hM2, hM4, by linarith, ?_, ?_, ?_⟩
  · rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hbm hN0.le
  · rw [div_pow, div_le_div_iff₀ (by positivity) hN0]; nlinarith
  · rw [← mul_div_assoc, div_le_one hN0]; exact hM4

/-- A start inside `G` has already visited `G` at time `0`. -/
lemma avoid_null_q (c : Config n) {G : Set (Config n)} (hc : c ∈ G) (h : ℕ) :
    (chain n q c).real {ω | ∀ k ≤ h, ω k ∉ G} = 0 := by
  have hnull : (chain n q c) {ω | ∀ k ≤ h, ω k ∉ G} = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (chain_start n q c))
    intro h0
    exact hω 0 (Nat.zero_le h) (h0 ▸ hc)
  rw [measureReal_def, hnull, ENNReal.toReal_zero]

/-- If every label is below `J`, then `qcoll ≤ J^{q-1}`. -/
lemma qcoll_le_pow (c : Config n) {J : ℕ} (hc : ∀ i, size n i c < J) : qcoll n q c ≤ (J : ℝ) ^ (q - 1) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hq : q = (q - 1) + 1 := by have := NeZero.ne q; omega
  unfold qcoll
  rw [div_le_iff₀ hn]
  calc ∑ k, (size n k c : ℝ) ^ q ≤ ∑ k, (size n k c : ℝ) * (J : ℝ) ^ (q - 1) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [hq, pow_succ, Nat.add_sub_cancel, mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast (hc k).le) _) (Nat.cast_nonneg _)
    _ = (J : ℝ) ^ (q - 1) * n := by rw [← Finset.sum_mul, TwoChoices.sum_size n c]; ring

omit [NeZero n] [NeZero q] in
lemma ssum_eq_sum (c : Config n) : ssum n q c = (∑ k, (size n k c : ℝ) ^ q) / (n : ℝ) ^ q := by
  unfold ssum pk
  rw [Finset.sum_div]
  simp [div_pow]

set_option maxHeartbeats 1000000 in
/-- **The drift phase of Lemma `lem:supportincrement` at power `q`.** Let label `i` start with `m` holders,
`1 ≤ b`, `200qb ≤ m`, `2m⁴ ≤ n` and `1 ≤ h·(m/n)^{q-1}`. The probability that for all `t ≤ h` both
`S_t ≤ ((m-8b)/n)^{q-1}` and `N_i(t) < m + b` is at most `2e^{-b²/(2m)}`. -/
theorem drift_phase_q (hq : 3 ≤ q) (c₀ : Config n) (i : Fin n) {m b h : ℕ} (hi : size n i c₀ = m)
    (hb1 : (1 : ℝ) ≤ b) (hbm : 200 * q * (b : ℝ) ≤ m) (hmn : 2 * (m : ℝ) ^ 4 ≤ n)
    (hh1 : 1 ≤ (h : ℝ) * ((m : ℝ) / n) ^ (q - 1)) :
    (chain n q c₀).real {ω | ∀ t ≤ h, ssum n q (ω t) ≤ (((m : ℝ) - 8 * b) / n) ^ (q - 1)
        ∧ size n i (ω t) < m + b}
      ≤ 2 * exp (-((b : ℝ) ^ 2 / (2 * m))) := by
  set mR : ℝ := (m : ℝ) with hmR
  set bR : ℝ := (b : ℝ) with hbR
  set N : ℝ := (n : ℝ) with hNdef
  obtain ⟨hbm', hN0, hM2, hM4, hJN, hbmN, hMB, hM4'⟩ := stage_norm hq hb1 hbm hmn
  have hM0 : 0 < mR := by linarith
  have hJn : m + b ≤ n := by
    have h := hJN
    rw [hmR, hbR, hNdef] at h
    exact_mod_cast h
  have hbm'' : b ≤ m := by
    have : (b : ℝ) ≤ m := by linarith
    exact_mod_cast this
  set M : ℝ := mR / N with hMdef
  set B : ℝ := bR / N with hBdef
  have hBp : 0 < B := by positivity
  have hMp : 0 < M := by positivity
  have hBM : 600 * B ≤ M := by
    rw [hMdef, hBdef, ← mul_div_assoc]; exact div_le_div_of_nonneg_right hbm' hN0.le
  set u : ℝ := M ^ (q - 1) with hu
  set lam : ℝ := bR / (2 * mR) with hlamdef
  have hl : 0 ≤ lam := by positivity
  have hlamMB : lam = B / (2 * M) := by rw [hlamdef, hMdef, hBdef]; field_simp
  set p : ℝ := (((m - b : ℕ) : ℝ) / n) ^ q with hpdef
  have hmbcast : ((m - b : ℕ) : ℝ) = mR - bR := by rw [Nat.cast_sub hbm'']
  have hpM : p = (M - B) ^ q := by rw [hpdef, hmbcast, hMdef, hBdef, sub_div]
  have hp0 : 0 ≤ p := by rw [hpM]; exact pow_nonneg (by linarith) _
  have hp1 : p ≤ 1 := by rw [hpM]; exact pow_le_one₀ (by linarith) (by linarith)
  set s : ℝ := ((mR - 8 * bR) / N) ^ (q - 1) with hsdef
  have hsM : s = (M - 8 * B) ^ (q - 1) := by rw [hsdef, hMdef, hBdef, sub_div, mul_div_assoc]
  have hs0 : 0 ≤ s := by rw [hsM]; exact pow_nonneg (by linarith) _
  set K : ℝ := -((n - (m + b) : ℕ) : ℝ) * p * (1 - exp (-lam)) + ((m + b : ℕ) : ℝ) * s * (exp lam - 1)
    with hKdef
  have hK := drift_step_le (N := n - (m + b)) (J := m + b) hp0 hp1 hs0 hl
  have hnJcast : ((n - (m + b) : ℕ) : ℝ) = N * (1 - M - B) := by
    rw [Nat.cast_sub hJn, hMdef, hBdef, ← hNdef]; push_cast; field_simp; ring
  have hJcast : ((m + b : ℕ) : ℝ) = N * (M + B) := by
    have : ((m + b : ℕ) : ℝ) = mR + bR := by push_cast; rfl
    rw [this, hMdef, hBdef]; field_simp
  have hKn : K = N * (-(1 - M - B) * (M - B) ^ q * (1 - exp (-(B / (2 * M))))
      + (M + B) * (M - 8 * B) ^ (q - 1) * (exp (B / (2 * M)) - 1)) := by
    rw [hKdef, hnJcast, hJcast, ← hpM, ← hsM, ← hlamMB]; ring
  have hKp := KPn hq hBp hbmN hMB hM4'
  have hNBM : N * (B ^ 2 / M) = bR ^ 2 / mR := by rw [hMdef, hBdef]; field_simp
  have hKle : K ≤ -3 * (bR ^ 2 / mR) * u := by
    rw [hKn, ← hNBM]
    have := mul_le_mul_of_nonneg_left hKp hN0.le
    have e : N * (-3 * (B ^ 2 / M) * M ^ (q - 1)) = -3 * (N * (B ^ 2 / M)) * u := by rw [hu]; ring
    linarith
  have hu0 : 0 < u := by positivity
  have hb2m : 0 ≤ bR ^ 2 / mR := by positivity
  have hK0 : K ≤ 0 := hKle.trans (by nlinarith)
  have hK' : (1 - p + p * exp (-lam)) ^ (n - (m + b)) * (1 - s + s * exp lam) ^ (m + b) ≤ exp K := hK
  have hsh := support_hit_q n q c₀ i (mlow := m - b) (J := m + b) (h := h) (s := s) hl hJn hK' hK0
  have hset : {ω : ℕ → Config n | ∀ t ≤ h, ssum n q (ω t) ≤ (((m : ℝ) - 8 * b) / n) ^ (q - 1)
      ∧ size n i (ω t) < m + b} = {ω | ∀ t ≤ h, ssum n q (ω t) ≤ s ∧ size n i (ω t) < m + b} := rfl
  rw [hset]
  refine hsh.trans ?_
  have hJc : ((m + b : ℕ) : ℝ) = mR + bR := by push_cast; rfl
  rw [hi, hmbcast, hJc]
  have hhK : (h : ℝ) * K ≤ -3 * (bR ^ 2 / mR) := by
    have h1 : (h : ℝ) * K ≤ (h : ℝ) * (-3 * (bR ^ 2 / mR) * u) :=
      mul_le_mul_of_nonneg_left hKle (Nat.cast_nonneg _)
    have e : (h : ℝ) * (-3 * (bR ^ 2 / mR) * u) = -3 * (bR ^ 2 / mR) * ((h : ℝ) * u) := by ring
    have h2 := mul_le_mul_of_nonneg_left hh1 hb2m
    linarith
  have e1 : lam * (mR - (mR - bR) + 1) = bR ^ 2 / (2 * mR) + bR / (2 * mR) := by rw [hlamdef]; ring
  have e2 : lam * (mR + bR - 1 - mR) = bR ^ 2 / (2 * mR) - bR / (2 * mR) := by rw [hlamdef]; ring
  have e3 : bR ^ 2 / mR = 2 * (bR ^ 2 / (2 * mR)) := by field_simp
  have hpos : 0 ≤ bR / (2 * mR) := by positivity
  have hsq : 0 ≤ bR ^ 2 / (2 * mR) := by positivity
  have f1 : exp (-(lam * (mR - (mR - bR) + 1))) ≤ exp (-(bR ^ 2 / (2 * mR))) :=
    exp_le_exp.2 (by rw [e1]; linarith)
  have f2 : exp (lam * (mR + bR - 1 - mR) + h * K) ≤ exp (-(bR ^ 2 / (2 * mR))) :=
    exp_le_exp.2 (by rw [e2]; linarith)
  linarith

set_option maxHeartbeats 1000000 in
/-- **The high phase of Lemma `lem:supportincrement` at power `q`.** Under the hypotheses of
`scalar_hit_lower_q`, from a start `c` with every label below `J = m + b` and `S > ((m-8b)/n)^{q-1}`, no label
reaches `J` within `h` rounds with probability at most `exp(-n^{3/4}/(3J))`. -/
theorem high_phase_q (hq : 3 ≤ q) (c : Config n) {m b h : ℕ} (hb1 : (1 : ℝ) ≤ b)
    (hbm : 200 * q * (b : ℝ) ≤ m)
    (hb2 : (b : ℝ) ^ 2 ≤ 4 * (1 / (10000 * q)) ^ 2 * m * log n)
    (hb2' : (1 / (10000 * q) : ℝ) ^ 2 * m * log n ≤ (b : ℝ) ^ 2) (hℓ : 10 ^ 9 * (q : ℝ) ^ 2 ≤ log n)
    (hmn : 2 * (m : ℝ) ^ 4 ≤ n) (hh1 : 1 ≤ (h : ℝ) * ((m : ℝ) / n) ^ (q - 1))
    (hh2 : (h : ℝ) * ((m : ℝ) / n) ^ (q - 1) ≤ 2)
    (hS : (((m : ℝ) - 8 * b) / n) ^ (q - 1) < ssum n q c) (hlt : ∀ i, size n i c < m + b) :
    (chain n q c).real {ω | ∀ k ≤ h, ∀ i, size n i (ω k) < m + b}
      ≤ exp (-((n : ℝ) ^ (3 / 4 : ℝ) / (3 * ((m : ℝ) + b)))) := by
  classical
  obtain ⟨hbm', hN0, hM2, hM4, hJN, -, -, -⟩ := stage_norm hq hb1 hbm hmn
  have hB0 : (0 : ℝ) < b := by linarith
  have hJn : m + b ≤ n := by exact_mod_cast hJN
  set J := m + b with hJdef
  have hJcast : (J : ℝ) = (m : ℝ) + b := by simp [hJdef]
  have hJ1 : 1 ≤ J := by
    have : (1 : ℝ) ≤ J := by rw [hJcast]; linarith
    exact_mod_cast this
  set dJ : ℝ := (J : ℝ) ^ (q - 1) with hdJ
  have hA : AdmissibleQ n q J dJ := admissible_pow hJ1 hJn
  have h16 : 16 * b ≤ m := by
    have : (16 * b : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hkcast : ((m - 16 * b : ℕ) : ℝ) = (m : ℝ) - 16 * b := by rw [Nat.cast_sub h16]; push_cast; ring
  set I := Finset.univ.filter (fun i => m - 16 * b ≤ size n i c) with hIdef
  have hw := witness_q (H := h) (d := fun _ => dJ) c (fun _ => hA) I (fun _ => m - 16 * b)
    (fun i hi => (Finset.mem_filter.1 hi).2)
  set P := 1 - avoidQ (n := n) (q := q) J h (fun _ => dJ) h (m - 16 * b) with hPdef
  have hprod : ∏ i ∈ I, hWQ (n := n) (q := q) J h (fun _ => dJ) 0 (m - 16 * b) = ∏ i ∈ I, (1 - P) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [hPdef, hWQ]
  have hsub : {ω : ℕ → Config n | ∀ k ≤ h, ∀ i, size n i (ω k) < J}
      ⊆ {ω | ∀ t ≤ h, (∀ i, size n i (ω t) < J) ∧ qcoll n q (ω t) ≤ (fun _ => dJ) t} :=
    fun ω hω t ht => ⟨hω t ht, qcoll_le_pow (ω t) (hω t ht)⟩
  refine (measureReal_mono hsub).trans (hw.trans ?_)
  rw [hprod]
  have hP := scalar_hit_lower_q (n := n) hq hb1 hbm hb2 hb2' hℓ hmn hh1 hh2
  have hP1 : P ≤ 1 := by
    have := (avoidQ_mem (n := n) (q := q) (J := J) (H := h) (d := fun _ => dJ) (fun _ => hA) h
      (m - 16 * b)).1
    rw [hPdef]; linarith
  -- The mass near the top.
  have hSsum : (n : ℝ) * ((m : ℝ) - 8 * b) ^ (q - 1) < ∑ k, (size n k c : ℝ) ^ q := by
    rw [ssum_eq_sum, div_pow, lt_div_iff₀ (by positivity)] at hS
    have hq' : q = (q - 1) + 1 := by have := NeZero.ne q; omega
    have e : ((m : ℝ) - 8 * b) ^ (q - 1) / (n : ℝ) ^ (q - 1) * (n : ℝ) ^ q
        = (n : ℝ) * ((m : ℝ) - 8 * b) ^ (q - 1) := by
      conv_lhs => rw [hq', pow_succ]
      rw [Nat.add_sub_cancel]
      field_simp
    linarith
  have hmass0 := many_near_top_q (fun i => (size n i c : ℝ)) hq hN0 hB0 hbm (fun i => Nat.cast_nonneg _)
    (fun i => by have : size n i c + 1 ≤ m + b := hlt i
                 have : ((size n i c : ℕ) : ℝ) + 1 ≤ (m : ℝ) + b := by exact_mod_cast this
                 linarith)
    (TwoChoices.sum_size n c) hSsum
  have hfilt : Finset.univ.filter (fun i => (m : ℝ) - 16 * b ≤ (size n i c : ℝ)) = I := by
    rw [hIdef]
    refine Finset.filter_congr fun i _ => ?_
    rw [← hkcast, Nat.cast_le]
  rw [hfilt] at hmass0
  have hJpos : (0 : ℝ) < (m : ℝ) + b := by linarith
  exact witness_failure_q I (fun i => (size n i c : ℝ)) (fun _ => P) hN0 hJpos hmass0
    (fun i _ => by
      have : size n i c + 1 ≤ m + b := hlt i
      have : ((size n i c : ℕ) : ℝ) + 1 ≤ (m : ℝ) + b := by exact_mod_cast this
      linarith)
    (fun i _ => hP) (fun i _ => hP1)

/-- `2e^{-x} + e^{-y} ≤ 3n^{-α²/2}` for the two failure terms, `α = 1/(10⁴q)`. -/
lemma final_numbers_q {q : ℕ} (hq : 3 ≤ q) {M B N ℓ : ℝ} (hℓ1 : 1 ≤ ℓ) (hℓN : ℓ = log N) (hMℓ : ℓ ≤ M)
    (hB1 : 1 ≤ B) (hBM : B ≤ M) (hb2' : (1 / (10000 * q) : ℝ) ^ 2 * M * ℓ ≤ B ^ 2) (hMN : 2 * M ^ 4 ≤ N) :
    2 * exp (-(B ^ 2 / (2 * M))) + exp (-(N ^ (3 / 4 : ℝ) / (3 * (M + B))))
      ≤ 3 * N ^ (-((1 / (10000 * q) : ℝ) ^ 2 / 2)) := by
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hN1 : 1 ≤ N := by nlinarith [pow_le_pow_left₀ zero_le_one hM1 4]
  have hN0 : 0 < N := by linarith
  set a : ℝ := (1 / (10000 * q) : ℝ) ^ 2 with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 / 100 := by
    rw [ha, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set E := a / 2 * ℓ with hE
  have hpow : N ^ (-(a / 2)) = exp (-E) := by
    rw [rpow_def_of_pos hN0, ← hℓN, hE]; ring_nf
  rw [hpow]
  have h1 : E ≤ B ^ 2 / (2 * M) := by
    rw [le_div_iff₀ (by linarith)]; rw [hE]; nlinarith
  have hM2 : M ^ 2 ≤ N ^ (3 / 4 : ℝ) := by
    have hs : M ^ 2 ≤ √N := by
      rw [le_sqrt (by positivity) hN0.le]
      nlinarith
    rw [sqrt_eq_rpow] at hs
    exact hs.trans (rpow_le_rpow_of_exponent_le hN1 (by norm_num))
  have h2 : E ≤ N ^ (3 / 4 : ℝ) / (3 * (M + B)) := by
    rw [le_div_iff₀ (by linarith)]
    have hE' : E ≤ M / 100 := by
      rw [hE]
      have : a / 2 * ℓ ≤ 1 / 100 / 2 * M := mul_le_mul (by linarith) hMℓ (by linarith) (by norm_num)
      linarith
    have hE0 : 0 ≤ E := by rw [hE]; positivity
    nlinarith
  have f1 := exp_le_exp.2 (neg_le_neg h1)
  have f2 := exp_le_exp.2 (neg_le_neg h2)
  linarith

set_option maxHeartbeats 1000000 in
/-- **Lemma `lem:supportincrement` at power `q`, explicit form.** Let `q ≥ 3`, `α = 1/(10⁴q)`,
`log n ≥ 10⁹q²`, and let the largest label of the start `c` have `m` holders with `log n ≤ m` and `2m⁴ ≤ n`.
Put `b = ⌈α√(m·log n)⌉`. Then some label reaches `m + b` holders within `2⌈(n/m)^{q-1}⌉` rounds, except with
probability at most `3n^{-α²/2}`. -/
theorem supportincrement_explicit_q (hq : 3 ≤ q) (c : Config n) (hℓ : 10 ^ 9 * (q : ℝ) ^ 2 ≤ log n)
    (hmℓ : log n ≤ mx n c) (hmn : 2 * (mx n c : ℝ) ^ 4 ≤ n) :
    (chain n q c).real {ω | ∀ k ≤ 2 * ⌈((n : ℝ) / mx n c) ^ (q - 1)⌉₊, ∀ i,
        size n i (ω k) < mx n c + TwoChoices.incr n (1 / (10000 * q)) (mx n c)}
      ≤ 3 * (n : ℝ) ^ (-((1 / (10000 * q) : ℝ) ^ 2 / 2)) := by
  classical
  set m := mx n c with hmdef
  set α : ℝ := 1 / (10000 * q) with hαdef
  set b := TwoChoices.incr n α m with hbdef
  set h := ⌈((n : ℝ) / m) ^ (q - 1)⌉₊ with hhdef
  set ℓ := log n with hℓdef
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (by positivity) hℓ
  have hℓ1 : 1 ≤ ℓ := le_trans (by nlinarith) hℓ
  have hM0 : (0 : ℝ) < m := by linarith
  have hN0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  -- The increment.
  have hs1 : ℓ ≤ √((m : ℝ) * ℓ) := by
    rw [le_sqrt hℓ0.le (by positivity)]; nlinarith
  have hs2 : √((m : ℝ) * ℓ) ≤ m := by
    rw [sqrt_le_left hM0.le]; nlinarith
  have hss : √((m : ℝ) * ℓ) ^ 2 = (m : ℝ) * ℓ := sq_sqrt (by positivity)
  have hblo : α * √((m : ℝ) * ℓ) ≤ b := Nat.le_ceil _
  have hbhi : (b : ℝ) < α * √((m : ℝ) * ℓ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hα0 : 0 < α := by positivity
  have hαs : 1 ≤ α * √((m : ℝ) * ℓ) := by
    have : 1 ≤ α * ℓ := by
      rw [hαdef, one_div_mul_eq_div, le_div_iff₀ (by positivity)]; nlinarith
    exact this.trans (mul_le_mul_of_nonneg_left hs1 hα0.le)
  have hb1 : (1 : ℝ) ≤ b := hαs.trans hblo
  have hbm : 200 * q * (b : ℝ) ≤ m := by
    have h1 : (b : ℝ) ≤ 2 * (α * √((m : ℝ) * ℓ)) := by linarith
    have h2 : α * √((m : ℝ) * ℓ) ≤ α * m := mul_le_mul_of_nonneg_left hs2 hα0.le
    have h3 : 200 * q * (2 * (α * m)) = m / 25 := by rw [hαdef]; field_simp; ring
    have h4 : 0 ≤ 200 * (q : ℝ) := by positivity
    nlinarith
  have hb2' : α ^ 2 * m * ℓ ≤ (b : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hblo 2
    rw [mul_pow, hss] at this; linarith
  have hb2 : (b : ℝ) ^ 2 ≤ 4 * α ^ 2 * m * ℓ := by
    have h2 : (b : ℝ) ≤ 2 * (α * √((m : ℝ) * ℓ)) := by linarith
    have := pow_le_pow_left₀ (by linarith) h2 2
    rw [mul_pow, mul_pow, hss] at this; linarith
  obtain ⟨hbm', -, hM2, hM4, hJN, -, -, -⟩ := stage_norm hq hb1 hbm hmn
  -- The stage length.
  set u : ℝ := ((m : ℝ) / n) ^ (q - 1) with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hN0).2 (by linarith))
  have hinv : ((n : ℝ) / m) ^ (q - 1) * u = 1 := by
    rw [hu, ← mul_pow]; field_simp; simp
  have hh1 : 1 ≤ (h : ℝ) * u := by
    rw [← hinv]; exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hu0.le
  have hh2 : (h : ℝ) * u ≤ 2 := by
    have h1 : (h : ℝ) < ((n : ℝ) / m) ^ (q - 1) + 1 := Nat.ceil_lt_add_one (by positivity)
    have := mul_le_mul_of_nonneg_right h1.le hu0.le
    nlinarith
  -- The two phases.
  set s : ℝ := (((m : ℝ) - 8 * b) / n) ^ (q - 1) with hsdef
  let Good : Set (Config n) := {c | ∃ i, m + b ≤ size n i c}
  let Big : Set (Config n) := {c | s < ssum n q c ∨ ∃ i, m + b ≤ size n i c}
  set δ2 := exp (-((n : ℝ) ^ (3 / 4 : ℝ) / (3 * ((m : ℝ) + b)))) with hδ2
  have hnotGood : ∀ c' : Config n, c' ∉ Good ↔ ∀ i, size n i c' < m + b := fun c' => by
    simp [Good]
  have hstage : ∀ c' ∈ Big, (GChain.chain (stepKernel n q) c').real {ω | ∀ k ≤ h, ω k ∉ Good} ≤ δ2 := by
    intro c' hc'
    rw [← chain_eq]
    by_cases hg : c' ∈ Good
    · rw [avoid_null_q c' hg h]; exact (exp_pos _).le
    · have hlt := (hnotGood c').1 hg
      have hS : s < ssum n q c' := by
        rcases hc' with hS | hex
        · exact hS
        · exact absurd hex hg
      have hset : {ω : ℕ → Config n | ∀ k ≤ h, ω k ∉ Good}
          = {ω | ∀ k ≤ h, ∀ i, size n i (ω k) < m + b} := by
        ext ω; simp only [Set.mem_ofPred_eq, hnotGood]
      rw [hset]
      exact high_phase_q hq c' hb1 hbm hb2 hb2' hℓ hmn hh1 hh2 hS hlt
  have hres : (chain n q c).real {ω | ∀ k ≤ h + h, ω k ∉ Good}
      ≤ (chain n q c).real {ω | ∀ k ≤ h, ω k ∉ Big} + δ2 :=
    GChain.restart_le (stepKernel n q) c (Big := Big) (Good := Good) (S := Big) le_rfl h h
      (exp_pos _).le hstage
  obtain ⟨i₀, hi₀⟩ := TwoChoices.exists_size_eq_maxSize n c
  have hdrift := drift_phase_q hq c i₀ (h := h) hi₀ hb1 hbm hmn hh1
  have hsub : {ω : ℕ → Config n | ∀ k ≤ h, ω k ∉ Big}
      ⊆ {ω | ∀ t ≤ h, ssum n q (ω t) ≤ (((m : ℝ) - 8 * b) / n) ^ (q - 1) ∧ size n i₀ (ω t) < m + b} := by
    intro ω hω t ht
    have h1 := hω t ht
    simp only [Big, Set.mem_ofPred_eq, not_or, not_lt, not_exists, not_le] at h1
    exact ⟨h1.1, h1.2 i₀⟩
  have hgoal : {ω : ℕ → Config n | ∀ k ≤ 2 * h, ∀ i, size n i (ω k) < m + b}
      = {ω | ∀ k ≤ h + h, ω k ∉ Good} := by
    ext ω; simp only [Set.mem_ofPred_eq, hnotGood, two_mul]
  rw [hgoal]
  refine hres.trans ((add_le_add ((measureReal_mono hsub).trans hdrift) le_rfl).trans ?_)
  exact final_numbers_q hq hℓ1 rfl hmℓ hb1 (by linarith) hb2' hmn

/-- **Lemma `lem:supportincrement` at power `q`, uniform form.** Let `q ≥ 3`, `α = 1/(10⁴q)`,
`log n ≥ 10⁹q²` and `2A⁴ ≤ n`. Uniformly over starts whose largest label has `m` holders with
`log n ≤ m < A`, some label reaches `m + ⌈α√(m·log n)⌉` within `2⌈(n/m)^{q-1}⌉` rounds, except with probability
at most `3n^{-α²/2}`. -/
theorem supportincrement_q (hq : 3 ≤ q) (hℓ : 10 ^ 9 * (q : ℝ) ^ 2 ≤ log n) {A : ℕ}
    (hA : 2 * (A : ℝ) ^ 4 ≤ n) :
    ∀ c : Config n, log n ≤ mx n c → mx n c < A →
      (chain n q c).real {ω | ∀ k ≤ 2 * ⌈((n : ℝ) / mx n c) ^ (q - 1)⌉₊, ∀ i,
        size n i (ω k) < mx n c + TwoChoices.incr n (1 / (10000 * q)) (mx n c)}
        ≤ 3 * (n : ℝ) ^ (-((1 / (10000 * q) : ℝ) ^ 2 / 2)) := by
  intro c hmℓ hmA
  refine supportincrement_explicit_q hq c hℓ hmℓ ?_
  have : (mx n c : ℝ) ≤ A := by exact_mod_cast hmA.le
  have := pow_le_pow_left₀ (Nat.cast_nonneg _) this 4
  linarith

end ReportFacts.QSample
