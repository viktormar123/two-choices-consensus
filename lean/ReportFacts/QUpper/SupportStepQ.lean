import ReportFacts.QUpper.LabelMgf
import ReportFacts.SupportStep

/-!
# The low-`S` drift phase of Lemma `lem:supportincrement` for the q-sample chain

The `q`-version of `SupportStep.lean`. Here `S = ∑_k (N_k/n)^q` (`ssum`) plays the role of `D/n`.

* `support_mgf_step_q`: if `m̲ ≤ j = N_i ≤ J ≤ n` and `S ≤ s`, then for `λ ≥ 0`,
  `𝔼 exp(-λ(N_i' - j)) ≤ (1 - p + p e^{-λ})^{n-J}(1 - s + s e^{λ})^J` with `p = (m̲/n)^q`.
* `support_mgf_step_up_q`: if `j ≤ J`, `𝔼 exp(λ(N_i' - j)) ≤ (1 - r + r e^{λ})^n` with `r = (J/n)^q`.
* `support_hit_q`: the phase bound `exp(-λ(N_i(0) - m̲ + 1)) + exp(λ(J - 1 - N_i(0)) + hK)`.
-/

open MeasureTheory ProbabilityTheory Real Finset

namespace ReportFacts.QSample

open ReportFacts.QUpper

variable (n q : ℕ) [NeZero n] [NeZero q]

/-- **One round of the low-`S` drift (Lemma `lem:supportincrement`).** -/
theorem support_mgf_step_q (c : Config n) (i : Fin n) {mlow J : ℕ} {s l : ℝ}
    (hlow : mlow ≤ size n i c) (hJ : size n i c ≤ J) (hJn : J ≤ n) (hS : ssum n q c ≤ s) (hl : 0 ≤ l) :
    ∫ σ, exp (-l * ((size n i (update n q c σ) : ℝ) - size n i c)) ∂(sampleLaw n q)
      ≤ (1 - ((mlow : ℝ) / n) ^ q + ((mlow : ℝ) / n) ^ q * exp (-l)) ^ (n - J)
        * (1 - s + s * exp l) ^ J := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  set j := size n i c with hj
  set x : ℝ := (j : ℝ) / n
  set S := ssum n q c
  have hxS : x ^ q ≤ S := pk_le_ssum n q c i
  have hS1 : S ≤ 1 := ssum_le_one n q c
  have hx0 : 0 ≤ x ^ q := by positivity
  have hfun : (fun σ => exp (-l * ((size n i (update n q c σ) : ℝ) - j)))
      = fun σ => exp (l * j) * exp (-l * size n i (update n q c σ)) := by
    funext σ; rw [← exp_add]; ring_nf
  rw [hfun, integral_const_mul, integral_exp_size]
  have hpk : pk n q c i = x ^ q := rfl
  rw [hpk]
  set p : ℝ := ((mlow : ℝ) / n) ^ q
  set r := S - x ^ q
  have hr0 : 0 ≤ r := by simp only [r]; linarith
  have hrs : r ≤ s := by simp only [r]; linarith
  have hel : 1 ≤ exp l := one_le_exp hl
  have hel' : exp (-l) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have hl0 : 0 < exp (-l) := exp_pos _
  -- the holders
  have hhold : exp (l * j) * (1 - (x ^ q + (1 - S)) + (x ^ q + (1 - S)) * exp (-l)) ^ j
      = (1 - r + r * exp l) ^ j := by
    rw [mul_comm l, exp_nat_mul, ← mul_pow]
    congr 1
    have : exp l * exp (-l) = 1 := by rw [← exp_add]; simp
    simp only [r]; linear_combination (x ^ q + (1 - S)) * this
  have hB1 : 1 ≤ 1 - s + s * exp l := by
    have : 0 ≤ s := hr0.trans hrs
    nlinarith
  have hB : (1 - r + r * exp l) ^ j ≤ (1 - s + s * exp l) ^ J := by
    calc (1 - r + r * exp l) ^ j ≤ (1 - s + s * exp l) ^ j :=
          pow_le_pow_left₀ (by nlinarith) (by nlinarith) _
      _ ≤ _ := pow_le_pow_right₀ hB1 hJ
  -- the outsiders
  have hpx : p ≤ x ^ q := by
    have : (mlow : ℝ) / n ≤ x := div_le_div_of_nonneg_right (by exact_mod_cast hlow) hn.le
    exact pow_le_pow_left₀ (by positivity) this q
  have hp0 : 0 ≤ p := by positivity
  have hx1 : x ^ q ≤ 1 := hxS.trans hS1
  have hA : 1 - x ^ q + x ^ q * exp (-l) ≤ 1 - p + p * exp (-l) := by nlinarith
  have hA0 : 0 ≤ 1 - x ^ q + x ^ q * exp (-l) := by nlinarith
  have hA1 : 1 - p + p * exp (-l) ≤ 1 := by nlinarith
  have hout : (1 - x ^ q + x ^ q * exp (-l)) ^ (n - j) ≤ (1 - p + p * exp (-l)) ^ (n - J) :=
    calc (1 - x ^ q + x ^ q * exp (-l)) ^ (n - j) ≤ (1 - p + p * exp (-l)) ^ (n - j) :=
          pow_le_pow_left₀ hA0 hA _
      _ ≤ _ := pow_le_pow_of_le_one (hA0.trans hA) hA1 (by omega)
  rw [← mul_assoc, hhold, mul_comm]
  exact mul_le_mul hout hB (pow_nonneg (by nlinarith) _) (pow_nonneg (hA0.trans hA) _)

/-- **The upper tail of one round.** If `N_i ≤ J`, then `𝔼 exp(λ(N_i' - N_i)) ≤ (1 - r + r e^{λ})^n`,
`r = (J/n)^q`. -/
theorem support_mgf_step_up_q (c : Config n) (i : Fin n) {J : ℕ} {l : ℝ} (hJ : size n i c ≤ J) (hl : 0 ≤ l) :
    ∫ σ, exp (l * ((size n i (update n q c σ) : ℝ) - size n i c)) ∂(sampleLaw n q)
      ≤ (1 - ((J : ℝ) / n) ^ q + ((J : ℝ) / n) ^ q * exp l) ^ n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  set j := size n i c with hj
  set x : ℝ := (j : ℝ) / n
  set S := ssum n q c
  have hxS : x ^ q ≤ S := pk_le_ssum n q c i
  have hS1 : S ≤ 1 := ssum_le_one n q c
  have hx0 : 0 ≤ x ^ q := by positivity
  have hfun : (fun σ => exp (l * ((size n i (update n q c σ) : ℝ) - j)))
      = fun σ => exp (-l * j) * exp (l * size n i (update n q c σ)) := by
    funext σ; rw [← exp_add]; ring_nf
  rw [hfun, integral_const_mul, integral_exp_size]
  have hpk : pk n q c i = x ^ q := rfl
  rw [hpk]
  set r : ℝ := ((J : ℝ) / n) ^ q
  have hel : 1 ≤ exp l := one_le_exp hl
  have hel' : exp (-l) ≤ 1 := exp_le_one_iff.2 (by linarith)
  set P := x ^ q + (1 - S)
  have hP0 : 0 ≤ P := by simp only [P]; linarith
  have hP1 : P ≤ 1 := by simp only [P]; linarith
  have hhold : exp (-l * j) * (1 - P + P * exp l) ^ j = (exp (-l) * (1 - P) + P) ^ j := by
    rw [mul_comm (-l), exp_nat_mul, ← mul_pow]
    congr 1
    have : exp (-l) * exp l = 1 := by rw [← exp_add]; simp
    linear_combination P * this
  have hxr : x ^ q ≤ r := by
    have : x ≤ (J : ℝ) / n := div_le_div_of_nonneg_right (by exact_mod_cast hJ) hn.le
    exact pow_le_pow_left₀ (by positivity) this q
  set A := 1 - r + r * exp l
  have hA1 : 1 ≤ A := by have : 0 ≤ r := by positivity
                         nlinarith
  have hh1 : exp (-l) * (1 - P) + P ≤ 1 := by nlinarith
  have hh0 : 0 ≤ exp (-l) * (1 - P) + P := by have := exp_pos (-l); nlinarith
  have hout : 1 - x ^ q + x ^ q * exp l ≤ A := by nlinarith
  have hout0 : 0 ≤ 1 - x ^ q + x ^ q * exp l := by nlinarith
  rw [← mul_assoc, hhold]
  have hjn : j ≤ n := size_le n c i
  calc (exp (-l) * (1 - P) + P) ^ j * (1 - x ^ q + x ^ q * exp l) ^ (n - j)
      ≤ 1 * A ^ (n - j) := mul_le_mul (pow_le_one₀ hh0 hh1) (pow_le_pow_left₀ hout0 hout _)
        (by positivity) zero_le_one
    _ ≤ A ^ n := by rw [one_mul]; exact pow_le_pow_right₀ hA1 (by omega)

/-- **The low-`S` drift phase (Lemma `lem:supportincrement`), explicit form.** Fix a label `i`, integers
`m̲, J, h` with `J ≤ n`, reals `s`, `λ ≥ 0` and `K ≤ 0` such that `e^K` bounds the one-round mgf of
`support_mgf_step_q`. From any start, the probability that for every `t ≤ h` both `S_t ≤ s` and `N_i(t) < J` is at
most `exp(-λ(N_i(0) - m̲ + 1)) + exp(λ(J - 1 - N_i(0)) + hK)`. -/
theorem support_hit_q (c₀ : Config n) (i : Fin n) {mlow J h : ℕ} {s l K : ℝ} (hl : 0 ≤ l) (hJn : J ≤ n)
    (hK : (1 - ((mlow : ℝ) / n) ^ q + ((mlow : ℝ) / n) ^ q * exp (-l)) ^ (n - J)
        * (1 - s + s * exp l) ^ J ≤ exp K) (hK0 : K ≤ 0) :
    (chain n q c₀).real {ω | ∀ t ≤ h, ssum n q (ω t) ≤ s ∧ size n i (ω t) < J}
      ≤ exp (-(l * ((size n i c₀ : ℝ) - mlow + 1)))
        + exp (l * ((J : ℝ) - 1 - size n i c₀) + h * K) := by
  classical
  set μ := chain n q c₀
  set N : (ℕ → Config n) → ℕ → ℝ := fun ω t => (size n i (ω t) : ℝ) with hN
  set X : ℕ → (ℕ → Config n) → ℝ := fun t ω => -N ω t with hX
  set G : Set (Config n) := {c | ssum n q c ≤ s ∧ mlow ≤ size n i c ∧ size n i c ≤ J} with hG
  set A : ℕ → Set (ℕ → Config n) := fun t => {ω | ∀ r ≤ t, ω r ∈ G} with hA
  have hadapt : ∀ t, StronglyMeasurable[TwoChoices.hist n t] (X t) := fun t =>
    (TwoChoices.coord_adapted n (fun c => -(size n i c : ℝ)) le_rfl).stronglyMeasurable
  have hB : ∀ t ω, X (t + 1) ω - X t ω ≤ n := fun t ω => by
    simp only [hX, hN]
    have h1 : (size n i (ω t) : ℝ) ≤ n := by exact_mod_cast size_le n (ω t) i
    have h2 : (0 : ℝ) ≤ size n i (ω (t + 1)) := Nat.cast_nonneg _
    linarith
  have hAm : ∀ t, MeasurableSet[TwoChoices.hist n t] (A t) := fun t => by
    have : A t = ⋂ r, ⋂ (_ : r ≤ t), {ω : ℕ → Config n | ω r ∈ G} := by ext ω; simp [hA]
    rw [this]
    exact MeasurableSet.iInter fun r => MeasurableSet.iInter fun hr => TwoChoices.coord_mem_adapted_le n G hr
  have hstep : ∀ t, ∀ᵐ ω ∂μ, ω ∈ A t →
      μ[fun ω => exp (l * (X (t + 1) ω - X t ω)) | TwoChoices.hist n t] ω ≤ exp K := by
    intro t
    have hfun : (fun ω : ℕ → Config n => exp (l * (X (t + 1) ω - X t ω)))
        = fun ω => (fun c c' : Config n => exp (-l * ((size n i c' : ℝ) - size n i c))) (ω t) (ω (t + 1)) := by
      funext ω; simp only [hX, hN]; congr 1; ring
    have hc := GChain.condExp_pair (stepKernel n q) c₀
      (fun c c' : Config n => exp (-l * ((size n i c' : ℝ) - size n i c))) t
    rw [← chain_eq] at hc
    filter_upwards [hc] with ω hω hωA
    rw [hfun, hω, integral_stepKernel]
    obtain ⟨hD, hlow, hJ⟩ := hωA t le_rfl
    exact (support_mgf_step_q n q (ω t) i hlow hJ hJn hD hl).trans hK
  have hgen := exp_gated_maximal (μ := μ) X hadapt hl hB A hAm hstep
  have htel : ∀ ω t, (∀ r < t, ω ∈ A r) →
      ∑ r ∈ Finset.range t, (A r).indicator (fun ω => l * (X (r + 1) ω - X r ω) - K) ω
        = l * (N ω 0 - N ω t) - t * K := by
    intro ω t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro hst
      rw [Finset.sum_range_succ, ih fun r hr => hst r (hr.trans (Nat.lt_succ_self t)),
        Set.indicator_of_mem (hst t (Nat.lt_succ_self t))]
      simp only [hX]
      push_cast
      ring
  set N0 : ℝ := (size n i c₀ : ℝ)
  set a1 : ℝ := l * (N0 - mlow + 1)
  set a2 : ℝ := l * (N0 - J + 1) - h * K
  set ε : ℝ := exp (min a1 a2) with hε
  set E := {ω : ℕ → Config n | ∃ t ≤ h, ε ≤ exp (∑ r ∈ Finset.range t,
      (A r).indicator (fun ω => l * (X (r + 1) ω - X r ω) - K) ω)} with hE
  have hincl : {ω : ℕ → Config n | ∀ t ≤ h, ssum n q (ω t) ≤ s ∧ size n i (ω t) < J}
      ≤ᵐ[μ] E := by
    filter_upwards [chain_start n q c₀] with ω hω0
      (hω : ∀ t ≤ h, ssum n q (ω t) ≤ s ∧ size n i (ω t) < J)
    have hN0 : N ω 0 = N0 := by simp [hN, hω0, N0]
    by_cases hall : ∀ r ≤ h, mlow ≤ size n i (ω r)
    · refine ⟨h, le_rfl, exp_le_exp.2 ((min_le_right _ _).trans (le_of_eq_of_le rfl ?_))⟩
      rw [htel ω h fun r hr u hu => ⟨(hω u (hu.trans hr.le)).1, hall u (hu.trans hr.le),
        (hω u (hu.trans hr.le)).2.le⟩, hN0]
      have : N ω h + 1 ≤ J := by
        simp only [hN]; exact_mod_cast (hω h le_rfl).2
      have := mul_le_mul_of_nonneg_left (by linarith : N0 - J + 1 ≤ N0 - N ω h) hl
      simp only [a2]; linarith
    · push Not at hall
      have hex : ∃ r, r ≤ h ∧ size n i (ω r) < mlow := by
        obtain ⟨r, hr, hr'⟩ := hall; exact ⟨r, hr, hr'⟩
      set ts := Nat.find hex with hts
      obtain ⟨hts_le, hts_lt⟩ := Nat.find_spec hex
      have hbefore : ∀ r < ts, ω ∈ A r := fun r hr u hu => by
        have hut : u < ts := lt_of_le_of_lt hu hr
        have hmin := Nat.find_min hex hut
        push Not at hmin
        have huh : u ≤ h := (hut.le.trans hts_le)
        exact ⟨(hω u huh).1, hmin huh, (hω u huh).2.le⟩
      refine ⟨ts, hts_le, exp_le_exp.2 ((min_le_left _ _).trans ?_)⟩
      rw [htel ω ts hbefore, hN0]
      have : N ω ts + 1 ≤ mlow := by simp only [hN]; exact_mod_cast hts_lt
      have h1 := mul_le_mul_of_nonneg_left (by linarith : N0 - mlow + 1 ≤ N0 - N ω ts) hl
      have h2 : 0 ≤ -(ts * K) := by
        have : (0 : ℝ) ≤ ts := Nat.cast_nonneg _
        nlinarith
      simp only [a1]; linarith
  have hεpos : 0 < ε := exp_pos _
  have hP : μ.real E ≤ 1 / ε := by
    rw [le_div_iff₀ hεpos, mul_comm]; exact hgen ε h
  calc μ.real {ω | ∀ t ≤ h, ssum n q (ω t) ≤ s ∧ size n i (ω t) < J}
      ≤ μ.real E := by
        rw [measureReal_def, measureReal_def]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hincl)
    _ ≤ 1 / ε := hP
    _ = max (exp (-a1)) (exp (-a2)) := by
        rw [hε, one_div, ← exp_neg]
        rcases le_total a1 a2 with h' | h'
        · rw [min_eq_left h', max_eq_left (exp_le_exp.2 (neg_le_neg h'))]
        · rw [min_eq_right h', max_eq_right (exp_le_exp.2 (neg_le_neg h'))]
    _ ≤ exp (-a1) + exp (-a2) := max_le (le_add_of_nonneg_right (exp_pos _).le)
        (le_add_of_nonneg_left (exp_pos _).le)
    _ = _ := by
        rw [show -a2 = l * ((J : ℝ) - 1 - N0) + h * K by simp only [a2]; ring]

end ReportFacts.QSample
