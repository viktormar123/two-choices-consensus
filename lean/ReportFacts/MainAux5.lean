import ReportFacts.MainAux4

/-!
# The lower probability bound of Theorem `thm:main`

`lower_prob` is the second probability bound of Theorem `thm:main`, as in the report's "Proof of the probability
bounds in Theorem `thm:main`" (Appendix `app:proofs`): Theorem `thm:lower` with `L = n`
(`consensus_slow_twoChoices`), `c = π²/4 - ε` and `δ = (π²/(4c) - 1)/2`. For `ε ≥ π²/4` the event is "consensus
at time `0`", which is impossible from a start whose groups have at most `log n/2 < n` holders.
-/

open Real MeasureTheory ProbabilityTheory Filter Set

namespace ReportFacts.Main

open TwoChoices

/-- A consensus configuration has a group of all `n` agents. -/
lemma size_eq_of_consensus {n : ℕ} {c : Config n} (h : consensus n c) : ∃ i, size n i c = n := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i, ?_⟩
  unfold size
  rw [Finset.filter_true_of_mem fun v _ => hi v]
  simp

/-- **The lower probability bound of Theorem `thm:main`.** For every `ε > 0` there are `c, η > 0` and `n₀` such that
for `n ≥ n₀` and every start whose groups have at most `η·log n` holders, the probability of consensus at some
time `k ≤ (π²/4 - ε)·n/log n` is at most `n^{-c}`. -/
theorem lower_prob {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ c₀ : Config n,
      (∀ i, (size n i c₀ : ℝ) ≤ η * log n) →
      (chain n c₀).real {ω | ∃ k : ℕ, (k : ℝ) ≤ (π ^ 2 / 4 - ε) * n / log n ∧ consensus n (ω k)}
        ≤ (n : ℝ) ^ (-c) := by
  by_cases hεπ : ε < π ^ 2 / 4
  · set c' := π ^ 2 / 4 - ε with hc'def
    have hc' : 0 < c' := by rw [hc'def]; linarith
    have hq : 1 < π ^ 2 / (4 * c') := by
      rw [one_lt_div (by positivity)]; rw [hc'def]; linarith
    set δ := (π ^ 2 / (4 * c') - 1) / 2 with hδdef
    have hδ : 0 < δ := by rw [hδdef]; linarith
    obtain ⟨η, hη, n₁, hslow⟩ := consensus_slow_twoChoices hc' hδ
    set P := π ^ 2 / (4 * c' ^ 2)
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (max n₁ 1)).and
      (Tilt.ev_log_pow (2 * P / δ) 1 one_pos))
    refine ⟨δ / 2, by positivity, η, hη, n₀, fun n hn _ c₀ hc₀ => ?_⟩
    obtain ⟨hn1, hlog⟩ := hn₀ n hn
    rw [pow_one, rpow_one] at hlog
    have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
    have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast (le_of_max_le_right hn1)
    have hℓ : 0 ≤ log (n : ℝ) := log_nonneg hn1R
    set X := c' * n / log n
    have hX : 0 ≤ X := by positivity
    have h := hslow n (le_of_max_le_left hn1) ⌊X⌋₊ (Nat.floor_le hX) c₀ hc₀
    refine le_trans (measureReal_mono ?_) (h.trans ?_)
    · rintro ω ⟨k, hk, hcons⟩
      exact ⟨k, Nat.le_floor hk, size_eq_of_consensus hcons⟩
    · apply rpow_le_rpow_of_exponent_le hn1R
      have hPl : π ^ 2 * log n / (4 * c' ^ 2 * n) ≤ δ / 2 := by
        have e : π ^ 2 * log n / (4 * c' ^ 2 * n) = P * log n / n := by
          simp only [P]; field_simp
        rw [e, div_le_iff₀ hnR]
        have : P * log n ≤ δ / 2 * n := by
          have e2 : 2 * P / δ * log n = (P * log n) * (2 / δ) := by ring
          rw [e2] at hlog
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 / δ)).2 hlog
          calc P * log n ≤ n / (2 / δ) := this
            _ = δ / 2 * n := by field_simp
        linarith
      have e3 : 1 - π ^ 2 / (4 * c') = -2 * δ := by rw [hδdef]; ring
      rw [e3]
      linarith
  · push Not at hεπ
    refine ⟨1, one_pos, 1 / 2, by norm_num, 1, fun n hn _ c₀ hc₀ => ?_⟩
    have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
    have hlt : log (n : ℝ) < n := (log_le_sub_one_of_pos hnR).trans_lt (by linarith)
    have hnull : (chain n c₀) {ω | ∃ k : ℕ, (k : ℝ) ≤ (π ^ 2 / 4 - ε) * n / log n ∧ consensus n (ω k)} = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (chain_start n c₀))
      obtain ⟨k, hk, hcons⟩ := hω
      intro h0
      have hk0 : k = 0 := by
        have : (π ^ 2 / 4 - ε) * n / log n ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hnR.le)
            (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)))
        have : (k : ℝ) ≤ 0 := hk.trans this
        exact_mod_cast le_antisymm (by exact_mod_cast this) (Nat.zero_le k)
      subst hk0
      rw [h0] at hcons
      obtain ⟨i, hi⟩ := size_eq_of_consensus hcons
      have := hc₀ i
      rw [hi] at this
      have hl0 : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n))
      linarith
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    exact (rpow_pos_of_pos hnR _).le

/-- **Theorem `thm:main`, the two probability bounds.** Assume Theorem `thm:completion`. For every `ε > 0` there are
`c_ε, η_ε > 0` and `n₀` such that for `n ≥ n₀`:
* for every start, `ℙ(T > (π²/4 + ε)·n/log n) ≤ n^{-c_ε}`, where `T > x` means no consensus at any time `k ≤ x`;
* for every start whose largest group has at most `η_ε·log n` holders, `ℙ(T ≤ (π²/4 - ε)·n/log n) ≤ n^{-c_ε}`. -/
theorem main_prob (hcomp : ∃ C₀, 0 < C₀ ∧ Completion C₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n],
      (∀ c₀ : Config n,
        (chain n c₀).real {ω | ∀ k : ℕ, (k : ℝ) ≤ (π ^ 2 / 4 + ε) * n / log n → ¬ consensus n (ω k)}
          ≤ (n : ℝ) ^ (-c)) ∧
      (∀ c₀ : Config n, (∀ i, (size n i c₀ : ℝ) ≤ η * log n) →
        (chain n c₀).real {ω | ∃ k : ℕ, (k : ℝ) ≤ (π ^ 2 / 4 - ε) * n / log n ∧ consensus n (ω k)}
          ≤ (n : ℝ) ^ (-c)) := by
  obtain ⟨c₁, hc₁, n₁, hup⟩ := upper_uniform hcomp hε
  obtain ⟨c₂, hc₂, η, hη, n₂, hlow⟩ := lower_prob hε
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, η, hη, max (max n₁ n₂) 1, fun n hn _ => ⟨fun c₀ => ?_, fun c₀ hc₀ => ?_⟩⟩
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
    exact (hup n (le_of_max_le_left (le_of_max_le_left hn)) c₀).trans
      (rpow_le_rpow_of_exponent_le h1 (neg_le_neg (min_le_left _ _)))
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
    exact (hlow n (le_of_max_le_right (le_of_max_le_left hn)) c₀ hc₀).trans
      (rpow_le_rpow_of_exponent_le h1 (neg_le_neg (min_le_right _ _)))

end ReportFacts.Main
