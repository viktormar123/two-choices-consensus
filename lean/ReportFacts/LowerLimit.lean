import ReportFacts.TwoChoices

/-!
# Theorem `thm:lower`: the `o(1)` and limit forms

Theorem `thm:lower` of the report states three things. The explicit-`δ` form is `lower_bound_twoChoices`
(`TwoChoices.lean`). This file derives the other two from it, for the 2-Choices chain on `n + 1` agents
(indexed by `n + 1` so that there is at least one agent, as in `qlower` and `diversity_tendsto`).

* `lower_bound_littleO`: the `o(1)` form. For starts, sets of opinions, targets `log n ≤ L ≤ n` and
  horizons `H ≤ c·n/log n`, all depending on `n`, with the largest initial group in the set of size
  `o(log n)`, the probability that one of the opinions reaches `L` holders within `H` rounds is at most
  `n^{1-π²/(4c)+π² log n/(4c²L)+δ}` eventually, for every `δ > 0`.
* `lower_tendsto`: the "in particular". If the largest initial group has `o(log n)` holders and
  `c < π²/4`, then `ℙ(T ≤ c·n/log n) → 0`, where `T` is the consensus time.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology

namespace ReportFacts

open TwoChoices

/-- **Theorem `thm:lower`, `o(1)` form.** Fix `c > 0`. For every `n` take a start `c₀ n` on `n + 1` agents, a set
`I n` of opinions, a target `L n` and a horizon `H n` on `m = n + 1` agents, such that eventually
`log m ≤ L n ≤ m` and `H n ≤ c·m/log m`, and such that the largest initial group in `I n` has `o(log n)` holders (for every `η > 0`,
eventually every opinion of `I n` has at most `η·log n` holders). Then for every `δ > 0`, eventually the probability
that one of the opinions of `I n` reaches `L n` holders within `H n` rounds is at most
`n^{1-π²/(4c)+π² log n/(4c²L)+δ}`. That is, the bound holds with `o(1)` in place of `δ`. -/
theorem lower_bound_littleO {c : ℝ} (hc : 0 < c)
    (c₀ : ∀ n : ℕ, Config (n + 1)) (I : ∀ n : ℕ, Finset (Fin (n + 1))) (L H : ℕ → ℕ)
    (hL : ∀ᶠ n in atTop, log ((n + 1 : ℕ) : ℝ) ≤ L n ∧ L n ≤ n + 1)
    (hH : ∀ᶠ n in atTop, (H n : ℝ) ≤ c * ((n + 1 : ℕ) : ℝ) / log ((n + 1 : ℕ) : ℝ))
    (hsmall : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
      ∀ i ∈ I n, (size (n + 1) i (c₀ n) : ℝ) ≤ η * log ((n + 1 : ℕ) : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, (chain (n + 1) (c₀ n)).real
        {ω | ∃ i ∈ I n, ∃ t ≤ H n, L n ≤ size (n + 1) i (ω t)}
      ≤ ((n + 1 : ℕ) : ℝ) ^ (1 - π ^ 2 / (4 * c)
          + π ^ 2 * log ((n + 1 : ℕ) : ℝ) / (4 * c ^ 2 * L n) + δ) := by
  obtain ⟨η, hη, n₀, h⟩ := lower_bound_twoChoices hc hδ
  filter_upwards [hL, hH, hsmall η hη, eventually_ge_atTop n₀] with n hLn hHn hs hn₀
  exact h (n + 1) (by omega) (L n) (H n) hLn.1 hLn.2 hHn (c₀ n) (I n) hs

/-- **Theorem `thm:lower`, "in particular".** Fix `c < π²/4`. For every `n` take a start `c₀ n` on `n + 1` agents
in which the largest group has `o(log n)` holders (for every `η > 0`, eventually all groups have at most
`η·log n` holders). Then the probability that consensus is reached within `c·n/log n` rounds tends to `0`:
`ℙ(T ≤ c·n/log n) → 0`. (Rounds are integers, so `T ≤ c·n/log n` means `T ≤ ⌊c·n/log n⌋`.) -/
theorem lower_tendsto {c : ℝ} (hc : c < π ^ 2 / 4) (c₀ : ∀ n : ℕ, Config (n + 1))
    (hsmall : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
      ∀ i, (size (n + 1) i (c₀ n) : ℝ) ≤ η * log ((n + 1 : ℕ) : ℝ)) :
    Tendsto (fun n : ℕ => (chain (n + 1) (c₀ n)).real
        {ω | ∃ t ≤ ⌊c * ((n + 1 : ℕ) : ℝ) / log ((n + 1 : ℕ) : ℝ)⌋₊, ∃ i, size (n + 1) i (ω t) = n + 1})
      atTop (𝓝 0) := by
  have hP : 0 < π ^ 2 / 4 := by positivity
  set c' := max c (π ^ 2 / 8) with hc'
  have hc'0 : 0 < c' := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hc'P : c' < π ^ 2 / 4 := max_lt hc (by linarith)
  set g := π ^ 2 / (4 * c') - 1 with hg
  have hg0 : 0 < g := by
    have : 1 < π ^ 2 / (4 * c') := by rw [one_lt_div (by positivity)]; linarith
    linarith
  obtain ⟨η, hη, n₀, h⟩ := consensus_slow_twoChoices hc'0 (show 0 < g / 3 by positivity)
  -- `log m / m → 0`, so the correction term `π² log m/(4c'²m)` is eventually at most `g/3`.
  have hlogm : Tendsto (fun n : ℕ => log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)) |>.congr fun n => by simp
  have hK : 0 < π ^ 2 / (4 * c' ^ 2) := by positivity
  have hcorr : ∀ᶠ n : ℕ in atTop,
      log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ g / 3 / (π ^ 2 / (4 * c' ^ 2)) :=
    (hlogm.eventually (ge_mem_nhds (by positivity)))
  have hlim : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(g / 3))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => measureReal_nonneg) ?_
  filter_upwards [hsmall η hη, eventually_ge_atTop n₀, hcorr] with n hn hn₀ hcn
  set m := n + 1 with hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hlog0 : 0 ≤ log (m : ℝ) := log_natCast_nonneg m
  have hH : ((⌊c * m / log m⌋₊ : ℕ) : ℝ) ≤ c' * m / log m := by
    rcases le_or_gt 0 (c * m / log m) with h0 | h0
    · refine (Nat.floor_le h0).trans ?_
      gcongr
      exact le_max_left _ _
    · rw [Nat.floor_eq_zero.mpr (by linarith)]
      push_cast
      positivity
  have hb := h m (by omega) ⌊c * m / log m⌋₊ hH (c₀ n) hn
  refine hb.trans (rpow_le_rpow_of_exponent_le hm1 ?_)
  have hmpos : (0 : ℝ) < m := by linarith
  have : π ^ 2 * log (m : ℝ) / (4 * c' ^ 2 * m) = π ^ 2 / (4 * c' ^ 2) * (log m / m) := by
    field_simp
  rw [this]
  have h3 : π ^ 2 / (4 * c' ^ 2) * (log (m : ℝ) / m) ≤ g / 3 := by
    rw [le_div_iff₀ hK] at hcn
    linarith
  have : 1 - π ^ 2 / (4 * c') = -g := by rw [hg]; ring
  linarith

end ReportFacts
