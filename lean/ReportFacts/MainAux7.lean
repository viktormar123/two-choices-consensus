import ReportFacts.MainAux6

/-!
# Corollary `cor:seed`: the two lower bounds

* `seed_reach`: the seed's own clock. Lemma `lem:comparison` (`growth_bound_of_phi` with `chain_phi_step`) with
  `s = δM²`, `log(1+x) ≥ x/(1+δ)` for `0 ≤ x ≤ δ` and `∑_{j=M}^{n-1} j⁻² ≥ 1/M - 1/n`: for `c·λ < 1`, a seed of
  `M ∈ [(λ-θ)log n, (λ+θ)log n]` holders reaches `n` holders within `c·n/log n` rounds only with probability
  `≤ n^{-a}`.
* `rivals_reach`: Theorem `thm:lower` with target `L = n` for the other opinions (`lower_bound_twoChoices`): for
  `0 < c < π²/4`, if every other group has at most `η log n` holders, none of them reaches `n` within
  `c·n/log n` rounds except with probability `≤ n^{-a}`.
-/

open Real MeasureTheory ProbabilityTheory Filter Set

namespace ReportFacts.Main

open TwoChoices

/-- `∑_{r=M}^{N-1} r⁻² ≥ 1/M - 1/N` for `1 ≤ M ≤ N`. -/
lemma sum_inv_sq_ge {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    1 / (M : ℝ) - 1 / N ≤ ∑ r ∈ Finset.Ico M N, 1 / (r : ℝ) ^ 2 := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ N hMN ih =>
    rw [Finset.sum_Ico_succ_top hMN]
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast hM.trans hMN
    have h : 1 / (N : ℝ) - 1 / ((N + 1 : ℕ) : ℝ) ≤ 1 / (N : ℝ) ^ 2 := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- `(1 + x)⁻¹ ≤ e^{-x/(1+δ)}` for `0 ≤ x ≤ δ`. -/
lemma inv_one_add_le {x δ : ℝ} (hx : 0 ≤ x) (hxδ : x ≤ δ) : (1 + x)⁻¹ ≤ exp (-(x / (1 + δ))) := by
  have h1 : 0 < 1 + x := by linarith
  have hlog : x / (1 + δ) ≤ log (1 + x) := by
    have := one_sub_inv_le_log_of_pos h1
    have e : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
    rw [e] at this
    exact (div_le_div_of_nonneg_left hx h1 (by linarith)).trans this
  rw [← exp_log (inv_pos.2 h1), log_inv]
  exact exp_le_exp.2 (by linarith)

/-- **The product bound for the seed's clock.** For `1 ≤ M ≤ N`, `δ > 0` and `s = δM²`:
`∏_{r=M}^{N-1}(1 + s/r²)⁻¹ ≤ exp(-s/(1+δ)·(1/M - 1/N))`. -/
lemma prod_seed_le {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) {δ : ℝ} (hδ : 0 < δ) :
    ∏ r ∈ Finset.Ico M N, (1 + δ * (M : ℝ) ^ 2 / (r : ℝ) ^ 2)⁻¹
      ≤ exp (-(δ * (M : ℝ) ^ 2 / (1 + δ) * (1 / (M : ℝ) - 1 / N))) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  calc ∏ r ∈ Finset.Ico M N, (1 + δ * (M : ℝ) ^ 2 / (r : ℝ) ^ 2)⁻¹
      ≤ ∏ r ∈ Finset.Ico M N, exp (-(δ * (M : ℝ) ^ 2 / (r : ℝ) ^ 2 / (1 + δ))) := by
        refine Finset.prod_le_prod₀ (fun r _ => by positivity) fun r hr => ?_
        have hr' : (M : ℝ) ≤ r := by exact_mod_cast (Finset.mem_Ico.1 hr).1
        have hr0 : (0 : ℝ) < r := hM0.trans_le hr'
        refine inv_one_add_le (by positivity) ?_
        rw [div_le_iff₀ (by positivity)]
        have : (M : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := pow_le_pow_left₀ hM0.le hr' 2
        nlinarith
    _ = exp (-(δ * (M : ℝ) ^ 2 / (1 + δ) * ∑ r ∈ Finset.Ico M N, 1 / (r : ℝ) ^ 2)) := by
        rw [← exp_sum]
        congr 1
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
    _ ≤ exp (-(δ * (M : ℝ) ^ 2 / (1 + δ) * (1 / (M : ℝ) - 1 / N))) := by
        apply exp_le_exp.2
        have : 0 ≤ δ * (M : ℝ) ^ 2 / (1 + δ) := by positivity
        nlinarith [sum_inv_sq_ge hM hMN]

/-- `n^{-a} = exp(-a·log n)`. -/
lemma rpow_neg_eq_exp {n : ℕ} (hn : 0 < n) (a : ℝ) : (n : ℝ) ^ (-a) = exp (-(a * log n)) := by
  rw [rpow_def_of_pos (by exact_mod_cast hn)]; ring_nf

/-- **The seed's clock (Corollary `cor:seed`, lower bound for the seed).** Fix `λ > 0` and `c ≥ 0` with `c·λ < 1`.
There are `a, θ > 0` and `n₀` such that for `n ≥ n₀` and every start with a group `i_s` of
`|N_{i_s}(0) - λ log n| ≤ θ log n` holders, the probability that this group reaches `n` holders within
`⌊c·n/log n⌋` rounds is at most `n^{-a}`. -/
theorem seed_reach {lam c : ℝ} (hlam : 0 < lam) (hc0 : 0 ≤ c) (hc : c * lam < 1) :
    ∃ a : ℝ, 0 < a ∧ ∃ θ : ℝ, 0 < θ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ (c₀ : Config n) (i : Fin n),
      |(size n i c₀ : ℝ) - lam * log n| ≤ θ * log n →
      (chain n c₀).real {ω | ∃ t ≤ ⌊c * n / log n⌋₊, n ≤ size n i (ω t)} ≤ (n : ℝ) ^ (-a) := by
  set γ := (1 - c * lam) / 4 with hγdef
  have hγ : 0 < γ := by rw [hγdef]; linarith
  set θ := min (lam / 2) (γ / (c + 1)) with hθdef
  have hθ : 0 < θ := lt_min (by positivity) (by positivity)
  have hθlam : θ ≤ lam / 2 := min_le_left _ _
  have hcθ : c * θ ≤ γ := by
    have h1 : θ ≤ γ / (c + 1) := min_le_right _ _
    have h2 : c * θ ≤ c * (γ / (c + 1)) := mul_le_mul_of_nonneg_left h1 hc0
    have h3 : c * (γ / (c + 1)) ≤ γ := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    linarith
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((Tilt.ev_le_log 1).and
    (Tilt.ev_log_pow ((lam + θ) / γ) 1 one_pos))
  refine ⟨γ ^ 2 * (lam / 2), by positivity, θ, hθ, max n₀ 1, fun n hn _ c₀ i hi => ?_⟩
  obtain ⟨hℓ1, hlog⟩ := hn₀ n (le_of_max_le_left hn)
  rw [pow_one, rpow_one] at hlog
  have hnpos : 0 < n := Nat.pos_of_neZero n
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  set ℓ := log (n : ℝ)
  have hℓ0 : 0 < ℓ := by linarith
  set M := size n i c₀
  have hMlo : (lam - θ) * ℓ ≤ M := by have := (abs_le.1 hi).1; linarith
  have hMhi : (M : ℝ) ≤ (lam + θ) * ℓ := by have := (abs_le.1 hi).2; linarith
  have hMlo' : lam / 2 * ℓ ≤ M := le_trans (by nlinarith) hMlo
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hMlo'
  have hM1 : 1 ≤ M := by exact_mod_cast hM0
  have hMn : M ≤ n := size_le n i c₀
  set s := γ * (M : ℝ) ^ 2
  have hs : 0 ≤ s := by positivity
  set H := ⌊c * n / ℓ⌋₊
  have hstart : ∀ᵐ ω ∂(chain n c₀), size n i (ω 0) = M := by
    filter_upwards [chain_start n c₀] with ω hω; rw [hω]
  have hgb := growth_bound_of_phi (μ := chain n c₀) (𝒢 := hist n) (L := n) (H := H) hnpos hs
    (fun t ω => size n i (ω t)) (fun t => size_adapted n i t) (fun t ω => size_le n i (ω t)) hstart
    (fun t => chain_phi_step n c₀ i M hs t)
  refine hgb.trans ?_
  have hprod := prod_seed_le hM1 hMn hγ
  have hHle : (H : ℝ) ≤ c * n / ℓ := Nat.floor_le (by positivity)
  calc exp (s * H / n) * ∏ r ∈ Finset.Ico M n, (1 + s / (r : ℝ) ^ 2)⁻¹
      ≤ exp (s * (c / ℓ)) * exp (-(γ * (M : ℝ) ^ 2 / (1 + γ) * (1 / (M : ℝ) - 1 / n))) := by
        apply mul_le_mul _ hprod (Finset.prod_nonneg fun r _ => by positivity) (exp_pos _).le
        apply exp_le_exp.2
        rw [div_le_iff₀ hnR]
        have : (H : ℝ) ≤ c / ℓ * n := by rw [div_mul_eq_mul_div]; exact hHle
        nlinarith
    _ = exp (γ * M * (c * M / ℓ - (1 - M / n) / (1 + γ))) := by
        rw [← exp_add]; congr 1
        field_simp
        ring
    _ ≤ exp (-(γ ^ 2 * (lam / 2) * ℓ)) := by
        apply exp_le_exp.2
        -- `c·M/ℓ ≤ 1 - 3γ` and `(1 - M/n)/(1+γ) ≥ 1 - 2γ`.
        have h1 : c * M / ℓ ≤ 1 - 3 * γ := by
          rw [div_le_iff₀ hℓ0]
          have : c * M ≤ c * ((lam + θ) * ℓ) := mul_le_mul_of_nonneg_left hMhi hc0
          have e : 1 - 3 * γ = c * lam + γ := by rw [hγdef]; ring
          rw [e]; nlinarith
        have hMn' : (M : ℝ) / n ≤ γ := by
          rw [div_le_iff₀ hnR]
          have e : (lam + θ) / γ * ℓ = (lam + θ) * ℓ / γ := by ring
          rw [e, div_le_iff₀ hγ] at hlog
          nlinarith
        have h2 : 1 - 2 * γ ≤ (1 - M / n) / (1 + γ) := by
          rw [le_div_iff₀ (by linarith)]; nlinarith
        have h3 : c * M / ℓ - (1 - M / n) / (1 + γ) ≤ -γ := by linarith
        have h4 : γ * M * (c * M / ℓ - (1 - M / n) / (1 + γ)) ≤ γ * M * (-γ) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        have h5 : γ * M * (-γ) ≤ -(γ ^ 2 * (lam / 2) * ℓ) := by nlinarith
        linarith
    _ = (n : ℝ) ^ (-(γ ^ 2 * (lam / 2))) := (rpow_neg_eq_exp hnpos _).symm

/-- **The rivals (Theorem `thm:lower` with `L = n`).** For `0 < c < π²/4` there are `a, η > 0` and `n₀` such that for
`n ≥ n₀`, every start and every set `I` of opinions with at most `η log n` initial holders each, the probability
that one of them reaches `n` holders within `⌊c·n/log n⌋` rounds is at most `n^{-a}`. -/
theorem rivals_reach {c : ℝ} (hc0 : 0 < c) (hc : c < π ^ 2 / 4) :
    ∃ a : ℝ, 0 < a ∧ ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ (c₀ : Config n) (I : Finset (Fin n)),
      (∀ i ∈ I, (size n i c₀ : ℝ) ≤ η * log n) →
      (chain n c₀).real {ω | ∃ i ∈ I, ∃ t ≤ ⌊c * n / log n⌋₊, n ≤ size n i (ω t)} ≤ (n : ℝ) ^ (-a) := by
  have hq : 1 < π ^ 2 / (4 * c) := by rw [one_lt_div (by positivity)]; linarith
  set δ := (π ^ 2 / (4 * c) - 1) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  obtain ⟨η, hη, n₁, hlow⟩ := lower_bound_twoChoices hc0 hδ
  set P := π ^ 2 / (4 * c ^ 2)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (max n₁ 2)).and
    (Tilt.ev_log_pow (2 * P / δ) 1 one_pos))
  refine ⟨δ / 2, by positivity, η, hη, n₀, fun n hn _ c₀ I hI => ?_⟩
  obtain ⟨hn1, hlog⟩ := hn₀ n hn
  rw [pow_one, rpow_one] at hlog
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn1
  have hℓ : 0 < log (n : ℝ) := log_pos (by linarith)
  have hlogn : log (n : ℝ) ≤ n := (log_le_sub_one_of_pos hnR).trans (by linarith)
  have h := hlow n (le_of_max_le_left hn1) n ⌊c * n / log n⌋₊ hlogn le_rfl
    (Nat.floor_le (by positivity)) c₀ I hI
  refine h.trans (rpow_le_rpow_of_exponent_le (by linarith) ?_)
  have hPl : π ^ 2 * log n / (4 * c ^ 2 * n) ≤ δ / 2 := by
    have e : π ^ 2 * log n / (4 * c ^ 2 * n) = P * log n / n := by simp only [P]; field_simp
    rw [e, div_le_iff₀ hnR]
    have e2 : 2 * P / δ * log n = (P * log n) * (2 / δ) := by ring
    rw [e2] at hlog
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 / δ)).2 hlog
    have e3 : (n : ℝ) / (2 / δ) = δ / 2 * n := by field_simp
    linarith
  have e3 : 1 - π ^ 2 / (4 * c) = -2 * δ := by rw [hδdef]; ring
  rw [e3]
  linarith

end ReportFacts.Main
