import ReportFacts.BinomialPGF
import ReportFacts.Supermartingale

/-!
# Lemma `lem:comparison` (Growth bound), for any process with the report's one-step growth property

The report's proof uses one property of the 2-Choices dynamics: ignoring losses, a group of `j` holders
gains at most `Γ ~ Bin(n-j, (j/n)²)` holders in a round. We state this as the hypothesis `hgrowth`:
for every nondecreasing `ψ ≥ 0`, `𝔼[ψ(N_{t+1}) | 𝓕_t] ≤ 𝔼[ψ(j + Γ)]` at `j = N_t`.
Under it, the probability that the group reaches `L` holders within `H` rounds is at most
`e^{sH/n}·∏_{r=k}^{L-1}(1 + s/r²)⁻¹`, which is `e^{sH/n}·𝔼[e^{-sS_{k,L}}]` by `clock_transform`.
-/

open Real MeasureTheory ProbabilityTheory

namespace ReportFacts

/-! ### The potential `φ` -/

/-- `φ(j) = ∏_{k ≤ r < j} (1 + s/r²)`. -/
noncomputable def phi (k : ℕ) (s : ℝ) (j : ℕ) : ℝ := ∏ r ∈ Finset.Ico k j, (1 + s / (r : ℝ) ^ 2)

lemma phi_pos (k : ℕ) {s : ℝ} (hs : 0 ≤ s) (j : ℕ) : 0 < phi k s j :=
  Finset.prod_pos fun r _ => by positivity

lemma phi_self (k : ℕ) (s : ℝ) : phi k s k = 1 := by simp [phi]

/-- One more holder multiplies `φ` by a factor in `[1, 1 + s/j²]` when the level is at least `j ≥ 1`. -/
lemma phi_succ (k : ℕ) {s : ℝ} (hs : 0 ≤ s) (i : ℕ) :
    phi k s i ≤ phi k s (i + 1) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ i → phi k s (i + 1) ≤ phi k s i * (1 + s / (j : ℝ) ^ 2) := by
  by_cases hki : k ≤ i
  · have hrec : phi k s (i + 1) = phi k s i * (1 + s / (i : ℝ) ^ 2) := by
      simp only [phi]; rw [Finset.prod_Ico_succ_top hki]
    have hφ := (phi_pos k hs i).le
    refine ⟨?_, fun j hj hji => ?_⟩
    · rw [hrec]
      have : 1 ≤ 1 + s / (i : ℝ) ^ 2 := by have : 0 ≤ s / (i : ℝ) ^ 2 := by positivity
                                           linarith
      nlinarith
    · rw [hrec]
      have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
      have hji' : (j : ℝ) ≤ i := by exact_mod_cast hji
      have : s / (i : ℝ) ^ 2 ≤ s / (j : ℝ) ^ 2 := by gcongr
      nlinarith
  · have h1 : phi k s (i + 1) = 1 := by
      simp only [phi]; rw [Finset.Ico_eq_empty_of_le (by omega), Finset.prod_empty]
    have h2 : phi k s i = 1 := by
      simp only [phi]; rw [Finset.Ico_eq_empty_of_le (by omega), Finset.prod_empty]
    refine ⟨by rw [h1, h2], fun j _ _ => ?_⟩
    rw [h1, h2, one_mul]
    have : 0 ≤ s / (j : ℝ) ^ 2 := by positivity
    linarith

lemma phi_mono (k : ℕ) {s : ℝ} (hs : 0 ≤ s) : Monotone (phi k s) :=
  monotone_nat_of_le_succ fun i => (phi_succ k hs i).1

/-- `φ(j + g) ≤ φ(j)·(1 + s/j²)^g` for `j ≥ 1`. -/
lemma phi_add_le (k : ℕ) {s : ℝ} (hs : 0 ≤ s) {j : ℕ} (hj : 1 ≤ j) (g : ℕ) :
    phi k s (j + g) ≤ phi k s j * (1 + s / (j : ℝ) ^ 2) ^ g := by
  induction g with
  | zero => simp
  | succ g ih =>
    have h := (phi_succ k hs (j + g)).2 j hj (Nat.le_add_right j g)
    have hpos : 0 ≤ 1 + s / (j : ℝ) ^ 2 := by positivity
    calc phi k s (j + (g + 1)) = phi k s (j + g + 1) := by rw [Nat.add_assoc]
      _ ≤ phi k s (j + g) * (1 + s / (j : ℝ) ^ 2) := h
      _ ≤ phi k s j * (1 + s / (j : ℝ) ^ 2) ^ g * (1 + s / (j : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right ih hpos
      _ = phi k s j * (1 + s / (j : ℝ) ^ 2) ^ (g + 1) := by ring

/-! ### The binomial step -/

/-- `𝔼[ψ(j + Γ)]` for `Γ ~ Bin(n-j, (j/n)²)`, written as a finite sum. -/
noncomputable def binomStep (n : ℕ) (ψ : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ g ∈ Finset.range (n - j + 1),
    ((n - j).choose g : ℝ) * (((j : ℝ) / n) ^ 2) ^ g * (1 - ((j : ℝ) / n) ^ 2) ^ (n - j - g) * ψ (j + g)

/-- **The step of Lemma `lem:comparison`.** `𝔼[φ(j + Γ)] ≤ φ(j)·e^{s/n}` for `j ≤ n`. -/
lemma binomStep_phi_le (k : ℕ) {n j : ℕ} (hjn : j ≤ n) {s : ℝ} (hs : 0 ≤ s) :
    binomStep n (phi k s) j ≤ phi k s j * exp (s / n) := by
  have hφ := phi_pos k hs j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · -- An empty group stays empty.
    have hsum : binomStep n (phi k s) 0 = phi k s 0 := by
      rw [binomStep, Finset.sum_eq_single 0]
      · simp
      · intro g _ hg; simp [zero_pow hg]
      · intro h; simp at h
    rw [hsum]
    exact le_mul_of_one_le_right (phi_pos k hs 0).le (one_le_exp (by positivity))
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hj hjn)
    set p : ℝ := ((j : ℝ) / n) ^ 2 with hp
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := by
      rw [hp]
      have : (j : ℝ) / n ≤ 1 := (div_le_one hn0).mpr (by exact_mod_cast hjn)
      have : 0 ≤ (j : ℝ) / n := by positivity
      nlinarith
    set a : ℝ := s / (j : ℝ) ^ 2 with ha
    calc binomStep n (phi k s) j
        ≤ ∑ g ∈ Finset.range (n - j + 1),
            ((n - j).choose g : ℝ) * p ^ g * (1 - p) ^ (n - j - g) * (phi k s j * (1 + a) ^ g) := by
          refine Finset.sum_le_sum fun g _ => ?_
          have hw : 0 ≤ ((n - j).choose g : ℝ) * p ^ g * (1 - p) ^ (n - j - g) := by
            have : 0 ≤ 1 - p := by linarith
            positivity
          exact mul_le_mul_of_nonneg_left (phi_add_le k hs hj g) hw
      _ = phi k s j * (1 + p * a) ^ (n - j) := by
          rw [show 1 + p * a = p * (1 + a) + (1 - p) by ring, add_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [mul_pow]; ring
      _ ≤ phi k s j * exp (s / n) :=
          mul_le_mul_of_nonneg_left (comparison_step hj hjn hs) hφ.le

/-! ### The supermartingale and the growth bound -/

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒢 : Filtration ℕ m0}

/-- **Lemma `lem:comparison`, core form.** If the potential satisfies the one-step bound
`𝔼[φ(N_{t+1}) | 𝓕_t] ≤ φ(N_t)·e^{s/n}`, and `N_0 = k` almost surely, then
`ℙ(N_t ≥ L for some t ≤ H) ≤ e^{sH/n}·∏_{r=k}^{L-1}(1 + s/r²)⁻¹`. -/
theorem growth_bound_of_phi {n k L H : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s)
    (N : ℕ → Ω → ℕ) (hadapt : ∀ t, Measurable[𝒢 t] (N t)) (hbound : ∀ t ω, N t ω ≤ n)
    (hstart : ∀ᵐ ω ∂μ, N 0 ω = k)
    (hstep : ∀ t, μ[fun ω => phi k s (N (t + 1) ω) | 𝒢 t]
      ≤ᵐ[μ] fun ω => phi k s (N t ω) * exp (s / n)) :
    μ.real {ω | ∃ t ≤ H, L ≤ N t ω}
      ≤ exp (s * H / n) * ∏ r ∈ Finset.Ico k L, (1 + s / (r : ℝ) ^ 2)⁻¹ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- The discounted potential `X_t = e^{-st/n}·φ(N_t)`.
  set X : ℕ → Ω → ℝ := fun t ω => exp (-(s * t / n)) * phi k s (N t ω) with hX
  have hXmeas : ∀ t, StronglyMeasurable[𝒢 t] (X t) := fun t =>
    (measurable_const.mul ((Measurable.of_discrete (f := phi k s)).comp (hadapt t))).stronglyMeasurable
  have hXnn : ∀ t ω, 0 ≤ X t ω := fun t ω => mul_nonneg (exp_pos _).le (phi_pos k hs _).le
  have hXint : ∀ t, Integrable (X t) μ := fun t => by
    refine Integrable.of_bound ((hXmeas t).mono (𝒢.le t)).aestronglyMeasurable (phi k s n)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (hXnn t ω)]
    calc X t ω ≤ 1 * phi k s (N t ω) := by
          simp only [hX]
          exact mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr (by
            have : 0 ≤ s * t / n := by positivity
            linarith)) (phi_pos k hs _).le
      _ ≤ phi k s n := by rw [one_mul]; exact phi_mono k hs (hbound t ω)
  have hsuper : Supermartingale X 𝒢 μ := by
    refine supermartingale_nat hXmeas hXint fun t => ?_
    have hsmul : X (t + 1) = exp (-(s * (t + 1 : ℕ) / n)) • fun ω => phi k s (N (t + 1) ω) := by
      funext ω; simp [hX]
    rw [hsmul]
    filter_upwards [condExp_smul (μ := μ) (exp (-(s * (t + 1 : ℕ) / n)))
      (fun ω => phi k s (N (t + 1) ω)) (𝒢 t),
      hstep t] with ω h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul]
    calc exp (-(s * (t + 1 : ℕ) / n)) * μ[fun ω => phi k s (N (t + 1) ω) | 𝒢 t] ω
        ≤ exp (-(s * (t + 1 : ℕ) / n)) * (phi k s (N t ω) * exp (s / n)) :=
          mul_le_mul_of_nonneg_left h2 (exp_pos _).le
      _ = X t ω := by
          simp only [hX]
          rw [mul_comm (phi k s (N t ω)), ← mul_assoc, ← exp_add]
          congr 2
          push_cast
          field_simp
          ring
  -- Apply the maximal inequality at level `ε = e^{-sH/n}·φ(L)`.
  set ε := exp (-(s * H / n)) * phi k s L with hε
  have hεpos : 0 < ε := mul_pos (exp_pos _) (phi_pos k hs L)
  have hmax := supermartingale_maximal hsuper hXnn ε H
  have hX0 : μ[X 0] = 1 := by
    rw [integral_congr_ae (g := fun _ => (1 : ℝ)) (by
      filter_upwards [hstart] with ω hω
      simp [hX, hω, phi_self])]
    simp
  rw [hX0] at hmax
  have hsub : {ω | ∃ t ≤ H, L ≤ N t ω} ⊆ {ω | ∃ t ≤ H, ε ≤ X t ω} := by
    rintro ω ⟨t, ht, hL⟩
    refine ⟨t, ht, ?_⟩
    simp only [hε, hX]
    apply mul_le_mul _ (phi_mono k hs hL) (phi_pos k hs L).le (exp_pos _).le
    apply exp_le_exp.mpr
    have : (t : ℝ) ≤ H := by exact_mod_cast ht
    have : s * t / n ≤ s * H / n := by gcongr
    linarith
  have hP : μ.real {ω | ∃ t ≤ H, L ≤ N t ω} ≤ 1 / ε := by
    rw [le_div_iff₀ hεpos, mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hεpos.le) hmax
  calc μ.real {ω | ∃ t ≤ H, L ≤ N t ω} ≤ 1 / ε := hP
    _ = exp (s * H / n) * ∏ r ∈ Finset.Ico k L, (1 + s / (r : ℝ) ^ 2)⁻¹ := by
        rw [hε, phi, Finset.prod_inv_distrib, one_div, mul_inv, ← exp_neg, neg_neg]

/-- **Lemma `lem:comparison` (Growth bound), one opinion.** Let `N_t` be the size of one group, adapted to
`𝒢`, with `N_0 = k`, `N_t ≤ n`, and the one-step growth property `hgrowth`. Then for
`s ≥ 0` and every integer `H ≥ 0`,
`ℙ(N_t ≥ L for some t ≤ H) ≤ e^{sH/n}·∏_{r=k}^{L-1}(1 + s/r²)⁻¹`. -/
theorem growth_bound {n k L H : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s)
    (N : ℕ → Ω → ℕ) (hadapt : ∀ t, Measurable[𝒢 t] (N t)) (hbound : ∀ t ω, N t ω ≤ n)
    (hstart : ∀ ω, N 0 ω = k)
    (hgrowth : ∀ t (ψ : ℕ → ℝ), Monotone ψ → (∀ j, 0 ≤ ψ j) →
      μ[fun ω => ψ (N (t + 1) ω) | 𝒢 t] ≤ᵐ[μ] fun ω => binomStep n ψ (N t ω)) :
    μ.real {ω | ∃ t ≤ H, L ≤ N t ω}
      ≤ exp (s * H / n) * ∏ r ∈ Finset.Ico k L, (1 + s / (r : ℝ) ^ 2)⁻¹ := by
  refine growth_bound_of_phi hn hs N hadapt hbound (Filter.Eventually.of_forall hstart) fun t => ?_
  filter_upwards [hgrowth t (phi k s) (phi_mono k hs) fun j => (phi_pos k hs j).le] with ω h
  exact h.trans (binomStep_phi_le k (hbound t ω) hs)

omit [IsProbabilityMeasure μ] in
/-- The binomial growth property `hgrowth` of `growth_bound` implies the `φ`-form step used by
`growth_bound_of_phi`, for every `k` and `s ≥ 0`. -/
lemma phi_step_of_growth {n : ℕ} (N : ℕ → Ω → ℕ) (hbound : ∀ t ω, N t ω ≤ n)
    (hgrowth : ∀ t (ψ : ℕ → ℝ), Monotone ψ → (∀ j, 0 ≤ ψ j) →
      μ[fun ω => ψ (N (t + 1) ω) | 𝒢 t] ≤ᵐ[μ] fun ω => binomStep n ψ (N t ω))
    (k : ℕ) {s : ℝ} (hs : 0 ≤ s) (t : ℕ) :
    μ[fun ω => phi k s (N (t + 1) ω) | 𝒢 t] ≤ᵐ[μ] fun ω => phi k s (N t ω) * exp (s / n) := by
  filter_upwards [hgrowth t (phi k s) (phi_mono k hs) fun j => (phi_pos k hs j).le] with ω h
  exact h.trans (binomStep_phi_le k (hbound t ω) hs)

/-- **Lemma `lem:comparison` (Growth bound), several opinions.** If each selected opinion `i ∈ I` satisfies
the hypotheses of `growth_bound_of_phi` with initial size `k i`, then the probability that one of them
reaches `L` holders within `H` rounds is at most `e^{sH/n}·∑_i ∏_{r=k_i}^{L-1}(1 + s/r²)⁻¹`. No
independence between opinions is needed. -/
theorem growth_bound_union {ι : Type*} (I : Finset ι) {n L H : ℕ} (hn : 0 < n) {s : ℝ}
    (hs : 0 ≤ s) (k : ι → ℕ) (N : ι → ℕ → Ω → ℕ)
    (hadapt : ∀ i t, Measurable[𝒢 t] (N i t)) (hbound : ∀ i t ω, N i t ω ≤ n)
    (hstart : ∀ i, ∀ᵐ ω ∂μ, N i 0 ω = k i)
    (hstep : ∀ i t, μ[fun ω => phi (k i) s (N i (t + 1) ω) | 𝒢 t]
      ≤ᵐ[μ] fun ω => phi (k i) s (N i t ω) * exp (s / n)) :
    μ.real {ω | ∃ i ∈ I, ∃ t ≤ H, L ≤ N i t ω}
      ≤ exp (s * H / n) * ∑ i ∈ I, ∏ r ∈ Finset.Ico (k i) L, (1 + s / (r : ℝ) ^ 2)⁻¹ := by
  have hset : {ω | ∃ i ∈ I, ∃ t ≤ H, L ≤ N i t ω} = ⋃ i ∈ I, {ω | ∃ t ≤ H, L ≤ N i t ω} := by
    ext ω; simp
  rw [hset, Finset.mul_sum]
  refine (measureReal_biUnion_finset_le I _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact growth_bound_of_phi hn hs (N i) (hadapt i) (hbound i) (hstart i) (hstep i)

end ReportFacts
