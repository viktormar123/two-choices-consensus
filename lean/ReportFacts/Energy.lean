import ReportFacts.EnergyDrift
import ReportFacts.Centers

/-!
# Lemma `lem:energy` (Tracking) for the 2-Choices chain

This file follows the report's proof (Appendix). The centers enter through a deterministic sequence of vectors
`Y_t` (`Y t k = N̄_k(t)` at integer times) with mass `n`, coordinates in `[0,B]`, and one-round error
`|Y_{t+1} - Y_t - f(Y_t)/n|² ≤ B²/n`. Let `Ψ_t` be the energy against `Y_t`, and let `Ψ̃_{t+1}` be the energy after
clipping the counts at `B`. Put `G = 1 + 14B/n` and

`ξ_t = ∑_{r<t} 𝟙{r < T_{J'}}·G^{-(r+1)}·(Ψ̃_{r+1} - 𝔼[Ψ̃_{r+1} ∣ 𝓕_r])`.

* `ξ` is a martingale, so `ξ²` is a submartingale. Its second moment is `∑_r 𝔼[(increment)²]`, and each
  increment has conditional variance at most `(4B/n)²·D ≤ (4B/n)²·B` (`variance_clipE`).
* Doob's maximal inequality: `ℙ(max_{t≤H} ξ_t² ≥ 1) ≤ 𝔼ξ_H² ≤ H·(4B/n)²·B`.
* On the complement, the drift bound `energy_drift` gives `G^{-t}(1 + Ψ_t) ≤ 1 + ξ_t < 2` for `t ≤ H` before
  `T_{J'}`. So `Ψ_t ≤ 2G^H` and, by Cauchy–Schwarz (`dbar_lip`), `|D_t - D̄_t| ≤ 2·(2B·G^H)^{1/2}`.
-/

open MeasureTheory ProbabilityTheory Real

namespace ReportFacts.TwoChoices

variable {n : ℕ} [NeZero n]

/-- **Tower property for one round.** For a bounded `𝓕_t`-measurable `W`:
`𝔼[W·F(C_{t+1})] = 𝔼[W·∫F(update(C_t, σ))dσ]`. -/
lemma chain_tower (c₀ : Config n) {t : ℕ} {W : (ℕ → Config n) → ℝ}
    (hW : StronglyMeasurable[hist n t] W) {C : ℝ} (hWb : ∀ ω, |W ω| ≤ C) (F : Config n → ℝ) :
    ∫ ω, W ω * F (ω (t + 1)) ∂(chain n c₀)
      = ∫ ω, W ω * ∫ σ, F (update n (ω t) σ) ∂(sampleLaw n) ∂(chain n c₀) := by
  set μ := chain n c₀
  have hWm : StronglyMeasurable W := hW.mono ((hist n).le t)
  have hYint : Integrable (fun ω : ℕ → Config n => F (ω (t + 1))) μ := by
    simpa using integrable_mul_coord (A := fun _ => 1) stronglyMeasurable_const (by simp) F (t + 1) μ
  have hWYint : Integrable ((W * fun ω : ℕ → Config n => F (ω (t + 1)))) μ := by
    refine Integrable.of_bound (C := C * ∑ z, |F z|)
      (hWm.mul (coord_measurable n F (t + 1)).stronglyMeasurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
    have hF : |F (ω (t + 1))| ≤ ∑ z, |F z| :=
      Finset.single_le_sum (f := fun z => |F z|) (fun z _ => abs_nonneg _) (Finset.mem_univ _)
    exact mul_le_mul (hWb ω) hF (abs_nonneg _) ((abs_nonneg _).trans (hWb ω))
  have h := integral_condExp (μ := μ) ((hist n).le t) (f := W * fun ω => F (ω (t + 1)))
  refine (h.symm.trans ?_)
  refine integral_congr_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hW hWYint hYint,
    chain_condExp_next n c₀ F t] with ω h1 h2
  rw [h1, Pi.mul_apply, h2]

omit [NeZero n] in
lemma clipE_mem {B : ℝ} {z : Fin n → ℝ} (hz0 : ∀ k, 0 ≤ z k) (hzB : ∀ k, z k ≤ B) (u : Config n) :
    0 ≤ clipE n B z u ∧ clipE n B z u ≤ B ^ 2 := by
  refine ⟨clipE_nonneg n B z u, ?_⟩
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  unfold clipE
  rcases eq_or_lt_of_le hn with h | h
  · rw [← h, div_zero]; exact sq_nonneg _
  rw [div_le_iff₀ h]
  calc ∑ k, (min (size n k u : ℝ) B - z k) ^ 2 ≤ ∑ _k : Fin n, B ^ 2 := Finset.sum_le_sum fun k _ => by
        have h1 : 0 ≤ min (size n k u : ℝ) B := le_min (Nat.cast_nonneg _) ((hz0 k).trans (hzB k))
        have h2 := min_le_right (size n k u : ℝ) B
        exact sq_le_sq' (by linarith [hz0 k, hzB k]) (by linarith [hz0 k, hzB k])
    _ = B ^ 2 * n := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

section Martingale

variable (c₀ : Config n) (Y : ℕ → Fin n → ℝ) (B : ℝ) (J : ℕ)

/-- `G = 1 + 14B/n`. -/
noncomputable def growth (B : ℝ) : ℝ := 1 + 14 * B / n

/-- `𝔼[Ψ̃_{t+1} ∣ C_t = c]`. -/
noncomputable def Qv (t : ℕ) (c : Config n) : ℝ := ∫ σ, clipE n B (Y (t + 1)) (update n c σ) ∂(sampleLaw n)

/-- The martingale increment `𝟙{t < T_J}·G^{-(t+1)}·(Ψ̃_{t+1} - 𝔼[Ψ̃_{t+1} ∣ 𝓕_t])`. -/
noncomputable def inc (t : ℕ) (ω : ℕ → Config n) : ℝ :=
  below J t ω * ((growth (n := n) B ^ (t + 1))⁻¹ *
    (clipE n B (Y (t + 1)) (ω (t + 1)) - Qv Y B t (ω t)))

/-- `ξ_t = ∑_{r<t} inc_r`. -/
noncomputable def xi (t : ℕ) (ω : ℕ → Config n) : ℝ := ∑ r ∈ Finset.range t, inc Y B J r ω

variable {Y B J}

omit [NeZero n] in
lemma growth_ge_one (hB : 0 ≤ B) : 1 ≤ growth (n := n) B := by
  unfold growth; have : 0 ≤ 14 * B / n := by positivity
  linarith

omit [NeZero n] in
lemma inv_growth_pow_mem (hB : 0 ≤ B) (t : ℕ) :
    0 ≤ (growth (n := n) B ^ t)⁻¹ ∧ (growth (n := n) B ^ t)⁻¹ ≤ 1 :=
  ⟨inv_nonneg.2 (pow_nonneg (zero_le_one.trans (growth_ge_one hB)) _),
    inv_le_one_of_one_le₀ (one_le_pow₀ (growth_ge_one hB))⟩

omit [NeZero n] in
/-- A bound for any function of a configuration. -/
lemma abs_le_sum_abs (F : Config n → ℝ) (c : Config n) : |F c| ≤ ∑ z, |F z| :=
  Finset.single_le_sum (f := fun z => |F z|) (fun z _ => abs_nonneg _) (Finset.mem_univ _)

/-- The bound `|inc_t| ≤ M_t`. -/
noncomputable def incBound (Y : ℕ → Fin n → ℝ) (B : ℝ) (t : ℕ) : ℝ :=
  ∑ z, |clipE n B (Y (t + 1)) z| + ∑ z, |Qv Y B t z|

lemma abs_inc_le (hB : 0 ≤ B) (t : ℕ) (ω : ℕ → Config n) : |inc Y B J t ω| ≤ incBound Y B t := by
  unfold inc incBound
  obtain ⟨hb0, hb1⟩ := below_mem J t ω
  obtain ⟨hg0, hg1⟩ := inv_growth_pow_mem (n := n) hB (t + 1)
  rw [abs_mul, abs_mul, abs_of_nonneg hb0, abs_of_nonneg hg0]
  have h3 : |clipE n B (Y (t + 1)) (ω (t + 1)) - Qv Y B t (ω t)|
      ≤ ∑ z, |clipE n B (Y (t + 1)) z| + ∑ z, |Qv Y B t z| :=
    (abs_sub _ _).trans (add_le_add (abs_le_sum_abs _ _) (abs_le_sum_abs _ _))
  have h4 : 0 ≤ |clipE n B (Y (t + 1)) (ω (t + 1)) - Qv Y B t (ω t)| := abs_nonneg _
  calc below J t ω * ((growth B ^ (t + 1))⁻¹ * |clipE n B (Y (t + 1)) (ω (t + 1)) - Qv Y B t (ω t)|)
      ≤ 1 * (1 * |clipE n B (Y (t + 1)) (ω (t + 1)) - Qv Y B t (ω t)|) := by
        gcongr
    _ ≤ _ := by rw [one_mul, one_mul]; exact h3

lemma inc_adapted (t : ℕ) : StronglyMeasurable[hist n (t + 1)] (inc (n := n) Y B J t) := by
  unfold inc
  exact ((below_adapted J t).mono ((hist n).mono (Nat.le_succ t))).mul
    (stronglyMeasurable_const.mul
      ((coord_adapted n (clipE n B (Y (t + 1))) le_rfl).stronglyMeasurable.sub
        (coord_adapted n (Qv Y B t) (Nat.le_succ t)).stronglyMeasurable))

lemma xi_adapted (t : ℕ) : StronglyMeasurable[hist n t] (xi (n := n) Y B J t) := by
  unfold xi
  refine Finset.stronglyMeasurable_fun_sum _ fun r hr => ?_
  exact (inc_adapted r).mono ((hist n).mono (Finset.mem_range.1 hr))

lemma abs_xi_le (hB : 0 ≤ B) (t : ℕ) (ω : ℕ → Config n) :
    |xi Y B J t ω| ≤ ∑ r ∈ Finset.range t, incBound Y B r :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => abs_inc_le hB r ω)

/-- **Orthogonality.** For a bounded `𝓕_t`-measurable `W`: `𝔼[W·inc_t] = 0`. -/
lemma integral_mul_inc (hB : 0 ≤ B) {t : ℕ} {W : (ℕ → Config n) → ℝ}
    (hW : StronglyMeasurable[hist n t] W) {C : ℝ} (hWb : ∀ ω, |W ω| ≤ C) :
    ∫ ω, W ω * inc Y B J t ω ∂(chain n c₀) = 0 := by
  set μ := chain n c₀
  set g := (growth (n := n) B ^ (t + 1))⁻¹
  set W' : (ℕ → Config n) → ℝ := fun ω => W ω * below J t ω * g
  have hW' : StronglyMeasurable[hist n t] W' := (hW.mul (below_adapted J t)).mul stronglyMeasurable_const
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hWb (fun _ => c₀))
  have hW'b : ∀ ω, |W' ω| ≤ C := fun ω => by
    have hg0 : 0 ≤ g := (inv_growth_pow_mem hB (t + 1)).1
    simp only [W', abs_mul, abs_of_nonneg (below_mem J t ω).1, abs_of_nonneg hg0]
    calc |W ω| * below J t ω * g ≤ C * 1 * 1 :=
          mul_le_mul (mul_le_mul (hWb ω) (below_mem J t ω).2 (below_mem J t ω).1 hC0)
            (inv_growth_pow_mem hB (t + 1)).2 hg0 (by positivity)
      _ = C := by ring
  have htow := chain_tower c₀ hW' hW'b (clipE n B (Y (t + 1)))
  have hpt : ∀ ω, W ω * inc Y B J t ω
      = W' ω * clipE n B (Y (t + 1)) (ω (t + 1)) - W' ω * Qv Y B t (ω t) := fun ω => by
    simp only [inc, W', g]; ring
  have hWm : StronglyMeasurable W' := hW'.mono ((hist n).le t)
  have hi1 : Integrable (fun ω => W' ω * clipE n B (Y (t + 1)) (ω (t + 1))) μ :=
    Integrable.of_bound (C := C * ∑ z, |clipE n B (Y (t + 1)) z|)
      (hWm.mul (coord_measurable n _ (t + 1)).stronglyMeasurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hW'b ω) (abs_le_sum_abs _ _) (abs_nonneg _) hC0)
  have hi2 : Integrable (fun ω => W' ω * Qv Y B t (ω t)) μ :=
    Integrable.of_bound (C := C * ∑ z, |Qv Y B t z|)
      (hWm.mul (coord_measurable n _ t).stronglyMeasurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hW'b ω) (abs_le_sum_abs _ _) (abs_nonneg _) hC0)
  simp only [hpt]
  rw [integral_sub hi1 hi2, htow]
  exact sub_self _

end Martingale

section Moments

variable (c₀ : Config n) {Y : ℕ → Fin n → ℝ} {B : ℝ} {J : ℕ}

omit [NeZero n] in
/-- A bounded measurable factor times a function of one coordinate is integrable. -/
lemma integrable_W_coord {W : (ℕ → Config n) → ℝ} (hW : StronglyMeasurable W) {C : ℝ}
    (hWb : ∀ ω, |W ω| ≤ C) (F : Config n → ℝ) (s : ℕ) (μ : Measure (ℕ → Config n))
    [IsProbabilityMeasure μ] : Integrable (fun ω => W ω * F (ω s)) μ := by
  refine Integrable.of_bound (C := C * ∑ z, |F z|)
    (hW.mul (coord_measurable n F s).stronglyMeasurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hWb ω) (abs_le_sum_abs _ _) (abs_nonneg _) ((abs_nonneg _).trans (hWb ω))

lemma collision_le_of_lt {c : Config n} (hc : ∀ i, (size n i c : ℝ) ≤ B) : collision n c ≤ B := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hb : Box (N := (n : ℝ)) B (fun k => (size n k c : ℝ)) := ⟨fun k => Nat.cast_nonneg _, hc, sum_size n c⟩
  exact (hb.dx_mem hn).2

set_option maxHeartbeats 400000 in
/-- **The second moment of an increment.** If `Y_{t+1}` has coordinates in `[0,B]` and `J ≤ B`, then
`𝔼[inc_t²] ≤ (4B/n)²·B`. -/
lemma integral_inc_sq (hB : 0 ≤ B) (hJB : (J : ℝ) ≤ B) (t : ℕ) (hz0 : ∀ k, 0 ≤ Y (t + 1) k)
    (hzB : ∀ k, Y (t + 1) k ≤ B) :
    ∫ ω, inc Y B J t ω ^ 2 ∂(chain n c₀) ≤ (4 * B / n) ^ 2 * B := by
  set μ := chain n c₀
  set g := (growth (n := n) B ^ (t + 1))⁻¹
  obtain ⟨hg0, hg1⟩ := inv_growth_pow_mem (n := n) hB (t + 1)
  set F := clipE n B (Y (t + 1))
  set A : (ℕ → Config n) → ℝ := fun ω => below J t ω ^ 2 * g ^ 2
  have hA : StronglyMeasurable[hist n t] A := ((below_adapted J t).pow 2).mul stronglyMeasurable_const
  have hAb : ∀ ω, |A ω| ≤ 1 := fun ω => by
    obtain ⟨h0, h1⟩ := below_mem J t ω
    rw [abs_of_nonneg (by positivity)]
    calc below J t ω ^ 2 * g ^ 2 ≤ 1 ^ 2 * 1 ^ 2 := by gcongr
      _ = 1 := by ring
  set Qf : (ℕ → Config n) → ℝ := fun ω => Qv Y B t (ω t)
  have hQ : StronglyMeasurable[hist n t] Qf := (coord_adapted n (Qv Y B t) le_rfl).stronglyMeasurable
  have hQb : ∀ ω, |Qf ω| ≤ B ^ 2 := fun ω => by
    have : 0 ≤ Qf ω := integral_nonneg fun σ => clipE_nonneg n B _ _
    rw [abs_of_nonneg this]
    calc Qf ω ≤ ∫ _σ, B ^ 2 ∂(sampleLaw n) :=
          integral_mono Integrable.of_finite (integrable_const _) fun σ => (clipE_mem hz0 hzB _).2
      _ = B ^ 2 := by simp
  have hAQ : StronglyMeasurable[hist n t] (fun ω => 2 * (A ω * Qf ω)) :=
    stronglyMeasurable_const.mul (hA.mul hQ)
  have hAQb : ∀ ω, |2 * (A ω * Qf ω)| ≤ 2 * B ^ 2 := fun ω => by
    rw [abs_mul, abs_mul, abs_two]
    have := mul_le_mul (hAb ω) (hQb ω) (abs_nonneg _) zero_le_one
    linarith
  -- Expand the square.
  have hpt : ∀ ω, inc Y B J t ω ^ 2
      = (A ω * F (ω (t + 1)) ^ 2 - 2 * (A ω * Qf ω) * F (ω (t + 1))) + A ω * Qf ω ^ 2 := fun ω => by
    simp only [inc, A, Qf, F, g]; ring
  have hAm := hA.mono ((hist n).le t)
  have i1 : Integrable (fun ω => A ω * F (ω (t + 1)) ^ 2) μ :=
    integrable_W_coord hAm hAb (fun c => F c ^ 2) (t + 1) μ
  have i2 : Integrable (fun ω => 2 * (A ω * Qf ω) * F (ω (t + 1))) μ :=
    integrable_W_coord (hAQ.mono ((hist n).le t)) hAQb F (t + 1) μ
  have i3 : Integrable (fun ω => A ω * Qf ω ^ 2) μ := by
    refine integrable_W_coord hAm hAb (fun c => Qv Y B t c ^ 2) t μ
  have t1 := chain_tower c₀ hA hAb (fun c => F c ^ 2)
  have t2 := chain_tower c₀ hAQ hAQb F
  -- The conditional variance.
  set V : Config n → ℝ := fun c => ∫ σ, (F (update n c σ) - Qv Y B t c) ^ 2 ∂(sampleLaw n)
  have hV : ∀ c, ∫ σ, F (update n c σ) ^ 2 ∂(sampleLaw n) = V c + Qv Y B t c ^ 2 := fun c => by
    have := integral_sq_sub_eq (sampleLaw n) (fun σ => F (update n c σ)) 0
    simp only [sub_zero] at this
    rw [this]; rfl
  have j1 := integrable_W_coord hAm hAb (fun c => ∫ σ, F (update n c σ) ^ 2 ∂(sampleLaw n)) t μ
  have j2 := integrable_W_coord (hAQ.mono ((hist n).le t)) hAQb
    (fun c => ∫ σ, F (update n c σ) ∂(sampleLaw n)) t μ
  have hint : ∫ ω, inc Y B J t ω ^ 2 ∂μ = ∫ ω, A ω * V (ω t) ∂μ := by
    calc ∫ ω, inc Y B J t ω ^ 2 ∂μ
        = (∫ ω, A ω * F (ω (t + 1)) ^ 2 ∂μ - ∫ ω, 2 * (A ω * Qf ω) * F (ω (t + 1)) ∂μ)
          + ∫ ω, A ω * Qf ω ^ 2 ∂μ := by
          have i12 : Integrable (fun ω => A ω * F (ω (t + 1)) ^ 2 - 2 * (A ω * Qf ω) * F (ω (t + 1))) μ :=
            i1.sub i2
          rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add i12 i3,
            integral_sub i1 i2]
      _ = (∫ ω, A ω * ∫ σ, F (update n (ω t) σ) ^ 2 ∂(sampleLaw n) ∂μ
          - ∫ ω, 2 * (A ω * Qf ω) * ∫ σ, F (update n (ω t) σ) ∂(sampleLaw n) ∂μ)
          + ∫ ω, A ω * Qf ω ^ 2 ∂μ := by rw [t1, t2]
      _ = ∫ ω, (A ω * ∫ σ, F (update n (ω t) σ) ^ 2 ∂(sampleLaw n)
          - 2 * (A ω * Qf ω) * ∫ σ, F (update n (ω t) σ) ∂(sampleLaw n)) + A ω * Qf ω ^ 2 ∂μ := by
          have j12 : Integrable (fun ω => A ω * ∫ σ, F (update n (ω t) σ) ^ 2 ∂(sampleLaw n)
              - 2 * (A ω * Qf ω) * ∫ σ, F (update n (ω t) σ) ∂(sampleLaw n)) μ := j1.sub j2
          rw [integral_add j12 i3, integral_sub j1 j2]
      _ = ∫ ω, A ω * V (ω t) ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
          simp only [hV, Qf]
          show A ω * (V (ω t) + Qv Y B t (ω t) ^ 2) - 2 * (A ω * Qv Y B t (ω t)) * Qv Y B t (ω t)
            + A ω * Qv Y B t (ω t) ^ 2 = A ω * V (ω t)
          ring
  rw [hint]
  have hbound : ∀ ω, A ω * V (ω t) ≤ (4 * B / n) ^ 2 * B := fun ω => by
    by_cases h0 : below J t ω = 0
    · simp only [A, h0]; simp; positivity
    · have hlt := lt_of_below h0
      have hD : collision n (ω t) ≤ B :=
        collision_le_of_lt fun i => (Nat.cast_le.2 (hlt i).le).trans hJB
      have hvar := variance_clipE n (ω t) hz0 hzB
      have hV0 : 0 ≤ V (ω t) := integral_nonneg fun σ => sq_nonneg _
      have hVle : V (ω t) ≤ (4 * B / n) ^ 2 * B :=
        hvar.trans (mul_le_mul_of_nonneg_left hD (sq_nonneg _))
      have hA1 : A ω ≤ 1 := (le_abs_self _).trans (hAb ω)
      have hA0 : 0 ≤ A ω := by positivity
      nlinarith
  calc ∫ ω, A ω * V (ω t) ∂μ ≤ ∫ _ω, (4 * B / n) ^ 2 * B ∂μ :=
        integral_mono (integrable_W_coord hAm hAb V t μ) (integrable_const _) hbound
    _ = (4 * B / n) ^ 2 * B := by simp

end Moments

section Maximal

variable (c₀ : Config n) {Y : ℕ → Fin n → ℝ} {B : ℝ} {J : ℕ}

omit [NeZero n] in
lemma integrable_of_bdd {f : (ℕ → Config n) → ℝ} (hf : StronglyMeasurable f) {C : ℝ}
    (hb : ∀ ω, |f ω| ≤ C) (μ : Measure (ℕ → Config n)) [IsProbabilityMeasure μ] : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs]; exact hb ω)

omit [NeZero n] in
lemma xi_succ (t : ℕ) (ω : ℕ → Config n) : xi Y B J (t + 1) ω = xi Y B J t ω + inc Y B J t ω := by
  simp only [xi, Finset.sum_range_succ]

lemma xi_sq_bdd (hB : 0 ≤ B) (t : ℕ) :
    ∀ ω, |xi Y B J t ω ^ 2| ≤ (∑ r ∈ Finset.range t, incBound Y B r) ^ 2 := fun ω => by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_xi_le hB t ω) 2

lemma integrable_xi_sq (hB : 0 ≤ B) (t : ℕ) :
    Integrable (fun ω => xi Y B J t ω ^ 2) (chain n c₀) :=
  integrable_of_bdd (((xi_adapted t).mono ((hist n).le t)).pow 2) (xi_sq_bdd hB t) _

lemma integrable_inc_sq (hB : 0 ≤ B) (t : ℕ) :
    Integrable (fun ω => inc Y B J t ω ^ 2) (chain n c₀) :=
  integrable_of_bdd (((inc_adapted t).mono ((hist n).le (t + 1))).pow 2) (C := incBound Y B t ^ 2)
    (fun ω => by
      show |inc Y B J t ω ^ 2| ≤ _
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_inc_le hB t ω) 2) _

lemma integrable_xi_inc (hB : 0 ≤ B) (t : ℕ) :
    Integrable (fun ω => 2 * xi Y B J t ω * inc Y B J t ω) (chain n c₀) :=
  integrable_of_bdd ((stronglyMeasurable_const.mul ((xi_adapted t).mono ((hist n).le t))).mul
      ((inc_adapted t).mono ((hist n).le (t + 1))))
    (C := 2 * (∑ r ∈ Finset.range t, incBound Y B r) * incBound Y B t) (fun ω => by
      show |2 * xi Y B J t ω * inc Y B J t ω| ≤ _
      rw [abs_mul, abs_mul, abs_two]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_xi_le hB t ω) zero_le_two) (abs_inc_le hB t ω)
        (abs_nonneg _) (by
          have := (abs_nonneg _).trans (abs_xi_le hB t ω (Y := Y) (J := J))
          linarith)) _

/-- `𝔼ξ_{t+1}² = 𝔼ξ_t² + 𝔼inc_t²`. -/
lemma integral_xi_sq_succ (hB : 0 ≤ B) (t : ℕ) :
    ∫ ω, xi Y B J (t + 1) ω ^ 2 ∂(chain n c₀)
      = ∫ ω, xi Y B J t ω ^ 2 ∂(chain n c₀) + ∫ ω, inc Y B J t ω ^ 2 ∂(chain n c₀) := by
  have hpt : ∀ ω, xi Y B J (t + 1) ω ^ 2
      = (xi Y B J t ω ^ 2 + 2 * xi Y B J t ω * inc Y B J t ω) + inc Y B J t ω ^ 2 := fun ω => by
    rw [xi_succ]; ring
  have h0 : ∫ ω, 2 * xi Y B J t ω * inc Y B J t ω ∂(chain n c₀) = 0 := by
    have := integral_mul_inc c₀ (Y := Y) (J := J) hB (t := t) (W := fun ω => 2 * xi Y B J t ω)
      (stronglyMeasurable_const.mul (xi_adapted t))
      (C := 2 * ∑ r ∈ Finset.range t, incBound Y B r) (fun ω => by
        rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left (abs_xi_le hB t ω) zero_le_two)
    simpa only [mul_assoc] using this
  have i12 : Integrable (fun ω => xi Y B J t ω ^ 2 + 2 * xi Y B J t ω * inc Y B J t ω) (chain n c₀) :=
    (integrable_xi_sq c₀ hB t).add (integrable_xi_inc c₀ hB t)
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add i12 (integrable_inc_sq c₀ hB t),
    integral_add (integrable_xi_sq c₀ hB t) (integrable_xi_inc c₀ hB t), h0, add_zero]

/-- **The second moment of `ξ`.** If `Y_r` has coordinates in `[0,B]` for `1 ≤ r ≤ H` and `J ≤ B`, then
`𝔼ξ_H² ≤ H·(4B/n)²·B`. -/
theorem integral_xi_sq_le (hB : 0 ≤ B) (hJB : (J : ℝ) ≤ B) {H : ℕ}
    (hz0 : ∀ r < H, ∀ k, 0 ≤ Y (r + 1) k) (hzB : ∀ r < H, ∀ k, Y (r + 1) k ≤ B) :
    ∫ ω, xi Y B J H ω ^ 2 ∂(chain n c₀) ≤ H * ((4 * B / n) ^ 2 * B) := by
  have : ∀ t ≤ H, ∫ ω, xi Y B J t ω ^ 2 ∂(chain n c₀) ≤ t * ((4 * B / n) ^ 2 * B) := by
    intro t ht
    induction t with
    | zero => simp [xi]
    | succ t ih =>
      rw [integral_xi_sq_succ c₀ hB t]
      have h1 := ih (by omega)
      have h2 := integral_inc_sq c₀ hB hJB t (hz0 t (by omega)) (hzB t (by omega))
      push_cast
      linarith
  exact this H le_rfl

/-- `ξ²` is a submartingale. -/
lemma xi_sq_submartingale (hB : 0 ≤ B) :
    Submartingale (fun t ω => xi Y B J t ω ^ 2) (hist n) (chain n c₀) := by
  refine submartingale_of_setIntegral_le_succ (fun t => (xi_adapted t).pow 2)
    (fun t => integrable_xi_sq c₀ hB t) fun t s hs => ?_
  have hsm : MeasurableSet s := (hist n).le t _ hs
  have hpt : ∀ ω, xi Y B J (t + 1) ω ^ 2
      = (xi Y B J t ω ^ 2 + 2 * xi Y B J t ω * inc Y B J t ω) + inc Y B J t ω ^ 2 := fun ω => by
    rw [xi_succ]; ring
  have h0 : ∫ ω in s, 2 * xi Y B J t ω * inc Y B J t ω ∂(chain n c₀) = 0 := by
    rw [← integral_indicator hsm]
    have hW : StronglyMeasurable[hist n t] (s.indicator fun ω => 2 * xi Y B J t ω) :=
      (stronglyMeasurable_const.mul (xi_adapted t)).indicator hs
    have := integral_mul_inc c₀ (Y := Y) (J := J) hB (t := t) hW
      (C := 2 * ∑ r ∈ Finset.range t, incBound Y B r) (fun ω => by
        by_cases hω : ω ∈ s
        · rw [Set.indicator_of_mem hω, abs_mul, abs_two]
          exact mul_le_mul_of_nonneg_left (abs_xi_le hB t ω) zero_le_two
        · rw [Set.indicator_of_notMem hω, abs_zero]
          have := (abs_nonneg _).trans (abs_xi_le hB t ω (Y := Y) (J := J))
          positivity)
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    by_cases hω : ω ∈ s
    · simp [Set.indicator_of_mem hω]
    · simp [Set.indicator_of_notMem hω]
  have i12 : Integrable (fun ω => xi Y B J t ω ^ 2 + 2 * xi Y B J t ω * inc Y B J t ω) (chain n c₀) :=
    (integrable_xi_sq c₀ hB t).add (integrable_xi_inc c₀ hB t)
  rw [setIntegral_congr_fun hsm (fun ω _ => hpt ω),
    integral_add i12.integrableOn (integrable_inc_sq c₀ hB t).integrableOn,
    integral_add (integrable_xi_sq c₀ hB t).integrableOn (integrable_xi_inc c₀ hB t).integrableOn, h0,
    add_zero]
  have := setIntegral_nonneg hsm (μ := chain n c₀) (f := fun ω => inc Y B J t ω ^ 2)
    fun ω _ => sq_nonneg _
  linarith

/-- **Doob's maximal inequality for `ξ`:** `ℙ(ξ_t² ≥ 1 for some t ≤ H) ≤ 𝔼ξ_H²`. -/
theorem xi_maximal (hB : 0 ≤ B) (H : ℕ) :
    (chain n c₀).real {ω | ∃ t ≤ H, 1 ≤ xi Y B J t ω ^ 2} ≤ ∫ ω, xi Y B J H ω ^ 2 ∂(chain n c₀) := by
  set μ := chain n c₀
  set f : ℕ → (ℕ → Config n) → ℝ := fun t ω => xi Y B J t ω ^ 2
  set S := {ω | ((1 : NNReal) : ℝ) ≤ (Finset.range (H + 1)).sup' Finset.nonempty_range_add_one
    fun k => f k ω}
  have hmax := maximal_ineq (xi_sq_submartingale c₀ (Y := Y) (J := J) hB)
    (fun t ω => sq_nonneg (xi Y B J t ω)) (ε := 1) H
  rw [ENNReal.coe_one, one_mul] at hmax
  have hsub : {ω | ∃ t ≤ H, 1 ≤ xi Y B J t ω ^ 2} ⊆ S := by
    rintro ω ⟨t, ht, h1⟩
    show ((1 : NNReal) : ℝ) ≤ _
    rw [NNReal.coe_one]
    exact h1.trans (Finset.le_sup' (fun k => f k ω) (Finset.mem_range.2 (Nat.lt_succ_of_le ht)))
  have hint := integrable_xi_sq c₀ (Y := Y) (J := J) hB H
  calc μ.real {ω | ∃ t ≤ H, 1 ≤ xi Y B J t ω ^ 2} ≤ μ.real S := measureReal_mono hsub
    _ ≤ ∫ ω in S, f H ω ∂μ := by
        rw [measureReal_def]
        refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmax).trans (le_of_eq ?_)
        exact ENNReal.toReal_ofReal (integral_nonneg fun ω => sq_nonneg _)
    _ ≤ ∫ ω, f H ω ∂μ :=
        setIntegral_le_integral hint (Filter.Eventually.of_forall fun ω => sq_nonneg _)

end Maximal

section Tracking

variable (c₀ : Config n) {Y : ℕ → Fin n → ℝ} {B : ℝ} {J H : ℕ}

omit [NeZero n] in
lemma below_eq_one {t : ℕ} {ω : ℕ → Config n} (h : ∀ s ≤ t, ∀ i, size n i (ω s) < J) :
    below J t ω = 1 := by
  classical
  unfold below
  exact Finset.prod_eq_one fun s hs => if_pos (h s (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)))

omit [NeZero n] in
lemma clipE_eq_energy {z : Fin n → ℝ} {u : Config n} (hu : ∀ i, (size n i u : ℝ) ≤ B) :
    clipE n B z u = energy n z u := by
  unfold clipE energy
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [min_eq_left (hu k)]

/-- The hypotheses on the centers at integer times. -/
structure CentersOK (c₀ : Config n) (Y : ℕ → Fin n → ℝ) (B : ℝ) (H : ℕ) : Prop where
  start : ∀ k, Y 0 k = size n k c₀
  box : ∀ t ≤ H, Box (N := (n : ℝ)) B (Y t)
  err : ∀ t < H, l2 (fun k => Y (t + 1) k - Y t k - fx n (Y t) k / n) ^ 2 ≤ B ^ 2 / n

/-- **The pathwise bound.** Before `T_J`, `G^{-t}·(1 + Ψ_t) ≤ 1 + ξ_t`. -/
lemma pathwise (hB : 0 < B) (hJB : (J : ℝ) ≤ B) (hY : CentersOK c₀ Y B H) (ha : 4 * B / n ≤ 1)
    {ω : ℕ → Config n} (hω0 : ω 0 = c₀) :
    ∀ t ≤ H, (∀ s ≤ t, ∀ i, size n i (ω s) < J) →
      (growth (n := n) B ^ t)⁻¹ * (1 + energy n (Y t) (ω t)) ≤ 1 + xi Y B J t ω := by
  have hG : 0 < growth (n := n) B := zero_lt_one.trans_le (growth_ge_one hB.le)
  intro t
  induction t with
  | zero =>
    intro _ _
    have h0 : energy n (Y 0) (ω 0) = 0 := by
      rw [hω0, energy]
      simp [hY.start]
    simp [h0, xi]
  | succ t ih =>
    intro ht hgood
    have ih' := ih (by omega) fun s hs => hgood s (by omega)
    have hb1 : below J t ω = 1 := below_eq_one fun s hs => hgood s (by omega)
    have hxB : ∀ i, (size n i (ω t) : ℝ) ≤ B := fun i => (Nat.cast_le.2 (hgood t (by omega) i).le).trans hJB
    have hxB' : ∀ i, (size n i (ω (t + 1)) : ℝ) ≤ B :=
      fun i => (Nat.cast_le.2 (hgood (t + 1) le_rfl i).le).trans hJB
    have hdrift := energy_drift n (ω t) hB hxB (hY.box t (by omega)) ((hY.box (t + 1) ht).le)
      (hY.err t (by omega)) ha
    have hinc : inc Y B J t ω = (growth (n := n) B ^ (t + 1))⁻¹
        * (energy n (Y (t + 1)) (ω (t + 1)) - Qv Y B t (ω t)) := by
      rw [inc, hb1, one_mul, clipE_eq_energy hxB']
    rw [xi_succ]
    have hQ : 1 + Qv Y B t (ω t) ≤ growth (n := n) B * (1 + energy n (Y t) (ω t)) := hdrift
    have hginv : (growth (n := n) B ^ (t + 1))⁻¹ * growth (n := n) B = (growth (n := n) B ^ t)⁻¹ := by
      rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hG.ne', mul_one]
    have hg0 : 0 ≤ (growth (n := n) B ^ (t + 1))⁻¹ := (inv_growth_pow_mem hB.le (t + 1)).1
    calc (growth (n := n) B ^ (t + 1))⁻¹ * (1 + energy n (Y (t + 1)) (ω (t + 1)))
        = (growth (n := n) B ^ (t + 1))⁻¹ * (1 + Qv Y B t (ω t)) + inc Y B J t ω := by rw [hinc]; ring
      _ ≤ (growth (n := n) B ^ (t + 1))⁻¹ * (growth (n := n) B * (1 + energy n (Y t) (ω t)))
          + inc Y B J t ω := by gcongr
      _ = (growth (n := n) B ^ t)⁻¹ * (1 + energy n (Y t) (ω t)) + inc Y B J t ω := by
          rw [← mul_assoc, hginv]
      _ ≤ 1 + (xi Y B J t ω + inc Y B J t ω) := by linarith

/-- **Lemma `lem:energy` (Tracking), explicit form.** Let `Y_t` be the centers at integer times: they start at
the initial counts, have mass `n` and coordinates in `[0,B]` for `t ≤ H`, and have one-round error
`|Y_{t+1} - Y_t - f(Y_t)/n|² ≤ B²/n`. Let `J ≤ B`, `0 < B` and `4B/n ≤ 1`, and put `G = 1 + 14B/n`. Then
`ℙ(|D_t - D̄_t| > (8B·G^H)^{1/2} for some t ≤ H with t < T_J) ≤ H·(4B/n)²·B`. -/
theorem tracking (hB : 0 < B) (hJB : (J : ℝ) ≤ B) (hY : CentersOK c₀ Y B H) (ha : 4 * B / n ≤ 1) :
    (chain n c₀).real {ω | ∃ t ≤ H, (∀ s ≤ t, ∀ i, size n i (ω s) < J) ∧
        √(8 * B * growth (n := n) B ^ H) < |collision n (ω t) - dx n (Y t)|}
      ≤ H * ((4 * B / n) ^ 2 * B) := by
  set μ := chain n c₀
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hG1 : 1 ≤ growth (n := n) B := growth_ge_one hB.le
  set E := {ω : ℕ → Config n | ∃ t ≤ H, (∀ s ≤ t, ∀ i, size n i (ω s) < J) ∧
        √(8 * B * growth (n := n) B ^ H) < |collision n (ω t) - dx n (Y t)|}
  set M := {ω : ℕ → Config n | ∃ t ≤ H, 1 ≤ xi Y B J t ω ^ 2}
  have hEM : E ≤ᵐ[μ] M := by
    filter_upwards [chain_start n c₀] with ω hω0 hωE
    obtain ⟨t, ht, hgood, hviol⟩ := hωE
    by_contra hωM
    simp only [M, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hωM
    have hxi : xi Y B J t ω < 1 := by
      have := hωM t ht
      nlinarith [sq_nonneg (xi Y B J t ω - 1)]
    have hp := pathwise c₀ hB hJB hY ha hω0 t ht hgood
    set Ψ := energy n (Y t) (ω t)
    have hΨ0 : 0 ≤ Ψ := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hn.le
    have hGt : 0 < growth (n := n) B ^ t := pow_pos (zero_lt_one.trans_le hG1) t
    have hGH : growth (n := n) B ^ t ≤ growth (n := n) B ^ H := pow_le_pow_right₀ hG1 ht
    have hΨle : Ψ ≤ 2 * growth (n := n) B ^ H := by
      have h1 : 1 + Ψ ≤ growth (n := n) B ^ t * (1 + xi Y B J t ω) := by
        rw [← inv_mul_le_iff₀ hGt]; exact hp
      nlinarith
    -- Cauchy–Schwarz.
    set x : Fin n → ℝ := fun k => (size n k (ω t) : ℝ)
    have hxb : Box (N := (n : ℝ)) B x :=
      ⟨fun k => Nat.cast_nonneg _, fun k => (Nat.cast_le.2 (hgood t le_rfl k).le).trans hJB, sum_size n _⟩
    have hlip := dbar_lip hn hxb (hY.box t ht)
    have hΨeq : Ψ = l2 (x - Y t) ^ 2 / n := by
      show energy n (Y t) (ω t) = _
      unfold energy; rw [l2_sq]; rfl
    have hsq : (collision n (ω t) - dx n (Y t)) ^ 2 ≤ 4 * B * Ψ := by
      have h1 : (n * |collision n (ω t) - dx n (Y t)|) ^ 2 ≤ (2 * √(B * n) * l2 (x - Y t)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlip 2
      have hBn : √(B * n) ^ 2 = B * n := sq_sqrt (by positivity)
      rw [mul_pow, mul_pow, mul_pow, hBn, sq_abs] at h1
      rw [hΨeq, mul_div_assoc', le_div_iff₀ hn]
      nlinarith
    have : |collision n (ω t) - dx n (Y t)| ≤ √(8 * B * growth (n := n) B ^ H) :=
      (abs_le_sqrt hsq).trans (sqrt_le_sqrt (by nlinarith))
    linarith
  have hz0 : ∀ r < H, ∀ k, 0 ≤ Y (r + 1) k := fun r hr k => (hY.box (r + 1) hr).nonneg k
  have hzB : ∀ r < H, ∀ k, Y (r + 1) k ≤ B := fun r hr k => (hY.box (r + 1) hr).le k
  calc μ.real E ≤ μ.real M := by
        rw [measureReal_def, measureReal_def]
        exact ENNReal.toReal_mono (measure_ne_top μ M) (measure_mono_ae hEM)
    _ ≤ ∫ ω, xi Y B J H ω ^ 2 ∂μ := xi_maximal c₀ hB.le H
    _ ≤ H * ((4 * B / n) ^ 2 * B) := integral_xi_sq_le c₀ hB.le hJB hz0 hzB

end Tracking

section Asymptotic

open Filter

/-- For every `A`, eventually `A·(log n)² ≤ n`. -/
lemma eventually_log_sq_le (A : ℝ) : ∀ᶠ n : ℕ in atTop, A * log n ^ 2 ≤ n := by
  rcases le_or_gt A 0 with hA | hA
  · exact Eventually.of_forall fun n => (mul_nonpos_of_nonpos_of_nonneg hA (sq_nonneg _)).trans
      (Nat.cast_nonneg _)
  have h := (isLittleO_pow_log_id_atTop (n := 2)).bound (c := 1 / A) (by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (0 : ℝ))] with n hn hn0
  simp only [norm_pow, Real.norm_eq_abs, id, sq_abs, abs_of_nonneg hn0] at hn
  rw [← le_div_iff₀' hA, div_eq_mul_one_div, mul_comm]
  simpa [div_eq_inv_mul] using hn

/-- For every `M`, eventually `M ≤ log n`. -/
lemma eventually_le_log (M : ℝ) : ∀ᶠ n : ℕ in atTop, M ≤ log n :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop M)

/-- `√(8BX) ≤ ℓ^{3/4}` when `B ≤ (K+2)ℓ`, `X ≤ E` and `8(K+2)E ≤ ℓ^{1/2}`. -/
lemma threshold_le {ℓ K E X B : ℝ} (hℓ : 1 ≤ ℓ) (hK : 0 ≤ K) (hX : X ≤ E) (hB : B ≤ (K + 2) * ℓ)
    (hX0 : 0 ≤ X) (hE : 8 * (K + 2) * E ≤ ℓ ^ ((1 : ℝ) / 2)) :
    √(8 * B * X) ≤ ℓ ^ ((3 : ℝ) / 4) := by
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hℓ
  have h34 : (ℓ ^ ((3 : ℝ) / 4)) ^ 2 = ℓ * ℓ ^ ((1 : ℝ) / 2) := by
    rw [← rpow_natCast, ← rpow_mul hℓ0.le, ← rpow_one_add' hℓ0.le (by norm_num)]
    norm_num
  rw [← sqrt_sq (rpow_nonneg hℓ0.le _), h34]
  refine sqrt_le_sqrt ?_
  have hE0 : 0 ≤ E := hX0.trans hX
  calc 8 * B * X ≤ 8 * ((K + 2) * ℓ) * E := by gcongr
    _ = ℓ * (8 * (K + 2) * E) := by ring
    _ ≤ ℓ * ℓ ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hE hℓ0.le

/-- **Lemma `lem:energy` (Tracking).** Fix `K, C ≥ 1`. There is `n₀`, depending only on `K` and `C`, such that
for `n ≥ n₀` the following holds. Let `H ≤ C·n/log n` be an integer horizon and let `N̄_i` be centers on `[0,H]`
(`IsCenters`) that start at the initial counts and stay below `K·log n`. Put `J' = ⌈(K+1)·log n⌉`. Then
`ℙ(|D_t - D̄_t| > log^{3/4} n for some t ≤ H with t < T_{J'}) ≤ 16·C·(K+2)³·log² n/n`. -/
theorem tracking_asymptotic (K C : ℝ) (hK : 1 ≤ K) (hC : 1 ≤ C) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ [NeZero n] (c₀ : Config n) (y : Fin n → ℝ → ℝ) (H : ℕ),
      (H : ℝ) ≤ C * n / log n → Centers.IsCenters (n : ℝ) (H : ℝ) y →
      (∀ i, y i 0 = size n i c₀) → (∀ t ∈ Set.Icc (0 : ℝ) H, ∀ i, y i t ≤ K * log n) →
      (chain n c₀).real {ω | ∃ t ≤ H, (∀ s ≤ t, ∀ i, size n i (ω s) < ⌈(K + 1) * log n⌉₊) ∧
          log n ^ ((3 : ℝ) / 4) < |collision n (ω t) - Centers.Dbar (n : ℝ) y t|}
        ≤ 16 * C * (K + 2) ^ 3 * log n ^ 2 / n := by
  set E := exp (14 * (K + 2) * C)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((eventually_log_sq_le (5 * K ^ 3 + 4 * (K + 2))).and
    ((eventually_le_log 1).and (eventually_le_log ((8 * (K + 2) * E) ^ 2))))
  refine ⟨n₀, fun n hn _ c₀ y H hH hy hy0 hyb => ?_⟩
  obtain ⟨hA, hℓ1, hℓE⟩ := hn₀ n hn
  set ℓ := log n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hℓ1
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  set B := (K + 2) * ℓ
  have hB : 0 < B := by positivity
  set J := ⌈(K + 1) * ℓ⌉₊
  have hJB : (J : ℝ) ≤ B := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (K + 1) * ℓ by positivity)
    simp only [B]; nlinarith
  have hℓsq : ℓ ≤ ℓ ^ 2 := by nlinarith
  have ha : 4 * B / n ≤ 1 := by
    rw [div_le_one hnpos]
    have : 4 * (K + 2) * ℓ ^ 2 ≤ n := by nlinarith [pow_nonneg hK0 3, sq_nonneg ℓ]
    simp only [B]; nlinarith
  -- The centers at integer times.
  set Y : ℕ → Fin n → ℝ := fun t k => y k t
  have hy0' : ∀ i, 0 ≤ y i 0 := fun i => by rw [hy0 i]; exact Nat.cast_nonneg _
  have hmass0 : ∑ i, y i 0 = n := by simp only [hy0]; exact sum_size n c₀
  have hnn : ∀ t ∈ Set.Icc (0 : ℝ) H, ∀ i, 0 ≤ y i t := fun t ht i => Centers.centers_nonneg hy i (hy0' i) t ht
  have hmass : ∀ t ∈ Set.Icc (0 : ℝ) H, ∑ i, y i t = n := Centers.centers_mass hy hnpos.ne' hmass0
  have hY : CentersOK c₀ Y B H := by
    refine ⟨fun k => hy0 k, fun t ht => ?_, fun t ht => ?_⟩
    · have htI : (t : ℝ) ∈ Set.Icc (0 : ℝ) H := ⟨Nat.cast_nonneg _, by exact_mod_cast ht⟩
      exact ⟨fun i => hnn t htI i, fun i => (hyb t htI i).trans (by simp only [B]; nlinarith),
        hmass t htI⟩
    · -- The one-round error of the centers.
      set b := K * ℓ
      have hb0 : 0 ≤ b := by positivity
      have hsub : ∀ s ∈ Set.Icc (t : ℝ) (t + 1), s ∈ Set.Icc (0 : ℝ) H := fun s hs =>
        ⟨(Nat.cast_nonneg t).trans hs.1, hs.2.trans (by exact_mod_cast ht)⟩
      have hstep := fun i => Centers.centers_step hy hnpos (Nat.cast_nonneg t)
        (by exact_mod_cast ht) (b := b) (fun s hs j => ⟨hnn s (hsub s hs) j, hyb s (hsub s hs) j⟩)
        (fun s hs => hmass s (hsub s hs)) i
      have hr : ∀ k, (Y (t + 1) k - Y t k - fx n (Y t) k / n) ^ 2 ≤ (5 * b ^ 3 / n ^ 2) ^ 2 := by
        intro k
        have h := hstep k
        simp only [Y, fx, dx]
        push_cast at h ⊢
        exact sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
      rw [l2_sq]
      calc ∑ k, (Y (t + 1) k - Y t k - fx n (Y t) k / n) ^ 2 ≤ ∑ _k : Fin n, (5 * b ^ 3 / n ^ 2) ^ 2 :=
            Finset.sum_le_sum fun k _ => hr k
        _ = n * (5 * b ^ 3 / n ^ 2) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ B ^ 2 / n := by
            have h5 : 5 * b ^ 3 ≤ B * n := by
              have : 5 * K ^ 3 * ℓ ^ 2 ≤ (K + 2) * n := by nlinarith [pow_nonneg hK0 3, sq_nonneg ℓ]
              simp only [b, B]; nlinarith [pow_pos hℓ0 2]
            rw [div_pow, show n * ((5 * b ^ 3) ^ 2 / (n ^ 2) ^ 2) = (5 * b ^ 3) ^ 2 / n ^ 3 by
              field_simp, div_le_div_iff₀ (by positivity) hnpos]
            have : (5 * b ^ 3) ^ 2 ≤ (B * n) ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
            nlinarith
  have htrack := tracking c₀ hB hJB hY ha
  -- The threshold and the probability.
  have hGH : growth (n := n) B ^ H ≤ E := by
    have h1 : growth (n := n) B ≤ exp (14 * B / n) := by
      rw [growth]; linarith [add_one_le_exp (14 * B / n)]
    calc growth (n := n) B ^ H ≤ exp (14 * B / n) ^ H :=
          pow_le_pow_left₀ (zero_le_one.trans (growth_ge_one hB.le)) h1 H
      _ = exp (14 * B / n * H) := by rw [← exp_nat_mul]; ring_nf
      _ ≤ E := by
          refine exp_le_exp.2 ?_
          have : 14 * B / n * H ≤ 14 * B / n * (C * n / ℓ) :=
            mul_le_mul_of_nonneg_left hH (by positivity)
          refine this.trans (le_of_eq ?_)
          simp only [B]; field_simp
  have hthr : √(8 * B * growth (n := n) B ^ H) ≤ ℓ ^ ((3 : ℝ) / 4) := by
    refine threshold_le hℓ1 hK0 hGH le_rfl (pow_nonneg (zero_le_one.trans (growth_ge_one hB.le)) H) ?_
    have hE0 : 0 ≤ 8 * (K + 2) * E := by positivity
    calc 8 * (K + 2) * E = √((8 * (K + 2) * E) ^ 2) := (sqrt_sq hE0).symm
      _ ≤ √ℓ := sqrt_le_sqrt hℓE
      _ = ℓ ^ ((1 : ℝ) / 2) := sqrt_eq_rpow ℓ
  have hsub : {ω : ℕ → Config n | ∃ t ≤ H, (∀ s ≤ t, ∀ i, size n i (ω s) < J) ∧
        ℓ ^ ((3 : ℝ) / 4) < |collision n (ω t) - Centers.Dbar (n : ℝ) y t|}
      ⊆ {ω | ∃ t ≤ H, (∀ s ≤ t, ∀ i, size n i (ω s) < J) ∧
        √(8 * B * growth (n := n) B ^ H) < |collision n (ω t) - dx n (Y t)|} := by
    rintro ω ⟨t, ht, hg, hv⟩
    exact ⟨t, ht, hg, hthr.trans_lt hv⟩
  refine (measureReal_mono hsub).trans (htrack.trans ?_)
  -- `H·(4B/n)²·B ≤ 16C(K+2)³ℓ²/n`.
  have hH' : (H : ℝ) * ℓ ≤ C * n := by rwa [le_div_iff₀ hℓ0] at hH
  rw [show (H : ℝ) * ((4 * B / n) ^ 2 * B) = 16 * (K + 2) ^ 3 * ℓ ^ 2 * ((H * ℓ) / n ^ 2) by
    simp only [B]; field_simp; ring]
  rw [show 16 * C * (K + 2) ^ 3 * ℓ ^ 2 / n = 16 * (K + 2) ^ 3 * ℓ ^ 2 * ((C * n) / n ^ 2) by
    field_simp]
  gcongr

end Asymptotic

end ReportFacts.TwoChoices
