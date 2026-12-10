import ReportFacts.QUpper.TrackingQStep

/-!
# Lemma `lem:energy` (Tracking) for the `q`-sample chain

The proof is that of `Energy.lean` with the one-round inputs of `TrackingQStep.lean`. Write `N = n^{q-1}` and
`u = qB^{q-1}/N`. The centers enter through a deterministic sequence `Y_t` with mass `n`, coordinates in `[0,B]`
and one-round error `|Y_{t+1} - Y_t - f(Y_t)/N|² ≤ u²n` (`CentersOKQ`). With `G = 1 + 14u`,

`ξ_t = ∑_{r<t} 𝟙{r < T_J}·G^{-(r+1)}·(Ψ̃_{r+1} - 𝔼[Ψ̃_{r+1} ∣ 𝓕_r])`

is a martingale whose increments have second moment at most `(4B/n)²·n·B^{q-1}/N` (`variance_clipEQ`, with
`S = D/N ≤ B^{q-1}/N` below `T_J`). Doob's inequality and the drift bound `energy_driftQ` give `Ψ_t ≤ 2G^H` before
`T_J` outside an event of probability `H·(4B/n)²·n·B^{q-1}/N`, and `dxQ_sq_lip` turns this into
`|D_t - D̄_t| ≤ (8q²B^{2q-3}G^H)^{1/2}` (`trackingQ`).

`trackingQ_asymptotic`: with `ℓ = log n`, `B = (K+2)ℓ`, `H ≤ C·(n/ℓ)^{q-1}`, the window is `ℓ^{q-5/4}` and the
failure probability is `16·C·(K+2)^{q+1}·ℓ²/n`.
-/

open MeasureTheory ProbabilityTheory Real

namespace ReportFacts.QSample

open TwoChoices (hist below below_mem below_adapted lt_of_below coord_adapted coord_measurable integrable_of_bdd
  abs_le_sum_abs integrable_W_coord clipE energy clipE_nonneg clipE_mem clipE_eq_energy below_eq_one)

variable {n : ℕ} (q : ℕ) [NeZero n] [NeZero q]

/-- **Tower property for one round of the `q`-sample chain.** -/
lemma chain_towerQ (c₀ : Config n) {t : ℕ} {W : (ℕ → Config n) → ℝ}
    (hW : StronglyMeasurable[hist n t] W) {C : ℝ} (hWb : ∀ ω, |W ω| ≤ C) (F : Config n → ℝ) :
    ∫ ω, W ω * F (ω (t + 1)) ∂(chain n q c₀)
      = ∫ ω, W ω * ∫ σ, F (update n q (ω t) σ) ∂(sampleLaw n q) ∂(chain n q c₀) := by
  rw [chain_eq, GChain.tower (stepKernel n q) c₀ hW hWb F]
  simp_rw [integral_stepKernel]

section Martingale

variable (c₀ : Config n) (Y : ℕ → Fin n → ℝ) (B : ℝ) (J : ℕ)

/-- `G = 1 + 14u` with `u = qB^{q-1}/n^{q-1}`. -/
noncomputable def growthQ (n q : ℕ) (B : ℝ) : ℝ := 1 + 14 * uQ n q B

/-- `𝔼[Ψ̃_{t+1} ∣ C_t = c]`. -/
noncomputable def QvQ (t : ℕ) (c : Config n) : ℝ :=
  ∫ σ, clipE n B (Y (t + 1)) (update n q c σ) ∂(sampleLaw n q)

/-- The martingale increment `𝟙{t < T_J}·G^{-(t+1)}·(Ψ̃_{t+1} - 𝔼[Ψ̃_{t+1} ∣ 𝓕_t])`. -/
noncomputable def incQ (t : ℕ) (ω : ℕ → Config n) : ℝ :=
  below J t ω * ((growthQ n q B ^ (t + 1))⁻¹ * (clipE n B (Y (t + 1)) (ω (t + 1)) - QvQ q Y B t (ω t)))

/-- `ξ_t = ∑_{r<t} inc_r`. -/
noncomputable def xiQ (t : ℕ) (ω : ℕ → Config n) : ℝ := ∑ r ∈ Finset.range t, incQ q Y B J r ω

variable {Y B J}

omit [NeZero n] [NeZero q] in
lemma uQ_nonneg (hB : 0 ≤ B) : 0 ≤ uQ n q B := by unfold uQ; positivity

omit [NeZero n] [NeZero q] in
lemma growthQ_ge_one (hB : 0 ≤ B) : 1 ≤ growthQ n q B := by
  unfold growthQ; have := uQ_nonneg (n := n) q hB; linarith

omit [NeZero n] [NeZero q] in
lemma inv_growthQ_pow_mem (hB : 0 ≤ B) (t : ℕ) :
    0 ≤ (growthQ n q B ^ t)⁻¹ ∧ (growthQ n q B ^ t)⁻¹ ≤ 1 :=
  ⟨inv_nonneg.2 (pow_nonneg (zero_le_one.trans (growthQ_ge_one q hB)) _),
    inv_le_one_of_one_le₀ (one_le_pow₀ (growthQ_ge_one q hB))⟩

/-- The bound `|inc_t| ≤ M_t`. -/
noncomputable def incBoundQ (Y : ℕ → Fin n → ℝ) (B : ℝ) (t : ℕ) : ℝ :=
  ∑ z, |clipE n B (Y (t + 1)) z| + ∑ z, |QvQ q Y B t z|

omit [NeZero n] in
lemma abs_incQ_le (hB : 0 ≤ B) (t : ℕ) (ω : ℕ → Config n) : |incQ q Y B J t ω| ≤ incBoundQ q Y B t := by
  unfold incQ incBoundQ
  obtain ⟨hb0, hb1⟩ := below_mem J t ω
  obtain ⟨hg0, hg1⟩ := inv_growthQ_pow_mem (n := n) q hB (t + 1)
  rw [abs_mul, abs_mul, abs_of_nonneg hb0, abs_of_nonneg hg0]
  have h3 : |clipE n B (Y (t + 1)) (ω (t + 1)) - QvQ q Y B t (ω t)|
      ≤ ∑ z, |clipE n B (Y (t + 1)) z| + ∑ z, |QvQ q Y B t z| :=
    (abs_sub _ _).trans (add_le_add (abs_le_sum_abs _ _) (abs_le_sum_abs _ _))
  calc below J t ω * ((growthQ n q B ^ (t + 1))⁻¹ * |clipE n B (Y (t + 1)) (ω (t + 1)) - QvQ q Y B t (ω t)|)
      ≤ 1 * (1 * |clipE n B (Y (t + 1)) (ω (t + 1)) - QvQ q Y B t (ω t)|) := by
        gcongr
    _ ≤ _ := by rw [one_mul, one_mul]; exact h3

omit [NeZero n] in
lemma incQ_adapted (t : ℕ) : StronglyMeasurable[hist n (t + 1)] (incQ q Y B J t) := by
  unfold incQ
  exact ((below_adapted J t).mono ((hist n).mono (Nat.le_succ t))).mul
    (stronglyMeasurable_const.mul
      ((coord_adapted n (clipE n B (Y (t + 1))) le_rfl).stronglyMeasurable.sub
        (coord_adapted n (QvQ q Y B t) (Nat.le_succ t)).stronglyMeasurable))

omit [NeZero n] in
lemma xiQ_adapted (t : ℕ) : StronglyMeasurable[hist n t] (xiQ q Y B J t) := by
  unfold xiQ
  refine Finset.stronglyMeasurable_fun_sum _ fun r hr => ?_
  exact (incQ_adapted q r).mono ((hist n).mono (Finset.mem_range.1 hr))

omit [NeZero n] in
lemma abs_xiQ_le (hB : 0 ≤ B) (t : ℕ) (ω : ℕ → Config n) :
    |xiQ q Y B J t ω| ≤ ∑ r ∈ Finset.range t, incBoundQ q Y B r :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => abs_incQ_le q hB r ω)

/-- **Orthogonality.** For a bounded `𝓕_t`-measurable `W`: `𝔼[W·inc_t] = 0`. -/
lemma integral_mul_incQ (hB : 0 ≤ B) {t : ℕ} {W : (ℕ → Config n) → ℝ}
    (hW : StronglyMeasurable[hist n t] W) {C : ℝ} (hWb : ∀ ω, |W ω| ≤ C) :
    ∫ ω, W ω * incQ q Y B J t ω ∂(chain n q c₀) = 0 := by
  set μ := chain n q c₀
  set g := (growthQ n q B ^ (t + 1))⁻¹
  set W' : (ℕ → Config n) → ℝ := fun ω => W ω * below J t ω * g
  have hW' : StronglyMeasurable[hist n t] W' := (hW.mul (below_adapted J t)).mul stronglyMeasurable_const
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hWb (fun _ => c₀))
  have hW'b : ∀ ω, |W' ω| ≤ C := fun ω => by
    have hg0 : 0 ≤ g := (inv_growthQ_pow_mem q hB (t + 1)).1
    simp only [W', abs_mul, abs_of_nonneg (below_mem J t ω).1, abs_of_nonneg hg0]
    calc |W ω| * below J t ω * g ≤ C * 1 * 1 :=
          mul_le_mul (mul_le_mul (hWb ω) (below_mem J t ω).2 (below_mem J t ω).1 hC0)
            (inv_growthQ_pow_mem q hB (t + 1)).2 hg0 (by positivity)
      _ = C := by ring
  have htow := chain_towerQ q c₀ hW' hW'b (clipE n B (Y (t + 1)))
  have hpt : ∀ ω, W ω * incQ q Y B J t ω
      = W' ω * clipE n B (Y (t + 1)) (ω (t + 1)) - W' ω * QvQ q Y B t (ω t) := fun ω => by
    simp only [incQ, W', g]; ring
  have hWm : StronglyMeasurable W' := hW'.mono ((hist n).le t)
  have hi1 : Integrable (fun ω => W' ω * clipE n B (Y (t + 1)) (ω (t + 1))) μ :=
    integrable_W_coord hWm hW'b _ (t + 1) μ
  have hi2 : Integrable (fun ω => W' ω * QvQ q Y B t (ω t)) μ :=
    integrable_W_coord hWm hW'b _ t μ
  simp only [hpt]
  rw [integral_sub hi1 hi2, htow]
  exact sub_self _

end Martingale

section Moments

variable (c₀ : Config n) {Y : ℕ → Fin n → ℝ} {B : ℝ} {J : ℕ}

/-- The variance bound of one increment: `(4B/n)²·n·B^{q-1}/n^{q-1}`. -/
noncomputable def varQ (n q : ℕ) (B : ℝ) : ℝ := (4 * B / n) ^ 2 * (n * (B ^ (q - 1) / (n : ℝ) ^ (q - 1)))

set_option maxHeartbeats 400000 in
/-- **The second moment of an increment.** If `Y_{t+1}` has coordinates in `[0,B]` and `J ≤ B`, then
`𝔼[inc_t²] ≤ (4B/n)²·n·B^{q-1}/n^{q-1}`. -/
lemma integral_incQ_sq (hB : 0 ≤ B) (hJB : (J : ℝ) ≤ B) (t : ℕ) (hz0 : ∀ k, 0 ≤ Y (t + 1) k)
    (hzB : ∀ k, Y (t + 1) k ≤ B) :
    ∫ ω, incQ q Y B J t ω ^ 2 ∂(chain n q c₀) ≤ varQ n q B := by
  set μ := chain n q c₀
  set g := (growthQ n q B ^ (t + 1))⁻¹
  obtain ⟨hg0, hg1⟩ := inv_growthQ_pow_mem (n := n) q hB (t + 1)
  set F := clipE n B (Y (t + 1))
  set A : (ℕ → Config n) → ℝ := fun ω => below J t ω ^ 2 * g ^ 2
  have hA : StronglyMeasurable[hist n t] A := ((below_adapted J t).pow 2).mul stronglyMeasurable_const
  have hAb : ∀ ω, |A ω| ≤ 1 := fun ω => by
    obtain ⟨h0, h1⟩ := below_mem J t ω
    rw [abs_of_nonneg (by positivity)]
    calc below J t ω ^ 2 * g ^ 2 ≤ 1 ^ 2 * 1 ^ 2 := by gcongr
      _ = 1 := by ring
  set Qf : (ℕ → Config n) → ℝ := fun ω => QvQ q Y B t (ω t)
  have hQ : StronglyMeasurable[hist n t] Qf := (coord_adapted n (QvQ q Y B t) le_rfl).stronglyMeasurable
  have hQb : ∀ ω, |Qf ω| ≤ B ^ 2 := fun ω => by
    have : 0 ≤ Qf ω := integral_nonneg fun σ => clipE_nonneg n B _ _
    rw [abs_of_nonneg this]
    calc Qf ω ≤ ∫ _σ, B ^ 2 ∂(sampleLaw n q) :=
          integral_mono Integrable.of_finite (integrable_const _) fun σ => (clipE_mem hz0 hzB _).2
      _ = B ^ 2 := by simp
  have hAQ : StronglyMeasurable[hist n t] (fun ω => 2 * (A ω * Qf ω)) :=
    stronglyMeasurable_const.mul (hA.mul hQ)
  have hAQb : ∀ ω, |2 * (A ω * Qf ω)| ≤ 2 * B ^ 2 := fun ω => by
    rw [abs_mul, abs_mul, abs_two]
    have := mul_le_mul (hAb ω) (hQb ω) (abs_nonneg _) zero_le_one
    linarith
  have hpt : ∀ ω, incQ q Y B J t ω ^ 2
      = (A ω * F (ω (t + 1)) ^ 2 - 2 * (A ω * Qf ω) * F (ω (t + 1))) + A ω * Qf ω ^ 2 := fun ω => by
    simp only [incQ, A, Qf, F, g]; ring
  have hAm := hA.mono ((hist n).le t)
  have i1 : Integrable (fun ω => A ω * F (ω (t + 1)) ^ 2) μ :=
    integrable_W_coord hAm hAb (fun c => F c ^ 2) (t + 1) μ
  have i2 : Integrable (fun ω => 2 * (A ω * Qf ω) * F (ω (t + 1))) μ :=
    integrable_W_coord (hAQ.mono ((hist n).le t)) hAQb F (t + 1) μ
  have i3 : Integrable (fun ω => A ω * Qf ω ^ 2) μ :=
    integrable_W_coord hAm hAb (fun c => QvQ q Y B t c ^ 2) t μ
  have t1 := chain_towerQ q c₀ hA hAb (fun c => F c ^ 2)
  have t2 := chain_towerQ q c₀ hAQ hAQb F
  set V : Config n → ℝ := fun c => ∫ σ, (F (update n q c σ) - QvQ q Y B t c) ^ 2 ∂(sampleLaw n q)
  have hV : ∀ c, ∫ σ, F (update n q c σ) ^ 2 ∂(sampleLaw n q) = V c + QvQ q Y B t c ^ 2 := fun c => by
    have := integral_sq_sub_eq (sampleLaw n q) (fun σ => F (update n q c σ)) 0
    simp only [sub_zero] at this
    rw [this]; rfl
  have j1 := integrable_W_coord hAm hAb (fun c => ∫ σ, F (update n q c σ) ^ 2 ∂(sampleLaw n q)) t μ
  have j2 := integrable_W_coord (hAQ.mono ((hist n).le t)) hAQb
    (fun c => ∫ σ, F (update n q c σ) ∂(sampleLaw n q)) t μ
  have hint : ∫ ω, incQ q Y B J t ω ^ 2 ∂μ = ∫ ω, A ω * V (ω t) ∂μ := by
    calc ∫ ω, incQ q Y B J t ω ^ 2 ∂μ
        = (∫ ω, A ω * F (ω (t + 1)) ^ 2 ∂μ - ∫ ω, 2 * (A ω * Qf ω) * F (ω (t + 1)) ∂μ)
          + ∫ ω, A ω * Qf ω ^ 2 ∂μ := by
          have i12 : Integrable (fun ω => A ω * F (ω (t + 1)) ^ 2 - 2 * (A ω * Qf ω) * F (ω (t + 1))) μ :=
            i1.sub i2
          rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add i12 i3,
            integral_sub i1 i2]
      _ = (∫ ω, A ω * ∫ σ, F (update n q (ω t) σ) ^ 2 ∂(sampleLaw n q) ∂μ
          - ∫ ω, 2 * (A ω * Qf ω) * ∫ σ, F (update n q (ω t) σ) ∂(sampleLaw n q) ∂μ)
          + ∫ ω, A ω * Qf ω ^ 2 ∂μ := by rw [t1, t2]
      _ = ∫ ω, (A ω * ∫ σ, F (update n q (ω t) σ) ^ 2 ∂(sampleLaw n q)
          - 2 * (A ω * Qf ω) * ∫ σ, F (update n q (ω t) σ) ∂(sampleLaw n q)) + A ω * Qf ω ^ 2 ∂μ := by
          have j12 : Integrable (fun ω => A ω * ∫ σ, F (update n q (ω t) σ) ^ 2 ∂(sampleLaw n q)
              - 2 * (A ω * Qf ω) * ∫ σ, F (update n q (ω t) σ) ∂(sampleLaw n q)) μ := j1.sub j2
          rw [integral_add j12 i3, integral_sub j1 j2]
      _ = ∫ ω, A ω * V (ω t) ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
          simp only [hV, Qf]
          show A ω * (V (ω t) + QvQ q Y B t (ω t) ^ 2) - 2 * (A ω * QvQ q Y B t (ω t)) * QvQ q Y B t (ω t)
            + A ω * QvQ q Y B t (ω t) ^ 2 = A ω * V (ω t)
          ring
  rw [hint]
  have hbound : ∀ ω, A ω * V (ω t) ≤ varQ n q B := fun ω => by
    have hv0 : 0 ≤ varQ n q B := by unfold varQ; positivity
    by_cases h0 : below J t ω = 0
    · simp only [A, h0]; simpa using hv0
    · have hlt := lt_of_below h0
      have hS : ssum n q (ω t) ≤ B ^ (q - 1) / (n : ℝ) ^ (q - 1) := by
        rw [ssum_eq_dcoll]
        exact div_le_div_of_nonneg_right
          (dcoll_le n q fun i => (Nat.cast_le.2 (hlt i).le).trans hJB) (by positivity)
      have hvar := variance_clipEQ n q (ω t) hz0 hzB
      have hV0 : 0 ≤ V (ω t) := integral_nonneg fun σ => sq_nonneg _
      have hVle : V (ω t) ≤ varQ n q B :=
        hvar.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _))
          (sq_nonneg _))
      have hA1 : A ω ≤ 1 := (le_abs_self _).trans (hAb ω)
      have hA0 : 0 ≤ A ω := by positivity
      nlinarith
  calc ∫ ω, A ω * V (ω t) ∂μ ≤ ∫ _ω, varQ n q B ∂μ :=
        integral_mono (integrable_W_coord hAm hAb V t μ) (integrable_const _) hbound
    _ = varQ n q B := by simp

end Moments

section Maximal

variable (c₀ : Config n) {Y : ℕ → Fin n → ℝ} {B : ℝ} {J : ℕ}

omit [NeZero n] in
lemma xiQ_succ (t : ℕ) (ω : ℕ → Config n) : xiQ q Y B J (t + 1) ω = xiQ q Y B J t ω + incQ q Y B J t ω := by
  simp only [xiQ, Finset.sum_range_succ]

lemma xiQ_sq_bdd (hB : 0 ≤ B) (t : ℕ) :
    ∀ ω, |xiQ q Y B J t ω ^ 2| ≤ (∑ r ∈ Finset.range t, incBoundQ q Y B r) ^ 2 := fun ω => by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_xiQ_le q hB t ω) 2

lemma integrable_xiQ_sq (hB : 0 ≤ B) (t : ℕ) :
    Integrable (fun ω => xiQ q Y B J t ω ^ 2) (chain n q c₀) :=
  integrable_of_bdd (((xiQ_adapted q t).mono ((hist n).le t)).pow 2) (xiQ_sq_bdd q hB t) _

lemma integrable_incQ_sq (hB : 0 ≤ B) (t : ℕ) :
    Integrable (fun ω => incQ q Y B J t ω ^ 2) (chain n q c₀) :=
  integrable_of_bdd (((incQ_adapted q t).mono ((hist n).le (t + 1))).pow 2) (C := incBoundQ q Y B t ^ 2)
    (fun ω => by
      show |incQ q Y B J t ω ^ 2| ≤ _
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_incQ_le q hB t ω) 2) _

lemma integrable_xiQ_inc (hB : 0 ≤ B) (t : ℕ) :
    Integrable (fun ω => 2 * xiQ q Y B J t ω * incQ q Y B J t ω) (chain n q c₀) :=
  integrable_of_bdd ((stronglyMeasurable_const.mul ((xiQ_adapted q t).mono ((hist n).le t))).mul
      ((incQ_adapted q t).mono ((hist n).le (t + 1))))
    (C := 2 * (∑ r ∈ Finset.range t, incBoundQ q Y B r) * incBoundQ q Y B t) (fun ω => by
      show |2 * xiQ q Y B J t ω * incQ q Y B J t ω| ≤ _
      rw [abs_mul, abs_mul, abs_two]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_xiQ_le q hB t ω) zero_le_two)
        (abs_incQ_le q hB t ω) (abs_nonneg _) (by
          have := (abs_nonneg _).trans (abs_xiQ_le q hB t ω (Y := Y) (J := J))
          linarith)) _

/-- `𝔼ξ_{t+1}² = 𝔼ξ_t² + 𝔼inc_t²`. -/
lemma integral_xiQ_sq_succ (hB : 0 ≤ B) (t : ℕ) :
    ∫ ω, xiQ q Y B J (t + 1) ω ^ 2 ∂(chain n q c₀)
      = ∫ ω, xiQ q Y B J t ω ^ 2 ∂(chain n q c₀) + ∫ ω, incQ q Y B J t ω ^ 2 ∂(chain n q c₀) := by
  have hpt : ∀ ω, xiQ q Y B J (t + 1) ω ^ 2
      = (xiQ q Y B J t ω ^ 2 + 2 * xiQ q Y B J t ω * incQ q Y B J t ω) + incQ q Y B J t ω ^ 2 :=
    fun ω => by rw [xiQ_succ]; ring
  have h0 : ∫ ω, 2 * xiQ q Y B J t ω * incQ q Y B J t ω ∂(chain n q c₀) = 0 := by
    have := integral_mul_incQ q c₀ (Y := Y) (J := J) hB (t := t) (W := fun ω => 2 * xiQ q Y B J t ω)
      (stronglyMeasurable_const.mul (xiQ_adapted q t))
      (C := 2 * ∑ r ∈ Finset.range t, incBoundQ q Y B r) (fun ω => by
        rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left (abs_xiQ_le q hB t ω) zero_le_two)
    simpa only [mul_assoc] using this
  have i12 : Integrable (fun ω => xiQ q Y B J t ω ^ 2 + 2 * xiQ q Y B J t ω * incQ q Y B J t ω)
      (chain n q c₀) := (integrable_xiQ_sq q c₀ hB t).add (integrable_xiQ_inc q c₀ hB t)
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_add i12 (integrable_incQ_sq q c₀ hB t),
    integral_add (integrable_xiQ_sq q c₀ hB t) (integrable_xiQ_inc q c₀ hB t), h0, add_zero]

/-- **The second moment of `ξ`:** `𝔼ξ_H² ≤ H·(4B/n)²·n·B^{q-1}/n^{q-1}`. -/
theorem integral_xiQ_sq_le (hB : 0 ≤ B) (hJB : (J : ℝ) ≤ B) {H : ℕ}
    (hz0 : ∀ r < H, ∀ k, 0 ≤ Y (r + 1) k) (hzB : ∀ r < H, ∀ k, Y (r + 1) k ≤ B) :
    ∫ ω, xiQ q Y B J H ω ^ 2 ∂(chain n q c₀) ≤ H * varQ n q B := by
  have : ∀ t ≤ H, ∫ ω, xiQ q Y B J t ω ^ 2 ∂(chain n q c₀) ≤ t * varQ n q B := by
    intro t ht
    induction t with
    | zero => simp [xiQ]
    | succ t ih =>
      rw [integral_xiQ_sq_succ q c₀ hB t]
      have h1 := ih (by omega)
      have h2 := integral_incQ_sq q c₀ hB hJB t (hz0 t (by omega)) (hzB t (by omega))
      push_cast
      linarith
  exact this H le_rfl

/-- `ξ²` is a submartingale. -/
lemma xiQ_sq_submartingale (hB : 0 ≤ B) :
    Submartingale (fun t ω => xiQ q Y B J t ω ^ 2) (hist n) (chain n q c₀) := by
  refine submartingale_of_setIntegral_le_succ (fun t => (xiQ_adapted q t).pow 2)
    (fun t => integrable_xiQ_sq q c₀ hB t) fun t s hs => ?_
  have hsm : MeasurableSet s := (hist n).le t _ hs
  have hpt : ∀ ω, xiQ q Y B J (t + 1) ω ^ 2
      = (xiQ q Y B J t ω ^ 2 + 2 * xiQ q Y B J t ω * incQ q Y B J t ω) + incQ q Y B J t ω ^ 2 :=
    fun ω => by rw [xiQ_succ]; ring
  have h0 : ∫ ω in s, 2 * xiQ q Y B J t ω * incQ q Y B J t ω ∂(chain n q c₀) = 0 := by
    rw [← integral_indicator hsm]
    have hW : StronglyMeasurable[hist n t] (s.indicator fun ω => 2 * xiQ q Y B J t ω) :=
      (stronglyMeasurable_const.mul (xiQ_adapted q t)).indicator hs
    have := integral_mul_incQ q c₀ (Y := Y) (J := J) hB (t := t) hW
      (C := 2 * ∑ r ∈ Finset.range t, incBoundQ q Y B r) (fun ω => by
        by_cases hω : ω ∈ s
        · rw [Set.indicator_of_mem hω, abs_mul, abs_two]
          exact mul_le_mul_of_nonneg_left (abs_xiQ_le q hB t ω) zero_le_two
        · rw [Set.indicator_of_notMem hω, abs_zero]
          have := (abs_nonneg _).trans (abs_xiQ_le q hB t ω (Y := Y) (J := J))
          positivity)
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    by_cases hω : ω ∈ s
    · simp [Set.indicator_of_mem hω]
    · simp [Set.indicator_of_notMem hω]
  have i12 : Integrable (fun ω => xiQ q Y B J t ω ^ 2 + 2 * xiQ q Y B J t ω * incQ q Y B J t ω)
      (chain n q c₀) := (integrable_xiQ_sq q c₀ hB t).add (integrable_xiQ_inc q c₀ hB t)
  rw [setIntegral_congr_fun hsm (fun ω _ => hpt ω),
    integral_add i12.integrableOn (integrable_incQ_sq q c₀ hB t).integrableOn,
    integral_add (integrable_xiQ_sq q c₀ hB t).integrableOn (integrable_xiQ_inc q c₀ hB t).integrableOn,
    h0, add_zero]
  have := setIntegral_nonneg hsm (μ := chain n q c₀) (f := fun ω => incQ q Y B J t ω ^ 2)
    fun ω _ => sq_nonneg _
  linarith

/-- **Doob's maximal inequality for `ξ`:** `ℙ(ξ_t² ≥ 1 for some t ≤ H) ≤ 𝔼ξ_H²`. -/
theorem xiQ_maximal (hB : 0 ≤ B) (H : ℕ) :
    (chain n q c₀).real {ω | ∃ t ≤ H, 1 ≤ xiQ q Y B J t ω ^ 2}
      ≤ ∫ ω, xiQ q Y B J H ω ^ 2 ∂(chain n q c₀) := by
  set μ := chain n q c₀
  set f : ℕ → (ℕ → Config n) → ℝ := fun t ω => xiQ q Y B J t ω ^ 2
  set S := {ω | ((1 : NNReal) : ℝ) ≤ (Finset.range (H + 1)).sup' Finset.nonempty_range_add_one
    fun k => f k ω}
  have hmax := maximal_ineq (xiQ_sq_submartingale q c₀ (Y := Y) (J := J) hB)
    (fun t ω => sq_nonneg (xiQ q Y B J t ω)) (ε := 1) H
  rw [ENNReal.coe_one, one_mul] at hmax
  have hsub : {ω | ∃ t ≤ H, 1 ≤ xiQ q Y B J t ω ^ 2} ⊆ S := by
    rintro ω ⟨t, ht, h1⟩
    show ((1 : NNReal) : ℝ) ≤ _
    rw [NNReal.coe_one]
    exact h1.trans (Finset.le_sup' (fun k => f k ω) (Finset.mem_range.2 (Nat.lt_succ_of_le ht)))
  have hint := integrable_xiQ_sq q c₀ (Y := Y) (J := J) hB H
  calc μ.real {ω | ∃ t ≤ H, 1 ≤ xiQ q Y B J t ω ^ 2} ≤ μ.real S := measureReal_mono hsub
    _ ≤ ∫ ω in S, f H ω ∂μ := by
        rw [measureReal_def]
        refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmax).trans (le_of_eq ?_)
        exact ENNReal.toReal_ofReal (integral_nonneg fun ω => sq_nonneg _)
    _ ≤ ∫ ω, f H ω ∂μ :=
        setIntegral_le_integral hint (Filter.Eventually.of_forall fun ω => sq_nonneg _)

end Maximal

section Tracking

variable (c₀ : Config n) {Y : ℕ → Fin n → ℝ} {B : ℝ} {J H : ℕ}

/-- The hypotheses on the centers at integer times: start at the counts, mass `n` and coordinates in `[0,B]`,
and one-round error `|Y_{t+1} - Y_t - f(Y_t)/n^{q-1}|² ≤ u²n` with `u = qB^{q-1}/n^{q-1}`. -/
structure CentersOKQ (c₀ : Config n) (Y : ℕ → Fin n → ℝ) (B : ℝ) (H : ℕ) : Prop where
  start : ∀ k, Y 0 k = size n k c₀
  box : ∀ t ≤ H, Box (N := (n : ℝ)) B (Y t)
  err : ∀ t < H, l2 (fun k => Y (t + 1) k - Y t k - fxQ n q (Y t) k / (n : ℝ) ^ (q - 1)) ^ 2
    ≤ uQ n q B ^ 2 * n

/-- **The pathwise bound.** Before `T_J`, `G^{-t}·(1 + Ψ_t) ≤ 1 + ξ_t`. -/
lemma pathwiseQ (hq : 2 ≤ q) (hB : 0 < B) (hJB : (J : ℝ) ≤ B) (hY : CentersOKQ q c₀ Y B H)
    (ha : 4 * uQ n q B ≤ 1) {ω : ℕ → Config n} (hω0 : ω 0 = c₀) :
    ∀ t ≤ H, (∀ s ≤ t, ∀ i, size n i (ω s) < J) →
      (growthQ n q B ^ t)⁻¹ * (1 + energy n (Y t) (ω t)) ≤ 1 + xiQ q Y B J t ω := by
  have hG : 0 < growthQ n q B := zero_lt_one.trans_le (growthQ_ge_one q hB.le)
  intro t
  induction t with
  | zero =>
    intro _ _
    have h0 : energy n (Y 0) (ω 0) = 0 := by
      rw [hω0, energy]
      simp [hY.start]
    simp [h0, xiQ]
  | succ t ih =>
    intro ht hgood
    have ih' := ih (by omega) fun s hs => hgood s (by omega)
    have hb1 : below J t ω = 1 := below_eq_one fun s hs => hgood s (by omega)
    have hxB : ∀ i, (size n i (ω t) : ℝ) ≤ B := fun i =>
      (Nat.cast_le.2 (hgood t (by omega) i).le).trans hJB
    have hxB' : ∀ i, (size n i (ω (t + 1)) : ℝ) ≤ B :=
      fun i => (Nat.cast_le.2 (hgood (t + 1) le_rfl i).le).trans hJB
    have hdrift := energy_driftQ n q hq (ω t) hB hxB (hY.box t (by omega)) ((hY.box (t + 1) ht).le)
      (hY.err t (by omega)) ha
    have hinc : incQ q Y B J t ω = (growthQ n q B ^ (t + 1))⁻¹
        * (energy n (Y (t + 1)) (ω (t + 1)) - QvQ q Y B t (ω t)) := by
      rw [incQ, hb1, one_mul, clipE_eq_energy hxB']
    rw [xiQ_succ]
    have hQ : 1 + QvQ q Y B t (ω t) ≤ growthQ n q B * (1 + energy n (Y t) (ω t)) := hdrift
    have hginv : (growthQ n q B ^ (t + 1))⁻¹ * growthQ n q B = (growthQ n q B ^ t)⁻¹ := by
      rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hG.ne', mul_one]
    have hg0 : 0 ≤ (growthQ n q B ^ (t + 1))⁻¹ := (inv_growthQ_pow_mem q hB.le (t + 1)).1
    calc (growthQ n q B ^ (t + 1))⁻¹ * (1 + energy n (Y (t + 1)) (ω (t + 1)))
        = (growthQ n q B ^ (t + 1))⁻¹ * (1 + QvQ q Y B t (ω t)) + incQ q Y B J t ω := by
          rw [hinc]; ring
      _ ≤ (growthQ n q B ^ (t + 1))⁻¹ * (growthQ n q B * (1 + energy n (Y t) (ω t)))
          + incQ q Y B J t ω := by gcongr
      _ = (growthQ n q B ^ t)⁻¹ * (1 + energy n (Y t) (ω t)) + incQ q Y B J t ω := by
          rw [← mul_assoc, hginv]
      _ ≤ 1 + (xiQ q Y B J t ω + incQ q Y B J t ω) := by linarith

/-- **Lemma `lem:energy` (Tracking) for the `q`-sample chain, explicit form.** Let `q ≥ 2`, `N = n^{q-1}` and
`u = qB^{q-1}/N`. Let `Y_t` start at the initial counts, have mass `n` and coordinates in `[0,B]` for `t ≤ H`, and
one-round error `|Y_{t+1} - Y_t - f(Y_t)/N|² ≤ u²n`. Let `J ≤ B`, `0 < B`, `4u ≤ 1` and `G = 1 + 14u`. Then
`ℙ(|D_t - D̄_t| > (8q²B^{2q-3}G^H)^{1/2} for some t ≤ H with t < T_J) ≤ H·(4B/n)²·n·B^{q-1}/N`. -/
theorem trackingQ (hq : 2 ≤ q) (hB : 0 < B) (hJB : (J : ℝ) ≤ B) (hY : CentersOKQ q c₀ Y B H)
    (ha : 4 * uQ n q B ≤ 1) :
    (chain n q c₀).real {ω | ∃ t ≤ H, (∀ s ≤ t, ∀ i, size n i (ω s) < J) ∧
        √(8 * q ^ 2 * B ^ (2 * q - 3) * growthQ n q B ^ H) < |dcoll n q (ω t) - dxQ n q (Y t)|}
      ≤ H * varQ n q B := by
  set μ := chain n q c₀
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hG1 : 1 ≤ growthQ n q B := growthQ_ge_one q hB.le
  set E := {ω : ℕ → Config n | ∃ t ≤ H, (∀ s ≤ t, ∀ i, size n i (ω s) < J) ∧
        √(8 * q ^ 2 * B ^ (2 * q - 3) * growthQ n q B ^ H) < |dcoll n q (ω t) - dxQ n q (Y t)|}
  set M := {ω : ℕ → Config n | ∃ t ≤ H, 1 ≤ xiQ q Y B J t ω ^ 2}
  have hEM : E ≤ᵐ[μ] M := by
    filter_upwards [chain_start n q c₀] with ω hω0 hωE
    obtain ⟨t, ht, hgood, hviol⟩ := hωE
    by_contra hωM
    simp only [M, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hωM
    have hxi : xiQ q Y B J t ω < 1 := by
      have := hωM t ht
      nlinarith [sq_nonneg (xiQ q Y B J t ω - 1)]
    have hp := pathwiseQ q c₀ hq hB hJB hY ha hω0 t ht hgood
    set Ψ := energy n (Y t) (ω t)
    have hΨ0 : 0 ≤ Ψ := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hn.le
    have hGt : 0 < growthQ n q B ^ t := pow_pos (zero_lt_one.trans_le hG1) t
    have hGH : growthQ n q B ^ t ≤ growthQ n q B ^ H := pow_le_pow_right₀ hG1 ht
    have hΨle : Ψ ≤ 2 * growthQ n q B ^ H := by
      have h1 : 1 + Ψ ≤ growthQ n q B ^ t * (1 + xiQ q Y B J t ω) := by
        rw [← inv_mul_le_iff₀ hGt]; exact hp
      nlinarith
    set x : Fin n → ℝ := fun k => (size n k (ω t) : ℝ)
    have hxb : Box (N := (n : ℝ)) B x :=
      ⟨fun k => Nat.cast_nonneg _, fun k => (Nat.cast_le.2 (hgood t le_rfl k).le).trans hJB,
        TwoChoices.sum_size n _⟩
    have hlip := dxQ_sq_lip hq hn hxb (hY.box t ht)
    have hΨeq : Ψ = l2 (x - Y t) ^ 2 / n := by
      show energy n (Y t) (ω t) = _
      unfold energy; rw [l2_sq]; rfl
    have hD : dcoll n q (ω t) = dxQ n q x := rfl
    have hB3 : 0 ≤ 8 * q ^ 2 * B ^ (2 * q - 3) := by positivity
    have hsq : (dcoll n q (ω t) - dxQ n q (Y t)) ^ 2 ≤ 8 * q ^ 2 * B ^ (2 * q - 3) * growthQ n q B ^ H := by
      rw [hD]
      refine hlip.trans ?_
      rw [mul_div_assoc, ← hΨeq]
      nlinarith
    have : |dcoll n q (ω t) - dxQ n q (Y t)| ≤ √(8 * q ^ 2 * B ^ (2 * q - 3) * growthQ n q B ^ H) :=
      abs_le_sqrt hsq
    linarith
  have hz0 : ∀ r < H, ∀ k, 0 ≤ Y (r + 1) k := fun r hr k => (hY.box (r + 1) hr).nonneg k
  have hzB : ∀ r < H, ∀ k, Y (r + 1) k ≤ B := fun r hr k => (hY.box (r + 1) hr).le k
  calc μ.real E ≤ μ.real M := by
        rw [measureReal_def, measureReal_def]
        exact ENNReal.toReal_mono (measure_ne_top μ M) (measure_mono_ae hEM)
    _ ≤ ∫ ω, xiQ q Y B J H ω ^ 2 ∂μ := xiQ_maximal q c₀ hB.le H
    _ ≤ H * varQ n q B := integral_xiQ_sq_le q c₀ hB.le hJB hz0 hzB

end Tracking

section Asymptotic

open Filter

omit [NeZero q] in
/-- `(ℓ^{q-5/4})² = ℓ^{2q-3}·ℓ^{1/2}`. -/
lemma window_sq {ℓ : ℝ} (hℓ : 0 < ℓ) (hq : 2 ≤ q) :
    (ℓ ^ ((q : ℝ) - 5 / 4)) ^ 2 = ℓ ^ (2 * q - 3) * ℓ ^ ((1 : ℝ) / 2) := by
  have hc : ((2 * q - 3 : ℕ) : ℝ) = 2 * q - 3 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [← rpow_natCast (ℓ ^ ((q : ℝ) - 5 / 4)) 2, ← rpow_mul hℓ.le, ← rpow_natCast ℓ (2 * q - 3),
    ← rpow_add hℓ, hc]
  congr 1; push_cast; ring

/-- **Lemma `lem:energy` (Tracking) for the `q`-sample chain.** Fix `q ≥ 2` and `K, C ≥ 1`. There is `n₀`
(depending only on `q`, `K`, `C`) such that for `n ≥ n₀` the following holds. Let `H ≤ C·(n/log n)^{q-1}` be an
integer horizon and let `N̄_i` be `q`-centers on `[0,H]` (`IsCentersQ`) that start at the initial counts and stay
below `K·log n`. Put `J' = ⌈(K+1)·log n⌉`. Then
`ℙ(|D_t - D̄_t| > (log n)^{q-5/4} for some t ≤ H with t < T_{J'}) ≤ 16·C·(K+2)^{q+1}·log² n/n`,
where `D_t = n⁻¹∑_k N_k(t)^q` (`dcoll`) and `D̄_t = n⁻¹∑_i N̄_i(t)^q` (`DbarQ`). -/
theorem trackingQ_asymptotic (hq : 2 ≤ q) (K C : ℝ) (hK : 1 ≤ K) (hC : 1 ≤ C) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ [NeZero n] (c₀ : Config n) (y : Fin n → ℝ → ℝ) (H : ℕ),
      (H : ℝ) ≤ C * ((n : ℝ) / log n) ^ (q - 1) → CentersQ.IsCentersQ (n : ℝ) q (H : ℝ) y →
      (∀ i, y i 0 = size n i c₀) → (∀ t ∈ Set.Icc (0 : ℝ) H, ∀ i, y i t ≤ K * log n) →
      (chain n q c₀).real {ω | ∃ t ≤ H, (∀ s ≤ t, ∀ i, size n i (ω s) < ⌈(K + 1) * log n⌉₊) ∧
          log n ^ ((q : ℝ) - 5 / 4) < |dcoll n q (ω t) - CentersQ.DbarQ (n : ℝ) q y t|}
        ≤ 16 * C * (K + 2) ^ (q + 1) * log n ^ 2 / n := by
  set E := exp (14 * q * (K + 2) ^ (q - 1) * C)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    ((TwoChoices.eventually_log_sq_le (4 * q * (K + 2) + (3 * q + 1) * (K + 2) ^ 2)).and
    ((TwoChoices.eventually_le_log 1).and
      (TwoChoices.eventually_le_log ((8 * q ^ 2 * (K + 2) ^ (2 * q - 3) * E) ^ 2))))
  refine ⟨n₀, fun n hn _ c₀ y H hH hy hy0 hyb => ?_⟩
  obtain ⟨hA, hℓ1, hℓE⟩ := hn₀ n hn
  set ℓ := log n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hℓ1
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hq1 : 1 ≤ q := by omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set B := (K + 2) * ℓ
  have hB : 0 < B := by positivity
  have hB1 : 1 ≤ B := by simp only [B]; nlinarith
  set J := ⌈(K + 1) * ℓ⌉₊
  have hJB : (J : ℝ) ≤ B := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (K + 1) * ℓ by positivity)
    simp only [B]; nlinarith
  have hN : 0 < (n : ℝ) ^ (q - 1) := pow_pos hnpos _
  have hℓsq : ℓ ≤ ℓ ^ 2 := by nlinarith
  have hA1 : 0 ≤ 4 * q * (K + 2) * ℓ ^ 2 := by positivity
  have hA2 : 0 ≤ (3 * q + 1) * (K + 2) ^ 2 * ℓ ^ 2 := by positivity
  have hB2 : (3 * q + 1) * B ^ 2 ≤ n := by
    have : (3 * q + 1) * B ^ 2 = (3 * q + 1) * (K + 2) ^ 2 * ℓ ^ 2 := by simp only [B]; ring
    rw [this]; nlinarith
  have h4qB : 4 * q * B ≤ n := by
    have : 4 * q * B ≤ 4 * q * (K + 2) * ℓ ^ 2 := by
      simp only [B]
      have : 0 ≤ 4 * q * (K + 2) := by positivity
      nlinarith
    nlinarith
  -- `4u ≤ 1`.
  have ha : 4 * uQ n q B ≤ 1 := by
    unfold uQ
    rw [show 4 * (q * B ^ (q - 1) / (n : ℝ) ^ (q - 1)) = 4 * q * B ^ (q - 1) / (n : ℝ) ^ (q - 1) by ring,
      div_le_one hN]
    calc 4 * q * B ^ (q - 1) ≤ (4 * q) ^ (q - 1) * B ^ (q - 1) :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) (by omega)) (by positivity)
      _ = (4 * q * B) ^ (q - 1) := (mul_pow _ _ _).symm
      _ ≤ (n : ℝ) ^ (q - 1) := pow_le_pow_left₀ (by positivity) h4qB _
  -- The centers at integer times.
  have hy0' : ∀ i, 0 ≤ y i 0 := fun i => by rw [hy0 i]; exact Nat.cast_nonneg _
  have hmass0 : ∑ i, y i 0 = n := by simp only [hy0]; exact TwoChoices.sum_size n c₀
  have hnn : ∀ t ∈ Set.Icc (0 : ℝ) H, ∀ i, 0 ≤ y i t := fun t ht i =>
    CentersQ.centersQ_nonneg hy i (hy0' i) t ht
  have hmass : ∀ t ∈ Set.Icc (0 : ℝ) H, ∑ i, y i t = n := CentersQ.centersQ_mass hq1 hy hnpos.ne' hmass0
  set Y : ℕ → Fin n → ℝ := fun t k => y k t
  have hY : CentersOKQ q c₀ Y B H := by
    refine ⟨fun k => hy0 k, fun t ht => ?_, fun t ht => ?_⟩
    · have htI : (t : ℝ) ∈ Set.Icc (0 : ℝ) H := ⟨Nat.cast_nonneg _, by exact_mod_cast ht⟩
      exact ⟨fun i => hnn t htI i, fun i => (hyb t htI i).trans (by simp only [B]; nlinarith),
        hmass t htI⟩
    · set b := K * ℓ
      have hb1 : 1 ≤ b := by simp only [b]; nlinarith
      have hbB : b ≤ B := by simp only [b, B]; nlinarith
      have hsub : ∀ s ∈ Set.Icc (t : ℝ) (t + 1), s ∈ Set.Icc (0 : ℝ) H := fun s hs =>
        ⟨(Nat.cast_nonneg t).trans hs.1, hs.2.trans (by exact_mod_cast ht)⟩
      have hstep := fun i => CentersQ.centersQ_step hq hy hnpos (Nat.cast_nonneg t)
        (by exact_mod_cast ht) (b := b) (fun s hs j => ⟨hnn s (hsub s hs) j, hyb s (hsub s hs) j⟩)
        (fun s hs => hmass s (hsub s hs)) i
      have hkey : (3 * q + 1) * b ^ (2 * q - 1) / ((n : ℝ) ^ (q - 1)) ^ 2 ≤ uQ n q B := by
        have hNB : (3 * q + 1) * B ^ q ≤ (n : ℝ) ^ (q - 1) := by
          calc (3 * q + 1) * B ^ q ≤ (3 * q + 1) ^ (q - 1) * (B ^ 2) ^ (q - 1) := by
                refine mul_le_mul (le_self_pow₀ (by linarith) (by omega)) ?_ (by positivity) (by positivity)
                rw [← pow_mul]; exact pow_le_pow_right₀ hB1 (by omega)
            _ = ((3 * q + 1) * B ^ 2) ^ (q - 1) := (mul_pow _ _ _).symm
            _ ≤ (n : ℝ) ^ (q - 1) := pow_le_pow_left₀ (by positivity) hB2 _
        have hb2 : b ^ (2 * q - 1) ≤ B ^ q * B ^ (q - 1) := by
          rw [← pow_add]
          exact (pow_le_pow_left₀ (by positivity) hbB _).trans (le_of_eq (by congr 1; omega))
        unfold uQ
        rw [div_le_div_iff₀ (by positivity) hN]
        have hBq : 0 ≤ B ^ (q - 1) := by positivity
        calc (3 * q + 1) * b ^ (2 * q - 1) * (n : ℝ) ^ (q - 1)
            ≤ (3 * q + 1) * (B ^ q * B ^ (q - 1)) * (n : ℝ) ^ (q - 1) := by gcongr
          _ = ((3 * q + 1) * B ^ q) * (B ^ (q - 1) * (n : ℝ) ^ (q - 1)) := by ring
          _ ≤ (n : ℝ) ^ (q - 1) * (B ^ (q - 1) * (n : ℝ) ^ (q - 1)) := by gcongr
          _ ≤ q * B ^ (q - 1) * ((n : ℝ) ^ (q - 1)) ^ 2 := by
              have : 0 ≤ B ^ (q - 1) * ((n : ℝ) ^ (q - 1)) ^ 2 := by positivity
              nlinarith
      have hr : ∀ k, (Y (t + 1) k - Y t k - fxQ n q (Y t) k / (n : ℝ) ^ (q - 1)) ^ 2 ≤ uQ n q B ^ 2 := by
        intro k
        have h := (hstep k).trans hkey
        have e : Y (t + 1) k - Y t k - fxQ n q (Y t) k / (n : ℝ) ^ (q - 1)
            = y k ((t : ℝ) + 1) - y k t - y k t * (y k t ^ (q - 1) - CentersQ.DbarQ n q y t) / (n : ℝ) ^ (q - 1) := by
          simp only [Y, fxQ, dxQ, CentersQ.DbarQ]; push_cast; ring
        rw [e]
        exact sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
      rw [l2_sq]
      calc ∑ k, (Y (t + 1) k - Y t k - fxQ n q (Y t) k / (n : ℝ) ^ (q - 1)) ^ 2
          ≤ ∑ _k : Fin n, uQ n q B ^ 2 := Finset.sum_le_sum fun k _ => hr k
        _ = uQ n q B ^ 2 * n := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have htrack := trackingQ q c₀ hq hB hJB hY ha
  -- The threshold.
  have hGH : growthQ n q B ^ H ≤ E := by
    have hu0 := uQ_nonneg (n := n) q hB.le
    have h1 : growthQ n q B ≤ exp (14 * uQ n q B) := by
      rw [growthQ]; linarith [add_one_le_exp (14 * uQ n q B)]
    calc growthQ n q B ^ H ≤ exp (14 * uQ n q B) ^ H :=
          pow_le_pow_left₀ (zero_le_one.trans (growthQ_ge_one q hB.le)) h1 H
      _ = exp (14 * uQ n q B * H) := by rw [← exp_nat_mul]; ring_nf
      _ ≤ E := by
          refine exp_le_exp.2 ?_
          have hH' : (H : ℝ) ≤ C * ((n : ℝ) ^ (q - 1) / ℓ ^ (q - 1)) := by rwa [div_pow] at hH
          have : 14 * uQ n q B * H ≤ 14 * uQ n q B * (C * ((n : ℝ) ^ (q - 1) / ℓ ^ (q - 1))) :=
            mul_le_mul_of_nonneg_left hH' (by positivity)
          refine this.trans (le_of_eq ?_)
          simp only [uQ, B]; rw [mul_pow]; field_simp
  have hthr : √(8 * q ^ 2 * B ^ (2 * q - 3) * growthQ n q B ^ H) ≤ ℓ ^ ((q : ℝ) - 5 / 4) := by
    rw [← sqrt_sq (rpow_nonneg hℓ0.le _), window_sq q hℓ0 hq]
    refine sqrt_le_sqrt ?_
    have hE0 : 0 ≤ 8 * q ^ 2 * (K + 2) ^ (2 * q - 3) * E := by positivity
    have hX : 8 * q ^ 2 * (K + 2) ^ (2 * q - 3) * E ≤ ℓ ^ ((1 : ℝ) / 2) := by
      calc 8 * q ^ 2 * (K + 2) ^ (2 * q - 3) * E = √((8 * q ^ 2 * (K + 2) ^ (2 * q - 3) * E) ^ 2) :=
            (sqrt_sq hE0).symm
        _ ≤ √ℓ := sqrt_le_sqrt hℓE
        _ = ℓ ^ ((1 : ℝ) / 2) := sqrt_eq_rpow ℓ
    have hB3 : 0 ≤ 8 * q ^ 2 * B ^ (2 * q - 3) := by positivity
    calc 8 * q ^ 2 * B ^ (2 * q - 3) * growthQ n q B ^ H ≤ 8 * q ^ 2 * B ^ (2 * q - 3) * E :=
          mul_le_mul_of_nonneg_left hGH hB3
      _ = ℓ ^ (2 * q - 3) * (8 * q ^ 2 * (K + 2) ^ (2 * q - 3) * E) := by simp only [B]; rw [mul_pow]; ring
      _ ≤ ℓ ^ (2 * q - 3) * ℓ ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hX (by positivity)
  have hsub : {ω : ℕ → Config n | ∃ t ≤ H, (∀ s ≤ t, ∀ i, size n i (ω s) < J) ∧
        ℓ ^ ((q : ℝ) - 5 / 4) < |dcoll n q (ω t) - CentersQ.DbarQ (n : ℝ) q y t|}
      ⊆ {ω | ∃ t ≤ H, (∀ s ≤ t, ∀ i, size n i (ω s) < J) ∧
        √(8 * q ^ 2 * B ^ (2 * q - 3) * growthQ n q B ^ H) < |dcoll n q (ω t) - dxQ n q (Y t)|} := by
    rintro ω ⟨t, ht, hg, hv⟩
    exact ⟨t, ht, hg, hthr.trans_lt hv⟩
  refine (measureReal_mono hsub).trans (htrack.trans ?_)
  -- `H·varQ ≤ 16C(K+2)^{q+1}ℓ²/n`.
  have hH' : (H : ℝ) * ℓ ^ (q - 1) ≤ C * (n : ℝ) ^ (q - 1) := by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)] at hH; exact hH
  have e1 : (H : ℝ) * varQ n q B
      = 16 * (K + 2) ^ (q + 1) * ℓ ^ 2 / n * ((H * ℓ ^ (q - 1)) / (n : ℝ) ^ (q - 1)) := by
    unfold varQ; simp only [B]
    rw [mul_pow, show q + 1 = 2 + (q - 1) by omega, pow_add]
    field_simp; ring
  have e2 : 16 * C * (K + 2) ^ (q + 1) * ℓ ^ 2 / n
      = 16 * (K + 2) ^ (q + 1) * ℓ ^ 2 / n * ((C * (n : ℝ) ^ (q - 1)) / (n : ℝ) ^ (q - 1)) := by
    field_simp
  rw [e1, e2]
  gcongr

end Asymptotic

end ReportFacts.QSample
