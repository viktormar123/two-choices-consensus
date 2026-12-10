import ReportFacts.QLowerChain
import ReportFacts.QUpper.NormTangent

/-!
# The label law of one agent in the `q`-sample rule, and one round of norm persistence

* `QSample.lab c v f`: the new label of agent `v` when it draws the tuple `f`; `update c σ v = lab c v (σ v)`.
* `QSample.integral_lab`: `∫ F(lab c v f) = F(c v) + ∑_k p_k·(F k - F(c v))` with `p_k = (N_k/n)^q`.
* `QSample.sum_size_mul`: `∑_k N_k·h(k) = ∑_v h(c v)`.
* `QSample.step_norm` (monograph Lemma `ne:norm`, one round): `𝔼 exp(-‖N'‖_q/4) ≤ exp(-‖N‖_q/4)`.
  The monograph uses the parameter `1/2` and a Taylor bound with `e^θ`; we use `1/4` and
  `|eˣ - 1 - x| ≤ x²` for `|x| ≤ 1`, which only halves the exponent of the crossing bound.
-/

open MeasureTheory ProbabilityTheory Real Finset

namespace ReportFacts.QSample

variable (n q : ℕ) [NeZero n] [NeZero q]

/-- The label of agent `v` after drawing the tuple `f`. -/
def lab (c : Config n) (v : Fin n) (f : Fin q → Fin n) : Fin n :=
  if ∀ a, c (f a) = c (f 0) then c (f 0) else c v

omit [NeZero n] in
lemma update_apply (c : Config n) (σ : Samples n q) (v : Fin n) :
    update n q c σ v = lab n q c v (σ v) := rfl

/-- `p_k = (N_k/n)^q`, the chance that all `q` samples of one agent hold `k`. -/
noncomputable def pk (c : Config n) (k : Fin n) : ℝ := ((size n k c : ℝ) / n) ^ q

omit [NeZero n] in
/-- Decomposition of a function of the new label over the events "all samples hold `k`". -/
lemma lab_decomp (F : Fin n → ℝ) (c : Config n) (v : Fin n) (f : Fin q → Fin n) :
    F (lab n q c v f) = F (c v) + ∑ k, (if ∀ a, c (f a) = k then F k - F (c v) else 0) := by
  unfold lab
  by_cases h : ∀ a, c (f a) = c (f 0)
  · rw [if_pos h, Finset.sum_eq_single (c (f 0))]
    · rw [if_pos h]; ring
    · intro k _ hk
      rw [if_neg]
      intro h'
      exact hk (h' 0).symm
    · simp
  · have hk : ∀ k, ¬ ∀ a, c (f a) = k := fun k h' => h fun a => (h' a).trans (h' 0).symm
    simp [h, hk]

/-- **Law of the new label.** `∫ F(lab c v f) = F(c v) + ∑_k p_k·(F k - F(c v))`. -/
lemma integral_lab (F : Fin n → ℝ) (c : Config n) (v : Fin n) :
    ∫ f, F (lab n q c v f) ∂(tupleLaw n q) = F (c v) + ∑ k, pk n q c k * (F k - F (c v)) := by
  rw [integral_congr_ae (Filter.Eventually.of_forall (lab_decomp n q F c v)),
    integral_add (integrable_const _) Integrable.of_finite, integral_const,
    integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_tuple n q k c (F k - F (c v)) 0, pk]
  ring

omit [NeZero n] in
/-- `∑_k N_k·h(k) = ∑_v h(c v)`. -/
lemma sum_size_mul (c : Config n) (h : Fin n → ℝ) :
    ∑ k, (size n k c : ℝ) * h k = ∑ v, h (c v) := by
  rw [← Finset.sum_fiberwise Finset.univ c (fun v => h (c v))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.1 hv).2]), Finset.sum_const,
    nsmul_eq_mul]
  rfl

/-- The `q`-norm of the group sizes, `‖N‖_q = (∑_k N_k^q)^{1/q}`. -/
noncomputable def qnorm (c : Config n) : ℝ := (∑ k, (size n k c : ℝ) ^ q) ^ (1 / (q : ℝ))

omit [NeZero q] in
lemma sum_size_pow_pos (c : Config n) : 0 < ∑ k, (size n k c : ℝ) ^ q := by
  refine Finset.sum_pos' (fun k _ => by positivity) ⟨c 0, Finset.mem_univ _, ?_⟩
  have : 0 < size n (c 0) c := Finset.card_pos.2 ⟨0, by simp⟩
  positivity

/-- `exp(x) - 1 ≤ x + x²` for `|x| ≤ 1`. -/
lemma exp_sub_one_le {x : ℝ} (hx : |x| ≤ 1) : exp x - 1 ≤ x + x ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le hx
  have := le_abs_self (exp x - 1 - x)
  linarith

/-- **One round of norm persistence** (monograph Lemma `ne:norm`, with parameter `1/4`).
For `q ≥ 2`: `𝔼 exp(-‖N'‖_q/4) ≤ exp(-‖N‖_q/4)`. -/
theorem step_norm (hq : 2 ≤ q) (c : Config n) :
    ∫ σ, exp (-qnorm n q (update n q c σ) / 4) ∂(sampleLaw n q) ≤ exp (-qnorm n q c / 4) := by
  set N : Fin n → ℝ := fun k => (size n k c : ℝ) with hN
  have hN0 : ∀ k, 0 ≤ N k := fun k => by positivity
  set S := ∑ k, N k ^ q with hS
  have hSpos : 0 < S := sum_size_pow_pos n q c
  set K := S ^ (((q : ℝ) - 1) / q) with hK
  have hKpos : 0 < K := rpow_pos_of_pos hSpos _
  set z : Fin n → ℝ := fun k => N k ^ (q - 1) with hz
  set w : Fin n → ℝ := fun k => z k / K with hw
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  -- `N_k^{q-1} ≤ K`, so `0 ≤ w ≤ 1`
  have hzK : ∀ k, z k ≤ K := by
    intro k
    have h1 : N k ^ q ≤ S := Finset.single_le_sum (f := fun k => N k ^ q)
      (fun k _ => pow_nonneg (hN0 k) q) (Finset.mem_univ k)
    have h2 : z k = (N k ^ q) ^ (((q : ℝ) - 1) / q) := by
      show N k ^ (q - 1) = _
      rw [← rpow_natCast (N k) q, ← rpow_mul (hN0 k), ← rpow_natCast (N k) (q - 1)]
      congr 1
      rw [Nat.cast_sub (by omega)]
      push_cast
      field_simp
    rw [h2]
    exact rpow_le_rpow (pow_nonneg (hN0 k) q) h1 (by
      have : (0 : ℝ) ≤ (q : ℝ) - 1 := by linarith
      positivity)
  have hw0 : ∀ k, 0 ≤ w k := fun k => div_nonneg (pow_nonneg (hN0 k) _) hKpos.le
  have hw1 : ∀ k, w k ≤ 1 := fun k => (div_le_one hKpos).2 (hzK k)
  have hzN : ∀ k, N k * z k = N k ^ q := fun k => by
    rw [hz, ← pow_succ']; congr 1; omega
  -- the current norm is `∑_v w(c v)`
  have hL : qnorm n q c = ∑ v, w (c v) := by
    rw [← sum_size_mul n c w]
    have : ∑ k, (size n k c : ℝ) * w k = S / K := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hw, ← hzN k]
      ring
    rw [this, qnorm]
    show S ^ (1 / (q : ℝ)) = S / K
    rw [eq_div_iff hKpos.ne', hK, ← rpow_add hSpos]
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    rw [show 1 / (q : ℝ) + ((q : ℝ) - 1) / q = 1 by field_simp; ring, rpow_one]
  -- Hölder: the new norm is at least `∑_v w(c' v)`
  have htan : ∀ σ, ∑ v, w (update n q c σ v) ≤ qnorm n q (update n q c σ) := by
    intro σ
    set c' := update n q c σ
    rw [← sum_size_mul n c' w]
    have hH := QUpper.holder_tangent Finset.univ hq N (fun k => (size n k c' : ℝ))
      (fun k _ => hN0 k) (fun k _ => by positivity)
    have : ∑ k, (size n k c' : ℝ) * w k = (∑ k, N k ^ (q - 1) * (size n k c' : ℝ)) / K := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hw, hz]; ring
    rw [this, div_le_iff₀ hKpos, qnorm]
    linarith
  -- the per-agent factors
  set g : Fin n → (Fin q → Fin n) → ℝ := fun v f => exp (-(w (lab n q c v f) - w (c v)) / 4) with hg
  have hpt : ∀ σ, exp (-qnorm n q (update n q c σ) / 4)
      ≤ exp (-qnorm n q c / 4) * ∏ v, g v (σ v) := by
    intro σ
    rw [hg, ← exp_sum, ← exp_add]
    refine exp_le_exp.2 ?_
    have h := htan σ
    rw [hL]
    simp only [update_apply] at h
    have hsum : ∑ v, -(w (lab n q c v (σ v)) - w (c v)) / 4
        = (1 / 4) * (∑ v, w (c v) - ∑ v, w (lab n q c v (σ v))) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [hsum]
    linarith
  -- one agent: `∫ g v ≤ exp(A v)`
  set A : Fin n → ℝ := fun i =>
    ∑ k, pk n q c k * (-(w k - w i) / 4 + (w k - w i) ^ 2 / 16) with hA
  have hagent : ∀ v, ∫ f, g v f ∂(tupleLaw n q) ≤ exp (A (c v)) := by
    intro v
    rw [hg, integral_lab n q (fun k => exp (-(w k - w (c v)) / 4)) c v]
    simp only [sub_self, neg_zero, zero_div, exp_zero]
    refine le_trans ?_ (add_one_le_exp _)
    have hle : ∀ k, pk n q c k * (rexp (-(w k - w (c v)) / 4) - 1)
        ≤ pk n q c k * (-(w k - w (c v)) / 4 + (w k - w (c v)) ^ 2 / 16) := by
      intro k
      refine mul_le_mul_of_nonneg_left ?_ (by unfold pk; positivity)
      have hx : |(-(w k - w (c v)) / 4)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hw0 k, hw1 k, hw0 (c v), hw1 (c v)]
      have := exp_sub_one_le hx
      nlinarith
    have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hle k
    rw [hA]
    linarith
  have hprod : ∏ v, ∫ f, g v f ∂(tupleLaw n q) ≤ exp (∑ v, A (c v)) := by
    rw [exp_sum]
    exact Finset.prod_le_prod₀ (fun v _ => integral_nonneg fun f => (exp_pos _).le)
      (fun v _ => hagent v)
  -- the exponent is nonpositive
  set D := ∑ i, ∑ k, N i * (N k * z k) * (z k / K - z i / K) with hD
  set V := ∑ i, ∑ k, N i * (N k * z k) * (z k / K - z i / K) ^ 2 with hV
  have hD0 : 0 ≤ D := QUpper.pair_drift_nonneg Finset.univ N z (fun k => z k / K)
    (fun i _ => hN0 i) (fun i _ j _ => by
      have : (z j - z i) * (z j / K - z i / K) = (z j - z i) ^ 2 / K := by field_simp
      rw [this]; positivity)
  have hVD : V ≤ 2 * D := QUpper.pair_second_le Finset.univ N z hKpos (fun i _ => hN0 i)
    (fun i _ => hzK i)
  have hsumA : ∑ v, A (c v) = (-(1 / 4) * D + (1 / 16) * V) / (n : ℝ) ^ q := by
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
    rw [← sum_size_mul n c A, hD, hV, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hA, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hp : pk n q c k = N k * z k / (n : ℝ) ^ q := by
      rw [pk, div_pow, hzN k]
    rw [hp, hw]
    field_simp
    ring
  have hA0 : ∑ v, A (c v) ≤ 0 := by
    rw [hsumA]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  -- assemble
  calc ∫ σ, exp (-qnorm n q (update n q c σ) / 4) ∂(sampleLaw n q)
      ≤ ∫ σ, exp (-qnorm n q c / 4) * ∏ v, g v (σ v) ∂(sampleLaw n q) :=
        integral_mono Integrable.of_finite Integrable.of_finite hpt
    _ = exp (-qnorm n q c / 4) * ∏ v, ∫ f, g v f ∂(tupleLaw n q) := by
        rw [integral_const_mul, sampleLaw, integral_fintype_prod_eq_prod g]
    _ ≤ exp (-qnorm n q c / 4) * exp (∑ v, A (c v)) :=
        mul_le_mul_of_nonneg_left hprod (exp_pos _).le
    _ ≤ exp (-qnorm n q c / 4) * 1 :=
        mul_le_mul_of_nonneg_left (exp_le_one_iff.2 hA0) (exp_pos _).le
    _ = exp (-qnorm n q c / 4) := mul_one _

end ReportFacts.QSample
