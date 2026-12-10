import ReportFacts.Energy
import ReportFacts.Bernstein

/-!
# The noise of one group's count (proof of Lemma `lem:largecenter`)

Given the past, the next count of group `i` is a sum of independent indicators, one for each agent: agent `v` takes
label `i` with probability `p_{v,i}`. So the centered increment `N_i(t+1) - m_i(C_t)`, with `m_i = ∑_v p_{v,i}`,
satisfies Bernstein's moment generating bound. The terms are at most `1` in absolute value, and the variance is
`∑_v p_{v,i}(1-p_{v,i}) ≤ (x·D + x²)/n`, where `x = N_i` and `D` is the collision statistic.

* `chain_condExp_pair`: `𝔼[F(C_t, C_{t+1}) | 𝓕_t] = ∫ F(C_t, update(C_t, σ)) dσ`;
* `mgf_step`: the one-round bound, for both signs of the increment;
* `gvar_le`: the variance bound.
-/

open MeasureTheory ProbabilityTheory Real

namespace ReportFacts.TwoChoices

variable (n : ℕ) [NeZero n]

/-- Given the history up to `t`, a function of `(C_t, C_{t+1})` has conditional mean
`∫ F(C_t, update(C_t, σ)) dσ`. -/
lemma chain_condExp_pair (c₀ : Config n) (F : Config n → Config n → ℝ) (t : ℕ) :
    (chain n c₀)[fun ω => F (ω t) (ω (t + 1)) | hist n t]
      =ᵐ[chain n c₀] fun ω => ∫ σ, F (ω t) (update n (ω t) σ) ∂(sampleLaw n) := by
  classical
  set μ := chain n c₀
  let A : Config n → (ℕ → Config n) → ℝ := fun c ω => if ω t = c then 1 else 0
  have hdecomp : (fun ω : ℕ → Config n => F (ω t) (ω (t + 1)))
      = ∑ c, fun ω => A c ω * F c (ω (t + 1)) := by
    funext ω
    rw [Finset.sum_apply, Finset.sum_eq_single (ω t) (fun c _ hc => by simp [A, Ne.symm hc])
      (by simp)]
    simp [A]
  have hAm : ∀ c, StronglyMeasurable[hist n t] (A c) := fun c =>
    (coord_adapted n (fun z => if z = c then (1 : ℝ) else 0) le_rfl).stronglyMeasurable
  have hA1 : ∀ c ω, |A c ω| ≤ 1 := fun c ω => by by_cases h : ω t = c <;> simp [A, h]
  have hAm' : ∀ c, StronglyMeasurable (A c) := fun c =>
    (hAm c).mono ((hist n).le t)
  have hint : ∀ c, Integrable (fun ω : ℕ → Config n => F c (ω (t + 1))) μ := fun c =>
    integrable_of_bdd (coord_measurable n (F c) (t + 1)).stronglyMeasurable
      (fun ω => abs_le_sum_abs (F c) (ω (t + 1))) μ
  have hprod : ∀ c, Integrable (fun ω : ℕ → Config n => A c ω * F c (ω (t + 1))) μ := fun c =>
    integrable_mul_coord (hAm' c) (hA1 c) (F c) (t + 1) μ
  have heach : ∀ c, μ[fun ω => A c ω * F c (ω (t + 1)) | hist n t]
      =ᵐ[μ] fun ω => A c ω * ∫ σ, F c (update n (ω t) σ) ∂(sampleLaw n) := fun c => by
    have h1 := condExp_mul_of_stronglyMeasurable_left (m := hist n t) (μ := μ) (hAm c)
      (hprod c) (hint c)
    filter_upwards [h1, chain_condExp_next n c₀ (F c) t] with ω h1 h2
    rw [show (fun ω => A c ω * F c (ω (t + 1))) = A c * fun ω => F c (ω (t + 1)) from rfl, h1,
      Pi.mul_apply, h2]
  rw [hdecomp]
  refine (condExp_finsetSum (fun c _ => hprod c) _).trans ?_
  filter_upwards [Filter.eventually_all.2 heach] with ω hω
  rw [Finset.sum_apply]
  simp_rw [hω]
  rw [Finset.sum_eq_single (ω t) (fun c _ hc => by simp [A, Ne.symm hc]) (by simp)]
  simp [A]

/-- The new mean `m_i(c) = ∑_v p_{v,i}` of group `i`. -/
noncomputable def gmean (i : Fin n) (c : Config n) : ℝ := ∑ v, lp n c v i

/-- The one-round variance `∑_v p_{v,i}(1 - p_{v,i})` of group `i`. -/
noncomputable def gvar (i : Fin n) (c : Config n) : ℝ := ∑ v, lp n c v i * (1 - lp n c v i)

lemma lp_le_one (c : Config n) (v k : Fin n) : lp n c v k ≤ 1 := measureReal_le_one

/-- **One round of Bernstein's bound for a group count.** For a sign `s = ±1` and `0 ≤ λ < 3`,
`𝔼 exp(λ s (N_i' - m_i)) ≤ exp(V_i·λ²/(2(1-λ/3)))` with `V_i = ∑_v p_{v,i}(1-p_{v,i})`. -/
theorem mgf_step (c : Config n) (i : Fin n) {l s : ℝ} (hl : 0 ≤ l) (hl3 : l < 3) (hs : s ^ 2 = 1) :
    ∫ σ, exp (l * (s * ((size n i (update n c σ) : ℝ) - gmean n i c))) ∂(sampleLaw n)
      ≤ exp (gvar n i c * bernsteinG 1 l) := by
  classical
  have hs1 : |s| ≤ 1 := by
    have : |s| ^ 2 = 1 := by rw [sq_abs, hs]
    nlinarith [abs_nonneg s]
  let ind : Fin n → Fin n × Fin n → ℝ := fun v p => if lab n c v p = i then 1 else 0
  let f : Fin n → Fin n × Fin n → ℝ := fun v p => s * (ind v p - lp n c v i)
  have hpt : ∀ σ : Samples n, s * ((size n i (update n c σ) : ℝ) - gmean n i c) = ∑ v, f v (σ v) := by
    intro σ
    rw [size_eq_sum, gmean, ← Finset.sum_sub_distrib, Finset.mul_sum]
    rfl
  have hind : ∀ v, ∫ p, ind v p ∂(pairLaw n) = lp n c v i := fun v => integral_indicator_lab n c v i
  have hbd : ∀ v, ∀ᵐ p ∂(pairLaw n), |f v p| ≤ 1 := fun v => Filter.Eventually.of_forall fun p => by
    have h0 := lp_nonneg n c v i
    have h1 := lp_le_one n c v i
    have hd : |ind v p - lp n c v i| ≤ 1 := by
      by_cases h : lab n c v p = i <;> simp only [ind, h, ite_true, ite_false] <;>
        exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    rw [abs_mul]; nlinarith [abs_nonneg s, abs_nonneg (ind v p - lp n c v i)]
  have hmean : ∀ v, ∫ p, f v p ∂(pairLaw n) = 0 := fun v => by
    simp only [f]
    rw [integral_const_mul, integral_sub Integrable.of_finite (integrable_const _), hind,
      integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  have hsq : ∀ v, ∫ p, f v p ^ 2 ∂(pairLaw n) = lp n c v i * (1 - lp n c v i) := fun v => by
    have hpt2 : ∀ p, f v p ^ 2 = (1 - 2 * lp n c v i) * ind v p + lp n c v i ^ 2 := fun p => by
      simp only [f, mul_pow, hs, one_mul]
      by_cases h : lab n c v p = i <;> simp only [ind, h, ite_true, ite_false] <;> ring
    simp_rw [hpt2]
    rw [integral_add (Integrable.of_finite) (integrable_const _), integral_const_mul, hind,
      integral_const, probReal_univ, one_smul]
    ring
  have h := bernstein_mgf_pi (fun _ : Fin n => pairLaw n) f
    (fun v => (Measurable.of_discrete (f := f v)).aestronglyMeasurable) hbd hmean hl (by linarith)
  calc ∫ σ, exp (l * (s * ((size n i (update n c σ) : ℝ) - gmean n i c))) ∂(sampleLaw n)
      = ∫ σ, exp (l * ∑ v, f v (σ v)) ∂(Measure.pi fun _ : Fin n => pairLaw n) := by
        simp_rw [hpt]; rfl
    _ ≤ exp ((∑ v, ∫ p, f v p ^ 2 ∂(pairLaw n)) * bernsteinG 1 l) := h
    _ = exp (gvar n i c * bernsteinG 1 l) := by simp_rw [hsq]; rfl

/-- **The variance bound.** `V_i ≤ (x·D + x²)/n` with `x = N_i` and `D` the collision statistic. -/
lemma gvar_le (c : Config n) (i : Fin n) :
    gvar n i c ≤ ((size n i c : ℝ) * collision n c + (size n i c : ℝ) ^ 2) / n := by
  classical
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  set x : ℝ := (size n i c : ℝ)
  have hterm : ∀ v, lp n c v i * (1 - lp n c v i)
      ≤ if c v = i then collision n c / n else (x / n) ^ 2 := fun v => by
    have h0 := lp_nonneg n c v i
    have h1 := lp_le_one n c v i
    split_ifs with h
    · have hp := lab_prob_in n c v i h
      have : 1 - lp n c v i ≤ collision n c / n := by
        rw [lp, hp]; nlinarith [sq_nonneg (x / n)]
      nlinarith
    · have hp : lp n c v i = (x / n) ^ 2 := lab_prob_out n c v i h
      nlinarith
  have hcard : ((Finset.univ.filter fun v => ¬ c v = i).card : ℝ) = n - x := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun v => c v = i)
    rw [Finset.card_univ, Fintype.card_fin] at this
    have hs : size n i c = (Finset.univ.filter fun v => c v = i).card := rfl
    rw [eq_sub_iff_add_eq, add_comm]
    simp only [x]; rw [hs]
    exact_mod_cast this
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  have hxn : x ≤ n := by simp only [x]; exact_mod_cast size_le n i c
  calc gvar n i c ≤ ∑ v, (if c v = i then collision n c / n else (x / n) ^ 2) :=
        Finset.sum_le_sum fun v _ => hterm v
    _ = x * (collision n c / n) + (n - x) * (x / n) ^ 2 := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard]
        rfl
    _ ≤ (x * collision n c + x ^ 2) / n := by
        have : (n - x) * (x / n) ^ 2 ≤ x ^ 2 / n := by
          rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hn]
          nlinarith [mul_nonneg (pow_nonneg hx0 3) hn.le]
        rw [add_div, mul_div_assoc]
        linarith

omit [NeZero n] in
lemma coord_meas_le {k t : ℕ} (hk : k ≤ t) : Measurable[hist n t] fun ω : ℕ → Config n => ω k := by
  have hcomp : (fun ω : ℕ → Config n => ω k)
      = (fun x : Π _ : Finset.Iic t, Config n => x ⟨k, Finset.mem_Iic.2 hk⟩) ∘ Preorder.frestrictLe t := rfl
  rw [hcomp, hist, Filtration.piLE_eq_comap_frestrictLe]
  exact (measurable_pi_apply _).comp (comap_measurable _)

/-- The centered partial sums `Z_t = s·∑_{r<t} (N_i(r+1) - m_i(C_r))` of group `i`. -/
noncomputable def gnoise (i : Fin n) (s : ℝ) (t : ℕ) (ω : ℕ → Config n) : ℝ :=
  s * ∑ r ∈ Finset.range t, ((size n i (ω (r + 1)) : ℝ) - gmean n i (ω r))

omit [NeZero n] in
lemma gnoise_adapted (i : Fin n) (s : ℝ) (t : ℕ) : Measurable[hist n t] (gnoise n i s t) := by
  have hterm : ∀ r ∈ Finset.range t, Measurable[hist n t]
      fun ω : ℕ → Config n => (size n i (ω (r + 1)) : ℝ) - gmean n i (ω r) := fun r hr => by
    have hr := Finset.mem_range.1 hr
    have h1 : Measurable fun z : Config n => (size n i z : ℝ) := Measurable.of_discrete
    have h2 : Measurable fun z : Config n => gmean n i z := Measurable.of_discrete
    exact (h1.comp (coord_meas_le n (by omega : r + 1 ≤ t))).sub (h2.comp (coord_meas_le n hr.le))
  have hsum : Measurable[hist n t] fun ω : ℕ → Config n =>
      ∑ r ∈ Finset.range t, ((size n i (ω (r + 1)) : ℝ) - gmean n i (ω r)) :=
    Finset.measurable_sum (Finset.range t) hterm
  exact hsum.const_mul s

lemma gmean_le (i : Fin n) (c : Config n) : gmean n i c ≤ n := by
  calc gmean n i c ≤ ∑ _v : Fin n, (1 : ℝ) := Finset.sum_le_sum fun v _ => lp_le_one n c v i
    _ = n := by simp

/-- **Bernstein's bound for a group count.** Let `τ` be a stopping time, and suppose the one-round variance of
group `i` is at most `V` before `τ`. Then for `s = ±1`, `v > 0` and `H ≥ 1`,
`ℙ(Z_t ≥ v for some t ≤ H ∧ τ) ≤ exp(-v²/(2(HV + v/3)))`. -/
theorem group_noise (c₀ : Config n) (i : Fin n) {s : ℝ} (hs : s ^ 2 = 1) {V : ℝ} (hV0 : 0 < V)
    (τ : (ℕ → Config n) → ℕ∞) (hτ : ∀ t : ℕ, MeasurableSet[hist n t] {ω | (t : ℕ∞) < τ ω})
    (hV : ∀ (ω : ℕ → Config n) (t : ℕ), (t : ℕ∞) < τ ω → gvar n i (ω t) ≤ V) {v : ℝ} (hv : 0 < v) {H : ℕ} (hH : 1 ≤ H) :
    (chain n c₀).real {ω | ∃ t : ℕ, t ≤ H ∧ (t : ℕ∞) ≤ τ ω ∧ v ≤ gnoise n i s t ω}
      ≤ exp (-(v ^ 2 / (2 * (H * V + 1 * v / 3)))) := by
  have hs1 : |s| ≤ 1 := by
    have : |s| ^ 2 = 1 := by rw [sq_abs, hs]
    nlinarith [abs_nonneg s]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hinc : ∀ t ω, gnoise n i s (t + 1) ω - gnoise n i s t ω
      = s * ((size n i (ω (t + 1)) : ℝ) - gmean n i (ω t)) := fun t ω => by
    simp only [gnoise, Finset.sum_range_succ]; ring
  refine bernstein_maximal_stopped (M := 1) (V := V) (B := 2 * n) one_pos hV0 (gnoise n i s) ?_
    (fun ω => by simp [gnoise]) ?_ τ hτ ?_ hv hH
  · exact fun t => (gnoise_adapted n i s t).stronglyMeasurable
  · intro t ω
    rw [hinc]
    have h1 : (size n i (ω (t + 1)) : ℝ) ≤ n := by exact_mod_cast size_le n i _
    have h2 := gmean_le n i (ω t)
    have h3 : 0 ≤ gmean n i (ω t) := Finset.sum_nonneg fun v _ => lp_nonneg n _ v i
    have h4 : |(size n i (ω (t + 1)) : ℝ) - gmean n i (ω t)| ≤ 2 * n :=
      abs_sub_le_iff.2 ⟨by linarith [Nat.cast_nonneg (α := ℝ) (size n i (ω (t + 1)))],
        by linarith [Nat.cast_nonneg (α := ℝ) (size n i (ω (t + 1)))]⟩
    calc s * ((size n i (ω (t + 1)) : ℝ) - gmean n i (ω t))
        ≤ |s * ((size n i (ω (t + 1)) : ℝ) - gmean n i (ω t))| := le_abs_self _
      _ = |s| * |(size n i (ω (t + 1)) : ℝ) - gmean n i (ω t)| := abs_mul _ _
      _ ≤ 1 * (2 * n) := mul_le_mul hs1 h4 (abs_nonneg _) zero_le_one
      _ = 2 * n := one_mul _
  · intro t l hl hl3
    have hfun : (fun ω : ℕ → Config n => exp (l * (gnoise n i s (t + 1) ω - gnoise n i s t ω)))
        = fun ω => (fun a b : Config n => exp (l * (s * ((size n i b : ℝ) - gmean n i a)))) (ω t)
            (ω (t + 1)) := by
      funext ω; rw [hinc]
    rw [hfun]
    filter_upwards [chain_condExp_pair n c₀
      (fun a b : Config n => exp (l * (s * ((size n i b : ℝ) - gmean n i a)))) t] with ω hω hτω
    rw [hω]
    refine (mgf_step n (ω t) i hl (by linarith) hs).trans (exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_right (hV ω t hτω) (bernsteinG_nonneg (by linarith))

end ReportFacts.TwoChoices
