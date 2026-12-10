import ReportFacts.QUpper.TrackingQStep
import ReportFacts.QUpper.NormPersist
import ReportFacts.GroupNoise

/-!
# The noise of one group's count in the `q`-sample chain (proof of Lemma `lem:largecenter` at power `q`)

Given the past, the next count of group `i` is a sum of independent indicators, one for each agent: agent `v` takes
label `i` with probability `p_{v,i}` (`plab`). With `x = N_i`, `N = n^{q-1}` and `D = n⁻¹∑_k N_k^q` (`dcoll`):

* `gmeanQ_eq`: the conditional mean is `m_i = ∑_v p_{v,i} = x + x(x^{q-1} - D)/N`;
* `mgf_stepQ`: Bernstein's one-round bound for `±(N_i' - m_i)`;
* `gvarQ_le`: the variance `∑_v p_{v,i}(1 - p_{v,i})` is at most `(x·D + x^q)/N`;
* `group_noiseQ`: Bernstein's maximal inequality for the centered sums `Z_t = ±∑_{r<t}(N_i(r+1) - m_i(C_r))`.
-/

open MeasureTheory ProbabilityTheory Real Finset

namespace ReportFacts.QSample

open ReportFacts.QUpper

variable (n q : ℕ) [NeZero n] [NeZero q]

/-- The conditional mean `m_i(c) = ∑_v p_{v,i}` of group `i`. -/
noncomputable def gmeanQ (i : Fin n) (c : Config n) : ℝ := ∑ v, plab n q c v i

/-- The one-round variance `∑_v p_{v,i}(1 - p_{v,i})` of group `i`. -/
noncomputable def gvarQ (i : Fin n) (c : Config n) : ℝ := ∑ v, plab n q c v i * (1 - plab n q c v i)

/-- **The conditional mean.** `m_i = x + x(x^{q-1} - D)/n^{q-1}` with `x = N_i`. -/
lemma gmeanQ_eq (i : Fin n) (c : Config n) :
    gmeanQ n q i c = size n i c
      + size n i c * ((size n i c : ℝ) ^ (q - 1) - dcoll n q c) / (n : ℝ) ^ (q - 1) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [gmeanQ, sum_plab, n_pk, ssum_eq_dcoll, div_pow]
  field_simp
  ring

/-- **One round of Bernstein's bound for a group count.** For a sign `s = ±1` and `0 ≤ λ < 3`,
`𝔼 exp(λ s (N_i' - m_i)) ≤ exp(V_i·λ²/(2(1-λ/3)))` with `V_i = ∑_v p_{v,i}(1-p_{v,i})`. -/
theorem mgf_stepQ (c : Config n) (i : Fin n) {l s : ℝ} (hl : 0 ≤ l) (hl3 : l < 3) (hs : s ^ 2 = 1) :
    ∫ σ, exp (l * (s * ((size n i (update n q c σ) : ℝ) - gmeanQ n q i c))) ∂(sampleLaw n q)
      ≤ exp (gvarQ n q i c * bernsteinG 1 l) := by
  classical
  have hs1 : |s| ≤ 1 := by
    have : |s| ^ 2 = 1 := by rw [sq_abs, hs]
    nlinarith [abs_nonneg s]
  let ind : Fin n → (Fin q → Fin n) → ℝ := fun v f => if lab n q c v f = i then 1 else 0
  let g : Fin n → (Fin q → Fin n) → ℝ := fun v f => s * (ind v f - plab n q c v i)
  have hpt : ∀ σ : Samples n q, s * ((size n i (update n q c σ) : ℝ) - gmeanQ n q i c)
      = ∑ v, g v (σ v) := by
    intro σ
    rw [TwoChoices.size_eq_sum, gmeanQ, ← Finset.sum_sub_distrib, Finset.mul_sum]
    rfl
  have hind : ∀ v, ∫ f, ind v f ∂(tupleLaw n q) = plab n q c v i := fun v => by
    rw [← real_lab n q c v i, ← integral_indicator_one ((Set.toFinite _).measurableSet)]
    congr 1
    funext f
    simp [ind, Set.indicator_apply]
  have hbd : ∀ v, ∀ᵐ f ∂(tupleLaw n q), |g v f| ≤ 1 := fun v => Filter.Eventually.of_forall fun f => by
    have h0 := (plab_mem n q c v i).1
    have h1 := (plab_mem n q c v i).2
    have hd : |ind v f - plab n q c v i| ≤ 1 := by
      by_cases h : lab n q c v f = i <;> simp only [ind, h, ite_true, ite_false] <;>
        exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    rw [abs_mul]; nlinarith [abs_nonneg s, abs_nonneg (ind v f - plab n q c v i)]
  have hmean : ∀ v, ∫ f, g v f ∂(tupleLaw n q) = 0 := fun v => by
    simp only [g]
    rw [integral_const_mul, integral_sub Integrable.of_finite (integrable_const _), hind,
      integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  have hsq : ∀ v, ∫ f, g v f ^ 2 ∂(tupleLaw n q) = plab n q c v i * (1 - plab n q c v i) := fun v => by
    have hpt2 : ∀ f, g v f ^ 2 = (1 - 2 * plab n q c v i) * ind v f + plab n q c v i ^ 2 := fun f => by
      simp only [g, mul_pow, hs, one_mul]
      by_cases h : lab n q c v f = i <;> simp only [ind, h, ite_true, ite_false] <;> ring
    simp_rw [hpt2]
    rw [integral_add (Integrable.of_finite) (integrable_const _), integral_const_mul, hind,
      integral_const, probReal_univ, one_smul]
    ring
  have h := bernstein_mgf_pi (fun _ : Fin n => tupleLaw n q) g
    (fun v => (Measurable.of_discrete (f := g v)).aestronglyMeasurable) hbd hmean hl (by linarith)
  calc ∫ σ, exp (l * (s * ((size n i (update n q c σ) : ℝ) - gmeanQ n q i c))) ∂(sampleLaw n q)
      = ∫ σ, exp (l * ∑ v, g v (σ v)) ∂(Measure.pi fun _ : Fin n => tupleLaw n q) := by
        simp_rw [hpt]; rfl
    _ ≤ exp ((∑ v, ∫ f, g v f ^ 2 ∂(tupleLaw n q)) * bernsteinG 1 l) := h
    _ = exp (gvarQ n q i c * bernsteinG 1 l) := by simp_rw [hsq]; rfl

/-- **The variance bound.** `V_i ≤ (x·D + x^q)/n^{q-1}` with `x = N_i`. -/
lemma gvarQ_le (c : Config n) (i : Fin n) :
    gvarQ n q i c ≤ ((size n i c : ℝ) * dcoll n q c + (size n i c : ℝ) ^ q) / (n : ℝ) ^ (q - 1) := by
  classical
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hq : q = q - 1 + 1 := (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (NeZero.ne q))).symm
  set x : ℝ := (size n i c : ℝ)
  have hterm : ∀ v, plab n q c v i * (1 - plab n q c v i)
      ≤ if c v = i then ssum n q c else pk n q c i := fun v => by
    have h0 := (plab_mem n q c v i).1
    have h1 := (plab_mem n q c v i).2
    split_ifs with h
    · have := one_sub_plab_le n q c v
      rw [h] at this
      nlinarith
    · have hp : plab n q c v i = pk n q c i := by unfold plab; simp only [h, ite_false, add_zero]
      rw [hp]
      have := pk_nonneg n q c i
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
  have hxn : x ≤ n := by simp only [x]; exact_mod_cast size_le n c i
  have hN : (0 : ℝ) < (n : ℝ) ^ (q - 1) := pow_pos hn _
  have hpk : pk n q c i = x ^ q / ((n : ℝ) ^ (q - 1) * n) := by
    rw [pk, div_pow, ← pow_succ, ← hq]
  calc gvarQ n q i c ≤ ∑ v, (if c v = i then ssum n q c else pk n q c i) :=
        Finset.sum_le_sum fun v _ => hterm v
    _ = x * ssum n q c + (n - x) * pk n q c i := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard]
        rfl
    _ ≤ x * ssum n q c + n * pk n q c i := by
        have := pk_nonneg n q c i
        nlinarith
    _ = (x * dcoll n q c + x ^ q) / (n : ℝ) ^ (q - 1) := by
        rw [ssum_eq_dcoll, hpk]
        field_simp

/-- The centered partial sums `Z_t = s·∑_{r<t} (N_i(r+1) - m_i(C_r))` of group `i`. -/
noncomputable def gnoiseQ (i : Fin n) (s : ℝ) (t : ℕ) (ω : ℕ → Config n) : ℝ :=
  s * ∑ r ∈ Finset.range t, ((size n i (ω (r + 1)) : ℝ) - gmeanQ n q i (ω r))

omit [NeZero n] [NeZero q] in
lemma gnoiseQ_adapted (i : Fin n) (s : ℝ) (t : ℕ) : Measurable[TwoChoices.hist n t] (gnoiseQ n q i s t) := by
  have hterm : ∀ r ∈ Finset.range t, Measurable[TwoChoices.hist n t]
      fun ω : ℕ → Config n => (size n i (ω (r + 1)) : ℝ) - gmeanQ n q i (ω r) := fun r hr => by
    have hr := Finset.mem_range.1 hr
    have h1 : Measurable fun z : Config n => (size n i z : ℝ) := Measurable.of_discrete
    have h2 : Measurable fun z : Config n => gmeanQ n q i z := Measurable.of_discrete
    exact (h1.comp (TwoChoices.coord_meas_le n (by omega : r + 1 ≤ t))).sub
      (h2.comp (TwoChoices.coord_meas_le n hr.le))
  have hsum : Measurable[TwoChoices.hist n t] fun ω : ℕ → Config n =>
      ∑ r ∈ Finset.range t, ((size n i (ω (r + 1)) : ℝ) - gmeanQ n q i (ω r)) :=
    Finset.measurable_sum (Finset.range t) hterm
  exact hsum.const_mul s

lemma gmeanQ_mem (i : Fin n) (c : Config n) : 0 ≤ gmeanQ n q i c ∧ gmeanQ n q i c ≤ n := by
  constructor
  · exact Finset.sum_nonneg fun v _ => (plab_mem n q c v i).1
  · calc gmeanQ n q i c ≤ ∑ _v : Fin n, (1 : ℝ) := Finset.sum_le_sum fun v _ => (plab_mem n q c v i).2
      _ = n := by simp

/-- **Bernstein's bound for a group count.** Let `τ` be a stopping time, and suppose the one-round variance of
group `i` is at most `V` before `τ`. Then for `s = ±1`, `v > 0` and `H ≥ 1`,
`ℙ(Z_t ≥ v for some t ≤ H ∧ τ) ≤ exp(-v²/(2(HV + v/3)))`. -/
theorem group_noiseQ (c₀ : Config n) (i : Fin n) {s : ℝ} (hs : s ^ 2 = 1) {V : ℝ} (hV0 : 0 < V)
    (τ : (ℕ → Config n) → ℕ∞) (hτ : ∀ t : ℕ, MeasurableSet[TwoChoices.hist n t] {ω | (t : ℕ∞) < τ ω})
    (hV : ∀ (ω : ℕ → Config n) (t : ℕ), (t : ℕ∞) < τ ω → gvarQ n q i (ω t) ≤ V) {v : ℝ} (hv : 0 < v)
    {H : ℕ} (hH : 1 ≤ H) :
    (chain n q c₀).real {ω | ∃ t : ℕ, t ≤ H ∧ (t : ℕ∞) ≤ τ ω ∧ v ≤ gnoiseQ n q i s t ω}
      ≤ exp (-(v ^ 2 / (2 * (H * V + 1 * v / 3)))) := by
  have hs1 : |s| ≤ 1 := by
    have : |s| ^ 2 = 1 := by rw [sq_abs, hs]
    nlinarith [abs_nonneg s]
  have hinc : ∀ t ω, gnoiseQ n q i s (t + 1) ω - gnoiseQ n q i s t ω
      = s * ((size n i (ω (t + 1)) : ℝ) - gmeanQ n q i (ω t)) := fun t ω => by
    simp only [gnoiseQ, Finset.sum_range_succ]; ring
  refine bernstein_maximal_stopped (M := 1) (V := V) (B := 2 * n) one_pos hV0 (gnoiseQ n q i s) ?_
    (fun ω => by simp [gnoiseQ]) ?_ τ hτ ?_ hv hH
  · exact fun t => (gnoiseQ_adapted n q i s t).stronglyMeasurable
  · intro t ω
    rw [hinc]
    have h1 : (size n i (ω (t + 1)) : ℝ) ≤ n := by exact_mod_cast size_le n _ i
    have h2 := gmeanQ_mem n q i (ω t)
    have h4 : |(size n i (ω (t + 1)) : ℝ) - gmeanQ n q i (ω t)| ≤ 2 * n :=
      abs_sub_le_iff.2 ⟨by linarith [Nat.cast_nonneg (α := ℝ) (size n i (ω (t + 1)))],
        by linarith [Nat.cast_nonneg (α := ℝ) (size n i (ω (t + 1)))]⟩
    calc s * ((size n i (ω (t + 1)) : ℝ) - gmeanQ n q i (ω t))
        ≤ |s * ((size n i (ω (t + 1)) : ℝ) - gmeanQ n q i (ω t))| := le_abs_self _
      _ = |s| * |(size n i (ω (t + 1)) : ℝ) - gmeanQ n q i (ω t)| := abs_mul _ _
      _ ≤ 1 * (2 * n) := mul_le_mul hs1 h4 (abs_nonneg _) zero_le_one
      _ = 2 * n := one_mul _
  · intro t l hl hl3
    have hfun : (fun ω : ℕ → Config n => exp (l * (gnoiseQ n q i s (t + 1) ω - gnoiseQ n q i s t ω)))
        = fun ω => (fun a b : Config n => exp (l * (s * ((size n i b : ℝ) - gmeanQ n q i a)))) (ω t)
            (ω (t + 1)) := by
      funext ω; rw [hinc]
    rw [hfun]
    have hc := GChain.condExp_pair (stepKernel n q) c₀
      (fun a b : Config n => exp (l * (s * ((size n i b : ℝ) - gmeanQ n q i a)))) t
    rw [← chain_eq] at hc
    filter_upwards [hc] with ω hω hτω
    rw [hω, integral_stepKernel]
    refine (mgf_stepQ n q (ω t) i hl (by linarith) hs).trans (exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_right (hV ω t hτω) (bernsteinG_nonneg (by linarith))

end ReportFacts.QSample
