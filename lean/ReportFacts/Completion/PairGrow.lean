import ReportFacts.Completion.Statements

/-!
# L7: multiplicative growth of the bias on the pair set

We prove `PairGrow_of_stmt`. The proof avoids the history-dependent scale `1/P_t` of the blueprint. Instead it
uses the deterministic scale `q^t`, `q = (1 + 0.79x/n)⁻¹`, and stops at the first time `τ` the chain leaves the
pair set or the signed bias falls below the target `(|δ₀|/2)(1+0.79x/n)^t`. Let
`X_t = s·δ(C_0) - q^t·s·δ(C_t)`. Before `τ` the signed bias is nonnegative and its drift factor `1+ρ` is at least
`1 + 0.79x/n = q⁻¹`, so the increment of `X` is at most `-q^{t+1}·s·ξ_{t+1}`, with `ξ` the centered bias step.
Its conditional moment generating function is bounded by `W3` and `F2` with the deterministic variance
`V_t = 25(x²/n)q^{2(t+1)}`, whose sum is at most `25x/1.58`. Then `I2` with `v = |δ₀|/2`, `M = 2` gives the bound.
-/

open Real MeasureTheory ProbabilityTheory Filter Set

namespace ReportFacts.CompletionProof

open TwoChoices

section

variable {n : ℕ}

lemma sum_mul_pairW {i j : Fin n} (hij : i ≠ j) (f : Fin n → ℝ) :
    ∑ k, f k * pairW i j k = f i - f j := by
  have h : ∀ k, f k * pairW i j k = (if k = i then f k else 0) + (if k = j then -f k else 0) := by
    intro k
    by_cases hi : k = i
    · subst hi; simp [pairW, hij]
    · by_cases hj : k = j
      · subst hj; simp [pairW, hi]
      · simp [pairW, hi, hj]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [sub_eq_add_neg]

lemma wsum_pairW {i j : Fin n} (hij : i ≠ j) (c : Config n) : wsum n c (pairW i j) = bias n i j c := by
  unfold wsum bias
  simp_rw [mul_comm (pairW i j _)]
  exact sum_mul_pairW hij _

lemma wmean_pairW [NeZero n] (hG : GmeanEq_stmt) {i j : Fin n} (hij : i ≠ j) (c : Config n) :
    wmean n c (pairW i j)
      = (1 + ((size n i c : ℝ) + size n j c - collision n c) / n) * bias n i j c := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have h1 : wmean n c (pairW i j) = gmean n i c - gmean n j c := by
    unfold wmean gmean
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => sum_mul_pairW hij _
  rw [h1, hG n i c, hG n j c, bias]
  field_simp
  ring

lemma abs_bias_le {i j : Fin n} (c : Config n) : |bias n i j c| ≤ n := by
  have h1 : (size n i c : ℝ) ≤ n := by exact_mod_cast size_le n i c
  have h2 : (size n j c : ℝ) ≤ n := by exact_mod_cast size_le n j c
  have h3 : (0 : ℝ) ≤ size n i c := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ size n j c := Nat.cast_nonneg _
  unfold bias
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- First time `r` with `B r (ω r)`, as an element of `ℕ∞`. -/
noncomputable def gStop (B : ℕ → Config n → Prop) (ω : ℕ → Config n) : ℕ∞ := by
  classical
  exact if h : ∃ r, B r (ω r) then ((Nat.find h : ℕ) : ℕ∞) else ⊤

lemma lt_gStop_iff (B : ℕ → Config n → Prop) (ω : ℕ → Config n) (t : ℕ) :
    (t : ℕ∞) < gStop B ω ↔ ∀ r ≤ t, ¬ B r (ω r) := by
  classical
  unfold gStop
  split_ifs with h
  · rw [ENat.natCast_lt_natCast]
    exact Nat.lt_find_iff h t
  · push Not at h
    simp only [ENat.natCast_lt_top, true_iff]
    exact fun r _ => h r

lemma exists_gStop (B : ℕ → Config n → Prop) (ω : ℕ → Config n) {t : ℕ} (ht : B t (ω t)) :
    ∃ r ≤ t, B r (ω r) ∧ gStop B ω = r := by
  classical
  unfold gStop
  rw [dite_eq_left_of_eq_true (eq_true ⟨t, ht⟩)]
  exact ⟨_, Nat.find_min' _ ht, Nat.find_spec (p := fun r => B r (ω r)) ⟨t, ht⟩, rfl⟩

lemma measurableSet_lt_gStop (B : ℕ → Config n → Prop) (t : ℕ) :
    MeasurableSet[hist n t] {ω | (t : ℕ∞) < gStop B ω} := by
  have h : {ω | (t : ℕ∞) < gStop B ω} = ⋂ r, ⋂ (_ : r ≤ t), (fun ω : ℕ → Config n => ω r) ⁻¹' {a | ¬ B r a} := by
    ext ω; simp [lt_gStop_iff]
  rw [h]
  refine MeasurableSet.iInter fun r => MeasurableSet.iInter fun hr => ?_
  exact (coord_meas_le n hr) (DiscreteMeasurableSpace.forall_measurableSet _)

lemma geom_aux (r : ℝ) (H : ℕ) :
    (∑ t ∈ Finset.range H, r ^ (t + 1)) * (1 - r) = r - r ^ (H + 1) := by
  induction H with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

/-- The geometric sum: `1.58·∑_{t<H} 25(x²/n) q^{2(t+1)} ≤ 25x`. -/
lemma geom_var_le {x A : ℝ} (hx : 0 < x) (hn : (0 : ℝ) < n) (hA : A = 0.79 * x / n) (H : ℕ) :
    1.58 * ∑ t ∈ Finset.range H, 25 * x ^ 2 / n * (((1 + A)⁻¹) ^ 2) ^ (t + 1) ≤ 25 * x := by
  have hA0 : 0 < A := by rw [hA]; positivity
  set r : ℝ := ((1 + A)⁻¹) ^ 2 with hr
  have hr0 : 0 ≤ r := by positivity
  set T := ∑ t ∈ Finset.range H, r ^ (t + 1) with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun t _ => pow_nonneg hr0 _
  have hgeom : T * (1 - r) = r - r ^ (H + 1) := by
    rw [hT]
    exact geom_aux r H
  have hrH : 0 ≤ r ^ (H + 1) := pow_nonneg hr0 _
  have hrA : r * (1 + A) ^ 2 = 1 := by
    rw [hr, inv_pow, inv_mul_cancel₀ (by positivity)]
  -- `1 - r = r(2A + A²)`, so `T(2A + A²) ≤ 1`.
  have h1 : T * (2 * A + A ^ 2) * r ≤ 1 * r := by
    have : 1 - r = r * (2 * A + A ^ 2) := by nlinarith [hrA]
    nlinarith [hgeom, this]
  have hrpos : 0 < r := by positivity
  have h2 : T * (2 * A + A ^ 2) ≤ 1 := le_of_mul_le_mul_right h1 hrpos
  have h3 : T * (2 * A) ≤ 1 := by nlinarith [mul_nonneg hT0 (sq_nonneg A)]
  have hsum : ∑ t ∈ Finset.range H, 25 * x ^ 2 / n * r ^ (t + 1) = 25 * x ^ 2 / n * T := by
    rw [hT, Finset.mul_sum]
  rw [hsum]
  have hxA : 1.58 * (x ^ 2 / n) = 2 * A * x := by rw [hA]; field_simp; ring
  calc 1.58 * (25 * x ^ 2 / n * T) = 25 * x * (T * (2 * A)) := by
        rw [mul_div_assoc, show 1.58 * (25 * (x ^ 2 / n) * T) = 25 * T * (1.58 * (x ^ 2 / n)) by ring, hxA]
        ring
    _ ≤ 25 * x * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 25 * x := mul_one _

lemma bernsteinG_scale {M l p : ℝ} (hM : 0 ≤ M) (hl : 0 ≤ l) (hlM : l * M < 3)
    (hp1 : p ≤ 1) : bernsteinG M (l * p) ≤ p ^ 2 * bernsteinG M l := by
  unfold bernsteinG
  have hd : 0 < 1 - l * M / 3 := by linarith
  have hlp : l * p * M ≤ l * M := by
    have := mul_le_mul_of_nonneg_left hp1 (mul_nonneg hl hM)
    nlinarith
  rw [mul_div_assoc', show (l * p) ^ 2 = p ^ 2 * l ^ 2 by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-- The final exponent comparison. -/
lemma final_exp_le {x b S : ℝ} (hx : 0 < x) (hS0 : 0 ≤ S) (hS : 1.58 * S ≤ 25 * x) (hb : |b| < 1.1 * x)
    (hb0 : b ≠ 0) :
    exp (-((|b| / 2) ^ 2 / (2 * (S + 2 * (|b| / 2) / 3)))) ≤ exp (-(b ^ 2 / (131 * x))) := by
  rw [exp_le_exp, neg_le_neg_iff]
  have hbpos : 0 < |b| := abs_pos.2 hb0
  have hD : 0 < 2 * (S + 2 * (|b| / 2) / 3) := by positivity
  rw [div_le_div_iff₀ (by positivity) hD, ← sq_abs b]
  have h : 2 * (S + 2 * (|b| / 2) / 3) ≤ 131 * x / 4 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg |b|)]

lemma pairW_abs_le (i j : Fin n) (k : Fin n) : |pairW i j k| ≤ 1 := by
  unfold pairW; split_ifs <;> norm_num

/-- **One step, pointwise.** Before the stopping time, the increment of `X` is at most `-q^{t+1}·s·ξ`. -/
lemma step_pt [NeZero n] (hG : GmeanEq_stmt) {i j : Fin n} (hij : i ≠ j) {x s : ℝ} {a : Config n}
    (ha : a ∈ pairSet n x i j) (hsb : 0 ≤ s * bias n i j a) (t : ℕ) {l : ℝ} (hl : 0 ≤ l)
    (a' : Config n) :
    l * (((1 + 0.79 * x / n)⁻¹) ^ t * (s * bias n i j a)
        - ((1 + 0.79 * x / n)⁻¹) ^ (t + 1) * (s * bias n i j a'))
      ≤ (l * ((1 + 0.79 * x / n)⁻¹) ^ (t + 1))
        * (-s * (wsum n a' (pairW i j) - wmean n a (pairW i j))) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ha
  have hx : 0 < x := by linarith [Nat.cast_nonneg (α := ℝ) (size n i a)]
  set A : ℝ := 0.79 * x / n with hA
  have hA0 : 0 < A := by positivity
  set ρ : ℝ := ((size n i a : ℝ) + size n j a - collision n a) / n with hρ
  have hρA : A ≤ ρ := div_le_div_of_nonneg_right (by linarith) hn.le
  set q : ℝ := (1 + A)⁻¹ with hq
  have hq0 : 0 < q := by positivity
  have hqA : q * (1 + A) = 1 := inv_mul_cancel₀ (by positivity)
  have hqt : q ^ t = q ^ (t + 1) * (1 + A) := by rw [pow_succ, mul_assoc, hqA, mul_one]
  rw [wsum_pairW hij, wmean_pairW hG hij]
  have key : (l * q ^ (t + 1)) * (-s * (bias n i j a' - (1 + ρ) * bias n i j a))
      - l * (q ^ t * (s * bias n i j a) - q ^ (t + 1) * (s * bias n i j a'))
      = l * q ^ (t + 1) * ((ρ - A) * (s * bias n i j a)) := by
    rw [hqt]; ring
  have hnn : 0 ≤ l * q ^ (t + 1) * ((ρ - A) * (s * bias n i j a)) :=
    mul_nonneg (mul_nonneg hl (pow_nonneg hq0.le _)) (mul_nonneg (sub_nonneg.2 hρA) hsb)
  linarith

/-- **L7.** -/
theorem pairGrow_of_proved : PairGrow_of_stmt := by
  intro hG _hW1 hW3 hPV hVB n _ x i j hij c hc hb0 H
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hc' := hc
  obtain ⟨hc1, hc2, hc3, hc4, -⟩ := hc'
  have hx : 0 < x := by linarith [Nat.cast_nonneg (α := ℝ) (size n i c)]
  have hb11 : |bias n i j c| < 1.1 * x := by
    unfold bias; exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
  set b0 := bias n i j c with hb0def
  set s : ℝ := if 0 < b0 then 1 else -1 with hsdef
  have hs2 : s ^ 2 = 1 := by rw [hsdef]; split_ifs <;> norm_num
  have hsb : ∀ c', sbias n i j c c' = s * bias n i j c' := by
    intro c'; unfold sbias; rw [hsdef, ← hb0def]; split_ifs <;> ring
  have hsb0 : s * b0 = |b0| := by
    rw [hsdef]; split_ifs with h
    · rw [abs_of_pos h]; ring
    · rw [abs_of_nonpos (not_lt.1 h)]; ring
  have hsabs : ∀ a, |s * bias n i j a| ≤ n := by
    intro a; rw [hsdef]; split_ifs <;> simp [abs_bias_le]
  set A : ℝ := 0.79 * x / n with hA
  have hA0 : 0 < A := by positivity
  set q : ℝ := (1 + A)⁻¹ with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hqA : q * (1 + A) = 1 := inv_mul_cancel₀ (by positivity)
  let Bd : ℕ → Config n → Prop := fun r a => a ∉ pairSet n x i j ∨ s * bias n i j a < |b0| / 2 * (1 + A) ^ r
  let τ := gStop Bd
  let X : ℕ → (ℕ → Config n) → ℝ := fun t ω => s * bias n i j (ω 0) - q ^ t * (s * bias n i j (ω t))
  let V : ℕ → ℝ := fun t => 25 * x ^ 2 / n * (q ^ 2) ^ (t + 1)
  have hinc : ∀ t ω, X (t + 1) ω - X t ω
      = q ^ t * (s * bias n i j (ω t)) - q ^ (t + 1) * (s * bias n i j (ω (t + 1))) := by
    intro t ω; simp only [X]; ring
  have hVpos : ∀ t, 0 < V t := fun t => by simp only [V]; positivity
  have hadapt : ∀ t, StronglyMeasurable[hist n t] (X t) := by
    intro t
    have : Measurable[hist n t] (X t) := by
      refine Measurable.sub ?_ ?_
      · exact (Measurable.of_discrete (f := fun a : Config n => s * bias n i j a)).comp
          (coord_meas_le n (Nat.zero_le t))
      · exact (Measurable.of_discrete (f := fun a : Config n => q ^ t * (s * bias n i j a))).comp
          (coord_meas_le n le_rfl)
    exact this.stronglyMeasurable
  have hX0 : ∀ ω, X 0 ω = 0 := fun ω => by simp [X]
  have hXinc : ∀ t ω, X (t + 1) ω - X t ω ≤ 2 * n := by
    intro t ω
    rw [hinc]
    have e1 : q ^ t * (s * bias n i j (ω t)) ≤ n := by
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul, abs_of_pos (pow_pos hq0 t)]
      exact (mul_le_mul (pow_le_one₀ hq0.le hq1) (hsabs _) (abs_nonneg _) zero_le_one).trans
        (one_mul _).le
    have e2 : -(q ^ (t + 1) * (s * bias n i j (ω (t + 1)))) ≤ n := by
      refine le_trans (neg_le_abs _) ?_
      rw [abs_mul, abs_of_pos (pow_pos hq0 _)]
      exact (mul_le_mul (pow_le_one₀ hq0.le hq1) (hsabs _) (abs_nonneg _) zero_le_one).trans
        (one_mul _).le
    linarith
  have hmgf : ∀ (t : ℕ) (l : ℝ), 0 ≤ l → l * 2 < 3 → ∀ᵐ ω ∂(chain n c), (t : ℕ∞) < τ ω →
      (chain n c)[fun ω => exp (l * (X (t + 1) ω - X t ω)) | hist n t] ω
        ≤ exp (V t * bernsteinG 2 l) := by
    intro t l hl hl3
    filter_upwards [chain_condExp_pair n c (fun a b : Config n =>
      exp (l * (q ^ t * (s * bias n i j a) - q ^ (t + 1) * (s * bias n i j b)))) t] with ω hω hτω
    have hfun : (fun ω : ℕ → Config n => exp (l * (X (t + 1) ω - X t ω)))
        = fun ω => (fun a b : Config n =>
          exp (l * (q ^ t * (s * bias n i j a) - q ^ (t + 1) * (s * bias n i j b)))) (ω t) (ω (t + 1)) := by
      funext ω; rw [hinc]
    rw [hfun, hω]
    have hnb := (lt_gStop_iff Bd ω t).1 hτω t le_rfl
    simp only [Bd, not_or, not_not, not_lt] at hnb
    obtain ⟨hmem, hsbt⟩ := hnb
    have hsb_nn : 0 ≤ s * bias n i j (ω t) := le_trans (by positivity) hsbt
    have hvar := hPV n x i j hij (ω t) hmem
    have hwv0 : 0 ≤ wvar n (ω t) (pairW i j) := le_trans (by positivity) hvar.1
    have hqp0 : 0 ≤ q ^ (t + 1) := pow_nonneg hq0.le _
    have hqp1 : q ^ (t + 1) ≤ 1 := pow_le_one₀ hq0.le hq1
    have hg := bernsteinG_scale (M := 2) (by norm_num) hl hl3 hqp1
    have hg0 : 0 ≤ bernsteinG 2 l := bernsteinG_nonneg hl3
    calc ∫ σ, exp (l * (q ^ t * (s * bias n i j (ω t))
            - q ^ (t + 1) * (s * bias n i j (update n (ω t) σ)))) ∂(sampleLaw n)
        ≤ ∫ σ, exp ((l * q ^ (t + 1)) * (-s * (wsum n (update n (ω t) σ) (pairW i j)
            - wmean n (ω t) (pairW i j)))) ∂(sampleLaw n) :=
          integral_mono Integrable.of_finite Integrable.of_finite fun σ =>
            exp_le_exp.2 (step_pt hG hij hmem hsb_nn t hl _)
      _ ≤ exp (wvar n (ω t) (pairW i j) * bernsteinG (2 * 1) (l * q ^ (t + 1))) :=
          hW3 n (ω t) (pairW i j) 1 (pairW_abs_le i j) (l * q ^ (t + 1)) (-s)
            (mul_nonneg hl hqp0) (by nlinarith) (by rw [neg_sq]; exact hs2)
      _ ≤ exp (V t * bernsteinG 2 l) := by
          rw [exp_le_exp, mul_one]
          calc wvar n (ω t) (pairW i j) * bernsteinG 2 (l * q ^ (t + 1))
              ≤ wvar n (ω t) (pairW i j) * ((q ^ (t + 1)) ^ 2 * bernsteinG 2 l) :=
                mul_le_mul_of_nonneg_left hg hwv0
            _ ≤ 25 * x ^ 2 / n * ((q ^ (t + 1)) ^ 2 * bernsteinG 2 l) :=
                mul_le_mul_of_nonneg_right hvar.2 (by positivity)
            _ = V t * bernsteinG 2 l := by simp only [V]; rw [← pow_mul, ← pow_mul, mul_comm (t + 1) 2]; ring
  have key := hVB (ℕ → Config n) (chain n c) (hist n) 2 (2 * n) V (by norm_num) hVpos X hadapt hX0
    hXinc τ (measurableSet_lt_gStop Bd) hmgf (|b0| / 2) (by positivity) (H + 1) (by omega)
  have hsum : 1.58 * ∑ t ∈ Finset.range (H + 1), V t ≤ 25 * x := geom_var_le hx hn hA (H + 1)
  have hS0 : 0 ≤ ∑ t ∈ Finset.range (H + 1), V t := Finset.sum_nonneg fun t _ => (hVpos t).le
  have hsub : {ω : ℕ → Config n | ∃ t ≤ H, (∀ r ≤ t, ω r ∈ pairSet n x i j) ∧
        sbias n i j c (ω t) < |b0| / 2 * (1 + A) ^ t}
      ⊆ {ω | ∃ t : ℕ, t ≤ H + 1 ∧ (t : ℕ∞) ≤ τ ω ∧ |b0| / 2 ≤ X t ω} ∪ {ω | ω 0 ≠ c} := by
    rintro ω ⟨t, htH, hstay, hlt⟩
    by_cases h0 : ω 0 = c
    swap
    · exact Or.inr h0
    left
    have hBt : Bd t (ω t) := Or.inr (by rw [← hsb]; exact hlt)
    obtain ⟨r, hrt, hBr, hτr⟩ := exists_gStop Bd ω hBt
    refine ⟨r, by omega, by simp only [τ]; rw [hτr], ?_⟩
    have hr' : s * bias n i j (ω r) < |b0| / 2 * (1 + A) ^ r :=
      hBr.resolve_left fun h => h (hstay r hrt)
    show |b0| / 2 ≤ s * bias n i j (ω 0) - q ^ r * (s * bias n i j (ω r))
    rw [h0, ← hb0def, hsb0]
    have hqr : q ^ r * (1 + A) ^ r = 1 := by rw [← mul_pow, hqA, one_pow]
    have h1 := mul_lt_mul_of_pos_left hr' (pow_pos hq0 r)
    have h2 : q ^ r * (|b0| / 2 * (1 + A) ^ r) = |b0| / 2 := by
      rw [show q ^ r * (|b0| / 2 * (1 + A) ^ r) = |b0| / 2 * (q ^ r * (1 + A) ^ r) by ring, hqr, mul_one]
    linarith
  have hN0 : (chain n c).real {ω : ℕ → Config n | ω 0 ≠ c} = 0 := by
    rw [measureReal_def, ae_iff.1 (chain_start n c), ENNReal.toReal_zero]
  calc (chain n c).real {ω : ℕ → Config n | ∃ t ≤ H, (∀ r ≤ t, ω r ∈ pairSet n x i j) ∧
        sbias n i j c (ω t) < |b0| / 2 * (1 + A) ^ t}
      ≤ (chain n c).real ({ω | ∃ t : ℕ, t ≤ H + 1 ∧ (t : ℕ∞) ≤ τ ω ∧ |b0| / 2 ≤ X t ω} ∪ {ω | ω 0 ≠ c}) :=
        measureReal_mono hsub
    _ ≤ (chain n c).real {ω | ∃ t : ℕ, t ≤ H + 1 ∧ (t : ℕ∞) ≤ τ ω ∧ |b0| / 2 ≤ X t ω}
        + (chain n c).real {ω : ℕ → Config n | ω 0 ≠ c} := measureReal_union_le _ _
    _ = (chain n c).real {ω | ∃ t : ℕ, t ≤ H + 1 ∧ (t : ℕ∞) ≤ τ ω ∧ |b0| / 2 ≤ X t ω} := by
        rw [hN0, add_zero]
    _ ≤ _ := key
    _ ≤ exp (-(b0 ^ 2 / (131 * x))) := final_exp_le hx hS0 hsum hb11 hb0

end

end ReportFacts.CompletionProof
