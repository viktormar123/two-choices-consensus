import ReportFacts.QUpper.LabelMgf
import ReportFacts.QUpper.CentersQ

/-!
# One round of the energy for the `q`-sample chain (Lemma `lem:energy` at power `q`)

Write `N = n^{q-1}`, `D_x = n⁻¹∑_i x_i^q` (`dxQ`) and `f_i(x) = x_i·(x_i^{q-1} - D_x)` (`fxQ`). For a configuration
`c` with counts `x_k = N_k`:

* `integral_size_eq`: `𝔼[N_k'] = x_k + f_k(x)/N`;
* `variance_sizes`: `∑_k Var(N_k') ≤ 2n·S` with `S = ∑_k (N_k/n)^q = D/N` (Efron–Stein: changing one agent's
  tuple to a stay tuple moves two counts by one, and the agent moves with probability at most `S`);
* `variance_clipEQ`: the clipped energy `Ψ̃'` has variance at most `(4B/n)²·n·S`;
* `dxQ_sq_lip`: `(D_x - D_y)² ≤ 4q²B^{2q-3}·|x - y|²/n` for `x, y` of mass `n` in `[0,B]` (Cauchy–Schwarz on
  `x_i^q - y_i^q`, the passage from the energy to `D`);
* `fxQ_lip`: `|f(x) - f(y)| ≤ (3q+1)B^{q-1}·|x - y|`;
* `energy_driftQ`: with `u = qB^{q-1}/N`, `1 + 𝔼[Ψ̃'] ≤ (1 + 14u)·(1 + Ψ)`.
-/

open MeasureTheory ProbabilityTheory Real Finset

namespace ReportFacts

section VectorsQ

variable {ι : Type*} [Fintype ι] {m B : ℝ} {q : ℕ} {x y : ι → ℝ}

/-- `D_x = m⁻¹∑_i x_i^q`. -/
noncomputable def dxQ (m : ℝ) (q : ℕ) (x : ι → ℝ) : ℝ := (∑ i, x i ^ q) / m

/-- `f_i(x) = x_i·(x_i^{q-1} - D_x)`. -/
noncomputable def fxQ (m : ℝ) (q : ℕ) (x : ι → ℝ) (i : ι) : ℝ := x i * (x i ^ (q - 1) - dxQ m q x)

lemma Box.B_nonneg (hm : 0 < m) (hx : Box (N := m) B x) : 0 ≤ B := by
  rcases isEmpty_or_nonempty ι with h | ⟨⟨i⟩⟩
  · have := hx.mass; simp at this; linarith
  · exact (hx.nonneg i).trans (hx.le i)

lemma Box.dxQ_mem (hq : 1 ≤ q) (hm : 0 < m) (hx : Box (N := m) B x) :
    0 ≤ dxQ m q x ∧ dxQ m q x ≤ B ^ (q - 1) := by
  refine ⟨div_nonneg (sum_nonneg fun i _ => pow_nonneg (hx.nonneg i) _) hm.le, ?_⟩
  rw [dxQ, div_le_iff₀ hm]
  calc ∑ i, x i ^ q ≤ ∑ i, B ^ (q - 1) * x i :=
        sum_le_sum fun i _ => CentersQ.pow_le_mul hq (hx.nonneg i) (hx.le i)
    _ = B ^ (q - 1) * m := by rw [← mul_sum, hx.mass]

/-- If `|v_i| ≤ W·|d_i|` for all `i`, then `|v| ≤ W·|d|`. -/
lemma l2_le_of_abs_le {v d : ι → ℝ} {W : ℝ} (hW : 0 ≤ W) (h : ∀ i, |v i| ≤ W * |d i|) :
    l2 v ≤ W * l2 d := by
  rw [l2, l2, show W * √(∑ i, d i ^ 2) = √(W ^ 2 * ∑ i, d i ^ 2) by
    rw [sqrt_mul (sq_nonneg _), sqrt_sq hW]]
  refine sqrt_le_sqrt ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h1 := h i
  have : |v i| ^ 2 ≤ (W * |d i|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, mul_pow, sq_abs] at this
  exact this

/-- **The passage from the energy to `D`.** For `x, y` of mass `m > 0` with coordinates in `[0,B]` and `q ≥ 2`:
`(D_x - D_y)² ≤ 4q²B^{2q-3}·|x - y|²/m`. -/
lemma dxQ_sq_lip (hq : 2 ≤ q) (hm : 0 < m) (hx : Box (N := m) B x) (hy : Box (N := m) B y) :
    (dxQ m q x - dxQ m q y) ^ 2 ≤ 4 * q ^ 2 * B ^ (2 * q - 3) * l2 (x - y) ^ 2 / m := by
  have hB : 0 ≤ B := hx.B_nonneg hm
  set a : ι → ℝ := fun i => q * B ^ (q - 2) * (x i + y i)
  have h1 : |m * (dxQ m q x - dxQ m q y)| ≤ ∑ i, a i * |(x - y) i| := by
    rw [dxQ, dxQ, ← sub_div, mul_div_cancel₀ _ hm.ne', ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    exact (CentersQ.abs_pow_sub_pow_le' hq (hx.nonneg i) (hy.nonneg i) (hx.le i) (hy.le i)).2
  have h2 : (∑ i, a i * |(x - y) i|) ^ 2 ≤ (∑ i, a i ^ 2) * l2 (x - y) ^ 2 := by
    rw [l2_sq]
    simpa [sq_abs] using sum_mul_sq_le_sq_mul_sq univ a (fun i => |(x - y) i|)
  have e1 : ∀ i, a i ^ 2 = q ^ 2 * B ^ (2 * q - 4) * (x i + y i) ^ 2 := fun i => by
    simp only [a]
    rw [mul_pow, mul_pow, ← pow_mul, show (q - 2) * 2 = 2 * q - 4 by omega]
  have e2 : B ^ (2 * q - 4) * B = B ^ (2 * q - 3) := by
    rw [← pow_succ]; congr 1; omega
  have h3 : ∑ i, a i ^ 2 ≤ 4 * q ^ 2 * B ^ (2 * q - 3) * m := by
    calc ∑ i, a i ^ 2 ≤ ∑ i, q ^ 2 * B ^ (2 * q - 4) * (2 * B) * (x i + y i) := sum_le_sum fun i _ => by
          rw [e1, mul_assoc _ (2 * B)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := hx.nonneg i; have := hy.nonneg i; have := hx.le i; have := hy.le i
          nlinarith
      _ = q ^ 2 * B ^ (2 * q - 4) * (2 * B) * (∑ i, x i + ∑ i, y i) := by
          rw [← sum_add_distrib, mul_sum]
      _ = 4 * q ^ 2 * B ^ (2 * q - 3) * m := by
          rw [hx.mass, hy.mass, ← e2]; ring
  have hsq : (m * (dxQ m q x - dxQ m q y)) ^ 2 ≤ 4 * q ^ 2 * B ^ (2 * q - 3) * m * l2 (x - y) ^ 2 := by
    rw [← sq_abs]
    calc |m * (dxQ m q x - dxQ m q y)| ^ 2 ≤ (∑ i, a i * |(x - y) i|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ (∑ i, a i ^ 2) * l2 (x - y) ^ 2 := h2
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  rw [le_div_iff₀ hm]
  have : m * ((dxQ m q x - dxQ m q y) ^ 2 * m) ≤ m * (4 * q ^ 2 * B ^ (2 * q - 3) * l2 (x - y) ^ 2) := by
    nlinarith
  exact le_of_mul_le_mul_left this hm

/-- `|f(x) - f(y)| ≤ (3q+1)B^{q-1}·|x - y|` for `x, y` of mass `m > 0` in `[0,B]`, `q ≥ 2`. -/
lemma fxQ_lip (hq : 2 ≤ q) (hm : 0 < m) (hx : Box (N := m) B x) (hy : Box (N := m) B y) :
    l2 (fun i => fxQ m q x i - fxQ m q y i) ≤ (3 * q + 1) * B ^ (q - 1) * l2 (x - y) := by
  have hq1 : 1 ≤ q := by omega
  have hB : 0 ≤ B := hx.B_nonneg hm
  obtain ⟨hD0, hD1⟩ := hx.dxQ_mem hq1 hm
  have hpow : ∀ a : ℝ, a * a ^ (q - 1) = a ^ q := fun a => by rw [← pow_succ', Nat.sub_add_cancel hq1]
  have hsplit : (fun i => fxQ m q x i - fxQ m q y i)
      = (fun i => (x i ^ q - y i ^ q) - dxQ m q x * (x - y) i) + (-(dxQ m q x - dxQ m q y)) • y := by
    funext i
    simp only [fxQ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, hpow]
    ring
  rw [hsplit]
  refine (l2_add _ _).trans ?_
  have hBq : 0 ≤ B ^ (q - 1) := pow_nonneg hB _
  have p1 : l2 (fun i => (x i ^ q - y i ^ q) - dxQ m q x * (x - y) i) ≤ (q + 1) * B ^ (q - 1) * l2 (x - y) := by
    refine l2_le_of_abs_le (by positivity) fun i => ?_
    have e := (CentersQ.abs_pow_sub_pow_le' hq (hx.nonneg i) (hy.nonneg i) (hx.le i) (hy.le i)).1
    have e2 : |dxQ m q x * (x - y) i| ≤ B ^ (q - 1) * |(x - y) i| := by
      rw [abs_mul, abs_of_nonneg hD0]; exact mul_le_mul_of_nonneg_right hD1 (abs_nonneg _)
    have : (x - y) i = x i - y i := rfl
    rw [this] at e2 ⊢
    calc |x i ^ q - y i ^ q - dxQ m q x * (x i - y i)|
        ≤ |x i ^ q - y i ^ q| + |dxQ m q x * (x i - y i)| := abs_sub _ _
      _ ≤ q * B ^ (q - 1) * |x i - y i| + B ^ (q - 1) * |x i - y i| := add_le_add e e2
      _ = (q + 1) * B ^ (q - 1) * |x i - y i| := by ring
  have p2 : l2 ((-(dxQ m q x - dxQ m q y)) • y) ≤ 2 * q * B ^ (q - 1) * l2 (x - y) := by
    rw [l2_smul, abs_neg]
    have hd := dxQ_sq_lip hq hm hx hy
    have hyl : l2 y ^ 2 ≤ B * m := by rw [l2_sq]; exact hy.sq_sum_le
    have e : B ^ (2 * q - 3) * B = (B ^ (q - 1)) ^ 2 := by
      rw [← pow_succ, ← pow_mul]; congr 1; omega
    have hsq : (|dxQ m q x - dxQ m q y| * l2 y) ^ 2 ≤ (2 * q * B ^ (q - 1) * l2 (x - y)) ^ 2 := by
      rw [mul_pow, sq_abs]
      calc (dxQ m q x - dxQ m q y) ^ 2 * l2 y ^ 2
          ≤ 4 * q ^ 2 * B ^ (2 * q - 3) * l2 (x - y) ^ 2 / m * (B * m) :=
            mul_le_mul hd hyl (sq_nonneg _) (by positivity)
        _ = (2 * q * B ^ (q - 1) * l2 (x - y)) ^ 2 := by
            rw [show 4 * q ^ 2 * B ^ (2 * q - 3) * l2 (x - y) ^ 2 / m * (B * m)
                = 4 * q ^ 2 * (B ^ (2 * q - 3) * B) * l2 (x - y) ^ 2 by field_simp, e]
            ring
    have h0 : 0 ≤ 2 * q * B ^ (q - 1) * l2 (x - y) := by
      have := l2_nonneg (x - y); positivity
    nlinarith [abs_nonneg (dxQ m q x - dxQ m q y), l2_nonneg y,
      mul_nonneg (abs_nonneg (dxQ m q x - dxQ m q y)) (l2_nonneg y)]
  calc _ ≤ (q + 1) * B ^ (q - 1) * l2 (x - y) + 2 * q * B ^ (q - 1) * l2 (x - y) := add_le_add p1 p2
    _ = (3 * q + 1) * B ^ (q - 1) * l2 (x - y) := by ring

end VectorsQ

namespace QSample

open TwoChoices (clipE energy clipE_le_energy clipE_nonneg clipE_update_agent drift_algebra)

variable (n q : ℕ) [NeZero n] [NeZero q]

/-- The `q`-collision statistic `dcoll c = n⁻¹·∑_k N_k^q` (the same quantity as `qcoll` of `WitnessStepQ.lean`).
It is `D_x` for the vector of counts. -/
noncomputable def dcoll (c : Config n) : ℝ := (∑ k, (size n k c : ℝ) ^ q) / n

/-- `S = D/n^{q-1}`. -/
lemma ssum_eq_dcoll (c : Config n) : ssum n q c = dcoll n q c / (n : ℝ) ^ (q - 1) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hq : q = q - 1 + 1 := (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (NeZero.ne q))).symm
  unfold ssum pk dcoll
  simp only [div_pow]
  rw [← sum_div, div_div]
  congr 1
  rw [← pow_succ']; exact congrArg _ hq

/-- If all counts are at most `B`, then `D ≤ B^{q-1}`. -/
lemma dcoll_le {c : Config n} {B : ℝ} (hc : ∀ k, (size n k c : ℝ) ≤ B) : dcoll n q c ≤ B ^ (q - 1) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  rw [dcoll, div_le_iff₀ hn]
  calc ∑ k, (size n k c : ℝ) ^ q ≤ ∑ k, B ^ (q - 1) * (size n k c : ℝ) :=
        sum_le_sum fun k _ => CentersQ.pow_le_mul hq (Nat.cast_nonneg _) (hc k)
    _ = B ^ (q - 1) * n := by rw [← mul_sum, TwoChoices.sum_size]

omit [NeZero q] in
/-- The integral of a function of one agent's tuple. -/
lemma integral_one_agentQ (v : Fin n) (g : (Fin q → Fin n) → ℝ) :
    ∫ σ, g (σ v) ∂(sampleLaw n q) = ∫ f, g f ∂(tupleLaw n q) := by
  classical
  set f : Fin n → (Fin q → Fin n) → ℝ := fun i => if i = v then g else fun _ => 1
  have hpt : ∀ σ : Samples n q, g (σ v) = ∏ i, f i (σ i) := by
    intro σ
    rw [prod_eq_single v (fun b _ hb => by simp [f, hb]) (by simp)]
    simp [f]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), sampleLaw, integral_fintype_prod_eq_prod f,
    prod_eq_single v (fun b _ hb => by simp [f, hb]) (by simp)]
  simp [f]

/-- The chance that agent `v` changes its label is `1 - plab(v, c v)`. -/
lemma integral_move (c : Config n) (v : Fin n) :
    ∫ σ, (if lab n q c v (σ v) = c v then (0 : ℝ) else 1) ∂(sampleLaw n q) = 1 - plab n q c v (c v) := by
  rw [integral_one_agentQ n q v (fun f => if lab n q c v f = c v then (0 : ℝ) else 1)]
  have hm : MeasurableSet {f : Fin q → Fin n | lab n q c v f = c v} := (Set.toFinite _).measurableSet
  have : (fun f => if lab n q c v f = c v then (0 : ℝ) else 1)
      = fun f => 1 - ({f | lab n q c v f = c v} : Set (Fin q → Fin n)).indicator 1 f := by
    funext f
    by_cases h : lab n q c v f = c v <;> simp [h]
  rw [this, integral_sub (integrable_const _) Integrable.of_finite, integral_const, probReal_univ, one_smul,
    integral_indicator_one hm, real_lab]

omit [NeZero n] [NeZero q] in
lemma one_sub_plab_le (c : Config n) (v : Fin n) : 1 - plab n q c v (c v) ≤ ssum n q c := by
  unfold plab
  rw [if_pos rfl]
  linarith [pk_nonneg n q c (c v)]

omit [NeZero n] in
/-- Replacing agent `v`'s tuple by the stay tuple `(v, …, v)` resets its label to `c v`. -/
lemma update_stay (c : Config n) (σ : Samples n q) (v : Fin n) :
    update n q c (Function.update σ v (fun _ => v)) = Function.update (update n q c σ) v (c v) := by
  funext w
  by_cases hw : w = v
  · subst hw; simp [update]
  · simp [update, Function.update_of_ne hw]

omit [NeZero n] [NeZero q] in
/-- Changing one agent's label moves two counts by one. -/
lemma sum_sq_size_update (u : Config n) (v a : Fin n) :
    ∑ k, ((size n k (Function.update u v a) : ℝ) - size n k u) ^ 2 ≤ 2 * (if u v = a then 0 else 1) := by
  by_cases h : u v = a
  · rw [if_pos h, ← h, Function.update_eq_self]; simp
  · rw [if_neg h]
    calc ∑ k, ((size n k (Function.update u v a) : ℝ) - size n k u) ^ 2
        ≤ ∑ k, ((if u v = k then (1 : ℝ) else 0) + (if a = k then 1 else 0)) := sum_le_sum fun k _ => by
          have h1 := TwoChoices.size_update_agent n u v a k
          set d := (size n k (Function.update u v a) : ℝ) - size n k u
          set s := (if u v = k then (1 : ℝ) else 0) + (if a = k then 1 else 0)
          have hs : 0 ≤ s ∧ s ≤ 1 := by
            by_cases h2 : u v = k <;> by_cases h3 : a = k
            · exact absurd (h2.trans h3.symm) h
            all_goals simp [s, h2, h3]
          have hd : |d| ≤ s := h1
          nlinarith [abs_nonneg d, sq_abs d]
      _ = 2 := by
          rw [sum_add_distrib, sum_ite_eq, sum_ite_eq]
          simp only [mem_univ, ite_true]; norm_num
    norm_num

/-- **Variance of the counts:** `∑_k Var(N_k') ≤ 2n·S`. -/
theorem variance_sizes (c : Config n) :
    ∑ k, ∫ σ, ((size n k (update n q c σ) : ℝ)
        - ∫ σ', (size n k (update n q c σ') : ℝ) ∂(sampleLaw n q)) ^ 2 ∂(sampleLaw n q)
      ≤ 2 * n * ssum n q c := by
  classical
  have hes := fun k : Fin n => efron_stein (tupleLaw n q) n (fun σ => (size n k (update n q c σ) : ℝ))
    (fun v => fun _ => v)
  refine (sum_le_sum fun k _ => hes k).trans ?_
  rw [sum_comm]
  have hterm : ∀ v : Fin n, ∑ k, ∫ σ, ((size n k (update n q c σ) : ℝ)
      - size n k (update n q c (Function.update σ v (fun _ => v)))) ^ 2 ∂(sampleLaw n q)
      ≤ 2 * ssum n q c := by
    intro v
    rw [← integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    calc _ ≤ ∫ σ, 2 * (if lab n q c v (σ v) = c v then (0 : ℝ) else 1) ∂(sampleLaw n q) :=
          integral_mono Integrable.of_finite Integrable.of_finite fun σ => by
            simp only [update_stay]
            have := sum_sq_size_update n (update n q c σ) v (c v)
            rw [update_apply] at this
            calc ∑ k, ((size n k (update n q c σ) : ℝ)
                  - size n k (Function.update (update n q c σ) v (c v))) ^ 2
                = ∑ k, ((size n k (Function.update (update n q c σ) v (c v)) : ℝ)
                  - size n k (update n q c σ)) ^ 2 := sum_congr rfl fun k _ => by ring
              _ ≤ _ := this
      _ = 2 * (1 - plab n q c v (c v)) := by rw [integral_const_mul, integral_move]
      _ ≤ 2 * ssum n q c := by linarith [one_sub_plab_le n q c v]
  calc ∑ v, ∑ k, ∫ σ, ((size n k (update n q c σ) : ℝ)
        - size n k (update n q c (Function.update σ v (fun _ => v)))) ^ 2 ∂(sampleLaw n q)
      ≤ ∑ _v : Fin n, 2 * ssum n q c := sum_le_sum fun v _ => hterm v
    _ = 2 * n * ssum n q c := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **The mean of a count:** `𝔼[N_k'] = x_k + f_k(x)/n^{q-1}`. -/
lemma integral_size_eq (c : Config n) (k : Fin n) :
    ∫ σ, (size n k (update n q c σ) : ℝ) ∂(sampleLaw n q)
      = size n k c + fxQ n q (fun j => (size n j c : ℝ)) k / (n : ℝ) ^ (q - 1) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [integral_size, ssum_eq_dcoll, div_pow]
  have : dxQ (n : ℝ) q (fun j => (size n j c : ℝ)) = dcoll n q c := rfl
  simp only [fxQ, this]
  field_simp
  ring

/-- Bias–variance: `𝔼∑_k (N_k' - z_k)² ≤ ∑_k (𝔼N_k' - z_k)² + 2n·S`. -/
lemma integral_sq_distQ (c : Config n) (z : Fin n → ℝ) :
    ∫ σ, (∑ k, ((size n k (update n q c σ) : ℝ) - z k) ^ 2) ∂(sampleLaw n q)
      ≤ ∑ k, (∫ σ, (size n k (update n q c σ) : ℝ) ∂(sampleLaw n q) - z k) ^ 2 + 2 * n * ssum n q c := by
  rw [integral_finsetSum _ fun _ _ => Integrable.of_finite]
  rw [sum_congr rfl fun k _ => integral_sq_sub_eq (sampleLaw n q)
    (fun σ => (size n k (update n q c σ) : ℝ)) (z k), sum_add_distrib]
  linarith [variance_sizes n q c]

/-- **Variance of the clipped energy:** `Var(Ψ̃') ≤ (4B/n)²·n·S`. -/
theorem variance_clipEQ (c : Config n) {B : ℝ} {z : Fin n → ℝ} (hz0 : ∀ k, 0 ≤ z k)
    (hzB : ∀ k, z k ≤ B) :
    ∫ σ, (clipE n B z (update n q c σ) - ∫ σ', clipE n B z (update n q c σ') ∂(sampleLaw n q)) ^ 2
        ∂(sampleLaw n q) ≤ (4 * B / n) ^ 2 * (n * ssum n q c) := by
  classical
  have hes := efron_stein (tupleLaw n q) n (fun σ => clipE n B z (update n q c σ)) (fun v => fun _ => v)
  refine hes.trans ?_
  have hterm : ∀ v : Fin n, ∫ σ, (clipE n B z (update n q c σ)
        - clipE n B z (update n q c (Function.update σ v (fun _ => v)))) ^ 2 ∂(sampleLaw n q)
      ≤ (4 * B / n) ^ 2 * ssum n q c := by
    intro v
    have hpt : ∀ σ : Samples n q, (clipE n B z (update n q c σ)
        - clipE n B z (update n q c (Function.update σ v (fun _ => v)))) ^ 2
        ≤ (4 * B / n) ^ 2 * (if lab n q c v (σ v) = c v then 0 else 1) := by
      intro σ
      rw [update_stay]
      by_cases h : lab n q c v (σ v) = c v
      · have : Function.update (update n q c σ) v (c v) = update n q c σ := by
          rw [← h]; exact Function.update_eq_self v _
        rw [this, sub_self, if_pos h]; simp
      · rw [if_neg h, mul_one, ← sq_abs, abs_sub_comm]
        exact pow_le_pow_left₀ (abs_nonneg _) (clipE_update_agent n hz0 hzB _ v (c v)) 2
    calc _ ≤ ∫ σ, (4 * B / n) ^ 2 * (if lab n q c v (σ v) = c v then (0 : ℝ) else 1) ∂(sampleLaw n q) :=
          integral_mono Integrable.of_finite Integrable.of_finite hpt
      _ = (4 * B / n) ^ 2 * (1 - plab n q c v (c v)) := by rw [integral_const_mul, integral_move]
      _ ≤ (4 * B / n) ^ 2 * ssum n q c :=
          mul_le_mul_of_nonneg_left (one_sub_plab_le n q c v) (sq_nonneg _)
  calc _ ≤ ∑ _v : Fin n, (4 * B / n) ^ 2 * ssum n q c := sum_le_sum fun v _ => hterm v
    _ = (4 * B / n) ^ 2 * (n * ssum n q c) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- `u = q·B^{q-1}/n^{q-1}`: the per-round rate of the energy drift. -/
noncomputable def uQ (B : ℝ) : ℝ := q * B ^ (q - 1) / (n : ℝ) ^ (q - 1)

/-- **The drift of the energy.** Let `q ≥ 2`, let `c` have all counts at most `B`, let `y` (the centers now) have
mass `n` and coordinates in `[0,B]`, and let `z` (the centers one round later) have coordinates at most `B`. Put
`u = qB^{q-1}/n^{q-1}`. If `4u ≤ 1` and the one-round error `r = z - y - f(y)/n^{q-1}` has `|r|² ≤ u²n`, then
`1 + 𝔼[Ψ̃'] ≤ (1 + 14u)·(1 + Ψ)`. -/
theorem energy_driftQ (hq : 2 ≤ q) (c : Config n) {B : ℝ} (hB : 0 < B) {y z : Fin n → ℝ}
    (hx : ∀ k, (size n k c : ℝ) ≤ B) (hy : Box (N := (n : ℝ)) B y) (hzB : ∀ k, z k ≤ B)
    (hr : l2 (fun k => z k - y k - fxQ n q y k / (n : ℝ) ^ (q - 1)) ^ 2 ≤ uQ n q B ^ 2 * n)
    (ha : 4 * uQ n q B ≤ 1) :
    1 + ∫ σ, clipE n B z (update n q c σ) ∂(sampleLaw n q) ≤ (1 + 14 * uQ n q B) * (1 + energy n y c) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  set N := (n : ℝ) ^ (q - 1) with hNdef
  have hN : 0 < N := pow_pos hn _
  set x : Fin n → ℝ := fun k => (size n k c : ℝ)
  have hxb : Box (N := (n : ℝ)) B x := ⟨fun k => Nat.cast_nonneg _, hx, TwoChoices.sum_size n c⟩
  set u := uQ n q B with hudef
  have hu : 0 < u := by
    have : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    simp only [hudef, uQ]; positivity
  set r : Fin n → ℝ := fun k => z k - y k - fxQ n q y k / N
  set m : Fin n → ℝ := fun k => ∫ σ, (size n k (update n q c σ) : ℝ) ∂(sampleLaw n q)
  have hm : ∀ k, m k = x k + fxQ n q x k / N := fun k => integral_size_eq n q c k
  have hdecomp : (fun k => m k - z k) = (x - y) + (N⁻¹ • fun k => fxQ n q x k - fxQ n q y k) + -r := by
    funext k
    simp only [hm, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, r]
    ring
  have hl2 : l2 (fun k => m k - z k) ≤ (1 + 4 * u) * l2 (x - y) + l2 r := by
    rw [hdecomp]
    refine (l2_add _ _).trans ?_
    rw [l2_neg]
    have h1 := l2_add (x - y) (N⁻¹ • fun k => fxQ n q x k - fxQ n q y k)
    rw [l2_smul, abs_of_pos (inv_pos.2 hN)] at h1
    have hf := fxQ_lip hq hn hxb hy
    have hq0 : (3 * q + 1 : ℝ) ≤ 4 * q := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
      linarith
    have h2 : N⁻¹ * l2 (fun k => fxQ n q x k - fxQ n q y k) ≤ 4 * u * l2 (x - y) := by
      calc N⁻¹ * l2 (fun k => fxQ n q x k - fxQ n q y k)
          ≤ N⁻¹ * ((3 * q + 1) * B ^ (q - 1) * l2 (x - y)) :=
            mul_le_mul_of_nonneg_left hf (inv_nonneg.2 hN.le)
        _ ≤ N⁻¹ * (4 * q * B ^ (q - 1) * l2 (x - y)) := by
            have := l2_nonneg (x - y)
            gcongr
        _ = 4 * u * l2 (x - y) := by simp only [hudef, uQ, ← hNdef]; field_simp
    linarith
  -- The variance term.
  have hS : n * ssum n q c ≤ u * n := by
    rw [ssum_eq_dcoll, mul_comm u]
    refine mul_le_mul_of_nonneg_left ?_ hn.le
    have hD := dcoll_le n q hx
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
    simp only [hudef, uQ, ← hNdef]
    refine div_le_div_of_nonneg_right (hD.trans ?_) hN.le
    have : 0 ≤ B ^ (q - 1) := pow_nonneg hB.le _
    nlinarith
  -- The expectation of the unclipped energy.
  have hE : ∫ σ, energy n z (update n q c σ) ∂(sampleLaw n q)
      ≤ (l2 (fun k => m k - z k) ^ 2 + 2 * (u * n)) / n := by
    unfold energy
    rw [integral_div]
    refine div_le_div_of_nonneg_right ((integral_sq_distQ n q c z).trans ?_) hn.le
    rw [l2_sq]
    linarith
  have hclip : ∫ σ, clipE n B z (update n q c σ) ∂(sampleLaw n q)
      ≤ ∫ σ, energy n z (update n q c σ) ∂(sampleLaw n q) :=
    integral_mono Integrable.of_finite Integrable.of_finite fun σ => clipE_le_energy n hzB _
  have hΨ : energy n y c = l2 (x - y) ^ 2 / n := by
    rw [energy, l2_sq]; rfl
  rw [hΨ]
  have hu4 : 4 * u ≤ 1 := ha
  have halg := drift_algebra hn hu hu4 (l2_nonneg (x - y)) (l2_nonneg r) hr
  have hsq : l2 (fun k => m k - z k) ^ 2 ≤ ((1 + 4 * u) * l2 (x - y) + l2 r) ^ 2 :=
    pow_le_pow_left₀ (l2_nonneg _) hl2 2
  have key : (l2 (fun k => m k - z k) ^ 2 + 2 * (u * n)) / n
      ≤ 14 * u + (1 + 14 * u) * (l2 (x - y) ^ 2 / n) := by
    rw [div_le_iff₀ hn]
    have e : (14 * u + (1 + 14 * u) * (l2 (x - y) ^ 2 / n)) * n
        = l2 (x - y) ^ 2 + 14 * u * (n + l2 (x - y) ^ 2) := by field_simp; ring
    rw [e]
    linarith
  nlinarith

end QSample

end ReportFacts
