import ReportFacts.Completion.Statements
import ReportFacts.Restart

/-!
# L8: a pair cannot stay balanced and strong for `A n log n / x` rounds

`pairBreak_of_proved : PairBreak_of_stmt`, from L6 (`PairEscape_stmt`), L7 (`PairGrow_stmt`) and I3b
(`WindowIter_stmt`).

Instead of the integer levels of the blueprint we use the continuous potential
`F(c) = 2/b₁` if `|bias c| < b₁`, else `1/|bias c|`, with `b₁ = √(1000x)`.
One window of `W = ⌈max(W_c,4)·n/x⌉` rounds contracts `∫ 1{stay} F(C_W)` by `7/8`:
* if `|bias| ≥ b₁`, L7 doubles `|bias|` except with probability `exp(-bias²/(131x))`;
* if `|bias| < b₁`, L6 plus L7 restarted (strong Markov) at the first time `bias² ≥ 4000x` give
  `ℙ(stay, |bias_W| < b₁) ≤ 1/2 + e^{-4000/131} ≤ 3/4`.
Then I3b with `m = ⌈72 log n⌉` windows gives the bound.
-/

open Real MeasureTheory ProbabilityTheory Filter Set

namespace ReportFacts.CompletionProof

open TwoChoices

section Meas

variable {n : ℕ}

lemma pb_meas_coord (p : Config n → Prop) (s : ℕ) :
    Measurable fun ω : ℕ → Config n => p (ω s) :=
  measurableSet_setOfPred.1 ((measurable_pi_apply s) (DiscreteMeasurableSpace.forall_measurableSet {c | p c}))

lemma pb_meas_stay (A : Set (Config n)) (W : ℕ) :
    MeasurableSet {ω : ℕ → Config n | ∀ s ≤ W, ω s ∈ A} :=
  measurableSet_setOfPred.2 (Measurable.forall fun s => Measurable.forall fun _ => pb_meas_coord (· ∈ A) s)

end Meas

/-- The potential. -/
noncomputable def pbF (n : ℕ) (x : ℝ) (i j : Fin n) (c : Config n) : ℝ :=
  if |bias n i j c| < √(1000 * x) then 2 / √(1000 * x) else 1 / |bias n i j c|

lemma pbF_nonneg (n : ℕ) (x : ℝ) (i j : Fin n) (c : Config n) : 0 ≤ pbF n x i j c := by
  unfold pbF; split_ifs <;> positivity

lemma pbF_le (n : ℕ) {x : ℝ} (hx : 0 < x) (i j : Fin n) (c : Config n) :
    pbF n x i j c ≤ 2 / √(1000 * x) := by
  have hb : 0 < √(1000 * x) := Real.sqrt_pos.2 (by linarith)
  unfold pbF; split_ifs with h
  · exact le_rfl
  · push Not at h
    calc 1 / |bias n i j c| ≤ 1 / √(1000 * x) := one_div_le_one_div_of_le hb h
      _ ≤ 2 / √(1000 * x) := div_le_div_of_nonneg_right (by norm_num) hb.le

lemma abs_bias_lt {n : ℕ} {x : ℝ} {i j : Fin n} {c : Config n} (hc : c ∈ pairSet n x i j) :
    |bias n i j c| < 1.1 * x := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hc
  unfold bias; rw [abs_lt]; constructor <;> linarith

lemma pbF_ge {n : ℕ} {x : ℝ} (hx : 63 ≤ x) {i j : Fin n} {c : Config n} (hc : c ∈ pairSet n x i j) :
    1 / (2 * x) ≤ pbF n x i j c := by
  have hab := abs_bias_lt hc
  have hx0 : 0 < x := by linarith
  have hb : 0 < √(1000 * x) := Real.sqrt_pos.2 (by linarith)
  unfold pbF; split_ifs with h
  · -- √(1000x) ≤ 4x
    have h4 : √(1000 * x) ≤ 4 * x := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    rw [div_le_div_iff₀ (by linarith) hb]; linarith
  · push Not at h
    have hpos : 0 < |bias n i j c| := lt_of_lt_of_le hb h
    exact one_div_le_one_div_of_le hpos (by linarith)


lemma sbias_le_abs {n : ℕ} (i j : Fin n) (c c' : Config n) : sbias n i j c c' ≤ |bias n i j c'| := by
  unfold sbias; split_ifs
  · exact le_abs_self _
  · exact neg_le_abs _

/-- The bad event of L7 with horizon `H`. -/
def pbG (n : ℕ) (x : ℝ) (i j : Fin n) (c : Config n) (H : ℕ) : Set (ℕ → Config n) :=
  {ω | ∃ t ≤ H, (∀ r ≤ t, ω r ∈ pairSet n x i j) ∧
    sbias n i j c (ω t) < |bias n i j c| / 2 * (1 + 0.79 * x / n) ^ t}

lemma pbG_meas (n : ℕ) (x : ℝ) (i j : Fin n) (c : Config n) (H : ℕ) : MeasurableSet (pbG n x i j c H) := by
  refine measurableSet_setOfPred.2 (Measurable.exists fun t => measurable_const.and
    ((Measurable.forall fun r => Measurable.forall fun _ => pb_meas_coord (· ∈ pairSet n x i j) r).and
      (pb_meas_coord (fun c' => sbias n i j c c' < |bias n i j c| / 2 * (1 + 0.79 * x / n) ^ t) t)))

lemma exp_neg_le_inv {y : ℝ} (hy : 0 < y) : exp (-y) ≤ 1 / y := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hy (by linarith [Real.add_one_le_exp y])

lemma high_arith {a b x e : ℝ} (hx : 0 < x) (hb : 0 < b) (hb2 : b ^ 2 = 1000 * x) (hab : b ≤ a)
    (he : e ≤ 1 / (a ^ 2 / (131 * x))) :
    1 / a / 2 + 2 / b * e ≤ 7 / 8 * (1 / a) := by
  have ha : 0 < a := lt_of_lt_of_le hb hab
  have he' : e ≤ 131 * x / a ^ 2 := by rwa [one_div_div] at he
  have h1 : 2 / b * e ≤ 2 / b * (131 * x / a ^ 2) := mul_le_mul_of_nonneg_left he' (by positivity)
  have h2 : 2 / b * (131 * x / a ^ 2) ≤ 3 / 8 * (1 / a) := by
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    have : 1000 * x ≤ b * a := by nlinarith
    have : 3 / 8 * (1 / a) * (b * a ^ 2) = 3 / 8 * (b * a) := by field_simp
    rw [this]; nlinarith
  linarith

variable {n : ℕ} [NeZero n] {x : ℝ} {i j : Fin n}

lemma window_high (hGrow : PairGrow_stmt) (hx : 0 < x) (hij : i ≠ j) {c : Config n}
    (hc : c ∈ pairSet n x i j) (W : ℕ) (hW : 4 ≤ (1 + 0.79 * x / n) ^ W)
    (hb : √(1000 * x) ≤ |bias n i j c|) :
    ∫ ω, {ω : ℕ → Config n | ∀ s ≤ W, ω s ∈ pairSet n x i j}.indicator
      (fun ω => pbF n x i j (ω W)) ω ∂(chain n c) ≤ 7 / 8 * pbF n x i j c := by
  set b₁ := √(1000 * x) with hb₁
  set a := |bias n i j c| with ha
  have hb₁0 : 0 < b₁ := Real.sqrt_pos.2 (by linarith)
  have ha0 : 0 < a := lt_of_lt_of_le hb₁0 hb
  have hbias0 : bias n i j c ≠ 0 := fun h => by rw [ha, h, abs_zero] at ha0; exact lt_irrefl _ ha0
  have hFc : pbF n x i j c = 1 / a := by unfold pbF; rw [if_neg (not_lt.2 hb)]
  set G := pbG n x i j c W
  have hGm : MeasurableSet G := pbG_meas n x i j c W
  have hS := pb_meas_stay (pairSet n x i j) W
  -- pointwise bound
  have hpt : ∀ ω, {ω : ℕ → Config n | ∀ s ≤ W, ω s ∈ pairSet n x i j}.indicator
      (fun ω => pbF n x i j (ω W)) ω ≤ 1 / a / 2 + G.indicator (fun _ => 2 / b₁) ω := by
    intro ω
    by_cases hω : ω ∈ {ω : ℕ → Config n | ∀ s ≤ W, ω s ∈ pairSet n x i j}
    · rw [indicator_of_mem hω]
      by_cases hg : ω ∈ G
      · rw [indicator_of_mem hg]
        have := pbF_le n hx i j (ω W)
        have : 0 ≤ 1 / a / 2 := by positivity
        linarith
      · rw [indicator_of_notMem hg, add_zero]
        have hgt : |bias n i j c| / 2 * (1 + 0.79 * x / n) ^ W ≤ sbias n i j c (ω W) := by
          by_contra hlt
          exact hg ⟨W, le_rfl, fun r hr => hω r hr, lt_of_not_ge hlt⟩
        have h2a : 2 * a ≤ |bias n i j (ω W)| := by
          have := sbias_le_abs i j c (ω W)
          have : a / 2 * 4 ≤ a / 2 * (1 + 0.79 * x / n) ^ W := mul_le_mul_of_nonneg_left hW (by positivity)
          linarith
        have hge : ¬ |bias n i j (ω W)| < b₁ := not_lt.2 (by linarith)
        unfold pbF; rw [if_neg hge]
        rw [div_div]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · rw [indicator_of_notMem hω]
      have : 0 ≤ G.indicator (fun _ => 2 / b₁) ω := indicator_nonneg (fun _ _ => by positivity) _
      have : 0 ≤ 1 / a / 2 := by positivity
      linarith
  have hint1 : Integrable (fun ω => {ω : ℕ → Config n | ∀ s ≤ W, ω s ∈ pairSet n x i j}.indicator
      (fun ω => pbF n x i j (ω W)) ω) (chain n c) := by
    refine Integrable.indicator ?_ hS
    refine Integrable.of_bound (C := 2 / b₁)
      ((Measurable.of_discrete (f := fun c' : Config n => pbF n x i j c')).comp
        (measurable_pi_apply W)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pbF_nonneg _ _ _ _ _)]
    exact pbF_le n hx i j _
  have hint2 : Integrable (G.indicator (fun _ => 2 / b₁)) (chain n c) :=
    (integrable_const _).indicator hGm
  have hP := hGrow n x i j hij c hc hbias0 W
  calc _ ≤ ∫ ω, (1 / a / 2 + G.indicator (fun _ => 2 / b₁) ω) ∂(chain n c) :=
        integral_mono hint1 ((integrable_const _).add hint2) hpt
    _ = 1 / a / 2 + 2 / b₁ * (chain n c).real G := by
        rw [integral_add (integrable_const _) hint2, integral_const, integral_indicator_const _ hGm]
        simp [smul_eq_mul, mul_comm]
    _ ≤ 7 / 8 * (1 / a) := by
        refine high_arith hx hb₁0 (by rw [hb₁, Real.sq_sqrt (by linarith)]) hb ?_
        have hsq : bias n i j c ^ 2 = a ^ 2 := (sq_abs _).symm
        have hP' : (chain n c).real G ≤ exp (-(a ^ 2 / (131 * x))) := by rw [← hsq]; exact hP
        exact hP'.trans (exp_neg_le_inv (by positivity))
    _ = 7 / 8 * pbF n x i j c := by rw [hFc]


/-- From a start with `bias² ≥ 4000x`, the chain stays in the pair set and brings `|bias|` below `b₁` within
`H` rounds with probability at most `1/4`. -/
lemma restart_bound (hGrow : PairGrow_stmt) (hx : 0 < x) (hij : i ≠ j) (H : ℕ) {c : Config n}
    (hc : c ∈ pairSet n x i j ∩ {c' | 4000 * x ≤ bias n i j c' ^ 2}) :
    (chain n c).real {ω | ∃ s ≤ H, (∀ r ≤ s, ω r ∈ pairSet n x i j) ∧
      |bias n i j (ω s)| < √(1000 * x)} ≤ 1 / 4 := by
  obtain ⟨hc1, hc2⟩ := hc
  simp only [mem_setOf_eq] at hc2
  have hb0 : bias n i j c ≠ 0 := by
    intro h; rw [h] at hc2; nlinarith
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hb₁ : √(1000 * x) ≤ |bias n i j c| / 2 := by
    calc √(1000 * x) ≤ √((|bias n i j c| / 2) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [div_pow, sq_abs]; linarith)
      _ = |bias n i j c| / 2 := Real.sqrt_sq (by positivity)
  have hsub : {ω : ℕ → Config n | ∃ s ≤ H, (∀ r ≤ s, ω r ∈ pairSet n x i j) ∧
      |bias n i j (ω s)| < √(1000 * x)} ⊆ pbG n x i j c H := by
    rintro ω ⟨s, hs, hstay, hlt⟩
    refine ⟨s, hs, hstay, ?_⟩
    have h0 : 0 ≤ 0.79 * x / n := by positivity
    have h1 : 1 ≤ (1 + 0.79 * x / n) ^ s := one_le_pow₀ (by linarith)
    have h2 : |bias n i j c| / 2 ≤ |bias n i j c| / 2 * (1 + 0.79 * x / n) ^ s :=
      le_mul_of_one_le_right (by positivity) h1
    exact lt_of_le_of_lt (sbias_le_abs i j c (ω s)) (by linarith)
  refine (measureReal_mono hsub).trans ((hGrow n x i j hij c hc1 hb0 H).trans ?_)
  calc exp (-(bias n i j c ^ 2 / (131 * x))) ≤ exp (-(4000 / 131)) := by
        rw [Real.exp_le_exp, neg_le_neg_iff, div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith
    _ ≤ 1 / (4000 / 131) := exp_neg_le_inv (by norm_num)
    _ ≤ 1 / 4 := by norm_num

lemma window_low (hGrow : PairGrow_stmt) (hx : 0 < x) (hij : i ≠ j) {c : Config n}
    (W W6 : ℕ) (hW6 : W6 ≤ W) (hb : |bias n i j c| < √(1000 * x))
    (hE6 : (chain n c).real {ω | ∀ k ≤ W6, ω k ∈ pairSet n x i j ∧ bias n i j (ω k) ^ 2 < 4000 * x}
      ≤ 1 / 2) :
    ∫ ω, {ω : ℕ → Config n | ∀ s ≤ W, ω s ∈ pairSet n x i j}.indicator
      (fun ω => pbF n x i j (ω W)) ω ∂(chain n c) ≤ 7 / 8 * pbF n x i j c := by
  classical
  set b₁ := √(1000 * x) with hb₁
  have hb₁0 : 0 < b₁ := Real.sqrt_pos.2 (by linarith)
  have hFc : pbF n x i j c = 2 / b₁ := by unfold pbF; rw [if_pos hb]
  set E := {ω : ℕ → Config n | (∀ s ≤ W, ω s ∈ pairSet n x i j) ∧ |bias n i j (ω W)| < b₁} with hEdef
  have hEm : MeasurableSet E :=
    (pb_meas_stay (pairSet n x i j) W).inter
      (measurableSet_setOfPred.2 (pb_meas_coord (fun c' => |bias n i j c'| < b₁) W))
  have hS := pb_meas_stay (pairSet n x i j) W
  have hpt : ∀ ω, {ω : ℕ → Config n | ∀ s ≤ W, ω s ∈ pairSet n x i j}.indicator
      (fun ω => pbF n x i j (ω W)) ω ≤ 1 / b₁ + E.indicator (fun _ => 1 / b₁) ω := by
    intro ω
    by_cases hω : ω ∈ {ω : ℕ → Config n | ∀ s ≤ W, ω s ∈ pairSet n x i j}
    · rw [indicator_of_mem hω]
      by_cases hl : |bias n i j (ω W)| < b₁
      · rw [indicator_of_mem (show ω ∈ E from ⟨hω, hl⟩)]
        unfold pbF; rw [if_pos hl]; exact le_of_eq (by ring)
      · have : 0 ≤ E.indicator (fun _ => 1 / b₁) ω := indicator_nonneg (fun _ _ => by positivity) _
        unfold pbF; rw [if_neg hl]
        push Not at hl
        have := one_div_le_one_div_of_le hb₁0 hl
        linarith
    · rw [indicator_of_notMem hω]
      have : 0 ≤ E.indicator (fun _ => 1 / b₁) ω := indicator_nonneg (fun _ _ => by positivity) _
      have : 0 ≤ 1 / b₁ := by positivity
      linarith
  have hint1 : Integrable (fun ω => {ω : ℕ → Config n | ∀ s ≤ W, ω s ∈ pairSet n x i j}.indicator
      (fun ω => pbF n x i j (ω W)) ω) (chain n c) := by
    refine Integrable.indicator ?_ hS
    refine Integrable.of_bound (C := 2 / b₁)
      ((Measurable.of_discrete (f := fun c' : Config n => pbF n x i j c')).comp
        (measurable_pi_apply W)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pbF_nonneg _ _ _ _ _)]
    exact pbF_le n hx i j _
  have hint2 : Integrable (E.indicator (fun _ => 1 / b₁)) (chain n c) :=
    (integrable_const _).indicator hEm
  -- the probability of `E`
  set Big := pairSet n x i j ∩ {c' | 4000 * x ≤ bias n i j c' ^ 2}
  set B := {ω : ℕ → Config n | ∃ s ≤ W, (∀ r ≤ s, ω r ∈ pairSet n x i j) ∧ |bias n i j (ω s)| < b₁}
  have hBm : MeasurableSet B :=
    measurableSet_setOfPred.2 (Measurable.exists fun s => measurable_const.and
      ((Measurable.forall fun r => Measurable.forall fun _ => pb_meas_coord (· ∈ pairSet n x i j) r).and
        (pb_meas_coord (fun c' => |bias n i j c'| < b₁) s)))
  have hex : ∀ ω : ℕ → Config n, ∃ k, ω k ∈ Big ∨ k = W6 + 1 := fun _ => ⟨W6 + 1, Or.inr rfl⟩
  let τ : (ℕ → Config n) → ℕ := fun ω => Nat.find (hex ω)
  have hτ : ∀ s, MeasurableSet[hist n s] {ω | τ ω = s} := fun s => by
    have hset : {ω | τ ω = s}
        = ({ω | ω s ∈ Big} ∪ {_ω : ℕ → Config n | s = W6 + 1})
          ∩ ⋂ k, ⋂ (_ : k < s), ({ω | ω k ∈ Big} ∪ {_ω : ℕ → Config n | k = W6 + 1})ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, Set.mem_iInter, Set.mem_compl_iff]
      exact Nat.find_eq_iff (hex ω)
    rw [hset]
    exact ((coord_mem_adapted n Big s).union (MeasurableSet.const _)).inter
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk =>
        ((coord_mem_adapted_le n Big hk.le).union (MeasurableSet.const _)).compl)
  have hsm := strong_markov_le n c τ hτ Big hBm (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (fun c' hc' => restart_bound hGrow hx hij W hc') W6
  have hsubE : E ⊆ {ω | ∀ k ≤ W6, ω k ∈ pairSet n x i j ∧ bias n i j (ω k) ^ 2 < 4000 * x} ∪
      {ω | τ ω ≤ W6 ∧ ω (τ ω) ∈ Big ∧ shift n (τ ω) ω ∈ B} := by
    rintro ω ⟨hstay, hlt⟩
    by_cases h6 : ∀ k ≤ W6, ω k ∈ pairSet n x i j ∧ bias n i j (ω k) ^ 2 < 4000 * x
    · exact Or.inl h6
    · right
      push Not at h6
      obtain ⟨k, hk, hk2⟩ := h6
      have hkB : ω k ∈ Big := ⟨hstay k (by omega), hk2 (hstay k (by omega))⟩
      have hτk : Nat.find (hex ω) ≤ k := Nat.find_min' (hex ω) (Or.inl hkB)
      have hτB : ω (Nat.find (hex ω)) ∈ Big := (Nat.find_spec (hex ω)).resolve_right (by omega)
      refine ⟨show Nat.find (hex ω) ≤ W6 by omega, hτB, W - Nat.find (hex ω), by omega,
        fun r hr => hstay (Nat.find (hex ω) + r) (by omega), ?_⟩
      show |bias n i j (ω (Nat.find (hex ω) + (W - Nat.find (hex ω))))| < b₁
      rwa [show Nat.find (hex ω) + (W - Nat.find (hex ω)) = W by omega]
  have hPE : (chain n c).real E ≤ 3 / 4 :=
    calc (chain n c).real E ≤ _ := measureReal_mono hsubE
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ 1 / 2 + 1 / 4 := add_le_add hE6 hsm
      _ = 3 / 4 := by norm_num
  calc _ ≤ ∫ ω, (1 / b₁ + E.indicator (fun _ => 1 / b₁) ω) ∂(chain n c) :=
        integral_mono hint1 ((integrable_const _).add hint2) hpt
    _ = 1 / b₁ + 1 / b₁ * (chain n c).real E := by
        rw [integral_add (integrable_const _) hint2, integral_const, integral_indicator_const _ hEm]
        simp [smul_eq_mul, mul_comm]
    _ ≤ 1 / b₁ + 1 / b₁ * (3 / 4) := by gcongr
    _ = 7 / 8 * pbF n x i j c := by rw [hFc]; ring


lemma pb_pow_le {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (hm : 72 * log n ≤ m) :
    (7 / 8 : ℝ) ^ m ≤ ((n : ℝ) ^ 9)⁻¹ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (7 / 8 : ℝ) ≤ exp (-1 / 8) := by linarith [Real.add_one_le_exp (-1 / 8 : ℝ)]
  have h2 : (7 / 8 : ℝ) ^ m ≤ exp (-1 / 8) ^ m := pow_le_pow_left₀ (by norm_num) h1 m
  rw [← Real.exp_nat_mul] at h2
  have h3 : exp (m * (-1 / 8 : ℝ)) ≤ exp (-(9 * log n)) := by
    rw [Real.exp_le_exp]; linarith
  have h4 : exp (-(9 * log n)) = ((n : ℝ) ^ 9)⁻¹ := by
    rw [Real.exp_neg]
    congr 1
    have := Real.log_pow (n : ℝ) 9
    push_cast at this
    rw [← this, Real.exp_log (by positivity)]
  linarith

lemma pb_final_arith {n : ℕ} (hn : 8 ≤ n) {x b q : ℝ} (hx : 0 < x) (hxn : 0.9 * x < n) (hb : 1 ≤ b)
    (hq : q ≤ ((n : ℝ) ^ 9)⁻¹) :
    2 * x * (q * (2 / b)) ≤ ((n : ℝ) ^ 7)⁻¹ := by
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h2b : 2 / b ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h1 : 2 * x * (q * (2 / b)) ≤ 2 * x * (((n : ℝ) ^ 9)⁻¹ * 2) := by gcongr
  refine h1.trans ?_
  have h7 : (0 : ℝ) < (n : ℝ) ^ 7 := by positivity
  have h9 : ((n : ℝ) ^ 9) = (n : ℝ) ^ 7 * (n * n) := by ring
  rw [h9, mul_inv]
  have : 2 * x * ((((n : ℝ) ^ 7)⁻¹ * ((n : ℝ) * n)⁻¹) * 2) = ((n : ℝ) ^ 7)⁻¹ * (4 * x / ((n : ℝ) * n)) := by
    field_simp; norm_num
  rw [this]
  have : 4 * x / ((n : ℝ) * n) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  calc ((n : ℝ) ^ 7)⁻¹ * (4 * x / ((n : ℝ) * n)) ≤ ((n : ℝ) ^ 7)⁻¹ * 1 := by gcongr
    _ = _ := mul_one _


lemma pb_integrable (hx : 0 < x) (c : Config n) (W : ℕ) :
    Integrable (fun ω => {ω : ℕ → Config n | ∀ s ≤ W, ω s ∈ pairSet n x i j}.indicator
      (fun ω => pbF n x i j (ω W)) ω) (chain n c) := by
  refine Integrable.indicator ?_ (pb_meas_stay _ W)
  refine Integrable.of_bound (C := 2 / √(1000 * x))
    ((Measurable.of_discrete (f := fun c' : Config n => pbF n x i j c')).comp
      (measurable_pi_apply W)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pbF_nonneg _ _ _ _ _)]
  exact pbF_le n hx i j _

/-- The probability of staying is at most `2x` times the potential integral. -/
lemma pb_prob_le (hx : 63 ≤ x) (c : Config n) (T : ℕ) :
    (chain n c).real {ω | ∀ k ≤ T, ω k ∈ pairSet n x i j}
      ≤ 2 * x * ∫ ω, {ω : ℕ → Config n | ∀ s ≤ T, ω s ∈ pairSet n x i j}.indicator
        (fun ω => pbF n x i j (ω T)) ω ∂(chain n c) := by
  have hx0 : 0 < x := by linarith
  have hS := pb_meas_stay (pairSet n x i j) T
  rw [← integral_indicator_one hS, ← integral_const_mul]
  refine integral_mono ((integrable_const 1).indicator hS)
    ((pb_integrable hx0 c T).const_mul _) fun ω => ?_
  by_cases hω : ω ∈ {ω : ℕ → Config n | ∀ s ≤ T, ω s ∈ pairSet n x i j}
  · rw [indicator_of_mem hω, indicator_of_mem hω, Pi.one_apply]
    have := pbF_ge hx (hω T le_rfl)
    rw [div_le_iff₀ (by linarith)] at this
    linarith
  · rw [indicator_of_notMem hω, indicator_of_notMem hω, mul_zero]

theorem pairBreak_of_proved : PairBreak_of_stmt := by
  intro hEsc hGrow hIter
  obtain ⟨Wc, hWc, C6, hC6, n6, hE⟩ := hEsc
  set Wc' := max Wc 4 with hWc'
  have hWc'4 : 4 ≤ Wc' := le_max_right _ _
  refine ⟨73 * (Wc' + 2), by positivity, max C6 63, by positivity, max n6 8, ?_⟩
  intro n hn _ x hx i j hij c
  have hn8 : 8 ≤ n := le_of_max_le_right hn
  have hn6 : n6 ≤ n := le_of_max_le_left hn
  have hnr : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hn0 : (0 : ℝ) < n := by linarith
  -- `log n ≥ 1`
  have hl : 1 ≤ log n := by
    rw [Real.le_log_iff_exp_le hn0]
    linarith [Real.exp_one_lt_d9]
  have hl2 : 1 ≤ log n ^ 2 := by nlinarith
  have hx63 : 63 ≤ x := by
    have : 63 ≤ max C6 63 * log n ^ 2 := by
      have := le_max_right C6 63; nlinarith
    linarith
  have hx0 : 0 < x := by linarith
  have hxC6 : C6 * log n ^ 2 ≤ x := le_trans (by gcongr; exact le_max_left _ _) hx
  -- if the pair set is empty there is nothing to prove
  by_cases hne : ∃ c' : Config n, c' ∈ pairSet n x i j
  swap
  · push Not at hne
    have : {ω : ℕ → Config n | ∀ k ≤ ⌈73 * (Wc' + 2) * n * log n / x⌉₊, ω k ∈ pairSet n x i j} = ∅ := by
      ext ω; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
      intro h; exact hne _ (h 0 (Nat.zero_le _))
    rw [this, measureReal_empty]; positivity
  obtain ⟨c', hc'⟩ := hne
  have hxn : 0.9 * x < n := by
    have := hc'.1
    have : (size n i c' : ℝ) ≤ n := by exact_mod_cast size_le n i c'
    linarith
  -- the window
  set W := ⌈Wc' * n / x⌉₊ with hWdef
  set W6 := ⌈Wc * n / x⌉₊ with hW6def
  have hW6 : W6 ≤ W := Nat.ceil_mono (by gcongr; exact le_max_left _ _)
  have hWge : Wc' * n / x ≤ W := Nat.le_ceil _
  have hWle : (W : ℝ) ≤ (Wc' + 2) * (n / x) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ Wc' * n / x by positivity)
    have h1 : 1 ≤ 2 * (n / x) := by
      have : 0.9 ≤ (n : ℝ) / x := by rw [le_div_iff₀ hx0]; linarith
      linarith
    rw [← hWdef] at this
    have : Wc' * n / x = Wc' * (n / x) := by ring
    nlinarith
  have hgrow : 4 ≤ (1 + 0.79 * x / n) ^ W := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 0.79 * x / n by
      have : 0 ≤ 0.79 * x / n := by positivity
      linarith) W
    have : 3 ≤ (W : ℝ) * (0.79 * x / n) := by
      have h2 : Wc' * n / x * (0.79 * x / n) = 0.79 * Wc' := by field_simp
      have h3 : Wc' * n / x * (0.79 * x / n) ≤ (W : ℝ) * (0.79 * x / n) :=
        mul_le_mul_of_nonneg_right hWge (by positivity)
      linarith
    linarith
  -- one window
  have hone : ∀ c ∈ pairSet n x i j,
      ∫ ω, {ω : ℕ → Config n | ∀ s ≤ W, ω s ∈ pairSet n x i j}.indicator
        (fun ω => pbF n x i j (ω W)) ω ∂(chain n c) ≤ 7 / 8 * pbF n x i j c := by
    intro c hc
    by_cases hb : |bias n i j c| < √(1000 * x)
    · exact window_low hGrow hx0 hij W W6 hW6 hb (hE n hn6 x hxC6 i j hij c hc)
    · exact window_high hGrow hx0 hij hc W hgrow (not_lt.1 hb)
  -- iterate
  set m := ⌈72 * log n⌉₊ with hmdef
  have hit := hIter n (pairSet n x i j) (pbF n x i j) W (7 / 8) (by norm_num)
    (pbF_nonneg n x i j) hone c m
  set T := ⌈73 * (Wc' + 2) * n * log n / x⌉₊
  have hmW : m * W ≤ T := by
    have hm1 : (m : ℝ) ≤ 73 * log n := by
      have := Nat.ceil_lt_add_one (show 0 ≤ 72 * log n by positivity)
      rw [← hmdef] at this; linarith
    have : ((m * W : ℕ) : ℝ) ≤ 73 * (Wc' + 2) * n * log n / x := by
      push_cast
      calc (m : ℝ) * W ≤ (73 * log n) * ((Wc' + 2) * (n / x)) :=
            mul_le_mul hm1 hWle (by positivity) (by positivity)
        _ = 73 * (Wc' + 2) * n * log n / x := by ring
    exact_mod_cast this.trans (Nat.le_ceil _)
  have hsub : {ω : ℕ → Config n | ∀ k ≤ T, ω k ∈ pairSet n x i j}
      ⊆ {ω | ∀ k ≤ m * W, ω k ∈ pairSet n x i j} := fun ω h k hk => h k (hk.trans hmW)
  have hb1 : 1 ≤ √(1000 * x) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
  calc (chain n c).real {ω | ∀ k ≤ T, ω k ∈ pairSet n x i j}
      ≤ (chain n c).real {ω | ∀ k ≤ m * W, ω k ∈ pairSet n x i j} := measureReal_mono hsub
    _ ≤ 2 * x * ∫ ω, {ω : ℕ → Config n | ∀ s ≤ m * W, ω s ∈ pairSet n x i j}.indicator
          (fun ω => pbF n x i j (ω (m * W))) ω ∂(chain n c) := pb_prob_le hx63 c (m * W)
    _ ≤ 2 * x * ((7 / 8) ^ m * (2 / √(1000 * x))) := by
        gcongr
        exact hit.trans (mul_le_mul_of_nonneg_left (pbF_le n hx0 i j c) (by positivity))
    _ ≤ ((n : ℝ) ^ 7)⁻¹ :=
        pb_final_arith hn8 hx0 hxn hb1
          (pb_pow_le (by omega) m (by rw [hmdef]; exact Nat.le_ceil _))

end ReportFacts.CompletionProof
