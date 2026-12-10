import ReportFacts.MainAux8

/-!
# Corollary `cor:seed`, explicit form

A start with a seed: one group `i_s` with `|N_{i_s}(0) - λ log n| ≤ θ log n` holders and all other groups with at most
`η log n` holders. With `m = min(π²/4, 1/λ)`:

* `seed_time`: `ℙ(T ≤ (m - ε)·n/log n) ≤ n^{-c}` and `ℙ(T > (m + ε)·n/log n) ≤ n^{-c}`;
* `seed_wins`: for `λ > 4/π²`, the first consensus is on the seed except with probability `n^{-c}`;
* `seed_loses`: for `0 < λ < 4/π²`, the first consensus is on the seed with probability at most `n^{-c}`.

"The seed wins" is read as "the opinion of the first consensus is the seed's" (`SeedWins`).
-/

open Real MeasureTheory ProbabilityTheory Filter Set

namespace ReportFacts.Main

open TwoChoices

/-- The first consensus is on opinion `i`. -/
def SeedWins (n : ℕ) (i : Fin n) (ω : ℕ → Config n) : Prop :=
  ∃ k, (∀ v, ω k v = i) ∧ ∀ k' < k, ¬ consensus n (ω k')

/-- Two bounds `n^{-a}, n^{-b}` with `a, b > 2c` add up to at most `n^{-c}` for large `n`. -/
lemma ev_two {a b c : ℝ} (ha : c < a) (hb : c < b) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-a) + (n : ℝ) ^ (-b) ≤ (n : ℝ) ^ (-c) := by
  filter_upwards [ev_small 1 0 ha, ev_small 1 0 hb, eventually_ge_atTop 1] with n h1 h2 hn
  simp only [pow_zero, mul_one, one_mul] at h1 h2
  have : 0 < (n : ℝ) ^ (-c) := rpow_pos_of_pos (by exact_mod_cast hn) _
  linarith

lemma max_sub_half {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) : 0 < max (m - ε) (m / 2) ∧
    max (m - ε) (m / 2) < m ∧ m - ε ≤ max (m - ε) (m / 2) :=
  ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), max_lt (by linarith) (by linarith), le_max_left _ _⟩

set_option maxHeartbeats 1000000 in
/-- **Corollary `cor:seed`, the consensus time, explicit form.** Assume Theorem `thm:completion`. Fix `λ > 0`, `ε > 0`
and put `m = min(π²/4, 1/λ)`. There are `c, θ, η > 0` and `n₀` such that for `n ≥ n₀` and every start with a group
`i_s` of `|N_{i_s}(0) - λ log n| ≤ θ log n` holders and all other groups of at most `η log n` holders:
`ℙ(T ≤ (m - ε)·n/log n) ≤ n^{-c}` and `ℙ(T > (m + ε)·n/log n) ≤ n^{-c}`. -/
theorem seed_time (hcomp : ∃ C₀, 0 < C₀ ∧ Completion C₀) {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ θ : ℝ, 0 < θ ∧ ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n],
      ∀ (c₀ : Config n) (i_s : Fin n), |(size n i_s c₀ : ℝ) - lam * log n| ≤ θ * log n →
      (∀ i, i ≠ i_s → (size n i c₀ : ℝ) ≤ η * log n) →
      (chain n c₀).real {ω | ∃ k : ℕ, (k : ℝ) ≤ (min (π ^ 2 / 4) (1 / lam) - ε) * n / log n ∧
          consensus n (ω k)} ≤ (n : ℝ) ^ (-c) ∧
      (chain n c₀).real {ω | ∀ k : ℕ, (k : ℝ) ≤ (min (π ^ 2 / 4) (1 / lam) + ε) * n / log n →
          ¬ consensus n (ω k)} ≤ (n : ℝ) ^ (-c) := by
  set m := min (π ^ 2 / 4) (1 / lam) with hmdef
  have hm : 0 < m := lt_min (by positivity) (by positivity)
  obtain ⟨hc'0, hc'm, hc'ε⟩ := max_sub_half hm hε
  set c' := max (m - ε) (m / 2)
  have hc'lam : c' * lam < 1 := by
    have : c' < 1 / lam := hc'm.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ hlam] at this
  have hc'π : c' < π ^ 2 / 4 := hc'm.trans_le (min_le_left _ _)
  obtain ⟨a₁, ha₁, θ₁, hθ₁, n₁, hseed⟩ := seed_reach hlam hc'0.le hc'lam
  obtain ⟨a₂, ha₂, η₂, hη₂, n₂, hriv⟩ := rivals_reach hc'0 hc'π
  obtain ⟨a₃, ha₃, θ₃, hθ₃, η₃, hη₃, n₃, hsu⟩ := seed_upper hcomp hlam hε
  obtain ⟨a₄, ha₄, n₄, hun⟩ := upper_uniform hcomp hε
  set c := min (min a₁ a₂) (min a₃ a₄) / 2 with hcdef
  have hmin : 0 < min (min a₁ a₂) (min a₃ a₄) := lt_min (lt_min ha₁ ha₂) (lt_min ha₃ ha₄)
  have hc : 0 < c := by rw [hcdef]; positivity
  have h1 : c < a₁ := by
    have := min_le_left (min a₁ a₂) (min a₃ a₄); have := min_le_left a₁ a₂; rw [hcdef]; linarith
  have h2 : c < a₂ := by
    have := min_le_left (min a₁ a₂) (min a₃ a₄); have := min_le_right a₁ a₂; rw [hcdef]; linarith
  have h3 : c ≤ a₃ := by
    have := min_le_right (min a₁ a₂) (min a₃ a₄); have := min_le_left a₃ a₄; rw [hcdef]; linarith
  have h4 : c ≤ a₄ := by
    have := min_le_right (min a₁ a₂) (min a₃ a₄); have := min_le_right a₃ a₄; rw [hcdef]; linarith
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (max (max n₁ n₂) (max n₃ n₄))).and
    ((ev_two h1 h2).and (eventually_ge_atTop 1)))
  refine ⟨c, hc, min θ₁ θ₃, lt_min hθ₁ hθ₃, min η₂ η₃, lt_min hη₂ hη₃, n₀,
    fun n hn _ c₀ i_s hs hr => ?_⟩
  obtain ⟨hnn, htwo, hn1⟩ := hn₀ n hn
  have hn1' : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnn
  have hn2' : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnn
  have hn3' : n₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnn
  have hn4' : n₄ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnn
  have hnR1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hℓ : 0 ≤ log (n : ℝ) := log_nonneg hnR1
  have hnR : (0 : ℝ) < n := by linarith
  have hs₁ : |(size n i_s c₀ : ℝ) - lam * log n| ≤ θ₁ * log n :=
    hs.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hℓ)
  have hs₃ : |(size n i_s c₀ : ℝ) - lam * log n| ≤ θ₃ * log n :=
    hs.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hℓ)
  have hr₂ : ∀ i ∈ Finset.univ.erase i_s, (size n i c₀ : ℝ) ≤ η₂ * log n := fun i hi =>
    (hr i (Finset.ne_of_mem_erase hi)).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hℓ)
  have hr₃ : ∀ i, i ≠ i_s → (size n i c₀ : ℝ) ≤ η₃ * log n := fun i hi =>
    (hr i hi).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hℓ)
  constructor
  · -- The lower bound: the seed or a rival must reach `n` by `c'·n/log n`.
    have hS := hseed n hn1' c₀ i_s hs₁
    have hR := hriv n hn2' c₀ (Finset.univ.erase i_s) hr₂
    refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans ((add_le_add hS hR).trans htwo))
    rintro ω ⟨k, hk, hcons⟩
    have hkH : k ≤ ⌊c' * n / log n⌋₊ := Nat.le_floor (hk.trans (by gcongr))
    obtain ⟨j, hj⟩ := size_eq_of_consensus hcons
    by_cases hji : j = i_s
    · subst hji; exact Or.inl ⟨k, hkH, hj.ge⟩
    · exact Or.inr ⟨j, Finset.mem_erase.2 ⟨hji, Finset.mem_univ _⟩, k, hkH, hj.ge⟩
  · -- The upper bound: whichever of `π²/4` and `1/λ` is smaller.
    have hpow3 : (n : ℝ) ^ (-a₃) ≤ (n : ℝ) ^ (-c) := rpow_le_rpow_of_exponent_le hnR1 (by linarith)
    have hpow4 : (n : ℝ) ^ (-a₄) ≤ (n : ℝ) ^ (-c) := rpow_le_rpow_of_exponent_le hnR1 (by linarith)
    rcases min_choice (π ^ 2 / 4) (1 / lam) with hmin' | hmin'
    · rw [hmdef, hmin']; exact (hun n hn4' c₀).trans hpow4
    · rw [hmdef, hmin']; exact (hsu n hn3' c₀ i_s hs₃ hr₃).trans hpow3

/-- **Corollary `cor:seed`, the seed wins for `λ > 4/π²`.** Assume Theorem `thm:completion`. There are `c, θ, η > 0`
and `n₀` such that for `n ≥ n₀` and every seed start as in `seed_time`, the first consensus is on the seed except
with probability `n^{-c}`. -/
theorem seed_wins (hcomp : ∃ C₀, 0 < C₀ ∧ Completion C₀) {lam : ℝ} (hlam : 4 / π ^ 2 < lam) :
    ∃ c : ℝ, 0 < c ∧ ∃ θ : ℝ, 0 < θ ∧ ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n],
      ∀ (c₀ : Config n) (i_s : Fin n), |(size n i_s c₀ : ℝ) - lam * log n| ≤ θ * log n →
      (∀ i, i ≠ i_s → (size n i c₀ : ℝ) ≤ η * log n) →
      (chain n c₀).real {ω | ¬ SeedWins n i_s ω} ≤ (n : ℝ) ^ (-c) := by
  have hlam0 : 0 < lam := lt_trans (by positivity) hlam
  have hinv : 1 / lam < π ^ 2 / 4 := by
    rw [div_lt_iff₀ hlam0]; rw [div_lt_iff₀ (by positivity)] at hlam; linarith
  set cs := (1 / lam + π ^ 2 / 4) / 2 with hcsdef
  have hcs1 : 1 / lam < cs := by rw [hcsdef]; linarith
  have hcs2 : cs < π ^ 2 / 4 := by rw [hcsdef]; linarith
  have hcs0 : 0 < cs := lt_trans (by positivity) hcs1
  obtain ⟨a₁, ha₁, θ₁, hθ₁, η₁, hη₁, n₁, hsu⟩ := seed_upper hcomp hlam0 (ε := cs - 1 / lam) (by linarith)
  obtain ⟨a₂, ha₂, η₂, hη₂, n₂, hriv⟩ := rivals_reach hcs0 hcs2
  set c := min a₁ a₂ / 2 with hcdef
  have hc : 0 < c := by rw [hcdef]; have := lt_min ha₁ ha₂; positivity
  have h1 : c < a₁ := by have := min_le_left a₁ a₂; have := lt_min ha₁ ha₂; rw [hcdef]; linarith
  have h2 : c < a₂ := by have := min_le_right a₁ a₂; have := lt_min ha₁ ha₂; rw [hcdef]; linarith
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (max n₁ n₂)).and (ev_two h1 h2))
  refine ⟨c, hc, θ₁, hθ₁, min η₁ η₂, lt_min hη₁ hη₂, max n₀ 1, fun n hn _ c₀ i_s hs hr => ?_⟩
  obtain ⟨hnn, htwo⟩ := hn₀ n (le_of_max_le_left hn)
  have hℓ : 0 ≤ log (n : ℝ) := log_natCast_nonneg n
  have hS := hsu n (le_of_max_le_left hnn) c₀ i_s hs fun i hi =>
    (hr i hi).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hℓ)
  have hR := hriv n (le_of_max_le_right hnn) c₀ (Finset.univ.erase i_s) fun i hi =>
    (hr i (Finset.ne_of_mem_erase hi)).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hℓ)
  rw [show 1 / lam + (cs - 1 / lam) = cs by ring] at hS
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans ((add_le_add hS hR).trans htwo))
  intro ω hω
  by_contra hno
  simp only [mem_union, mem_setOf_eq, not_or, not_forall, not_not, exists_prop] at hno
  obtain ⟨⟨k, hk, hkc⟩, hnoriv⟩ := hno
  classical
  have hex : ∃ k, consensus n (ω k) := ⟨k, hkc⟩
  set k₀ := Nat.find hex
  have hk₀ : consensus n (ω k₀) := Nat.find_spec hex
  have hk₀k : k₀ ≤ k := Nat.find_min' hex hkc
  obtain ⟨j, hj⟩ := hk₀
  apply hω
  by_cases hji : j = i_s
  · subst hji
    exact ⟨k₀, hj, fun k' hk' => Nat.find_min hex hk'⟩
  · exfalso
    apply hnoriv
    refine ⟨j, Finset.mem_erase.2 ⟨hji, Finset.mem_univ _⟩, k₀,
      Nat.le_floor ((Nat.cast_le.2 hk₀k).trans hk), ?_⟩
    have := size_eq_of_consensus (c := ω k₀) ⟨j, hj⟩
    unfold size
    rw [Finset.filter_true_of_mem fun v _ => hj v]
    simp

/-- **Corollary `cor:seed`, the seed loses for `λ < 4/π²`.** Assume Theorem `thm:completion`. For `0 < λ < 4/π²`
there are `c, θ, η > 0` and `n₀` such that for `n ≥ n₀` and every start with a group `i_s` of
`|N_{i_s}(0) - λ log n| ≤ θ log n` holders, the first consensus is on the seed with probability at most `n^{-c}`. -/
theorem seed_loses (hcomp : ∃ C₀, 0 < C₀ ∧ Completion C₀) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : lam < 4 / π ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ θ : ℝ, 0 < θ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n],
      ∀ (c₀ : Config n) (i_s : Fin n), |(size n i_s c₀ : ℝ) - lam * log n| ≤ θ * log n →
      (chain n c₀).real {ω | SeedWins n i_s ω} ≤ (n : ℝ) ^ (-c) := by
  have hinv : π ^ 2 / 4 < 1 / lam := by
    rw [lt_div_iff₀ hlam0]; rw [lt_div_iff₀ (by positivity)] at hlam; linarith
  set cs := (1 / lam + π ^ 2 / 4) / 2 with hcsdef
  have hcs1 : cs < 1 / lam := by rw [hcsdef]; linarith
  have hcs2 : π ^ 2 / 4 < cs := by rw [hcsdef]; linarith
  have hcs0 : 0 < cs := lt_trans (by positivity) hcs2
  have hcslam : cs * lam < 1 := by rwa [lt_div_iff₀ hlam0] at hcs1
  obtain ⟨a₁, ha₁, n₁, hun⟩ := upper_uniform hcomp (ε := cs - π ^ 2 / 4) (by linarith)
  obtain ⟨a₂, ha₂, θ₂, hθ₂, n₂, hseed⟩ := seed_reach hlam0 hcs0.le hcslam
  set c := min a₁ a₂ / 2 with hcdef
  have hc : 0 < c := by rw [hcdef]; have := lt_min ha₁ ha₂; positivity
  have h1 : c < a₁ := by have := min_le_left a₁ a₂; have := lt_min ha₁ ha₂; rw [hcdef]; linarith
  have h2 : c < a₂ := by have := min_le_right a₁ a₂; have := lt_min ha₁ ha₂; rw [hcdef]; linarith
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (max n₁ n₂)).and (ev_two h1 h2))
  refine ⟨c, hc, θ₂, hθ₂, n₀, fun n hn _ c₀ i_s hs => ?_⟩
  obtain ⟨hnn, htwo⟩ := hn₀ n hn
  have hU := hun n (le_of_max_le_left hnn) c₀
  have hS := hseed n (le_of_max_le_right hnn) c₀ i_s hs
  rw [show π ^ 2 / 4 + (cs - π ^ 2 / 4) = cs by ring] at hU
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans ((add_le_add hU hS).trans htwo))
  rintro ω ⟨k, hk, hbefore⟩
  by_cases hkc : (k : ℝ) ≤ cs * n / log n
  · right
    refine ⟨k, Nat.le_floor hkc, ?_⟩
    unfold size
    rw [Finset.filter_true_of_mem fun v _ => hk v]
    simp
  · left
    intro k' hk'
    push Not at hkc
    exact hbefore k' (by exact_mod_cast hk'.trans_lt hkc)

end ReportFacts.Main
