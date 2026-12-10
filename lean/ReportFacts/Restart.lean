import ReportFacts.Markov

/-!
# Restarting at a hitting time (second claim of Lemma `lem:largefinish`)

The second claim of Lemma `lem:largefinish` reads: for every start, `V_ε log n ≤ J ≤ n` and `H ≥ 0`,
`ℙ(T > H + ε n/log n) ≤ ℙ(T_J > H) + sup_{c : M(c) ≥ V_ε log n} ℙ_c(T > ε n/log n)`.

`restart_le` proves this for any target set `Big ⊆ S` and any goal set `Good`, by the strong Markov property at the
first time `τ` the chain enters `Big`. `largefinish_restart` instantiates it with consensus (`Good`) and "some group
has at least `J` holders" (`Big`). Times are integers: `T > x` for real `x` means no consensus at rounds `≤ ⌊x⌋`.
-/

open MeasureTheory ProbabilityTheory Finset

namespace ReportFacts.TwoChoices

variable (n : ℕ) [NeZero n]

omit [NeZero n] in
lemma coord_mem_adapted_le (S : Set (Config n)) {k s : ℕ} (hks : k ≤ s) :
    MeasurableSet[hist n s] {ω | ω k ∈ S} :=
  (hist n).mono hks _ (coord_mem_adapted n S k)

omit [NeZero n] in
lemma measurableSet_avoid (G : Set (Config n)) (h : ℕ) :
    MeasurableSet {ω : ℕ → Config n | ∀ k ≤ h, ω k ∉ G} := by
  refine measurableSet_setOfPred.2 (Measurable.forall fun k => Measurable.forall fun _ => ?_)
  exact (measurableSet_setOfPred.1 ((measurable_pi_apply k) (DiscreteMeasurableSpace.forall_measurableSet G))).not

/-- **Restart at a hitting time.** If every start in `S` reaches `Good` within `h` rounds except with probability
`δ`, and `Big ⊆ S`, then `ℙ(no visit to Good by H + h) ≤ ℙ(no visit to Big by H) + δ`. -/
theorem restart_le (c₀ : Config n) {Big Good S : Set (Config n)} (hBig : Big ⊆ S) (H h : ℕ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : ∀ c ∈ S, (chain n c).real {ω | ∀ k ≤ h, ω k ∉ Good} ≤ δ) :
    (chain n c₀).real {ω | ∀ k ≤ H + h, ω k ∉ Good}
      ≤ (chain n c₀).real {ω | ∀ k ≤ H, ω k ∉ Big} + δ := by
  classical
  have hex : ∀ ω : ℕ → Config n, ∃ k, ω k ∈ Big ∨ k = H + 1 := fun _ => ⟨H + 1, Or.inr rfl⟩
  let τ : (ℕ → Config n) → ℕ := fun ω => Nat.find (hex ω)
  have hτ : ∀ s, MeasurableSet[hist n s] {ω | τ ω = s} := fun s => by
    have hset : {ω | τ ω = s}
        = ({ω | ω s ∈ Big} ∪ {_ω | s = H + 1})
          ∩ ⋂ k, ⋂ (_ : k < s), ({ω | ω k ∈ Big} ∪ {_ω | k = H + 1})ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, Set.mem_iInter, Set.mem_compl_iff]
      exact Nat.find_eq_iff (hex ω)
    rw [hset]
    exact ((coord_mem_adapted n Big s).union (MeasurableSet.const _)).inter
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk =>
        ((coord_mem_adapted_le n Big hk.le).union (MeasurableSet.const _)).compl)
  have hB := measurableSet_avoid n Good h
  have hsm := strong_markov_le n c₀ τ hτ S hB hδ0 hδ H
  refine le_trans (measureReal_mono ?_) (le_trans (measureReal_union_le _ _) (add_le_add le_rfl hsm))
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω
  by_cases hbig : ∀ k ≤ H, ω k ∉ Big
  · exact Or.inl hbig
  · push Not at hbig
    obtain ⟨k, hkH, hk⟩ := hbig
    have hτk : Nat.find (hex ω) ≤ k := Nat.find_min' (hex ω) (Or.inl hk)
    have hτB : ω (Nat.find (hex ω)) ∈ Big := (Nat.find_spec (hex ω)).resolve_right (by omega)
    exact Or.inr ⟨show Nat.find (hex ω) ≤ H by omega, hBig hτB,
      fun j hj => hω _ (show Nat.find (hex ω) + j ≤ H + h by omega)⟩

/-- All agents hold the same opinion. -/
def consensus (c : Config n) : Prop := ∃ i, ∀ v, c v = i

/-- **Lemma `lem:largefinish`, second claim.** Let `L ≤ J`. If every start with some group of at least `L` holders
reaches consensus within `h` rounds except with probability `δ`, then from any start
`ℙ(T > H + h) ≤ ℙ(T_J > H) + δ`, where `T` is the consensus time and `T_J` the first time some group has `J`
holders. -/
theorem largefinish_restart (c₀ : Config n) {L : ℝ} {J : ℕ} (hLJ : L ≤ J) (H h : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ c : Config n, (∃ i, L ≤ size n i c) →
      (chain n c).real {ω | ∀ k ≤ h, ¬ consensus n (ω k)} ≤ δ) :
    (chain n c₀).real {ω | ∀ k ≤ H + h, ¬ consensus n (ω k)}
      ≤ (chain n c₀).real {ω | ∀ k ≤ H, ∀ i, size n i (ω k) < J} + δ := by
  have h1 := restart_le n c₀ (Big := {c | ∃ i, J ≤ size n i c}) (Good := {c | consensus n c})
    (S := {c | ∃ i, L ≤ size n i c})
    (fun c ⟨i, hi⟩ => ⟨i, hLJ.trans (by exact_mod_cast hi)⟩) H h hδ0 (fun c hc => hδ c hc)
  convert h1 using 3
  ext ω
  simp only [Set.mem_ofPred_eq, not_exists, not_le]

end ReportFacts.TwoChoices
