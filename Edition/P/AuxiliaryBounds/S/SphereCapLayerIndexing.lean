/- Reading edition
Records how copy indices advance with the layer counter and when equal indices force equal
layers, then derives a sphere cap threshold from layer bounds under a band approximant
hypothesis.
-/

module
public import P.AuxiliaryBounds.C.CapPairingAndErrorBudget
public import P.AuxiliaryBounds.Q.QuantitativeApproximantExistenceStatements
public import P.AuxiliaryBounds.W.WeakeningExponentForCapCovers
public import P.AuxiliaryBounds.S.SphereCapStageModuliAndGridExtension
public import P.AuxiliaryBounds.S.SphereCapCardinalityBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace ZeroEstimates.Field.Quantitative2.LowerBound.LayoutLemmas
open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem rectangle_change_of_step_relation {g : ExtendedGridPoint} {ν : Type} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {x y : ν}
    {τ : L ≃ₐ[ℚ] L} {lo hi : ℝ} (h : singleRectangleChange (g := g) a x y τ lo hi) (hβ : 0 < g.β) (hη : 0 < g.η)
    (hhi : hi ≤ lo) (hi' : ℝ) : singleRectangleChange (g := g) a x y τ lo hi' := by
  obtain ⟨A, B, h1, h2, h3, h4, h5⟩ := h
  refine ⟨A, B, h1, h2, h3, h4, fun i => ?_⟩
  obtain ⟨e1, e2, hDualPairingBound, hAlgebraProjection⟩ := h5 i
  refine ⟨e1, e2, hDualPairingBound, fun hPowNeZero => ?_⟩
  obtain ⟨l1, hProjectionWitness⟩ := hAlgebraProjection hPowNeZero
  have hlt : gridValue g i < gridValue g (i + 1) := by
    unfold gridValue
    have hi : (i : ℝ) * g.η < ((i + 1 : ℕ) : ℝ) * g.η := by push_cast; nlinarith
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hi) hβ
  exact absurd (hProjectionWitness.trans (hhi.trans l1)) (not_le.mpr hlt)

theorem layerIndex_succ {κ : Type} {Ps : Finset (Place2 L)} {n : ℕ} (p : Ps) (j : ℕ) (α : κ) :
    copyIndex3 (n := n) p (j + 1) α = Sum.inr (p, α, ⟨j % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) := by
  simp [copyIndex3]

theorem layer_eq_of_index_eq {κ : Type} {Ps : Finset (Place2 L)} {n : ℕ} (p : Ps) {j j' : ℕ} {α α' : κ}
    (hj : j ≤ 2 * n + 1) (hj' : j' ≤ 2 * n + 1) (h : copyIndex3 (n := n) p j α = copyIndex3 p j' α') :
    j = j' ∧ α = α' := by
  unfold copyIndex3 at h
  split_ifs at h with h1 h2 h2 <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and, reduceCtorEq] at h
  all_goals first
    | exact ⟨by omega, h⟩
    | (obtain ⟨hα, hm⟩ := h
       rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm
       exact ⟨by omega, hα⟩)

end ZeroEstimates.Field.Quantitative2.LowerBound.LayoutLemmas

namespace ZeroEstimates.Field.Quantitative2.LowerBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem sphere_cap_threshold_of_layer_bounds (hH : BandApproximantExists L) : ∃ cMin2 : ℕ, 10 ≤ cMin2 ∧ ∀ c₂ : ℕ, cMin2 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → RectangleRepresentation g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.VanishingWeightsFamily sc (q α) (fun τ' => (twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (V : ∀ α, SampleDomain → Θ α) (Ps : Finset (Place2 L)) (s : κ → Place2 L → ℝ),
      SphereCapInput w c sc g σ iA tA S q X V Ps s →
      σ ≠ 1 →
    ∀ U : PrimeStageContext w c c₂ cF sc g σ iA tA S q J X V Ps, letI := U.lv.modulusNeZero; ∀ p (hp : p ∈ Ps),
      (w.stageFactor p).b (U.lv.Λ.point2 U.lv.copyPoints)
          ((w.stageFactor p).nu2 (mixedLiftPoint w p (fun α => U.lv.copyPoints (copyIndex3 ⟨p, hp⟩ 0 α)) fun α => (s α p).toNNReal)) ≤
        (w.stageFactor p).b (U.lv.Λ.point2 U.lv.copyPoints)
          ((w.stageFactor p).nu2 (mixedLiftPoint w p (fun α => U.lv.copyPoints (copyIndex3 ⟨p, hp⟩ sc.n α)) fun α => (s α p).toNNReal)) +
        ∑ α, (sc.n : ℝ) * (16 * Real.log (g.β * sc.T ^ 61) * (5 * gridValue g (iA α) / (underlyingPrime p : ℝ)) +
          g.β * (sc.T ^ 50)⁻¹) := by
  obtain ⟨cMin, -, hDropUnit⟩ := dropUnit hH
  refine ⟨max 10 cMin, le_max_left _ _, fun c₂ hc₂ cF hcF => ?_⟩
  have hCMinLeCTwo : cMin ≤ c₂ := (le_max_right _ _).trans hc₂
  have hTenLeCTwo : 10 ≤ c₂ := (le_max_left _ _).trans hc₂
  obtain ⟨c₁, h₁⟩ := eventually_stage_context_condition (L := L) c₂ cF
  obtain ⟨c₃, h₃⟩ := eventually_stage_modulus_bound (L := L) c₂ cF
  obtain ⟨c₄, h₄⟩ := eventually_stage_relations (L := L) c₂ cF
  obtain ⟨cFive, h₅⟩ := card_index_le_T_pow_four_refined (L := L) c₂ cF hTenLeCTwo
  obtain ⟨c₆, h₆⟩ := refined_context_derived_bound (L := L) c₂ cF hTenLeCTwo
  refine ⟨max (max c₁ c₃) (max c₄ (max cFive c₆)), ?_⟩
  intro c hc w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s hyp hσ U
  letI := U.lv.modulusNeZero
  intro p hp
  have hc₁ : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hc₃ : c₃ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc₄ : c₄ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hCFiveLeC : cFive ≤ c := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hc
  have hCSixLeC : c₆ ≤ c := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hc
  have hcard := h₅ c hCFiveLeC w sc g σ κ iA tA S q J Θ X V Ps s hyp U
  have hSixApplied := h₆ c hCSixLeC w sc g σ κ iA tA S q J Θ X V Ps s hyp U
  have hUAtP := U.contextCondition p hp
  have hHundredLeT : (100 : ℝ) ≤ sc.T := (U.ctx p hp).cardBound_ge_hundred
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hTPowThirtyNineLeBeta : sc.T ^ 39 ≤ g.β := by
    have h3 := (U.ctx p hp).hGood14.1.2.2.2.1
    rw [(U.ctx p hp).T_eq, ← pow_mul] at h3
    exact (pow_le_pow_right₀ hOneLeT (by omega)).trans h3
  have hBetaPos : 0 < g.β := lt_of_lt_of_le (by positivity) hTPowThirtyNineLeBeta
  have hEtaPos : 0 < g.η := lt_of_lt_of_le (inv_pos.mpr hTPos) (U.ctx p hp).eta
  let pMem : Ps := ⟨p, hp⟩
  let st : κ → ℝ≥0 := fun α => (s α p).toNNReal
  let F : (κ → CopyIndex2 κ Ps sc.n) → ℝ := fun pos =>
    (w.stageFactor p).b (U.lv.Λ.point2 U.lv.copyPoints) (stageResidueMixture w p U.lv.copyPoints pos st)
  let stepCost : κ → ℝ := fun α => 16 * Real.log (g.β * sc.T ^ 61) * (5 * gridValue g (iA α) / (underlyingPrime p : ℝ)) +
    g.β * (sc.T ^ 50)⁻¹
  have hPositionStep : ∀ j < sc.n, ∀ (α₀ : κ) (pos : κ → CopyIndex2 κ Ps sc.n), Function.Injective pos →
      pos α₀ = copyIndex3 pMem j α₀ → copyIndex3 pMem (j + 1) α₀ ∉ Set.range pos →
      F pos ≤ F (Function.update pos α₀ (copyIndex3 pMem (j + 1) α₀)) + stepCost α₀ := by
    intro j hj α₀ pos hinj hpos hy
    have hFourLePSize : 4 ≤ underlyingPrime p := by
      have hPrimeAtAlpha := (hyp.primeDivisors p hp).2.2.2 α₀
      have he : 1 ≤ Real.exp (((tA α₀ : ℝ) - iA α₀) * g.η) :=
        Real.one_le_exp (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (hyp.tiles α₀).1)) hEtaPos.le)
      have h4 : (4 : ℝ) ≤ (underlyingPrime p : ℝ) := by simp only [underlyingPrime]; linarith
      exact_mod_cast h4
    have hFourAtJ := (h₄ c hc₄ w sc g σ κ iA tA S q J Θ X V Ps s hyp U p hp hσ α₀).1 j hj
    have hRatioNonneg : 0 ≤ 5 * gridValue g (iA α₀) / (underlyingPrime p : ℝ) :=
      div_nonneg (mul_nonneg (by norm_num) (mul_nonneg hBetaPos.le (Real.exp_pos _).le)) (Nat.cast_nonneg _)
    obtain ⟨hi, hHiSpec, hhi⟩ : ∃ hi : ℝ, singleRectangleChange (g := extendedGrid g sc.T) (copyProfile g σ sc.n iA tA S)
        (copyIndex3 pMem j α₀) (copyIndex3 pMem (j + 1) α₀) σ g.β hi ∧ hi ≤ 5 * gridValue g (iA α₀) / (underlyingPrime p : ℝ) := by
      rcases Nat.eq_zero_or_pos (lowerGridIndex g (iA α₀) (underlyingPrime p)) with h0 | h0
      · refine ⟨0, LayoutLemmas.rectangle_change_of_step_relation hFourAtJ hBetaPos hEtaPos ?_ 0, hRatioNonneg⟩
        rw [h0]
        simp [gridValue]
      · exact ⟨_, hFourAtJ, (lower_grid_value_bounds g (iA α₀) (underlyingPrime p) hFourLePSize).2 h0⟩
    have hNextPosition : (U.ctx p hp).IsAdmissibleModulus4 (copyModulus (Ps := Ps) g sc.T sc.n q (copyIndex3 pMem (j + 1) α₀)) := by
      rw [LayoutLemmas.layerIndex_succ]
      exact h₁ c hc₁ w sc g σ κ iA tA S q J Θ X V Ps s hyp U p hp α₀ _
    have hsucc : (copyModulus (Ps := Ps) g sc.T sc.n q (copyIndex3 pMem (j + 1) α₀) : ℝ) * (U.ctx p hp).Γ ≤
        copyModulus (Ps := Ps) g sc.T sc.n q (copyIndex3 pMem j α₀) := by
      exact_mod_cast h₃ c hc₃ w sc g σ κ iA tA S q J Θ X V Ps s hyp U p hp α₀ j (by omega)
    have hPositionAux := (hUAtP.2 (copyIndex3 pMem j α₀)).2.2
    have hxy : copyIndex3 pMem j α₀ ≠ copyIndex3 pMem (j + 1) α₀ := fun h =>
      absurd (LayoutLemmas.layer_eq_of_index_eq (n := sc.n) pMem (by omega) (by omega) h).1 (by omega)
    have hst : ∀ α, (st α : ℝ) ≤ (extendedGrid g sc.T).β * sc.T := fun α => by
      simp only [st, Real.coe_toNNReal']
      exact max_le (hyp.weights α p).2 (mul_nonneg hBetaPos.le hTPos.le)
    have hd := hDropUnit c₂ hCMinLeCTwo cF hcF w U.sc₂ (extendedGrid g sc.T) sc.T σ p κ (U.ctx p hp) (CopyIndex2 κ Ps sc.n)
      (copyModulus (Ps := Ps) g sc.T sc.n q) (copyProfile g σ sc.n iA tA S) (U.sc₂.T ^ 5)⁻¹ U.lv.Λ le_rfl hUAtP
      hcard U.lv.copyPoints (Uniform2.of_pair_left (E := fun o γ => U.lv.copyPoints γ o) (E' := fun o α => V α o) U.lv.nondegenerate) hSixApplied
      (copyIndex3 pMem j α₀) (copyIndex3 pMem (j + 1) α₀) g.β hi (5 * gridValue g (iA α₀) / (underlyingPrime p : ℝ)) hxy hσ hTPowThirtyNineLeBeta
      hHiSpec le_rfl hhi hRatioNonneg hNextPosition hsucc hPositionAux pos hinj α₀ hpos hy st hst
    have hz : sc.T ^ (-50 : ℤ) = (sc.T ^ 50)⁻¹ := by rw [zpow_neg]; norm_cast
    have hBetaEq : (extendedGrid g sc.T).β = g.β := rfl
    rw [hBetaEq, hz] at hd
    simp only [F, stepCost]
    linarith
  let stepMap : ℕ → Finset κ → κ → CopyIndex2 κ Ps sc.n := fun j M α =>
    if α ∈ M then copyIndex3 pMem (j + 1) α else copyIndex3 pMem j α
  have hStepMapInjective : ∀ j M, j < sc.n → Function.Injective (stepMap j M) := by
    intro j M hj α α' h
    simp only [stepMap] at h
    split_ifs at h <;> exact (LayoutLemmas.layer_eq_of_index_eq (n := sc.n) pMem (by omega) (by omega) h).2
  have hStepSubsetBound : ∀ j < sc.n, ∀ M : Finset κ, F (stepMap j ∅) ≤ F (stepMap j M) + ∑ α ∈ M, stepCost α := by
    intro j hj M
    refine Finset.induction_on M (by simp) ?_
    intro a M ha ih
    have hUpdateEqInsert : Function.update (stepMap j M) a (copyIndex3 pMem (j + 1) a) = stepMap j (insert a M) := by
      funext α
      by_cases h : α = a
      · subst h
        simp [stepMap]
      · simp [stepMap, Function.update_of_ne h, Finset.mem_insert, h]
    have hpa : stepMap j M a = copyIndex3 pMem j a := by simp [stepMap, ha]
    have hy : copyIndex3 pMem (j + 1) a ∉ Set.range (stepMap j M) := by
      rintro ⟨α, hα⟩
      simp only [stepMap] at hα
      split_ifs at hα with hAlphaAux5
      · obtain ⟨-, rfl⟩ := LayoutLemmas.layer_eq_of_index_eq (n := sc.n) pMem (by omega) (by omega) hα
        exact ha hAlphaAux5
      · exact absurd (LayoutLemmas.layer_eq_of_index_eq (n := sc.n) pMem (by omega) (by omega) hα).1 (by omega)
    have h1 := hPositionStep j hj a (stepMap j M) (hStepMapInjective j M hj) hpa hy
    rw [hUpdateEqInsert] at h1
    rw [Finset.sum_insert ha]
    linarith
  have hIteratedStepBound : ∀ j ≤ sc.n, F (stepMap 0 ∅) ≤ F (stepMap j ∅) + (j : ℝ) * ∑ α, stepCost α := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hStepSubsetBound j (by omega) Finset.univ
      have h3 : stepMap j Finset.univ = stepMap (j + 1) ∅ := by
        funext α
        simp [stepMap]
      rw [h3] at h2
      have h4 : ((j + 1 : ℕ) : ℝ) * ∑ α, stepCost α = (j : ℝ) * ∑ α, stepCost α + ∑ α, stepCost α := by
        push_cast
        ring
      rw [h4]
      linarith
  have hfin := hIteratedStepBound sc.n le_rfl
  have h0 : stepMap 0 ∅ = fun α => copyIndex3 pMem 0 α := by
    funext α
    simp [stepMap]
  have hn : stepMap sc.n ∅ = fun α => copyIndex3 pMem sc.n α := by
    funext α
    simp [stepMap]
  rw [h0, hn] at hfin
  rw [← Finset.mul_sum]
  exact hfin

end ZeroEstimates.Field.Quantitative2.LowerBound
