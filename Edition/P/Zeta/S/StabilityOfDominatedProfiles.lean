/- Reading edition
Transfers inverse power stability from a bounded profile to a pointwise smaller bounded
profile under the stated size and height restrictions.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.T.TopModulusToProfileStability
public import P.Zeta.C.CatZeroSplittingDistanceBound
public import P.Zeta.T.TopAndReducedModulusSizeParams
public import P.Zeta.R.RadixCoupledVariableConstruction
public import P.Zeta.P.PerturbedReductionDistanceBound
public import P.Zeta.C.CoupledSumGramLowerBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem profile_stability_of_le : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m r : ℕ) (a s : GaloisWeightFamily L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → GaloisWeightFamily.On2 E.g m a → GaloisWeightFamily.On2 E.g m s →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ τ j μ, a τ j μ ≤ s τ j μ) → E.liftStable m r (E.Z ^ k')⁻¹ s →
      E.liftStable m r (E.Z ^ k)⁻¹ a := by
  intro k
  obtain ⟨k₁, c₁, hStepOne⟩ := profile_stability_of_top_stability (L := L) k
  obtain ⟨k₂, c₂, hStepTwo⟩ := descent_of_two_gram_lower_bounds (L := L) 0 k₁
  obtain ⟨k₃, c₃, hStepThree⟩ := AdditiveCouplingBounds.coupled_sum_pairing_lower_bound (L := L) k₂
  obtain ⟨c₄, hFour⟩ := AdditiveCouplingBounds.dist_add_restrictedGather_combinedOutput_le (L := L) k₂
  obtain ⟨cFrame, hframe⟩ := AdditiveCouplingBounds.exists_coupled_residue_vectors (L := L)
  obtain ⟨c₆, hSix⟩ := AdditiveCouplingBounds.size_params_top (L := L)
  refine ⟨k₃, max c₁ (max c₂ (max c₃ (max c₄ (max cFrame c₆)))), ?_⟩
  intro E hE m r a s hm hmr hmn ha hs hr hle hLe
  have h₁ : E.withinBounds c₁ := hE.mono (le_max_left _ _)
  have h₂ : E.withinBounds c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have h₃ : E.withinBounds c₃ := hE.mono (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have h₄ : E.withinBounds c₄ := hE.mono ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _))
  have h₅ : E.withinBounds cFrame := hE.mono (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _))
  have h₆ : E.withinBounds c₆ := hE.mono (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _))
  refine hStepOne E h₁ m r a hm hmr hmn ha hr ?_
  intro hSetup
  obtain ⟨D, D₁, D₂, A₁, A₂, W, Ê, H₁, H₂, hU, hA₁, hA₂, hFirstResult, hSecondResult, hD, hDomainAux, hFrameW, hFrameE, hFrameHOne, hFrameHTwo, hShear,
    hFrameLast⟩ := hframe E h₅ m r a hm hmr hmn ha hr hSetup
  have hTop : E.SizeParams m s E.top := (hSix E h₆ m r s hm hmr hmn hs hr hSetup).1
  have hcard : (Fintype.card Unit : ℝ) ≤ E.Z ^ (0 : ℕ) := by simp
  exact hStepTwo E h₂ m r a (fun _ : Unit => s) (fun _ => E.top) (fun _ => D) Ê H₁ H₂ A₁ A₂
    (E.restrictedGather a (E.complementModulus E.υ) W ⊞₂ E.restrictedGather s E.top D) hcard hm hmr hmn ha hr (fun _ => hTop) hU hA₁ hA₂ hFirstResult hSecondResult
    (hFour E h₄ m r a s hm hmr hmn ha hs hr hSetup D W hDomainAux)
    (hStepThree E h₃ m r a s hm hmr hmn ha hs hr hle hLe hSetup D D₁ A₁ W hD hFrameW hA₁ hFrameHOne hShear)
    (hStepThree E h₃ m r a s hm hmr hmn ha hs hr hle hLe hSetup D D₂ A₂ W hD hFrameE hA₂ hFrameHTwo hFrameLast) hSetup

end ZetaTheory.ZeroDensityData2

end
