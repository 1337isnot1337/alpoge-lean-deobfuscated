/- Reading edition
Specializes earlier results to the algebraic closure of ℚ, deriving the strip property for
finitely generated extensions and assembling the main stated proposition.
-/

import P.AdditionalResults.M.ModPSpanWitnessesAndAnalyticLifts
import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules
import P.AdditionalResults.P.ProductSpanCoefficientExpansion
import P.AdditionalResults.R.ResidueReductionModPrimes
import P.AdditionalResults.Z.ZeroCharacteristicInputInstances

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.WeightedSpecialization
open Filter Submodule Set blockSubmodule
open DerivationHeights.Frame2 (primesAtTop upperThreshold residueImage2 Corresponds residueImageSpan)
open DerivationHeights.ModPReduction (boundedStrip ValuationFamily IntegralChangeOfBasis)
open Coordinates4 (Qbar)

theorem strip_of_fg_over_qbar {K : Type} [Field K] [Algebra Qbar K] (h : FinitelyGeneratedExtension Qbar K) : boundedStrip Qbar K :=
  have := charZero_of_algebra Qbar K
  ⟨h, reg2⟩

theorem main_assembly_over_qbar : UniformBounds2.WitnessGivesCriterion := by
  intro pow hHeightBound Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D hBaseInput tb coordForm interp gt
  obtain ⟨W, hW⟩ := DerivationHeights.ModPReduction.definingMatrixHeightBound_holds (k := Qbar)
  obtain ⟨m, m1, c, l, b, E, V, F, hApprox, hStdEnv, hEnvAux, -, hWeightedBound, hF, h⟩ := hHeightBound Ω R τ κ t y D hBaseInput tb coordForm interp gt W hW
  obtain ⟨r, ψ, li, rfl⟩ := right_independent_of_basis_change hApprox
  refine ⟨m, by omega, c, l, r, b, ψ, fun i => hWeightedBound _ (subset_span ⟨i, rfl⟩), fun n L _ _ _ _ ι hι => ?_⟩
  obtain ⟨M, hMSpec, hM, ev⟩ := h (Fin n) L ι hι
  have r1 := strip_of_fg_over_qbar hBaseInput
  obtain ⟨fL, -, -, -, ind, -⟩ := pow.2 Ω R coordForm.fg interp L (Fin n) ι hι
  have r2 : boundedStrip Qbar R := strip_of_fg_over_qbar (hBaseInput.trans coordForm.fg)
  have hQBarL : boundedStrip Qbar L := strip_of_fg_over_qbar (hBaseInput.trans fL)
  obtain ⟨e, hEMem, e0⟩ := (Submodule.ne_bot_iff E).1 hStdEnv
  have mem : ∏ i, ι i e ∈ span Ω (M : Set L) := by
    obtain ⟨hAdjointPairs, -, hLower, hSlopeBound⟩ := DerivationHeights.ModPReduction.reductionAxioms_holds W hW Ω L
    have fr : ∃ᶠ p in primesAtTop, p % m = 1 := primeDivisors m1
    obtain ⟨p, p1, ⟨⟨o⟩, -⟩, hTwoPowLe, hFourSmulMem, hQuinticRel, hQuinticImage⟩ := (fr.and_eventually (hAdjointPairs.and ((hLower _ (finite_singleton (∏ i, ι i e))).and
      ((hSlopeBound _ _ (fg_span (finite_singleton (∏ i, ι i e))) (fg_span_of_fg2 hMSpec)).1.and ((hW.mem R e).and ev))))).exists
    refine hFourSmulMem.2.2 ?_ (mem_span_singleton_self _)
    rw [hTwoPowLe.1, image_singleton, span_singleton_le_iff_mem]
    have := hQuinticImage p1 _ rfl (subset_span ⟨fun _ => e, fun _ => (hF p e).1 hEMem hQuinticRel, rfl⟩)
    refine span_mono ?_ this
    rintro a ⟨-, g, hgMem, rfl⟩
    exact ⟨g, subset_span hgMem, rfl⟩
  obtain ⟨a, hAMem, a0⟩ := change_support_weight_bound ψ ι (ind _ ψ li) (hEnvAux hEMem) e0 M (fun g hg => (hM g hg).2) mem
  exact ⟨a, (hM _ hAMem).1, a0⟩

end UniformBounds2.WeightedSpecialization
