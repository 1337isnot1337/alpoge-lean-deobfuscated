/- Reading edition
Proves that gathered elements from a jointly nondegenerate base sample form an admissible
pair and have disjoint support from the corresponding gathered copy sums under the
band-approximant hypothesis.
-/

module

public import P.Zeta.C.CopyFrameShiftedGatherDefinitions
public import P.Zeta.C.ConfigurationDepthProfileBounds
public import P.Zeta.C.ConfigurationSizeParameterChecks

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.CopyFrameShift.SuperadditivityInputs
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ZetaTheory.ZeroDensityData2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem base_pair_mem_and_disjoint_copies (hH : Quantitative2.BandApproximantExists L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ F : E.CopyFrame, (F.M : ℝ) ≤ E.Z ^ κ → ∀ X₀ : SampleDomain → ResidueVector E.w.D F.q,
      Uniform2 (fun ω => (X₀ ω, fun k => F.coords3 k ω)) →
      (E.ℛ.evalOrZero F.y F.q X₀, E.ℛ.evalOrZero F.fixedSiteWeight F.q X₀) ∈ gatheredPairSet E.ℛ E.g ∧
        IsSeparatedSupport E.w.toExt {E.ℛ.evalOrZero F.y F.q X₀, E.ℛ.evalOrZero F.fixedSiteWeight F.q X₀} {F.cutAtSix, shiftCopiesGather F} := by
  intro κ
  obtain ⟨c2, h2⟩ := Moduli.sizeParams_of_admissible_le_top (L := L)
  obtain ⟨thirdBound, h3⟩ := ZetaTheory.ZeroDensityData2.exists_const_size_conditions (L := L)
  refine ⟨max c2 thirdBound, fun E hE F _ X₀ hU => ?_⟩
  have hEWithinSecondBound : E.withinBounds c2 := hE.mono (le_max_left _ _)
  have hEWithinThirdBound : E.withinBounds thirdBound := hE.mono (le_max_right _ _)
  have hWordPolynomialQ : E.SizeParams F.m F.fixedSiteWeight F.q := (h3 E hEWithinThirdBound F).1 F.fixedSiteWeight (by simp) F.q (by simp)
  have hy₁ : E.SizeParams F.m F.y F.q₁ := h2 E hEWithinSecondBound F.m 0 F.q F.q₁ F.y F.sizeParams_lower_profile F.admissible_second_modulus F.second_modulus_le_top
  have hs₁ : E.SizeParams F.m F.s F.q₁ := h2 E hEWithinSecondBound F.m 0 F.q F.q₁ F.s F.sizeParams_upper_profile F.admissible_second_modulus F.second_modulus_le_top
  obtain ⟨hX, hXs, -⟩ := (nondegenerate_pair_iff (E := X₀) (E' := fun ω k => F.coords3 k ω)).1 hU
  obtain ⟨hEachNondegenerate, -⟩ := (nondegenerate_family_iff (E := F.coords3)).1 hXs
  have hSizeImpliesShiftChain : ∀ {a : GaloisWeightFamily L} {q : ℕ}, E.SizeParams F.m a q → ShiftChainCondition E.w E.sc E.depth6 E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.width_params_exist, E.hAdmit, h.2.2.2.1⟩
  have hfix : ∀ a : GaloisWeightFamily L, E.SizeParams F.m a F.q₁ →
      Invariant2 (fun ω j => F.coords3 j ω) (coneSum Finset.univ fun j => E.ℛ.evalOrZero a F.q₁ (F.coords3 j)) := fun a ha =>
    RealizationSystem.fixed_by_stabilizer_finset_box_sum4 hXs _ (fun j => E.ℛ.outputNode (F.coords3 j) (hSizeImpliesShiftChain ha) ha.2.2.2.2 (hEachNondegenerate j))
      (fun j => E.ℛ.fix (F.coords3 j) (hSizeImpliesShiftChain ha) ha.2.2.2.2 (hEachNondegenerate j))
  refine ⟨⟨F.m, F.q, inferInstance, F.y, F.fixedSiteWeight, X₀, F.hOneLeM6, F.m_le_n, F.sizeParams_lower_profile.2.2.2.1, hWordPolynomialQ.2.2.2.1, F.adm, hX,
    rfl⟩, ?_⟩
  refine ImportedHeightTransferSite.fixedByStabilizer_pair_relation hU ?_ ?_
  · intro y hy
    rcases hy with rfl | hy
    · exact E.ℛ.fix X₀ (hSizeImpliesShiftChain F.sizeParams_lower_profile) F.adm hX
    · rw [Set.mem_singleton_iff.1 hy]; exact E.ℛ.fix X₀ (hSizeImpliesShiftChain hWordPolynomialQ) F.adm hX
  · intro z hz
    rcases hz with rfl | hz
    · exact hfix F.y hy₁
    · rw [Set.mem_singleton_iff.1 hz]; exact hfix F.s hs₁

end ZetaTheory.ZeroDensityData2.CopyFrameShift.SuperadditivityInputs

end
