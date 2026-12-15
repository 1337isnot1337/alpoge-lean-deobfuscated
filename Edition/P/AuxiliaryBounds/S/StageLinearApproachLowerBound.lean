/- Reading edition
Combines an adapted path distance identity with a linear approach map and an equivalent
coefficient map to lower-bound the stage bilinear form on shifted mixtures up to explicit
error terms.
-/

module
public import P.AuxiliaryBounds.A.AdaptedPathMassDefectOverField
public import P.AuxiliaryBounds.B.BusemannAdditivityForSplitVectors
public import P.AuxiliaryBounds.N.NuDistanceInterpolationBounds
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
public import P.AuxiliaryBounds.P.PolarOutputClosureAndIsometry
import P.AuxiliaryBounds.E.EquivariantStageFactorsOnBasicFiltrations
import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
import P.Auxiliary.O.OrthogonalOppositePairsInConeMetrics
import P.Auxiliary.F.FiltrationPairingAndOpposites
import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem stage_bilinear_lower_bound_linear_approach {h : LocalExpansionData L} (hI : AdaptedPathDistanceIdentity h) (p : Place2 L) {Γ Alpha2 Beta2 Gamma2 Delta2 Epsilon : Type} [Fintype Γ] [AddCommGroup Γ]
    [Fintype Alpha2] [Fintype Beta2] [Fintype Gamma2] [Fintype Delta2] [Fintype Epsilon]
    (m : (SampleDomain → Γ) → h.W.M.F) (hm : EquivariantPolarFamily m) {s : ℝ≥0} (hle : Le m fun E => s • partitionValue h.W E)
    (hmp : ∀ E, Uniform2 E → InAdaptedPathRange h (m E)) (embed10 : (SampleDomain → Γ) → h.W.M.F) (hEqv : Eqv embed10)
    (hMapPolar : ∀ E, Uniform2 E → InFixedPolar (embed10 E))
    (Z : SampleDomain → Γ) (G : SampleDomain → Alpha2) (Y₀ : SampleDomain → Beta2) (U : SampleDomain → Gamma2) (values4 : SampleDomain → Delta2) (W : SampleDomain → Epsilon)
    (hZGYNondeg : Uniform2 (pair2 Z (pair2 G Y₀))) (hZU : Uniform2 (pair2 Z (pair2 U (pair2 values4 W)))) (hUDeterminedByG : determinedBy U G)
    (hDetermined16 : determinedBy values4 (pair2 G Y₀)) (hW : determinedBy W (pair2 G Y₀))
    {eU2 e₀ eA2 eB2 eG2 : h.W.M.F} (heU : Invariant2 U eU2) (he₀ : Invariant2 (pair2 U values4) e₀) (hFixedA : Invariant2 values4 eA2)
    (hFixedB4 : Invariant2 (pair2 values4 W) eB2) (hFixedG : Invariant2 G eG2) (hPolarU : InFixedPolar eU2) (hPolarZero2 : InFixedPolar e₀)
    (hPolarA : InFixedPolar eA2) (hPolarB2 : InFixedPolar eB2) (hPolarG : InFixedPolar eG2)
    (κ : Gamma2 × Delta2 → Γ) (κ' : Alpha2 → Γ) (σ : RenamingGroup) (hRenameZ4 : rename2 σ Z = Z) (hRenameU2 : rename2 σ U = U) (hSigmaW2 : rename2 σ W = W)
    (hSigmaA : σ • eA2 = eB2) {η γ₁ γ₂ o o' ϱ : ℝ}
    (hη : dist ((h.stageFactor p).nu2 (eU2 ⊞₂ eA2)) ((h.stageFactor p).nu2 (e₀ ⊞₂ eA2)) ≤ η)
    (hGammaOneLe : γ₁ ≤ pairing2 (embed10 fun ω => Z ω + κ (U ω, values4 ω)) ((e₀ ⊞₂ eA2) ⊞₂ m Z))
    (ho : dist (embed10 (rename2 σ fun ω => Z ω + κ (U ω, values4 ω)) ⊞₂ partitionValue h.W W)
      (embed10 (fun ω => Z ω + κ (U ω, values4 ω)) ⊞₂ partitionValue h.W W) ≤ o)
    (ho' : dist eB2 eG2 ≤ o') (hGramLower6 : ∀ B : SignedDigitExpansion, B.Is W → -γ₂ ≤ pairing2 eB2 (B.neg2 h.W))
    (hGammaLe10 : norm2 ((eU2 ⊞₂ eB2) ⊞₂ m Z) ≤ ϱ) :
    γ₁ - γ₂ - norm2 (embed10 fun ω => Z ω + κ (U ω, values4 ω)) * (η + o') - o * ϱ ≤
      (h.stageFactor p).b (embed10 fun ω => Z ω + κ (U ω, values4 ω))
        ((h.stageFactor p).nu2 (m (fun ω => Z ω + κ' (G ω)) ⊞₂ ((eU2 ⊞₂ eG2) ⊞₂ s • partitionValue h.W G))) := by
  classical
  haveI : h.W.IsDense := h.isDense
  have hPolarU : eU2.mean2 = 0 := hPolarU.mean2
  have hPolarZero2 : e₀.mean2 = 0 := hPolarZero2.mean2
  have hPolarA : eA2.mean2 = 0 := hPolarA.mean2
  have hPolarB2 : eB2.mean2 = 0 := hPolarB2.mean2
  have hPolarG : eG2.mean2 = 0 := hPolarG.mean2
  obtain ⟨hZNondeg, hUYWNondeg, hZUYWIndep⟩ := nondegenerate_pair_iff.1 hZU
  obtain ⟨-, hGYNondeg, hZGYIndep⟩ := nondegenerate_pair_iff.1 hZGYNondeg
  obtain ⟨hFirst, -, -⟩ := nondegenerate_pair_iff.1 hGYNondeg
  have hUFDetermined : determinedBy (pair2 U values4) (pair2 U (pair2 values4 W)) := fun ω ω' hh => by
    simp only [Prod.mk.injEq] at hh ⊢; exact ⟨hh.1, hh.2.1⟩
  have hZUYIndep : Indep Z (pair2 U values4) := hZUYWIndep.mono (Locality.factors_through_self Z) hUFDetermined
  have hZGIndep : Indep Z G := hZGYIndep.mono (Locality.factors_through_self Z) (Locality.fst_factors_through_pair G Y₀)
  obtain ⟨-, hYW, hUYWIndep⟩ := nondegenerate_pair_iff.1 hUYWNondeg
  obtain ⟨-, -, hYWIndep⟩ := nondegenerate_pair_iff.1 hYW
  have hUYPairIndepW : Indep (pair2 U values4) W := (Indep.box_assoc2 hUYWIndep hYWIndep).1
  have hfr : determinedBy (pair2 (pair2 U values4) W) (pair2 U (pair2 values4 W)) := fun ω ω' hh => by
    simp only [Prod.mk.injEq] at hh ⊢; exact ⟨⟨hh.1, hh.2.1⟩, hh.2.2⟩
  have hZIndepUYPairW : Indep Z (pair2 (pair2 U values4) W) := hZUYWIndep.mono (Locality.factors_through_self Z) hfr
  have hZUYPairIndepW : Indep (pair2 Z (pair2 U values4)) W := (Indep.box_assoc2 hZIndepUYPairW hUYPairIndepW).1
  obtain ⟨-, hWNondeg, -⟩ := nondegenerate_pair_iff.1 hYW
  have hWIndepZUY : Indep W (pair2 Z (pair2 U values4)) := hZUYPairIndepW.symm
  have hDetByGY : determinedBy (pair2 U values4) (pair2 G Y₀) := fun ω ω' hh => by
    simp only [Prod.mk.injEq] at hh ⊢
    exact ⟨hUDeterminedByG ω ω' hh.1, hDetermined16 ω ω' (by simp [hh.1, hh.2])⟩
  let f : Alpha2 × Beta2 → Γ := fun c => if hc : ∃ ω, (G ω, Y₀ ω) = c then κ (U hc.choose, values4 hc.choose) else 0
  have hf : ∀ ω, κ (U ω, values4 ω) = f (G ω, Y₀ ω) := by
    intro ω
    have hc : ∃ ω', (G ω', Y₀ ω') = (G ω, Y₀ ω) := ⟨ω, rfl⟩
    dsimp only [f]
    rw [dif_pos hc]
    exact (congrArg κ (hDetByGY _ _ hc.choose_spec)).symm
  have hShearPairSpec := Indep.shearMatrix hZNondeg hZGYIndep (fun c => Equiv.addRight (f c))
  have hShearEq : (fun ω => Equiv.addRight (f (G ω, Y₀ ω)) (Z ω)) = (fun ω => Z ω + κ (U ω, values4 ω)) := by
    funext ω; simp [hf ω]
  rw [hShearEq] at hShearPairSpec
  obtain ⟨hShearNondeg, hShearPairIndep⟩ := hShearPairSpec
  have hShearIndepG : Indep (fun ω => Z ω + κ (U ω, values4 ω)) G := hShearPairIndep.mono (Locality.factors_through_self (fun ω => Z ω + κ (U ω, values4 ω))) (Locality.fst_factors_through_pair G Y₀)
  have hShearPrimeSpec := Indep.shearMatrix hZNondeg hZGIndep (fun c => Equiv.addRight (κ' c))
  obtain ⟨hShearFirst, hShearSecond⟩ := hShearPrimeSpec
  have hClosed : InFixedPolar (embed10 (fun ω => Z ω + κ (U ω, values4 ω))) := hMapPolar (fun ω => Z ω + κ (U ω, values4 ω)) hShearNondeg
  have hy0 : (embed10 (fun ω => Z ω + κ (U ω, values4 ω))).mean2 = 0 := hClosed.mean2
  have hShearImageFixed : Invariant2 (fun ω => Z ω + κ (U ω, values4 ω)) (embed10 (fun ω => Z ω + κ (U ω, values4 ω))) := hEqv.perm_apply_eq_of_fixes_torsion hShearNondeg
  have hMoment : InAdaptedPathRange h (m Z) := hmp Z hZNondeg
  have hMomentZero : (m Z).mean2 = 0 := hMoment.first_moment_eq_zero2
  have hPolarMZ : InFixedPolar (m Z) := hMoment.outputNode
  have hFixedZ : Invariant2 Z (m Z) := hm.eqv.perm_apply_eq_of_fixes_torsion hZNondeg
  have hDep : determinedBy (fun ω => Z ω + κ (U ω, values4 ω)) (pair2 Z (pair2 U values4)) := fun ω ω' hh => by
    simp only [Prod.mk.injEq] at hh; simp [hh.1, hh.2.1, hh.2.2]
  have hvol : ∀ u0 : h.W.M.F, (h.stageFactor p).volume3 ((h.stageFactor p).nu2 u0) = 0 := fun u0 => ((h.stageFactor p).center_properties u0 u0).2.1
  have hGramLe : ∀ a u0 : h.W.M.F, a.mean2 = 0 → u0.mean2 = 0 → pairing2 a u0 ≤ (h.stageFactor p).b a ((h.stageFactor p).nu2 u0) := fun a u0 ha hp => by
    have := ((h.stageFactor p).inner_le_busemann a u0).1; rwa [centered_of_first_moment_zero ha, centered_of_first_moment_zero hp] at this
  have hMomentAdd : ∀ a b : h.W.M.F, (a ⊞₂ b).mean2 = a.mean2 + b.mean2 := fun a b => Filtration2.degree_box a b
  have hLiftedBoxZMomentZero : ((e₀ ⊞₂ eA2) ⊞₂ m Z).mean2 = 0 := by simp only [hMomentAdd, hMomentAdd, hPolarZero2, hPolarA, hMomentZero, add_zero, zero_add]
  have c1 : γ₁ ≤ (h.stageFactor p).b (embed10 (fun ω => Z ω + κ (U ω, values4 ω))) ((h.stageFactor p).nu2 ((e₀ ⊞₂ eA2) ⊞₂ m Z)) := hGammaOneLe.trans (hGramLe _ _ hy0 hLiftedBoxZMomentZero)
  have hp0 : (eU2 ⊞₂ eA2).mean2 = 0 := by simp only [hMomentAdd, hPolarU, hPolarA, add_zero, zero_add]
  have hBaseLiftedMomentZero : (e₀ ⊞₂ eA2).mean2 = 0 := by simp only [hMomentAdd, hPolarZero2, hPolarA, add_zero, zero_add]
  have hpf : Invariant2 (pair2 U values4) (eU2 ⊞₂ eA2) :=
    (stabilizer_fixed_closed_subcone _).1.box _ (heU.mono (Locality.fst_factors_through_pair U values4)) _ (hFixedA.mono (Locality.snd_factors_through_pair U values4))
  have hBaseLiftedFixedByUY : Invariant2 (pair2 U values4) (e₀ ⊞₂ eA2) :=
    (stabilizer_fixed_closed_subcone _).1.box _ he₀ _ (hFixedA.mono (Locality.snd_factors_through_pair U values4))
  obtain ⟨hMomentFirst, hpz, hMomentThird⟩ := hMoment
  have hDefectZero : sectionMassDefect (h.stageFactor p) (m Z) (eU2 ⊞₂ eA2) = 0 := by
    rw [← hMomentThird]; exact pairing_eq_zero_of_indep hI p hZUYIndep hpz (hMomentThird ▸ hFixedZ) hpf hp0
  have hDefectZeroE0 : sectionMassDefect (h.stageFactor p) (m Z) (e₀ ⊞₂ eA2) = 0 := by
    rw [← hMomentThird]; exact pairing_eq_zero_of_indep hI p hZUYIndep hpz (hMomentThird ▸ hFixedZ) hBaseLiftedFixedByUY hBaseLiftedMomentZero
  have c2 : dist ((h.stageFactor p).nu2 ((eU2 ⊞₂ eA2) ⊞₂ m Z)) ((h.stageFactor p).nu2 ((e₀ ⊞₂ eA2) ⊞₂ m Z)) ≤ η :=
    (nu_dist_add_le (h.stageFactor p) hp0 hBaseLiftedMomentZero hMomentZero hDefectZero hDefectZeroE0).trans hη
  have hLowerBound : γ₁ - norm2 (embed10 (fun ω => Z ω + κ (U ω, values4 ω))) * η ≤ (h.stageFactor p).b (embed10 (fun ω => Z ω + κ (U ω, values4 ω))) ((h.stageFactor p).nu2 ((eU2 ⊞₂ eA2) ⊞₂ m Z)) := by
    have hh := abs_pairing_sub_le_dist_right (h.stageFactor p) hy0 (hvol ((eU2 ⊞₂ eA2) ⊞₂ m Z)) (hvol ((e₀ ⊞₂ eA2) ⊞₂ m Z))
    have hn : 0 ≤ norm2 (embed10 (fun ω => Z ω + κ (U ω, values4 ω))) := normOf_nonneg (embed10 (fun ω => Z ω + κ (U ω, values4 ω)))
    have := mul_le_mul_of_nonneg_left c2 hn
    linarith [abs_le.1 hh]
  obtain ⟨B, hWMem, hBSpec⟩ := hWNondeg.exists_representative_of_blocks hWIndepZUY
  have hTopEq : B.top h.W = partitionValue h.W W := SignedDigitExpansion.Is.top (W := h.W) hWMem
  have hOpposite : Filtration2.IsOpposite (B.top h.W) (B.neg2 h.W) := SignedDigitExpansion.of_equiv2 (W := h.W) B
  have hsum : B.top h.W ⊞₂ B.neg2 h.W = 0 := hOpposite
  have hsum' : B.neg2 h.W ⊞₂ B.top h.W = 0 := by rw [box_comm]; exact hsum
  have hTopMoment : InAdaptedPathRange h (B.top h.W) := hTopEq ▸ partition_element_output hWMem.compare_of_coordinate_dependence
  have hNegMoment : InAdaptedPathRange h (B.neg2 h.W) := block_neg_output B
  have hTopMomentZero : (B.top h.W).mean2 = 0 := hTopMoment.first_moment_eq_zero2
  have hNegMomentZero : (B.neg2 h.W).mean2 = 0 := hNegMoment.first_moment_eq_zero2
  have hOutput := SignedDigitExpansion.outputNode (W := h.W) B
  have hon := SignedDigitExpansion.on_top (W := h.W) B
  have hoff : ∀ u0 : h.W.M.F, Invariant2 (pair2 Z (pair2 U values4)) u0 → B.IsAdapted h.W u0 := fun u0 hp => Invariant2.agreeOff (W := h.W) hp hBSpec
  have hOff : B.IsAdapted h.W (embed10 (fun ω => Z ω + κ (U ω, values4 ω))) := hoff (embed10 (fun ω => Z ω + κ (U ω, values4 ω))) (hShearImageFixed.mono hDep)
  have hyk := cancellation_and_gram_of_adapted hOpposite ⟨hOutput.1, hon.1⟩ ⟨hOutput.2, hon.2⟩ hOff
  set pt := (eU2 ⊞₂ eA2) ⊞₂ m Z with hPtDef
  have hPtFixedByZUY : Invariant2 (pair2 Z (pair2 U values4)) pt :=
    (stabilizer_fixed_closed_subcone _).1.box _ (hpf.mono (Locality.snd_factors_through_pair Z (pair2 U values4))) _
      (hFixedZ.mono (Locality.fst_factors_through_pair Z (pair2 U values4)))
  have hPtMomentZero : pt.mean2 = 0 := by simp only [hPtDef, hMomentAdd, hPolarU, hPolarA, hMomentZero, add_zero, zero_add]
  have hPtCancellationAndGram := cancellation_and_gram_of_adapted hOpposite ⟨hOutput.1, hon.1⟩ ⟨hOutput.2, hon.2⟩ (hoff pt hPtFixedByZUY)
  have d1 : (h.stageFactor p).b (embed10 (fun ω => Z ω + κ (U ω, values4 ω))) ((h.stageFactor p).nu2 pt) + (h.stageFactor p).b (B.top h.W) ((h.stageFactor p).nu2 pt) ≤ (h.stageFactor p).b ((embed10 (fun ω => Z ω + κ (U ω, values4 ω))) ⊞₂ B.top h.W) ((h.stageFactor p).nu2 pt) :=
    busemann_add_le_of_split (h.stageFactor p) hy0 hTopMomentZero hNegMomentZero hsum (hTopMoment.dist_nu_smul hI p hNegMoment)
      (by rw [inner_comm, hyk.2.1, inner_comm, hyk.2.2]; ring) (hvol pt)
  have d2 : 0 ≤ (h.stageFactor p).b (B.top h.W) ((h.stageFactor p).nu2 pt) := by
    have := hGramLe _ _ hTopMomentZero hPtMomentZero; rwa [hPtCancellationAndGram.2.1] at this
  have hLowerBoundTop : γ₁ - norm2 (embed10 (fun ω => Z ω + κ (U ω, values4 ω))) * η ≤ (h.stageFactor p).b ((embed10 (fun ω => Z ω + κ (U ω, values4 ω))) ⊞₂ B.top h.W) ((h.stageFactor p).nu2 pt) := by linarith
  set newPoint := (eU2 ⊞₂ eB2) ⊞₂ m Z with hNewPointDef
  have hSigmaPtEq : σ • pt = newPoint := by
    rw [hPtDef, hNewPointDef, smul_box2, smul_box2, heU σ hRenameU2, hSigmaA, hFixedZ σ hRenameZ4]
  have hSmulBox : σ • ((embed10 (fun ω => Z ω + κ (U ω, values4 ω))) ⊞₂ B.top h.W) = embed10 (rename2 σ (fun ω => Z ω + κ (U ω, values4 ω))) ⊞₂ B.top h.W := by
    rw [smul_box2, hEqv σ (fun ω => Z ω + κ (U ω, values4 ω)) hShearNondeg, hTopEq, smul_partitionElement (W := h.W) σ hWMem.compare_of_coordinate_dependence, hSigmaW2]
  have hLowerBoundPerm : γ₁ - norm2 (embed10 (fun ω => Z ω + κ (U ω, values4 ω))) * η ≤ (h.stageFactor p).b (embed10 (rename2 σ (fun ω => Z ω + κ (U ω, values4 ω))) ⊞₂ B.top h.W) ((h.stageFactor p).nu2 newPoint) := by
    have h1 := StageEquivariance.nu_action h p σ pt
    have h2 := StageEquivariance.pairing_action_invariant h p σ ((embed10 (fun ω => Z ω + κ (U ω, values4 ω))) ⊞₂ B.top h.W) ((h.stageFactor p).nu2 pt)
    rw [← EquivariantModel.smul_eq_actOn] at h1
    rw [← EquivariantModel.smul_eq_actOn, ← h1] at h2
    rw [hSigmaPtEq] at h2
    rw [hSmulBox] at h2
    rw [h2]; exact hLowerBoundTop
  have hNewPointMomentZero : newPoint.mean2 = 0 := by simp only [hNewPointDef, hMomentAdd, hMomentAdd, hPolarU, hPolarB2, hMomentZero, add_zero, zero_add]
  have hRenameMomentZero : (embed10 (rename2 σ (fun ω => Z ω + κ (U ω, values4 ω)))).mean2 = 0 := (hMapPolar _ (hShearNondeg.rename2 σ)).mean2
  have hLowerBoundDist : γ₁ - norm2 (embed10 (fun ω => Z ω + κ (U ω, values4 ω))) * η - o * ϱ ≤ (h.stageFactor p).b ((embed10 (fun ω => Z ω + κ (U ω, values4 ω))) ⊞₂ B.top h.W) ((h.stageFactor p).nu2 newPoint) := by
    have hh := abs_pairing_sub_le_dist_left (h.stageFactor p) (y := embed10 (rename2 σ (fun ω => Z ω + κ (U ω, values4 ω))) ⊞₂ B.top h.W) (y' := (embed10 (fun ω => Z ω + κ (U ω, values4 ω))) ⊞₂ B.top h.W) (by simp only [hMomentAdd, hRenameMomentZero, hTopMomentZero, add_zero, zero_add]) (by simp only [hMomentAdd, hy0, hTopMomentZero, add_zero, zero_add]) (hvol newPoint)
    have hd : dist ((h.stageFactor p).nu2 newPoint) ImportedChain.o = norm2 newPoint := by rw [(h.stageFactor p).dist_center_origin, centered_of_first_moment_zero hNewPointMomentZero]
    have hONonneg : 0 ≤ o := dist_nonneg.trans ho
    have hdist : dist (embed10 (rename2 σ (fun ω => Z ω + κ (U ω, values4 ω))) ⊞₂ B.top h.W) ((embed10 (fun ω => Z ω + κ (U ω, values4 ω))) ⊞₂ B.top h.W) ≤ o := by rw [hTopEq]; exact ho
    have := mul_le_mul hdist (hd ▸ hGammaLe10) dist_nonneg hONonneg
    linarith [abs_le.1 hh]
  have hOrthZ : MetricCone.Orthogonal2 (B.top h.W) (B.neg2 h.W) (embed10 (fun ω => Z ω + κ (U ω, values4 ω))) := (Filtration2.IsOpposite.compatible_iff_params_ok hOpposite).1 (SignedDigitExpansion.cancelsOnSteps_of_adapted (W := h.W) hOff)
  have hOrthBox : MetricCone.Orthogonal2 (B.top h.W) (B.neg2 h.W) ((embed10 (fun ω => Z ω + κ (U ω, values4 ω))) ⊞₂ B.top h.W) := MetricCone.Orthogonal2.box hsum hOrthZ (MetricCone.compatible_self_of_box_eq_zero hsum)
  have hkx := (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero hOpposite ((embed10 (fun ω => Z ω + κ (U ω, values4 ω))) ⊞₂ B.top h.W)).1 ((Filtration2.IsOpposite.compatible_iff_params_ok hOpposite).2 hOrthBox)
  have g1 : (h.stageFactor p).b ((embed10 (fun ω => Z ω + κ (U ω, values4 ω))) ⊞₂ B.top h.W) ((h.stageFactor p).nu2 newPoint) + (h.stageFactor p).b (B.neg2 h.W) ((h.stageFactor p).nu2 newPoint) ≤ (h.stageFactor p).b (embed10 (fun ω => Z ω + κ (U ω, values4 ω))) ((h.stageFactor p).nu2 newPoint) := by
    have hh := busemann_add_le_of_split (h.stageFactor p) (x := (embed10 (fun ω => Z ω + κ (U ω, values4 ω))) ⊞₂ B.top h.W) (by simp only [hMomentAdd, hy0, hTopMomentZero, add_zero, zero_add]) hNegMomentZero hTopMomentZero hsum' (hNegMoment.dist_nu_smul hI p hTopMoment)
      (by linarith) (hvol newPoint)
    rwa [MetricCone.Orthogonal2.field_point_ext_of_base_change hsum hOrthZ] at hh
  have hFixedLift : ∀ u0 : h.W.M.F, Invariant2 U u0 → Invariant2 (pair2 Z (pair2 U values4)) u0 := fun u0 hp =>
    hp.mono (fun ω ω' hh => Locality.fst_factors_through_pair U values4 ω ω' (Locality.snd_factors_through_pair Z (pair2 U values4) ω ω' hh))
  have hCoordCancellationAndGram := cancellation_and_gram_of_adapted hOpposite ⟨hOutput.1, hon.1⟩ ⟨hOutput.2, hon.2⟩ (hoff eU2 (hFixedLift eU2 heU))
  have hCancellationAndGram := cancellation_and_gram_of_adapted hOpposite ⟨hOutput.1, hon.1⟩ ⟨hOutput.2, hon.2⟩
    (hoff (m Z) (hFixedZ.mono (Locality.fst_factors_through_pair Z (pair2 U values4))))
  have g2 : -γ₂ ≤ (h.stageFactor p).b (B.neg2 h.W) ((h.stageFactor p).nu2 newPoint) := by
    have h1 := hGramLe _ _ hNegMomentZero hNewPointMomentZero
    have h2 := inner_box_left_of_compatible (B.neg2 h.W) (eU2 ⊞₂ eB2) (m Z)
    have h3 := inner_box_left_of_compatible (B.neg2 h.W) eU2 eB2
    have h4 := hGramLower6 B hWMem
    rw [inner_comm] at h4
    rw [hCoordCancellationAndGram.2.2] at h3; rw [hCancellationAndGram.2.2] at h2
    linarith
  have hLowerGammaTwo : γ₁ - γ₂ - norm2 (embed10 (fun ω => Z ω + κ (U ω, values4 ω))) * η - o * ϱ ≤ (h.stageFactor p).b (embed10 (fun ω => Z ω + κ (U ω, values4 ω))) ((h.stageFactor p).nu2 newPoint) := by linarith
  set oppositePoint := (eU2 ⊞₂ eG2) ⊞₂ m Z with hPtOppDef
  have hOppositePointMomentZero : oppositePoint.mean2 = 0 := by simp only [hPtOppDef, hMomentAdd, hMomentAdd, hPolarU, hPolarG, hMomentZero, add_zero, zero_add]
  have hLowerEta : γ₁ - γ₂ - norm2 (embed10 (fun ω => Z ω + κ (U ω, values4 ω))) * (η + o') - o * ϱ ≤ (h.stageFactor p).b (embed10 (fun ω => Z ω + κ (U ω, values4 ω))) ((h.stageFactor p).nu2 oppositePoint) := by
    have hh := abs_pairing_sub_le_dist_right (h.stageFactor p) hy0 (hvol newPoint) (hvol oppositePoint)
    have hν : dist ((h.stageFactor p).nu2 newPoint) ((h.stageFactor p).nu2 oppositePoint) ≤ dist newPoint oppositePoint := by
      have := ((h.stageFactor p).center_properties newPoint oppositePoint).1; rwa [centered_of_first_moment_zero hNewPointMomentZero, centered_of_first_moment_zero hOppositePointMomentZero] at this
    have hd : dist newPoint oppositePoint ≤ o' := by
      have h1 := dist_box_eq_of_compatible (eU2 ⊞₂ eB2) (m Z) (eU2 ⊞₂ eG2) (m Z)
      have h2 := dist_box_eq_of_compatible eU2 eB2 eU2 eG2
      simp only [dist_self] at h1 h2
      linarith
    have := mul_le_mul_of_nonneg_left (hν.trans hd) (normOf_nonneg (embed10 (fun ω => Z ω + κ (U ω, values4 ω))))
    linarith [abs_le.1 hh]
  obtain ⟨B', hBPrimeRepresentsG, hBPrimeBlocks⟩ := hFirst.exists_representative_of_blocks hZGIndep.symm
  have hTopEqG : B'.top h.W = partitionValue h.W G := SignedDigitExpansion.Is.top (W := h.W) hBPrimeRepresentsG
  have hOppositeB : Filtration2.IsOpposite (B'.top h.W) (B'.neg2 h.W) := SignedDigitExpansion.of_equiv2 (W := h.W) B'
  have hSmulSumZero : s • B'.top h.W ⊞₂ s • B'.neg2 h.W = 0 := MetricCone.smul_box_eq_zero hOppositeB s
  have hTopMomentB : InAdaptedPathRange h (B'.top h.W) := hTopEqG ▸ partition_element_output hBPrimeRepresentsG.compare_of_coordinate_dependence
  have hNegMomentB : InAdaptedPathRange h (B'.neg2 h.W) := block_neg_output B'
  have ha : Invariant2 G (eU2 ⊞₂ eG2) := (stabilizer_fixed_closed_subcone _).1.box _ (heU.mono hUDeterminedByG) _ hFixedG
  have hpa : MetricCone.Orthogonal2 (B'.top h.W) (B'.neg2 h.W) (eU2 ⊞₂ eG2) :=
    (Filtration2.IsOpposite.compatible_iff_params_ok hOppositeB).1 (SignedDigitExpansion.cancelsOnSteps_of_on (W := h.W) (Invariant2.on ha (le_of_eq (Eq.symm hBPrimeRepresentsG))))
  have hOrthMZ : MetricCone.Orthogonal2 (B'.top h.W) (B'.neg2 h.W) (m Z) :=
    (Filtration2.IsOpposite.compatible_iff_params_ok hOppositeB).1 (SignedDigitExpansion.cancelsOnSteps_of_adapted (W := h.W) (Invariant2.agreeOff (W := h.W) hFixedZ hBPrimeBlocks))
  have hOppositePointRelation := (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero hOppositeB oppositePoint).1 ((Filtration2.IsOpposite.compatible_iff_params_ok hOppositeB).2 (MetricCone.Orthogonal2.box hOppositeB hpa hOrthMZ))
  have hBilinZero := busemann_add_gram_le (h.stageFactor p) hOppositePointMomentZero (by rw [Filtration2.degree_smul, hTopMomentB.first_moment_eq_zero2, mul_zero])
    (by rw [Filtration2.degree_smul, hNegMomentB.first_moment_eq_zero2, mul_zero]) hy0 hSmulSumZero
    ((hTopMomentB.smul s).dist_nu_smul hI p (hNegMomentB.smul s))
    (by rw [inner_smul_right2, inner_smul_right2, ← mul_add, hOppositePointRelation, mul_zero])
  have hGramZero : pairing2 (embed10 (fun ω => Z ω + κ (U ω, values4 ω))) (s • B'.top h.W) = 0 := by
    rw [inner_smul_right2, hTopEqG, gram_eq_zero_of_indep hShearIndepG hClosed hShearImageFixed (partitionElement_fixedByStabilizer (W := h.W) hBPrimeRepresentsG.compare_of_coordinate_dependence), mul_zero]
  have hc : Invariant2 G (s • partitionValue h.W G) := (stabilizer_fixed_closed_subcone _).1.smul s _ (partitionElement_fixedByStabilizer (W := h.W) hBPrimeRepresentsG.compare_of_coordinate_dependence)
  have hShearPrimeNondeg : Uniform2 (fun ω => Z ω + κ' (G ω)) := hShearFirst
  have hShearPrimeIndepG : Indep (fun ω => Z ω + κ' (G ω)) G := hShearSecond
  have hShearPrimeMomentZero : (m fun ω => Z ω + κ' (G ω)).mean2 = 0 := (hmp _ hShearPrimeNondeg).first_moment_eq_zero2
  have e1 : oppositePoint ⊞₂ s • partitionValue h.W G = m (fun ω => Z ω + κ' (G ω)) ⊞₂ ((eU2 ⊞₂ eG2) ⊞₂ s • partitionValue h.W G) := by
    have n1 := (dist_box_and_assoc_of_indep hZGIndep hPolarMZ hFixedZ ha hc).2
    have hDistBox := (dist_box_and_assoc_of_indep hZGIndep hPolarMZ hFixedZ hc ha).2
    have hDistBoxAux := (dist_box_and_assoc_of_indep hShearPrimeIndepG (hmp _ hShearPrimeNondeg).outputNode (hm.eqv.perm_apply_eq_of_fixes_torsion hShearPrimeNondeg) hc ha).2
    have hShearPrimeMomentEq := shift_eq_of_le_partition hm.eqv hle hZNondeg hZGIndep κ'
    rw [hPtOppDef, box_comm (eU2 ⊞₂ eG2) (m Z), ← n1, box_comm (eU2 ⊞₂ eG2), hDistBox, ← hShearPrimeMomentEq, ← hDistBoxAux]
  rw [hTopEqG, e1] at hBilinZero
  rw [hTopEqG] at hGramZero
  linarith

end ZeroEstimates.Field.Quantitative2
