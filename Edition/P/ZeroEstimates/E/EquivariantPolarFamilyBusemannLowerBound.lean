/- Reading edition
Lower-bounds the prime-place Busemann pairing between a shifted equivariant mean-zero map
and the box sum of an equivariant polar family with a scaled partition element under
place-reduction isometry.
-/

module

public import P.ZeroEstimates.I.IndependentSectionMassDefect
public import P.ZeroEstimates.I.IsometricFiltrationRaysAndSuperadditivity
public import P.ZeroEstimates.F.FiltrationZeroDefectContractionBounds
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
public import P.ZeroEstimates.S.SupportedVectorsBasicClosure
import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
import P.Auxiliary.O.OrthogonalOppositePairsInConeMetrics
import P.Auxiliary.F.FiltrationPairingAndOpposites
import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates

variable {A : ArithmeticModel}

theorem local_pairing_shift_comparison (hI : AdaptedPathDistanceIdentity A) (ℓ : Nat.Primes) {Γ GValue YZeroValue UValue FrameValue WValue : Type} [Fintype Γ] [AddCommGroup Γ]
    [Fintype GValue] [Fintype YZeroValue] [Fintype UValue] [Fintype FrameValue] [Fintype WValue]
    (m : (SampleDomain → Γ) → A.M.F) (hm : EquivariantPolarFamily m) {s : ℝ≥0} (hle : Le m fun E => s • partitionValue A.toEquivariantModel E)
    (hmp : ∀ E, Uniform2 E → InAdaptedPathRange A (m E)) (testPoint : (SampleDomain → Γ) → A.M.F) (hTestEqv : Eqv testPoint)
    (hTestMomentZero : ∀ E, Uniform2 E → (testPoint E).mean2 = 0)
    (Z : SampleDomain → Γ) (G : SampleDomain → GValue) (Y₀ : SampleDomain → YZeroValue) (U : SampleDomain → UValue) (values4 : SampleDomain → FrameValue) (W : SampleDomain → WValue)
    (hZGYNondeg : Uniform2 (pair2 Z (pair2 G Y₀))) (hZU : Uniform2 (pair2 Z (pair2 U (pair2 values4 W)))) (hUDeterminedByG : determinedBy U G)
    (hFrameDetermined : determinedBy values4 (pair2 G Y₀)) (hW : determinedBy W (pair2 G Y₀))
    {eU e₀ framePoint renamedFramePoint eG : A.M.F} (heU : Invariant2 U eU) (he₀ : Invariant2 (pair2 U values4) e₀) (hFrameFixed : Invariant2 values4 framePoint)
    (hRenamedFrameFixed : Invariant2 (pair2 values4 W) renamedFramePoint) (hGFixed2 : Invariant2 G eG) (hUMomentZero : eU.mean2 = 0) (hEZeroMomentZero : e₀.mean2 = 0)
    (hFrameMomentZero : framePoint.mean2 = 0) (hRenamedFrameMomentZero : renamedFramePoint.mean2 = 0) (hGMomentZero : eG.mean2 = 0)
    (κ : UValue × FrameValue → Γ) (κ' : GValue → Γ) (σ : RenamingGroup) (hRenameZ4 : rename2 σ Z = Z) (hRenameU2 : rename2 σ U = U) (hRenameW : rename2 σ W = W)
    (hSmulFramePoint : σ • framePoint = renamedFramePoint) {η γ₁ γ₂ o o' ϱ : ℝ}
    (hη : dist ((A.pl ℓ).nu2 (eU ⊞₂ framePoint)) ((A.pl ℓ).nu2 (e₀ ⊞₂ framePoint)) ≤ η)
    (hGammaOneLeGram : γ₁ ≤ pairing2 (testPoint fun ω => Z ω + κ (U ω, values4 ω)) ((e₀ ⊞₂ framePoint) ⊞₂ m Z))
    (ho : dist (testPoint (rename2 σ fun ω => Z ω + κ (U ω, values4 ω)) ⊞₂ partitionValue A.toEquivariantModel W)
      (testPoint (fun ω => Z ω + κ (U ω, values4 ω)) ⊞₂ partitionValue A.toEquivariantModel W) ≤ o)
    (ho' : dist renamedFramePoint eG ≤ o') (hNegGammaTwoLeGram : ∀ B : SignedDigitExpansion, B.Is W → -γ₂ ≤ pairing2 renamedFramePoint (B.neg2 A.toEquivariantModel))
    (hGammaLe10 : norm2 ((eU ⊞₂ renamedFramePoint) ⊞₂ m Z) ≤ ϱ) :
    γ₁ - γ₂ - norm2 (testPoint fun ω => Z ω + κ (U ω, values4 ω)) * (η + o') - o * ϱ ≤
      (A.pl ℓ).b (testPoint fun ω => Z ω + κ (U ω, values4 ω))
        ((A.pl ℓ).nu2 (m (fun ω => Z ω + κ' (G ω)) ⊞₂ ((eU ⊞₂ eG) ⊞₂ s • partitionValue A.toEquivariantModel G))) := by
  classical
  obtain ⟨hZNondeg, hUYWNondeg, hZUYWIndep⟩ := nondegenerate_pair_iff.1 hZU
  obtain ⟨-, hGYNondeg, hZGYIndep⟩ := nondegenerate_pair_iff.1 hZGYNondeg
  obtain ⟨hGNondeg, -, -⟩ := nondegenerate_pair_iff.1 hGYNondeg
  have hUYDeterminedByUYW : determinedBy (pair2 U values4) (pair2 U (pair2 values4 W)) := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2.1⟩
  have hZUYIndep : Indep Z (pair2 U values4) := hZUYWIndep.mono (Locality.factors_through_self Z) hUYDeterminedByUYW
  have hZGIndep : Indep Z G := hZGYIndep.mono (Locality.factors_through_self Z) (Locality.fst_factors_through_pair G Y₀)
  obtain ⟨-, hYW, hUYWIndep⟩ := nondegenerate_pair_iff.1 hUYWNondeg
  obtain ⟨-, -, hYWIndep⟩ := nondegenerate_pair_iff.1 hYW
  have hUYPairIndepW : Indep (pair2 U values4) W := (Indep.box_assoc2 hUYWIndep hYWIndep).1
  have hfr : determinedBy (pair2 (pair2 U values4) W) (pair2 U (pair2 values4 W)) := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h ⊢; exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  have hZIndepUYPairW : Indep Z (pair2 (pair2 U values4) W) := hZUYWIndep.mono (Locality.factors_through_self Z) hfr
  have hZUYPairIndepW : Indep (pair2 Z (pair2 U values4)) W := (Indep.box_assoc2 hZIndepUYPairW hUYPairIndepW).1
  obtain ⟨-, hWNondeg, -⟩ := nondegenerate_pair_iff.1 hYW
  have hWIndepZUY : Indep W (pair2 Z (pair2 U values4)) := hZUYPairIndepW.symm
  have hUYDeterminedByGY : determinedBy (pair2 U values4) (pair2 G Y₀) := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨hUDeterminedByG ω ω' h.1, hFrameDetermined ω ω' (by simp [h.1, h.2])⟩
  let f : GValue × YZeroValue → Γ := fun c => if hc : ∃ ω, (G ω, Y₀ ω) = c then κ (U hc.choose, values4 hc.choose) else 0
  have hf : ∀ ω, κ (U ω, values4 ω) = f (G ω, Y₀ ω) := by
    intro ω
    have hc : ∃ ω', (G ω', Y₀ ω') = (G ω, Y₀ ω) := ⟨ω, rfl⟩
    dsimp only [f]
    rw [dif_pos hc]
    exact (congrArg κ (hUYDeterminedByGY _ _ hc.choose_spec)).symm
  have hShearPairSpec := Indep.shearMatrix hZNondeg hZGYIndep (fun c => Equiv.addRight (f c))
  have hShearEq : (fun ω => Equiv.addRight (f (G ω, Y₀ ω)) (Z ω)) = (fun ω => Z ω + κ (U ω, values4 ω)) := by
    funext ω; simp [hf ω]
  rw [hShearEq] at hShearPairSpec
  obtain ⟨hShearNondeg, hShearPairIndep⟩ := hShearPairSpec
  have hShearIndepG : Indep (fun ω => Z ω + κ (U ω, values4 ω)) G := hShearPairIndep.mono (Locality.factors_through_self (fun ω => Z ω + κ (U ω, values4 ω))) (Locality.fst_factors_through_pair G Y₀)
  have hShearPrimeSpec := Indep.shearMatrix hZNondeg hZGIndep (fun c => Equiv.addRight (κ' c))
  obtain ⟨hShearPrimeNondeg2, hShearPrimeIndepG2⟩ := hShearPrimeSpec
  have hy0 : (testPoint (fun ω => Z ω + κ (U ω, values4 ω))).mean2 = 0 := hTestMomentZero (fun ω => Z ω + κ (U ω, values4 ω)) hShearNondeg
  have hShearImageFixed : Invariant2 (fun ω => Z ω + κ (U ω, values4 ω)) (testPoint (fun ω => Z ω + κ (U ω, values4 ω))) := hTestEqv.perm_apply_eq_of_fixes_torsion hShearNondeg
  have hMoment : InAdaptedPathRange A (m Z) := hmp Z hZNondeg
  have hMomentZZero : (m Z).mean2 = 0 := hMoment.first_moment_eq_zero2
  have hFixedZ : Invariant2 Z (m Z) := hm.eqv.perm_apply_eq_of_fixes_torsion hZNondeg
  have hShearDeterminedByZUY : determinedBy (fun ω => Z ω + κ (U ω, values4 ω)) (pair2 Z (pair2 U values4)) := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h; simp [h.1, h.2.1, h.2.2]
  have hvol : ∀ p : A.M.F, (A.pl ℓ).volume3 ((A.pl ℓ).nu2 p) = 0 := fun p => ((A.pl ℓ).center_properties p p).2.1
  have hGramLePairing : ∀ a p : A.M.F, a.mean2 = 0 → p.mean2 = 0 → pairing2 a p ≤ (A.pl ℓ).b a ((A.pl ℓ).nu2 p) := fun a p ha hp => by
    have := ((A.pl ℓ).inner_le_busemann a p).1; rwa [centered_of_first_moment_zero ha, centered_of_first_moment_zero hp] at this
  have hFirstMomentBox : ∀ a b : A.M.F, (a ⊞₂ b).mean2 = a.mean2 + b.mean2 := fun a b => Filtration2.degree_box a b
  have hLiftedBoxZMomentZero : ((e₀ ⊞₂ framePoint) ⊞₂ m Z).mean2 = 0 := by simp only [hFirstMomentBox, hFirstMomentBox, hEZeroMomentZero, hFrameMomentZero, hMomentZZero, add_zero, zero_add]
  have c1 : γ₁ ≤ (A.pl ℓ).b (testPoint (fun ω => Z ω + κ (U ω, values4 ω))) ((A.pl ℓ).nu2 ((e₀ ⊞₂ framePoint) ⊞₂ m Z)) := hGammaOneLeGram.trans (hGramLePairing _ _ hy0 hLiftedBoxZMomentZero)
  have hp0 : (eU ⊞₂ framePoint).mean2 = 0 := by simp only [hFirstMomentBox, hUMomentZero, hFrameMomentZero, add_zero, zero_add]
  have hBaseLiftedMomentZero : (e₀ ⊞₂ framePoint).mean2 = 0 := by simp only [hFirstMomentBox, hEZeroMomentZero, hFrameMomentZero, add_zero, zero_add]
  have hpf : Invariant2 (pair2 U values4) (eU ⊞₂ framePoint) :=
    (stabilizer_fixed_closed_subcone _).1.box _ (heU.mono (Locality.fst_factors_through_pair U values4)) _ (hFrameFixed.mono (Locality.snd_factors_through_pair U values4))
  have hBaseLiftedFixedByUY : Invariant2 (pair2 U values4) (e₀ ⊞₂ framePoint) :=
    (stabilizer_fixed_closed_subcone _).1.box _ he₀ _ (hFrameFixed.mono (Locality.snd_factors_through_pair U values4))
  obtain ⟨hMomentFirst, hpz, hMomentThird⟩ := hMoment
  have hCoordLiftedDefectZero : sectionMassDefect (A.pl ℓ) (m Z) (eU ⊞₂ framePoint) = 0 := by
    rw [← hMomentThird]; exact sectionMassDefect_eq_zero hI ℓ hZUYIndep hpz (hMomentThird ▸ hFixedZ) hpf hp0
  have hBaseLiftedDefectZero : sectionMassDefect (A.pl ℓ) (m Z) (e₀ ⊞₂ framePoint) = 0 := by
    rw [← hMomentThird]; exact sectionMassDefect_eq_zero hI ℓ hZUYIndep hpz (hMomentThird ▸ hFixedZ) hBaseLiftedFixedByUY hBaseLiftedMomentZero
  have c2 : dist ((A.pl ℓ).nu2 ((eU ⊞₂ framePoint) ⊞₂ m Z)) ((A.pl ℓ).nu2 ((e₀ ⊞₂ framePoint) ⊞₂ m Z)) ≤ η :=
    (nu_dist_add_le (A.pl ℓ) hp0 hBaseLiftedMomentZero hMomentZZero hCoordLiftedDefectZero hBaseLiftedDefectZero).trans hη
  have hShearPairingLower : γ₁ - norm2 (testPoint (fun ω => Z ω + κ (U ω, values4 ω))) * η ≤ (A.pl ℓ).b (testPoint (fun ω => Z ω + κ (U ω, values4 ω))) ((A.pl ℓ).nu2 ((eU ⊞₂ framePoint) ⊞₂ m Z)) := by
    have h := abs_pairing_sub_le_dist_right (A.pl ℓ) hy0 (hvol ((eU ⊞₂ framePoint) ⊞₂ m Z)) (hvol ((e₀ ⊞₂ framePoint) ⊞₂ m Z))
    have hn : 0 ≤ norm2 (testPoint (fun ω => Z ω + κ (U ω, values4 ω))) := normOf_nonneg (testPoint (fun ω => Z ω + κ (U ω, values4 ω)))
    have := mul_le_mul_of_nonneg_left c2 hn
    linarith [abs_le.1 h]
  obtain ⟨B, hBRepresentsW, hBBlocks⟩ := hWNondeg.exists_representative_of_blocks hWIndepZUY
  have hTopEq : B.top A.toEquivariantModel = partitionValue A.toEquivariantModel W := SignedDigitExpansion.Is.top (W := A.toEquivariantModel) hBRepresentsW
  have hOpposite : Filtration2.IsOpposite (B.top A.toEquivariantModel) (B.neg2 A.toEquivariantModel) := SignedDigitExpansion.of_equiv2 (W := A.toEquivariantModel) B
  have hsum : B.top A.toEquivariantModel ⊞₂ B.neg2 A.toEquivariantModel = 0 := hOpposite
  have hsum' : B.neg2 A.toEquivariantModel ⊞₂ B.top A.toEquivariantModel = 0 := by rw [box_comm]; exact hsum
  have hTopMoment : InAdaptedPathRange A (B.top A.toEquivariantModel) := hTopEq ▸ partition_element_representable_of_loc hBRepresentsW.compare_of_coordinate_dependence
  have hNegMoment : InAdaptedPathRange A (B.neg2 A.toEquivariantModel) := signed_digit_neg_representable B
  have hTopMomentZero : (B.top A.toEquivariantModel).mean2 = 0 := hTopMoment.first_moment_eq_zero2
  have hNegMomentZero : (B.neg2 A.toEquivariantModel).mean2 = 0 := hNegMoment.first_moment_eq_zero2
  have hOff := SignedDigitExpansion.outputNode (W := A.toEquivariantModel) B
  have hon := SignedDigitExpansion.on_top (W := A.toEquivariantModel) B
  have hoff : ∀ p : A.M.F, Invariant2 (pair2 Z (pair2 U values4)) p → B.IsAdapted A.toEquivariantModel p := fun p hp => Invariant2.agreeOff (W := A.toEquivariantModel) hp hBBlocks
  have hShearImageAdapted : B.IsAdapted A.toEquivariantModel (testPoint (fun ω => Z ω + κ (U ω, values4 ω))) := hoff (testPoint (fun ω => Z ω + κ (U ω, values4 ω))) (hShearImageFixed.mono hShearDeterminedByZUY)
  have hyk := cancellation_and_gram_of_adapted hOpposite ⟨hOff.1, hon.1⟩ ⟨hOff.2, hon.2⟩ hShearImageAdapted
  set pt := (eU ⊞₂ framePoint) ⊞₂ m Z with hPtDef
  have hPtFixedByZUY : Invariant2 (pair2 Z (pair2 U values4)) pt :=
    (stabilizer_fixed_closed_subcone _).1.box _ (hpf.mono (Locality.snd_factors_through_pair Z (pair2 U values4))) _
      (hFixedZ.mono (Locality.fst_factors_through_pair Z (pair2 U values4)))
  have hPtMomentZero : pt.mean2 = 0 := by simp only [hPtDef, hFirstMomentBox, hUMomentZero, hFrameMomentZero, hMomentZZero, add_zero, zero_add]
  have hPtCancellationAndGram := cancellation_and_gram_of_adapted hOpposite ⟨hOff.1, hon.1⟩ ⟨hOff.2, hon.2⟩ (hoff pt hPtFixedByZUY)
  have d1 : (A.pl ℓ).b (testPoint (fun ω => Z ω + κ (U ω, values4 ω))) ((A.pl ℓ).nu2 pt) + (A.pl ℓ).b (B.top A.toEquivariantModel) ((A.pl ℓ).nu2 pt) ≤ (A.pl ℓ).b ((testPoint (fun ω => Z ω + κ (U ω, values4 ω))) ⊞₂ B.top A.toEquivariantModel) ((A.pl ℓ).nu2 pt) :=
    busemann_add_le_of_split (A.pl ℓ) hy0 hTopMomentZero hNegMomentZero hsum (hTopMoment.dist_nu_smul_eq_mul_dist hI ℓ hNegMoment)
      (by rw [inner_comm, hyk.2.1, inner_comm, hyk.2.2]; ring) (hvol pt)
  have d2 : 0 ≤ (A.pl ℓ).b (B.top A.toEquivariantModel) ((A.pl ℓ).nu2 pt) := by
    have := hGramLePairing _ _ hTopMomentZero hPtMomentZero; rwa [hPtCancellationAndGram.2.1] at this
  have hShearTopPairingLower : γ₁ - norm2 (testPoint (fun ω => Z ω + κ (U ω, values4 ω))) * η ≤ (A.pl ℓ).b ((testPoint (fun ω => Z ω + κ (U ω, values4 ω))) ⊞₂ B.top A.toEquivariantModel) ((A.pl ℓ).nu2 pt) := by linarith
  set newPoint := (eU ⊞₂ renamedFramePoint) ⊞₂ m Z with hNewPointDef
  have hSigmaPtEq : σ • pt = newPoint := by
    rw [hPtDef, hNewPointDef, smul_box2, smul_box2, heU σ hRenameU2, hSmulFramePoint, hFixedZ σ hRenameZ4]
  have hSigmaShearTopEq : σ • ((testPoint (fun ω => Z ω + κ (U ω, values4 ω))) ⊞₂ B.top A.toEquivariantModel) = testPoint (rename2 σ (fun ω => Z ω + κ (U ω, values4 ω))) ⊞₂ B.top A.toEquivariantModel := by
    rw [smul_box2, hTestEqv σ (fun ω => Z ω + κ (U ω, values4 ω)) hShearNondeg, hTopEq, smul_partitionElement (W := A.toEquivariantModel) σ hBRepresentsW.compare_of_coordinate_dependence, hRenameW]
  have hRenamedPairingLower : γ₁ - norm2 (testPoint (fun ω => Z ω + κ (U ω, values4 ω))) * η ≤ (A.pl ℓ).b (testPoint (rename2 σ (fun ω => Z ω + κ (U ω, values4 ω))) ⊞₂ B.top A.toEquivariantModel) ((A.pl ℓ).nu2 newPoint) := by
    have h := A.placeData_actOn ℓ σ pt ((testPoint (fun ω => Z ω + κ (U ω, values4 ω))) ⊞₂ B.top A.toEquivariantModel) ((A.pl ℓ).nu2 pt)
    rw [← EquivariantModel.smul_eq_actOn, ← EquivariantModel.smul_eq_actOn, hSigmaPtEq, hSigmaShearTopEq] at h
    rw [h.1, h.2]; exact hShearTopPairingLower
  have hNewPointMomentZero : newPoint.mean2 = 0 := by simp only [hNewPointDef, hFirstMomentBox, hFirstMomentBox, hUMomentZero, hRenamedFrameMomentZero, hMomentZZero, add_zero, zero_add]
  have hRenamedShearMomentZero : (testPoint (rename2 σ (fun ω => Z ω + κ (U ω, values4 ω)))).mean2 = 0 := hTestMomentZero _ (hShearNondeg.rename2 σ)
  have hAdjustedPairingLower : γ₁ - norm2 (testPoint (fun ω => Z ω + κ (U ω, values4 ω))) * η - o * ϱ ≤ (A.pl ℓ).b ((testPoint (fun ω => Z ω + κ (U ω, values4 ω))) ⊞₂ B.top A.toEquivariantModel) ((A.pl ℓ).nu2 newPoint) := by
    have h := abs_pairing_sub_le_dist_left (A.pl ℓ) (y := testPoint (rename2 σ (fun ω => Z ω + κ (U ω, values4 ω))) ⊞₂ B.top A.toEquivariantModel) (y' := (testPoint (fun ω => Z ω + κ (U ω, values4 ω))) ⊞₂ B.top A.toEquivariantModel) (by simp only [hFirstMomentBox, hRenamedShearMomentZero, hTopMomentZero, add_zero, zero_add]) (by simp only [hFirstMomentBox, hy0, hTopMomentZero, add_zero, zero_add]) (hvol newPoint)
    have hd : dist ((A.pl ℓ).nu2 newPoint) ImportedChain.o = norm2 newPoint := by rw [(A.pl ℓ).dist_center_origin, centered_of_first_moment_zero hNewPointMomentZero]
    have hONonneg : 0 ≤ o := dist_nonneg.trans ho
    have hdist : dist (testPoint (rename2 σ (fun ω => Z ω + κ (U ω, values4 ω))) ⊞₂ B.top A.toEquivariantModel) ((testPoint (fun ω => Z ω + κ (U ω, values4 ω))) ⊞₂ B.top A.toEquivariantModel) ≤ o := by rw [hTopEq]; exact ho
    have := mul_le_mul hdist (hd ▸ hGammaLe10) dist_nonneg hONonneg
    linarith [abs_le.1 h]
  have hShearOrthogonal : MetricCone.Orthogonal2 (B.top A.toEquivariantModel) (B.neg2 A.toEquivariantModel) (testPoint (fun ω => Z ω + κ (U ω, values4 ω))) := (Filtration2.IsOpposite.compatible_iff_params_ok hOpposite).1 (SignedDigitExpansion.cancelsOnSteps_of_adapted (W := A.toEquivariantModel) hShearImageAdapted)
  have hShearTopOrthogonal : MetricCone.Orthogonal2 (B.top A.toEquivariantModel) (B.neg2 A.toEquivariantModel) ((testPoint (fun ω => Z ω + κ (U ω, values4 ω))) ⊞₂ B.top A.toEquivariantModel) := MetricCone.Orthogonal2.box hsum hShearOrthogonal (MetricCone.compatible_self_of_box_eq_zero hsum)
  have hkx := (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero hOpposite ((testPoint (fun ω => Z ω + κ (U ω, values4 ω))) ⊞₂ B.top A.toEquivariantModel)).1 ((Filtration2.IsOpposite.compatible_iff_params_ok hOpposite).2 hShearTopOrthogonal)
  have g1 : (A.pl ℓ).b ((testPoint (fun ω => Z ω + κ (U ω, values4 ω))) ⊞₂ B.top A.toEquivariantModel) ((A.pl ℓ).nu2 newPoint) + (A.pl ℓ).b (B.neg2 A.toEquivariantModel) ((A.pl ℓ).nu2 newPoint) ≤ (A.pl ℓ).b (testPoint (fun ω => Z ω + κ (U ω, values4 ω))) ((A.pl ℓ).nu2 newPoint) := by
    have h := busemann_add_le_of_split (A.pl ℓ) (x := (testPoint (fun ω => Z ω + κ (U ω, values4 ω))) ⊞₂ B.top A.toEquivariantModel) (by simp only [hFirstMomentBox, hy0, hTopMomentZero, add_zero, zero_add]) hNegMomentZero hTopMomentZero hsum' (hNegMoment.dist_nu_smul_eq_mul_dist hI ℓ hTopMoment)
      (by linarith) (hvol newPoint)
    rwa [MetricCone.Orthogonal2.field_point_ext_of_base_change hsum hShearOrthogonal] at h
  have hFixedUToFixedZUY : ∀ p : A.M.F, Invariant2 U p → Invariant2 (pair2 Z (pair2 U values4)) p := fun p hp =>
    hp.mono (fun ω ω' h => Locality.fst_factors_through_pair U values4 ω ω' (Locality.snd_factors_through_pair Z (pair2 U values4) ω ω' h))
  have hCoordCancellationAndGram := cancellation_and_gram_of_adapted hOpposite ⟨hOff.1, hon.1⟩ ⟨hOff.2, hon.2⟩ (hoff eU (hFixedUToFixedZUY eU heU))
  have hCancellationAndGram := cancellation_and_gram_of_adapted hOpposite ⟨hOff.1, hon.1⟩ ⟨hOff.2, hon.2⟩
    (hoff (m Z) (hFixedZ.mono (Locality.fst_factors_through_pair Z (pair2 U values4))))
  have g2 : -γ₂ ≤ (A.pl ℓ).b (B.neg2 A.toEquivariantModel) ((A.pl ℓ).nu2 newPoint) := by
    have h1 := hGramLePairing _ _ hNegMomentZero hNewPointMomentZero
    have h2 := inner_box_left_of_compatible (B.neg2 A.toEquivariantModel) (eU ⊞₂ renamedFramePoint) (m Z)
    have h3 := inner_box_left_of_compatible (B.neg2 A.toEquivariantModel) eU renamedFramePoint
    have h4 := hNegGammaTwoLeGram B hBRepresentsW
    rw [inner_comm] at h4
    rw [hCoordCancellationAndGram.2.2] at h3; rw [hCancellationAndGram.2.2] at h2
    linarith
  have hNewPointPairingLower : γ₁ - γ₂ - norm2 (testPoint (fun ω => Z ω + κ (U ω, values4 ω))) * η - o * ϱ ≤ (A.pl ℓ).b (testPoint (fun ω => Z ω + κ (U ω, values4 ω))) ((A.pl ℓ).nu2 newPoint) := by linarith
  set oppositePoint := (eU ⊞₂ eG) ⊞₂ m Z with hPtOppDef
  have hOppositePointMomentZero : oppositePoint.mean2 = 0 := by simp only [hPtOppDef, hFirstMomentBox, hFirstMomentBox, hUMomentZero, hGMomentZero, hMomentZZero, add_zero, zero_add]
  have hOppositePointPairingLower : γ₁ - γ₂ - norm2 (testPoint (fun ω => Z ω + κ (U ω, values4 ω))) * (η + o') - o * ϱ ≤ (A.pl ℓ).b (testPoint (fun ω => Z ω + κ (U ω, values4 ω))) ((A.pl ℓ).nu2 oppositePoint) := by
    have h := abs_pairing_sub_le_dist_right (A.pl ℓ) hy0 (hvol newPoint) (hvol oppositePoint)
    have hν : dist ((A.pl ℓ).nu2 newPoint) ((A.pl ℓ).nu2 oppositePoint) ≤ dist newPoint oppositePoint := by
      have := ((A.pl ℓ).center_properties newPoint oppositePoint).1; rwa [centered_of_first_moment_zero hNewPointMomentZero, centered_of_first_moment_zero hOppositePointMomentZero] at this
    have hd : dist newPoint oppositePoint ≤ o' := by
      have h1 := dist_box_eq_of_compatible (eU ⊞₂ renamedFramePoint) (m Z) (eU ⊞₂ eG) (m Z)
      have h2 := dist_box_eq_of_compatible eU renamedFramePoint eU eG
      simp only [dist_self] at h1 h2
      linarith
    have := mul_le_mul_of_nonneg_left (hν.trans hd) (normOf_nonneg (testPoint (fun ω => Z ω + κ (U ω, values4 ω))))
    linarith [abs_le.1 h]
  obtain ⟨B', hBPrimeRepresentsG, hBPrimeBlocks⟩ := hGNondeg.exists_representative_of_blocks hZGIndep.symm
  have hTopPrimeEq : B'.top A.toEquivariantModel = partitionValue A.toEquivariantModel G := SignedDigitExpansion.Is.top (W := A.toEquivariantModel) hBPrimeRepresentsG
  have hPrimeOpposite : Filtration2.IsOpposite (B'.top A.toEquivariantModel) (B'.neg2 A.toEquivariantModel) := SignedDigitExpansion.of_equiv2 (W := A.toEquivariantModel) B'
  have hScaledBoxZero : s • B'.top A.toEquivariantModel ⊞₂ s • B'.neg2 A.toEquivariantModel = 0 := MetricCone.smul_box_eq_zero hPrimeOpposite s
  have hTopPrimeMoment : InAdaptedPathRange A (B'.top A.toEquivariantModel) := hTopPrimeEq ▸ partition_element_representable_of_loc hBPrimeRepresentsG.compare_of_coordinate_dependence
  have hNegPrimeMoment : InAdaptedPathRange A (B'.neg2 A.toEquivariantModel) := signed_digit_neg_representable B'
  have ha : Invariant2 G (eU ⊞₂ eG) := (stabilizer_fixed_closed_subcone _).1.box _ (heU.mono hUDeterminedByG) _ hGFixed2
  have hpa : MetricCone.Orthogonal2 (B'.top A.toEquivariantModel) (B'.neg2 A.toEquivariantModel) (eU ⊞₂ eG) :=
    (Filtration2.IsOpposite.compatible_iff_params_ok hPrimeOpposite).1 (SignedDigitExpansion.cancelsOnSteps_of_on (W := A.toEquivariantModel) (Invariant2.on ha (le_of_eq (Eq.symm hBPrimeRepresentsG))))
  have hMomentZOrthogonal : MetricCone.Orthogonal2 (B'.top A.toEquivariantModel) (B'.neg2 A.toEquivariantModel) (m Z) :=
    (Filtration2.IsOpposite.compatible_iff_params_ok hPrimeOpposite).1 (SignedDigitExpansion.cancelsOnSteps_of_adapted (W := A.toEquivariantModel) (Invariant2.agreeOff (W := A.toEquivariantModel) hFixedZ hBPrimeBlocks))
  have hOppositePointRelation := (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero hPrimeOpposite oppositePoint).1 ((Filtration2.IsOpposite.compatible_iff_params_ok hPrimeOpposite).2 (MetricCone.Orthogonal2.box hPrimeOpposite hpa hMomentZOrthogonal))
  have hPairingRelation := b_box_add_gram_of_opposite (A.pl ℓ) hOppositePointMomentZero (by rw [Filtration2.degree_smul, hTopPrimeMoment.first_moment_eq_zero2, mul_zero])
    (by rw [Filtration2.degree_smul, hNegPrimeMoment.first_moment_eq_zero2, mul_zero]) hy0 hScaledBoxZero
    ((hTopPrimeMoment.smul s).dist_nu_smul_eq_mul_dist hI ℓ (hNegPrimeMoment.smul s))
    (by rw [inner_smul_right2, inner_smul_right2, ← mul_add, hOppositePointRelation, mul_zero])
  have hShearScaledTopGramZero : pairing2 (testPoint (fun ω => Z ω + κ (U ω, values4 ω))) (s • B'.top A.toEquivariantModel) = 0 := by
    rw [inner_smul_right2, hTopPrimeEq, gram_eq_zero_of_indep hShearIndepG (polar_of_firstMoment_eq_zero hy0) hShearImageFixed (partitionElement_fixedByStabilizer (W := A.toEquivariantModel) hBPrimeRepresentsG.compare_of_coordinate_dependence), mul_zero]
  have hc : Invariant2 G (s • partitionValue A.toEquivariantModel G) := (stabilizer_fixed_closed_subcone _).1.smul s _ (partitionElement_fixedByStabilizer (W := A.toEquivariantModel) hBPrimeRepresentsG.compare_of_coordinate_dependence)
  have hShearPrimeNondeg : Uniform2 (fun ω => Z ω + κ' (G ω)) := hShearPrimeNondeg2
  have hShearPrimeIndepG : Indep (fun ω => Z ω + κ' (G ω)) G := hShearPrimeIndepG2
  have hMomentZPolar : InFixedPolar (m Z) := polar_of_firstMoment_eq_zero hMomentZZero
  have hShearPrimeMomentZero : (m fun ω => Z ω + κ' (G ω)).mean2 = 0 := (hmp _ hShearPrimeNondeg).first_moment_eq_zero2
  have e1 : oppositePoint ⊞₂ s • partitionValue A.toEquivariantModel G = m (fun ω => Z ω + κ' (G ω)) ⊞₂ ((eU ⊞₂ eG) ⊞₂ s • partitionValue A.toEquivariantModel G) := by
    have n1 := (dist_box_and_assoc_of_indep hZGIndep hMomentZPolar hFixedZ ha hc).2
    have hMomentZBoxAssoc := (dist_box_and_assoc_of_indep hZGIndep hMomentZPolar hFixedZ hc ha).2
    have hShearPrimeBoxAssoc := (dist_box_and_assoc_of_indep hShearPrimeIndepG (polar_of_firstMoment_eq_zero hShearPrimeMomentZero) (hm.eqv.perm_apply_eq_of_fixes_torsion hShearPrimeNondeg) hc ha).2
    have hShearPrimeMomentEq := shift_eq_of_le_partition hm.eqv hle hZNondeg hZGIndep κ'
    rw [hPtOppDef, box_comm (eU ⊞₂ eG) (m Z), ← n1, box_comm (eU ⊞₂ eG), hMomentZBoxAssoc, ← hShearPrimeMomentEq, ← hShearPrimeBoxAssoc]
  rw [hTopPrimeEq, e1] at hPairingRelation
  rw [hTopPrimeEq] at hShearScaledTopGramZero
  linarith

end ZeroEstimates
