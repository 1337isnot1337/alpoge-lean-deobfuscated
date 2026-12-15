/- Reading edition
Establishes a lower bound for the prime-place pairing between a combined approximant and a
weighted row mixture plus an auxiliary construction, assuming scale bounds and uniform
distance estimates on nondegenerate modular pairs.
-/

module

public import P.ZeroEstimates.F.FactorizedApproximantNormBounds
public import P.ZeroEstimates.E.EquivariantPolarFamilyBusemannLowerBound
import P.ZeroEstimates.P.PlaceNuDistanceEqualsCenteredDistance
import P.ZeroEstimates.S.SignedDigitExpansionGramLowerBound
import P.ZeroEstimates.M.MixedRadixCouplingsAndShiftErrors
import P.ZeroEstimates.S.SetupParameterScaleInequalities
import P.ZeroEstimates.C.CombinedRealizationNormBound

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ConeTheory

variable {w : Setup2} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → RectangleRepresentation g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.VanishingWeights sc (q α) (S α).toBoundedStep} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

theorem local_pairing_mix_rows_bound (ST : FactorizationScaleData w sc g S hi q J P s cS)
    (hImported4 : ∀ α, (S α).ImportedBelow (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (hSZeroLe : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) {η : ℝ}
    (hη : ∀ (U : ∀ α, SampleDomain → ZMod (ST.hU2 α)) (values4 : ∀ α, SampleDomain → ZMod (ST.D α * ST.h ^ 2)),
      Uniform2 (fun ω α => (U α ω, values4 α ω)) →
      dist ((w.A.pl P).nu2 (w.weightedVanishingSum ST.ballData (fun α => (s α).toNNReal) U ⊞₂
          w.weightedVanishingSum ST.excluded (fun α => (s α).toNNReal) values4))
        ((w.A.pl P).nu2 (w.weightedVanishingSum ST.ballData (fun α => (s α).toNNReal)
            (fun α ω => U α ω - ((P * (values4 α ω).val : ℕ) : ZMod (ST.hU2 α))) ⊞₂
          w.weightedVanishingSum ST.excluded (fun α => (s α).toNNReal) values4)) ≤ η)
    {v : σ → ℕ} [∀ α, NeZero (v α)] (X : SampleDomain → ∀ α, ZMod (q α)) (Rx : SampleDomain → ∀ α, Fin (v α))
    (G : SampleDomain → ST.Construction3) (hU : Uniform2 (pair2 (pair2 X Rx) G)) :
    ∃ (Y₀ : SampleDomain → ∀ α, ZMod (ST.D α)) (X'' : SampleDomain → ∀ α, ZMod (q α)),
      Uniform2 (pair2 (fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α)) G) ∧
      (∀ ω α, X ω α = X'' ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α))) ∧
      ∑ α, s α * (crossEnergy sc.n (S α).toBoundedStep (scaledTowerProfile g (S α) (hi α) (s α) P (s α) 0) -
            totalWeight5 sc.n (scaledTowerProfile g (S α) (hi α) (s α) P (s α) 1)) -
          Fintype.card σ * s₀ * (10000 * √(2 * sc.T) * (ST.scale10.e + entropyErrorBudget ST) +
            400 * ST.scale10.e * sc.T ^ 2) -
          3 * sc.T * (η + Fintype.card σ * s₀ * (20 * ST.scale10.e + 20 * entropyErrorBudget ST)) -
          Fintype.card σ * (70 * ST.scale10.e + 40 * entropyErrorBudget ST) * (10 * s₀ * √(Fintype.card σ * z)) ≤
        (w.A.pl P).b (w.combinedApproximant J fun α ω => X ω α)
          ((w.A.pl P).nu2 (mixRows w.A.toEquivariantModel (fun α ω => X'' ω α) (fun α => (s α).toNNReal) ⊞₂
            realizationPoint ST s₀ G)) := by
  classical
  have hI : AdaptedPathDistanceIdentity w.A := fun ℓ x x' hx hx' => dist_nu_eq_dist_centered w.exact ℓ hx hx'
  let U : SampleDomain → ∀ α, ZMod (ST.hU2 α) := fun ω => (G ω).1
  let V₀ : SampleDomain → ∀ _ : σ, ZMod (ST.h ^ 2) := fun ω => (G ω).2.1
  let H : SampleDomain → ∀ _ : σ, ZMod ST.h := fun ω => (G ω).2.2.1
  let L : SampleDomain → ∀ α, ZMod (ST.D α) := fun ω => (G ω).2.2.2
  have hG : pair2 U (pair2 V₀ (pair2 H L)) = G := rfl
  have hU' : Uniform2 (pair2 (pair2 X Rx) (pair2 U (pair2 V₀ (pair2 H L)))) := by rw [hG]; exact hU
  obtain ⟨Y₀, hv1, hVSpec, hVal, hUDetG, hVFiveDet, hWDet, hSevenProp, hvEight, hVPow, hSigmaAux, hAuxSpec, hSigmaU, hAuxBound, hLastSpec⟩ :=
    exists_packed_translation_renaming q ST.hU2 (fun _ => ST.h) ST.D v P X Rx U V₀ H L hU'
  refine ⟨Y₀, correctedZ q ST.hU2 (fun _ => ST.h) ST.D P
    (shiftedX2 q ST.hU2 (fun _ => ST.h) ST.D P X U (packedCoordinate (fun _ => ST.h) ST.D V₀ Y₀)) U V₀, ?_, hvEight, ?_⟩
  · rw [← hG]; exact hVPow
  ·
    set s' : σ → ℝ≥0 := fun α => (s α).toNNReal with hs'
    have hs'₀ : ∀ α, s' α ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.2 (hs₀ α)
    let Z := shiftedX2 q ST.hU2 (fun _ => ST.h) ST.D P X U (packedCoordinate (fun _ => ST.h) ST.D V₀ Y₀)
    let values4 := packedCoordinate (fun _ => ST.h) ST.D V₀ Y₀
    let W := translationOffset (fun _ => ST.h) ST.D H L Y₀
    let residualCoord : ∀ α, SampleDomain → ZMod (ST.hU2 α) := fun α ω => U ω α - ((P * (values4 ω α).val : ℕ) : ZMod (ST.hU2 α))
    let uRealized := w.weightedVanishingSum ST.ballData s' (fun α ω => U ω α)
    let e₀ := w.weightedVanishingSum ST.ballData s' residualCoord
    let vRealized := w.weightedVanishingSum ST.excluded s' (fun α ω => values4 ω α)
    let wRealized := w.weightedVanishingSum ST.excluded s' (fun α ω => translatedCoordinate (fun _ => ST.h) ST.D values4 W ω α)
    let lifted2 := w.weightedVanishingSum ST.excluded s' (fun α ω => combineDigitCoords ST V₀ H L ω α)
    let κ : (∀ α, ZMod (ST.hU2 α)) × (∀ α, ZMod (ST.D α * ST.h ^ 2)) → (∀ α, ZMod (q α)) :=
      fun uy α => (((uy.1 α).val : ℕ) : ZMod (q α)) - ((P * (uy.2 α).val : ℕ) : ZMod (q α))
    let κ' : ST.Construction3 → (∀ α, ZMod (q α)) :=
      fun gg α => (((gg.1 α).val : ℕ) : ZMod (q α)) - ((P * ST.D α * (gg.2.1 α).val : ℕ) : ZMod (q α))
    let m : (SampleDomain → ∀ α, ZMod (q α)) → w.A.M.F := fun E => mixRows w.A.toEquivariantModel (fun α ω => E ω α) s'
    let familyValue : (SampleDomain → ∀ α, ZMod (q α)) → w.A.M.F := fun E => w.combinedApproximant J fun α ω => E ω α
    have hXκ : (fun ω => Z ω + κ (U ω, values4 ω)) = X := by
      funext ω α
      have := hSevenProp ω α
      simp only [Pi.add_apply, κ]
      rw [this]; ring
    have hUnitWeightsEq : ∀ X' : ∀ α, SampleDomain → ZMod (q α), w.combinedApproximant J X' = w.weightedVanishingSum J (fun _ => 1) X' := fun X' => by
      simp only [Setup2.combinedApproximant, Setup2.weightedVanishingSum, one_smul]
    have hEqv : Eqv familyValue := by
      intro g E hE
      simp only [familyValue, hUnitWeightsEq]
      exact w.weightedVanishingSum_eqv J _ g E hE
    have hFirstMomentZero : ∀ E, Uniform2 E → (familyValue E).mean2 = 0 := fun E hE => by
      simp only [familyValue, hUnitWeightsEq]
      exact w.weightedVanishingSum_moment_zero J _ hE
    have hGNondeg : Uniform2 G := Locality.nondegenerate_snd_of_pair hU
    have hX : Uniform2 X := Locality.nondegenerate_fst_of_pair (Locality.nondegenerate_fst_of_pair hU)
    have hUNondegenerate : Uniform2 U := by
      have h' : Uniform2 (pair2 U (pair2 V₀ (pair2 H L))) := by rw [hG]; exact hGNondeg
      exact Locality.nondegenerate_fst_of_pair h'
    have hVNondeg : Uniform2 values4 := Locality.nondegenerate_fst_of_pair (Locality.nondegenerate_snd_of_pair (Locality.nondegenerate_snd_of_pair hVal))
    have hWNondeg : Uniform2 (translatedCoordinate (fun _ => ST.h) ST.D values4 W) := by
      rw [← hLastSpec]; exact hVNondeg.rename2 hSigmaAux
    have hLogQLeT : ∀ α, Real.log (q α) ≤ sc.T := fun α => (hq α).trans hz
    obtain ⟨hn1, hn2, hn3, hNondegenerateAux, hNondegenerateLast⟩ := shift_scale_and_modulus_bounds ST hLogQLeT
    obtain ⟨hIndepRx, hDetV, hDetH, hDetL, hDetY⟩ := nondegenerate_reduction2 ST X Rx U V₀ H L Y₀ hv1
    obtain ⟨hCombinedNondegenerate2, hJointSpec⟩ := prob_ne_le_two_div ST X Rx U V₀ H L Y₀ hv1
    obtain ⟨hLeftSpec, hRightSpec⟩ := prob_ne_le_inv ST X Rx U V₀ H L Y₀ hv1 hSigmaAux hAuxSpec hSigmaU hAuxBound hLastSpec
    have hWZeroNondeg : Uniform2 (fun ω α => residualCoord α ω) := hDetV
    have hCombinedNondegenerate : Uniform2 (combineDigitCoords ST V₀ H L) := hCombinedNondegenerate2
    have hTripleNondeg : Uniform2 (pair2 Z (pair2 G Y₀)) := by rw [← hG]; exact hVSpec
    have hZU : Uniform2 (pair2 Z (pair2 U (pair2 values4 W))) := hVal
    have hUDet : determinedBy U G := by rw [← hG]; exact hUDetG
    have hVDet : determinedBy values4 (pair2 G Y₀) := by rw [← hG]; exact hVFiveDet
    have hW : determinedBy W (pair2 G Y₀) := by rw [← hG]; exact hWDet
    have heU : Invariant2 U uRealized := w.weightedVanishingSum_fixed ST.ballData s' hUNondegenerate
    have he₀ : Invariant2 (pair2 U values4) e₀ := by
      refine (w.weightedVanishingSum_fixed ST.ballData s' hWZeroNondeg).mono ?_
      intro ω ω' h
      have h1 : U ω = U ω' := (Prod.ext_iff.1 h).1
      have h2 : values4 ω = values4 ω' := (Prod.ext_iff.1 h).2
      funext α
      simp only [residualCoord, h1, h2]
    have hVFixed : Invariant2 values4 vRealized := w.weightedVanishingSum_fixed ST.excluded s' hVNondeg
    have hPairFixed : Invariant2 (pair2 values4 W) wRealized := by
      refine (w.weightedVanishingSum_fixed ST.excluded s' hWNondeg).mono ?_
      intro ω ω' h
      have h1 : values4 ω = values4 ω' := (Prod.ext_iff.1 h).1
      have h2 : W ω = W ω' := (Prod.ext_iff.1 h).2
      funext α
      simp only [translatedCoordinate, h1, h2]
    have hGFixed : Invariant2 G lifted2 := by
      refine (w.weightedVanishingSum_fixed ST.excluded s' hCombinedNondegenerate).mono ?_
      intro ω ω' h
      funext α
      simp only [combineDigitCoords, V₀, H, L, h]
    have hCoordFirstMomentZero : uRealized.mean2 = 0 := w.weightedVanishingSum_moment_zero ST.ballData s' hUNondegenerate
    have hBaseFirstMomentZero : e₀.mean2 = 0 := w.weightedVanishingSum_moment_zero ST.ballData s' hWZeroNondeg
    have hLiftedFirstMomentZero : vRealized.mean2 = 0 := w.weightedVanishingSum_moment_zero ST.excluded s' hVNondeg
    have hAuxFirstMomentZero : wRealized.mean2 = 0 := w.weightedVanishingSum_moment_zero ST.excluded s' hWNondeg
    have hOtherFirstMomentZero : lifted2.mean2 = 0 := w.weightedVanishingSum_moment_zero ST.excluded s' hCombinedNondegenerate
    have hSigmaSmulLifted : hSigmaAux • vRealized = wRealized := by
      have := w.weightedVanishingSum_eqv ST.excluded s' hSigmaAux values4 hVNondeg
      exact this.trans (by rw [hLastSpec])
    have hNuDistLeEta : dist ((w.A.pl P).nu2 (uRealized ⊞₂ vRealized)) ((w.A.pl P).nu2 (e₀ ⊞₂ vRealized)) ≤ η := by
      have hPairUYWNondeg : Uniform2 (pair2 U (pair2 values4 W)) := Locality.nondegenerate_snd_of_pair hVal
      obtain ⟨hUNondeg, hYW, hUYWIndep⟩ := nondegenerate_pair_iff.1 hPairUYWNondeg
      obtain ⟨hYNondeg, -, -⟩ := nondegenerate_pair_iff.1 hYW
      have hUY : Uniform2 (pair2 U values4) :=
        nondegenerate_pair_iff.2 ⟨hUNondeg, hYNondeg, hUYWIndep.mono (Locality.factors_through_self U) (Locality.fst_factors_through_pair values4 W)⟩
      let e : (∀ α, ZMod (ST.hU2 α)) × (∀ α, ZMod (ST.D α * ST.h ^ 2)) ≃
          ∀ α, ZMod (ST.hU2 α) × ZMod (ST.D α * ST.h ^ 2) :=
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      exact hη (fun α ω => U ω α) (fun α ω => values4 ω α) (Locality.nondegenerate_comp_equiv hUY e)
    have hWeightedSumDiff : (∑ α, s α * crossEnergy sc.n (S α).toBoundedStep (scaledTowerProfile g (S α) (hi α) (s α) P (s α) 0) -
        Fintype.card σ * s₀ * (10000 * √(2 * sc.T) * (ST.scale10.e + entropyErrorBudget ST))) ≤
        pairing2 (familyValue fun ω => Z ω + κ (U ω, values4 ω)) ((e₀ ⊞₂ vRealized) ⊞₂ m Z) := by
      have hpg := w.combined_approximant_gram_lower_bound ST.weightFamily ST.ballData ST.excluded hs'₀ (fun α ω => X ω α) (fun α ω => Z ω α) residualCoord
        (fun α ω => values4 ω α) hIndepRx hDetH hDetL hn1 hDetY
      have e2 : familyValue (fun ω => Z ω + κ (U ω, values4 ω)) = w.combinedApproximant ST.weightFamily (fun α ω => X ω α) := by
        rw [hXκ]; simp only [familyValue, Setup2.combinedApproximant, ST.spec2]
      rw [e2]
      have hn : ST.scale10.n = sc.n := ST.hFieldsEq.2.1
      have hT : ST.scale10.T = 2 * sc.T := ST.hFieldsEq.2.2.2.2
      have hs0 : ∀ α, 0 ≤ s α := fun α => by
        rcases hs α with h | h
        · exact h.ge
        · exact (div_nonneg g.betaPos.le (by linarith [sc.hundred_le_T])).trans h.1
      have hsum : ∑ α, ((s' α : ℝ≥0) : ℝ) * crossEnergy ST.scale10.n (S α).toBoundedStep
            (scaledTowerProfile g (S α) (hi α) (s α) P (s α) 0) =
          ∑ α, s α * crossEnergy sc.n (S α).toBoundedStep (scaledTowerProfile g (S α) (hi α) (s α) P (s α) 0) := by
        rw [hn]; congr 1; funext α; rw [hs', Real.coe_toNNReal _ (hs0 α)]
      simp only [entropyErrorBudget]
      rw [hsum, hT] at hpg
      rw [hT]
      exact hpg
    have ho : dist (familyValue (rename2 hSigmaAux fun ω => Z ω + κ (U ω, values4 ω)) ⊞₂ partitionValue w.A.toEquivariantModel W)
        (familyValue (fun ω => Z ω + κ (U ω, values4 ω)) ⊞₂ partitionValue w.A.toEquivariantModel W) ≤
        Fintype.card σ * (70 * ST.scale10.e + 40 * entropyErrorBudget ST) := by
      have hRenamedCoordNondeg : ∀ α, Uniform2 (fun ω => rename2 hSigmaAux X ω α) := (nondegenerate_family_iff.1 (hX.rename2 hSigmaAux)).1
      have hps := w.combined_approximant_dist_le ST.weightFamily (fun α ω => X ω α) (fun α ω => rename2 hSigmaAux X ω α) (fun α ω => W ω α) hNondegenerateAux hLeftSpec
        hRenamedCoordNondeg (fun α d => -((P : ℤ) * (d.val : ℤ))) hn1 hNondegenerateLast (fun α => (hRightSpec α).trans hn2)
      have e1 : familyValue (rename2 hSigmaAux fun ω => Z ω + κ (U ω, values4 ω)) = w.combinedApproximant ST.weightFamily (fun α ω => rename2 hSigmaAux X ω α) := by
        rw [hXκ]; simp only [familyValue, Setup2.combinedApproximant, ST.spec2]
      have e2 : familyValue (fun ω => Z ω + κ (U ω, values4 ω)) = w.combinedApproximant ST.weightFamily (fun α ω => X ω α) := by
        rw [hXκ]; simp only [familyValue, Setup2.combinedApproximant, ST.spec2]
      rw [e1, e2]
      exact hps
    have ho' : dist wRealized lifted2 ≤ Fintype.card σ * s₀ * (20 * ST.scale10.e + 20 * entropyErrorBudget ST) :=
      w.weighted_sum_dist_le ST.excluded hs'₀ (fun α ω => translatedCoordinate (fun _ => ST.h) ST.D values4 W ω α)
        (fun α ω => combineDigitCoords ST V₀ H L ω α) (nondegenerate_family_iff.1 hWNondeg).1 (nondegenerate_family_iff.1 hCombinedNondegenerate).1 hn1
        (fun α => (hJointSpec α).trans hn3)
    have hNegWeightedSumBound : ∀ B : SignedDigitExpansion, B.Is W → -(∑ α, s α * totalWeight5 sc.n (scaledTowerProfile g (S α) (hi α) (s α) P (s α) 1) +
        Fintype.card σ * s₀ * (400 * ST.scale10.e * sc.T ^ 2)) ≤ pairing2 wRealized (B.neg2 w.A.toEquivariantModel) :=
      fun B hB => lower_bound_gram_weighted_neg ST hσ hs hs₀ hq hz _ (nondegenerate_family_iff.1 hWNondeg).1 W B hB
    have hJointNormBound : norm2 ((uRealized ⊞₂ wRealized) ⊞₂ m Z) ≤ 10 * s₀ * √(Fintype.card σ * z) :=
      norm_weighted_box_add_mix_rows_le ST hImported4 hf hP hσ hs hs₀ hSZeroLe hq hz (fun α ω => U ω α) hUNondegenerate
        (fun α ω => translatedCoordinate (fun _ => ST.h) ST.D values4 W ω α) hWNondeg Z (Locality.nondegenerate_fst_of_pair hZU)
    have key := local_pairing_shift_comparison hI P m (equivariant_polar_family_of_weights s') (weighted_family_le_of_le hs'₀) (fun E hE => mixRows_adaptedImage s' hE) familyValue hEqv hFirstMomentZero
      Z G Y₀ U values4 W hTripleNondeg hZU hUDet hVDet hW heU he₀ hVFixed hPairFixed hGFixed hCoordFirstMomentZero hBaseFirstMomentZero hLiftedFirstMomentZero hAuxFirstMomentZero hOtherFirstMomentZero κ κ' hSigmaAux hAuxSpec hSigmaU hAuxBound
      hSigmaSmulLifted hNuDistLeEta hWeightedSumDiff ho ho' hNegWeightedSumBound hJointNormBound
    have hB : familyValue (fun ω => Z ω + κ (U ω, values4 ω)) = w.combinedApproximant J fun α ω => X ω α := by
      simp only [familyValue]; congr 1; funext α ω; exact congrFun (congrFun hXκ ω) α
    have hM : m (fun ω => Z ω + κ' (G ω)) = mixRows w.A.toEquivariantModel (fun α ω => correctedZ q ST.hU2 (fun _ => ST.h) ST.D P
        (shiftedX2 q ST.hU2 (fun _ => ST.h) ST.D P X U (packedCoordinate (fun _ => ST.h) ST.D V₀ Y₀)) U V₀ ω α) s' := by
      simp only [m]; congr 1; funext α ω; simp only [Pi.add_apply, κ', correctedZ]; ring
    have hR : (uRealized ⊞₂ lifted2) ⊞₂ s₀ • partitionValue w.A.toEquivariantModel G = realizationPoint ST s₀ G := rfl
    rw [hB, hM, hR] at key
    have hN : norm2 (w.combinedApproximant J fun α ω => X ω α) ≤ 3 * sc.T :=
      norm_combinedApproximant_le ST hImported4 hf hP hσ hs hs₀ hSZeroLe hq hz (fun α ω => X ω α) hX
    have hEtaNonneg : 0 ≤ η := dist_nonneg.trans hNuDistLeEta
    have hΦ : 0 ≤ entropyErrorBudget ST := Real.sqrt_nonneg _
    have he'' : 0 < ST.scale10.e := ST.scale10.tPowInvPos
    have hScaleErrorNonneg : 0 ≤ (Fintype.card σ : ℝ) * s₀ * (20 * ST.scale10.e + 20 * entropyErrorBudget ST) := by positivity
    have hNormMulErrorBound : norm2 (w.combinedApproximant J fun α ω => X ω α) * (η + Fintype.card σ * s₀ * (20 * ST.scale10.e + 20 * entropyErrorBudget ST)) ≤
        3 * sc.T * (η + Fintype.card σ * s₀ * (20 * ST.scale10.e + 20 * entropyErrorBudget ST)) :=
      mul_le_mul_of_nonneg_right hN (by linarith)
    have hsum : ∑ α, s α * (crossEnergy sc.n (S α).toBoundedStep (scaledTowerProfile g (S α) (hi α) (s α) P (s α) 0) -
          totalWeight5 sc.n (scaledTowerProfile g (S α) (hi α) (s α) P (s α) 1)) =
        ∑ α, s α * crossEnergy sc.n (S α).toBoundedStep (scaledTowerProfile g (S α) (hi α) (s α) P (s α) 0) -
          ∑ α, s α * totalWeight5 sc.n (scaledTowerProfile g (S α) (hi α) (s α) P (s α) 1) := by
      rw [← Finset.sum_sub_distrib]; congr 1; funext α; ring
    rw [hsum]
    nlinarith [key, hNormMulErrorBound]

end ZeroEstimates
