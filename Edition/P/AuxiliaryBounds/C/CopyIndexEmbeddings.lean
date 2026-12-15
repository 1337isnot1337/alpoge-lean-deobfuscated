/- Reading edition
Establishes injectivity and explicit values of copy-index embeddings into the sum type of
base indices and prime-labelled slots, then uses them in a constant-selection statement
for good configurations.
-/

module
public import P.AuxiliaryBounds.C.CapIterationAuxiliaryLemmas
public import P.AuxiliaryBounds.P.PrimePowerComponentEstimate
public import P.AuxiliaryBounds.S.SphereCapEvaluationBound
public import P.AuxiliaryBounds.R.ReducedMixtureGramBounds
public import P.AuxiliaryBounds.G.GaloisRectangleDecrementChains
public import P.AuxiliaryBounds.S.SphereCapStageModuliAndGridExtension
public import P.AuxiliaryBounds.S.SphereCapCardinalityBounds
public import P.AuxiliaryBounds.M.MixedLiftBusemannComparison
public import P.AuxiliaryBounds.S.SphereCapCoordinateNondegeneracy
public import P.AuxiliaryBounds.R.ResidueFieldCardinalityLogSplit
public import P.AuxiliaryBounds.S.SphereCapAssembly
public import P.AuxiliaryBounds.S.SphereCapComponentEntropy

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.BlockLayout
open AuxiliaryTheory ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem layerIndex_injective {κ : Type} {Ps : Finset (Place2 L)} {n : ℕ} (p : Ps) (j : ℕ) :
    Function.Injective fun α : κ => (copyIndex3 p j α : CopyIndex2 κ Ps n) := by
  intro a b h
  simp only [copyIndex3] at h
  split_ifs at h with hj
  · exact Sum.inl_injective h
  · simpa using h

theorem middle_ne_last_layer {κ : Type} {Ps : Finset (Place2 L)} {n : ℕ} (hn : 1 ≤ n) (p : Ps) (a b : κ) :
    (copyIndex3 p n a : CopyIndex2 κ Ps n) ≠ copyIndex3 p (2 * n + 1) b := by
  simp only [copyIndex3, if_neg (show n ≠ 0 by omega), if_neg (show 2 * n + 1 ≠ 0 by omega)]
  intro h
  simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem last_layer_eq_inr {κ : Type} {Ps : Finset (Place2 L)} {n : ℕ} (p : Ps) (a : κ) :
    (copyIndex3 p (2 * n + 1) a : CopyIndex2 κ Ps n) = Sum.inr (p, a, Fin.last (2 * n)) := by
  simp only [copyIndex3, if_neg (show 2 * n + 1 ≠ 0 by omega)]
  congr
  simp [Nat.mod_eq_of_lt (show 2 * n < 2 * n + 1 by omega)]

theorem middle_layer_eq_inr {κ : Type} {Ps : Finset (Place2 L)} {n : ℕ} (hn : 1 ≤ n) (p : Ps) (a : κ) :
    (copyIndex3 p n a : CopyIndex2 κ Ps n) = Sum.inr (p, a, ⟨(n - 1) % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) := by
  simp only [copyIndex3, if_neg (show n ≠ 0 by omega)]

end ZeroEstimates.Field.Quantitative2.LowerBound.BlockLayout

namespace ZeroEstimates.Field.Quantitative2.LowerBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem sphere_cap_threshold_of_separation (hH : BandApproximantExists L) : ∃ cMin2 : ℕ, 10 ≤ cMin2 ∧ ∀ c₂ : ℕ, cMin2 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → RectangleRepresentation g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.VanishingWeightsFamily sc (q α) (fun τ' => (twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (V : ∀ α, SampleDomain → Θ α) (Ps : Finset (Place2 L)) (s : κ → Place2 L → ℝ),
      SphereCapInput w c sc g σ iA tA S q X V Ps s →
      σ ≠ 1 →
    ∀ U : PrimeStageContext w c c₂ cF sc g σ iA tA S q J X V Ps, letI := U.lv.modulusNeZero; ∀ p (hp : p ∈ Ps),
      (w.stageFactor p).b (U.lv.Λ.point2 U.lv.copyPoints)
          ((w.stageFactor p).nu2 (mixedLiftPoint w p (fun α => U.lv.copyPoints (copyIndex3 ⟨p, hp⟩ sc.n α)) fun α => (s α p).toNNReal)) ≤
        ∑ α, s α p * (Real.log (underlyingPrime p : ℝ) + 3 * g.η) + g.β / (4 * sc.T) := by
  classical
  obtain ⟨a₁, ha₁, h₁⟩ := exists_cap_iteration_constants hH
  obtain ⟨a₂, ha₂, h₂⟩ := hLowerBound7 hH
  obtain ⟨a₃, ha₃, h₃⟩ := exists_threshold_weighted_log_bound hH
  obtain ⟨a₄, h₄⟩ := gram_lower_bound_mixture hH
  refine ⟨a₁ + a₂ + a₃ + a₄, by omega, fun c₂ hc₂ cF hcF => ?_⟩
  have hTenLeCTwo : 10 ≤ c₂ := by omega
  obtain ⟨b₁, hb₁⟩ := h₁ c₂ (by omega) cF hcF
  obtain ⟨b₂, hb₂⟩ := eventually_initial_stage_condition (L := L) c₂ cF
  obtain ⟨b₃, hBThree⟩ := card_D_mul_bound_le_tau (L := L) c₂ cF hTenLeCTwo
  obtain ⟨b₄, hBFour⟩ := card_index_le_T_pow_four_refined (L := L) c₂ cF hTenLeCTwo
  obtain ⟨bFive, hBFive⟩ := refined_context_derived_bound (L := L) c₂ cF hTenLeCTwo
  obtain ⟨b₆, hBSix⟩ := eventually_stage_context_condition (L := L) c₂ cF
  obtain ⟨gradedPieceBound, hGradedPieceMapLe⟩ := SphereCapAssembly.graded_piece_map_le (L := L) c₂ cF hTenLeCTwo
  obtain ⟨b₈, hBEight⟩ := ComponentEntropy.exists_uniform_threshold_for_sphere_caps (L := L) c₂ cF hTenLeCTwo
  refine ⟨b₁ + b₂ + b₃ + b₄ + bFive + b₆ + gradedPieceBound + b₈ + 1, ?_⟩
  intro c hc w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s hyp hσ U
  intro p hp
  letI := U.lv.modulusNeZero
  have hn : 1 ≤ sc.n := sc.one_le_n
  set P : Ps := ⟨p, hp⟩ with hP
  set K := U.ctx p hp with hK
  set pos : κ → CopyIndex2 κ Ps sc.n := fun α => copyIndex3 P sc.n α with hpos
  set farPos : κ → CopyIndex2 κ Ps sc.n := fun α => copyIndex3 P (2 * sc.n + 1) α with hft
  have hPosInjective : Function.Injective pos := BlockLayout.layerIndex_injective P sc.n
  have hFarPosInjective : Function.Injective farPos := BlockLayout.layerIndex_injective P (2 * sc.n + 1)
  have hdisj : ∀ a b, pos a ≠ farPos b := fun a b => BlockLayout.middle_ne_last_layer hn P a b
  have hFarPartZero : ∀ a, U.lv.Λ.part (farPos a) = 0 := fun a => by
    rw [show farPos a = _ from BlockLayout.last_layer_eq_inr P a]
    exact U.lv.hLowerBound7 P a
  have hF := fun a => hb₂ c (by omega) w sc g σ κ iA tA S q J Θ X V Ps s hyp U p hp a
  have hc1 : 1 ≤ c := by omega
  have hHundredLeT : (100 : ℝ) ≤ sc.T := K.cardBound_ge_hundred
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hTLeBeta : sc.T ≤ g.β := (le_self_pow₀ (by linarith) (by omega)).trans hyp.hGood14.1.2.2.2.1
  have hBetaNonneg : (0 : ℝ) ≤ g.β := by linarith
  have hx : 1 < copyScale g sc.T := by
    unfold copyScale
    have h1 : (1 : ℝ) < g.β * sc.T := by nlinarith
    calc (1 : ℝ) < g.β * sc.T := h1
      _ ≤ (g.β * sc.T) ^ 3 := le_self_pow₀ h1.le (by norm_num)
  have hP2 : 2 ≤ underlyingPrime p := (p.1.P).2.two_le
  have hPrimeScaleBounds := power_ceiling_bounds_and_dvd hP2 hx
  have hPrimeScalePos : 0 < powerCeiling (underlyingPrime p) (copyScale g sc.T) := by
    have : (0 : ℝ) < powerCeiling (underlyingPrime p) (copyScale g sc.T) := by linarith [hPrimeScaleBounds.1]
    exact_mod_cast this
  set s₀ := stageDivisor (underlyingPrime p) (copyScale g sc.T) sc.n with hs₀
  set ω := stageDivisorTimesBase (underlyingPrime p) (copyScale g sc.T) sc.n with hω
  have hPs : underlyingPrime p ∣ s₀ := by
    simp only [hs₀, stageDivisor]
    exact dvd_pow hPrimeScaleBounds.2.2 (by omega)
  have hSZeroDvdOmega : s₀ ∣ ω := by
    simp only [hs₀, hω, stageDivisorTimesBase]
    exact dvd_mul_right _ _
  have hOmegaNeZero : ω ≠ 0 := by
    simp only [hω, stageDivisorTimesBase, stageDivisor]
    positivity
  haveI : NeZero ω := ⟨hOmegaNeZero⟩
  obtain ⟨W, hW⟩ := CoordinateNondegeneracy.exists_disjoint_uniform_copy U ω
  have hPointMapNondeg : Uniform2 (fun o γ => U.lv.copyPoints γ o) := CoordinateNondegeneracy.level_pointMap_nondegenerate U
  have hFamilyAux := hBFour c (by omega) w sc g σ κ iA tA S q J Θ X V Ps s hyp U
  have hnr := hBFive c (by omega) w sc g σ κ iA tA S q J Θ X V Ps s hyp U
  have hPosCondition : ∀ α, K.IsAdmissibleModulus2 (copyModulus (Ps := Ps) g sc.T sc.n q (pos α)) := fun α => (hF α).2.2.2.2.1
  have hFarPosCondition : ∀ α, K.IsAdmissibleModulus2 (copyModulus (Ps := Ps) g sc.T sc.n q (farPos α)) := fun α => (hF α).2.2.2.2.2.1
  have hPosProperty : ∀ α, K.IsAdmissibleModulus4 (copyModulus (Ps := Ps) g sc.T sc.n q (pos α)) := fun α => by
    have e : pos α = Sum.inr (P, α, ⟨(sc.n - 1) % (2 * sc.n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) :=
      BlockLayout.middle_layer_eq_inr hn P α
    rw [e]
    exact hBSix c (by omega) w sc g σ κ iA tA S q J Θ X V Ps s hyp U p hp α _
  have hom := fun α => (hBThree c (by omega) w sc g σ κ iA tA S q J Θ X V Ps s hyp U p hp α).1
  have e1 := hb₁ c (by omega) w sc g σ κ iA tA S q J Θ X V Ps s hyp hσ U p hp
  have e2 := h₂ c₂ (by omega) cF hcF w U.sc₂ (extendedGrid g sc.T) sc.T σ p κ K (CopyIndex2 κ Ps sc.n)
    (copyModulus (Ps := Ps) g sc.T sc.n q) (copyProfile g σ sc.n iA tA S) ((U.sc₂.T ^ 5)⁻¹) U.lv.Λ le_rfl (U.contextCondition p hp)
    hFamilyAux U.lv.copyPoints hPointMapNondeg hnr pos farPos hPosInjective hFarPosInjective hdisj hFarPartZero s₀ hPs (fun α => ⟨(hF α).2.2.1, (hF α).2.2.2.1⟩)
    hPosCondition hFarPosCondition (fun α => (hF α).2.2.2.2.2.2.1) (fun α => by exact_mod_cast (hF α).2.2.2.2.2.2.2.1)
    (fun α => by exact_mod_cast (hF α).2.2.2.2.2.2.2.2) ω W hW hSZeroDvdOmega hom
  set s' : κ → ℝ≥0 := fun α => (s α p).toNNReal with hs'
  set supWeight : ℝ≥0 := Finset.univ.sup s' with hSupWeight
  set t : κ → ℝ≥0 := fun α => s' α / supWeight with ht'
  have hle : ∀ α, s' α ≤ supWeight := fun α => Finset.le_sup (f := s') (Finset.mem_univ α)
  have ht : ∀ α, t α ≤ 1 := fun α => div_le_one_of_le₀ (hle α) (by positivity)
  have hst : s' = supWeight • t := by
    funext α
    simp only [Pi.smul_apply, smul_eq_mul, ht']
    by_cases h0 : supWeight = 0
    · have h := hle α
      rw [h0] at h ⊢
      simpa using le_antisymm h (zero_le)
    · rw [mul_div_cancel₀ _ h0]
  have hSupWeightLeBetaT : (supWeight : ℝ) ≤ g.β * sc.T := by
    have h : supWeight ≤ (g.β * sc.T).toNNReal :=
      Finset.sup_le fun α _ => Real.toNNReal_le_toNNReal (hyp.weights α p).2
    have h' := NNReal.coe_le_coe.mpr h
    rwa [Real.coe_toNNReal _ (by positivity)] at h'
  set u := w.restrictValue p (K.U.sumAdmissibleExtensions (fun α => copyModulus (Ps := Ps) g sc.T sc.n q (pos α)) (K.extension_of_admissible_moduli hPosCondition)
    fun α => U.lv.copyPoints (pos α)) with hu
  set errorSum : ℝ := (sc.n + 1) * Fintype.card κ * (sc.T ^ 30)⁻¹ +
    2 * Fintype.card κ * (4 * U.sc₂.T ^ (-9 : ℤ)) * norm2 (w.restrictValue p (U.lv.Λ.point2 U.lv.copyPoints)) with hDef16
  have hErrorSumNonneg : 0 ≤ errorSum := by
    have : (0 : ℝ) ≤ U.sc₂.T := by rw [U.inner.1.2.2.2.2]; positivity
    have hInnerTNegPowNonneg : (0 : ℝ) ≤ U.sc₂.T ^ (-9 : ℤ) := zpow_nonneg this _
    have : (0 : ℝ) ≤ norm2 (w.restrictValue p (U.lv.Λ.point2 U.lv.copyPoints)) := dist_nonneg
    positivity
  have hchain : pairing2 (w.restrictValue p (U.lv.Λ.point2 U.lv.copyPoints)) u ≤
      pairing2 u (w.restrictValue p (U.lv.Λ.point2 (transvectSelectedRows w U.lv.copyPoints pos W))) + errorSum := by
    have := e1; have := e2; simp only [hDef16]; linarith
  set υ : ℝ := ∑ α, (t α : ℝ) * (totalWeight5 1 (interiorBandProfile (extendedGrid g sc.T) (K.iA α) (residuePrimePower p)) -
    U.sc₂.T ^ (-4 : ℤ)) with hUpsilonLe
  have hPosPointMapNondeg : Uniform2 (fun o α => U.lv.copyPoints (pos α) o) := CoordinateNondegeneracy.selected_pointMap_nondegenerate U hPosInjective
  have hM := h₄ c₂ (by omega) cF w U.sc₂ (extendedGrid g sc.T) sc.T σ p κ K
    (fun α => copyModulus (Ps := Ps) g sc.T sc.n q (pos α)) (K.extension_of_admissible_moduli hPosCondition) hPosProperty
    (fun α => U.lv.copyPoints (pos α)) hPosPointMapNondeg t ht
  have hInnerScaleEstimate := h₃ c₂ (by omega) cF hcF w U.sc₂ (extendedGrid g sc.T) sc.T σ p κ K (CopyIndex2 κ Ps sc.n)
    (copyModulus (Ps := Ps) g sc.T sc.n q) (copyProfile g σ sc.n iA tA S) ((U.sc₂.T ^ 5)⁻¹) U.lv.Λ le_rfl (U.contextCondition p hp)
    hFamilyAux U.lv.copyPoints hPointMapNondeg hnr pos hPosInjective (K.extension_of_admissible_moduli hPosCondition) ω W hW (hPs.trans hSZeroDvdOmega) hom u (Or.inr rfl) t ht errorSum υ
    hErrorSumNonneg hchain hM
  have hR := ResidueNorm.residue_card_log_split p
  have hGradedPieceEstimate := hGradedPieceMapLe c (by omega) w sc g σ κ iA tA S q J Θ X V Ps s hyp U p hp
  rw [← hDef16] at hGradedPieceEstimate
  have hSupWeightEstimate := hBEight c (by omega) w sc g σ κ iA tA S q J Θ X V Ps s hyp U (supWeight : ℝ) (NNReal.coe_nonneg supWeight) hSupWeightLeBetaT
  have hLogSubEtaLe : ∀ α, Real.log (residuePrimePower p) - 3 * g.η ≤
      totalWeight5 1 (interiorBandProfile (extendedGrid g sc.T) (K.iA α) (residuePrimePower p)) := fun α =>
    (interior_band_profile_bounds (extendedGrid g sc.T) (K.iA α) hR.1).1
  have he0 : (0 : ℝ) ≤ U.sc₂.T ^ (-4 : ℤ) := zpow_nonneg (by rw [U.inner.1.2.2.2.2]; positivity) _
  have hIp : pairing2 (w.restrictValue p (U.lv.Λ.point2 U.lv.copyPoints)) (reducedResidueMixture w p U.lv.copyPoints pos t) ≤
      ∑ α, (t α : ℝ) * (Real.log (underlyingPrime p : ℝ) + 3 * g.η) + sc.T ^ (-10 : ℤ) := by
    have hsum : ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) - υ ≤
        ∑ α, (t α : ℝ) * (Real.log (underlyingPrime p : ℝ) + 3 * g.η) + Fintype.card κ * U.sc₂.T ^ (-4 : ℤ) := by
      rw [hUpsilonLe, ← Finset.sum_sub_distrib]
      calc _ ≤ ∑ α : κ, ((t α : ℝ) * (Real.log (underlyingPrime p : ℝ) + 3 * g.η) + U.sc₂.T ^ (-4 : ℤ)) :=
            Finset.sum_le_sum fun α _ => by
              have h1 := mul_le_mul_of_nonneg_left (hLogSubEtaLe α) (NNReal.coe_nonneg (t α))
              have h2 : (t α : ℝ) * U.sc₂.T ^ (-4 : ℤ) ≤ U.sc₂.T ^ (-4 : ℤ) :=
                mul_le_of_le_one_left he0 (by exact_mod_cast ht α)
              rw [hR.2]
              nlinarith
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  have hB := StabilizerCover.busemann_mixed_lift_le_scaled_gram w p (fun α => U.lv.copyPoints (pos α)) hPosPointMapNondeg (U.lv.Λ.point2 U.lv.copyPoints) s' t supWeight hst
  have hSupWeightMulSum : (supWeight : ℝ) * ∑ α, (t α : ℝ) * (Real.log (underlyingPrime p : ℝ) + 3 * g.η) =
      ∑ α, s α p * (Real.log (underlyingPrime p : ℝ) + 3 * g.η) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have h := congrArg (fun f => ((f α : ℝ≥0) : ℝ)) hst
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, hs', Real.coe_toNNReal _ (hyp.weights α p).1] at h
    rw [← mul_assoc, ← h]
  have hs0 : (0 : ℝ) ≤ supWeight := NNReal.coe_nonneg supWeight
  calc _ ≤ (supWeight : ℝ) * pairing2 (w.restrictValue p (U.lv.Λ.point2 U.lv.copyPoints)) (reducedResidueMixture w p U.lv.copyPoints pos t) +
          2 * norm2 (U.lv.Λ.point2 U.lv.copyPoints).center2 := hB
    _ ≤ (supWeight : ℝ) * (∑ α, (t α : ℝ) * (Real.log (underlyingPrime p : ℝ) + 3 * g.η) + sc.T ^ (-10 : ℤ)) +
          2 * norm2 (U.lv.Λ.point2 U.lv.copyPoints).center2 := by gcongr
    _ = ∑ α, s α p * (Real.log (underlyingPrime p : ℝ) + 3 * g.η) +
          ((supWeight : ℝ) * sc.T ^ (-10 : ℤ) + 2 * norm2 (U.lv.Λ.point2 U.lv.copyPoints).center2) := by
      rw [mul_add, hSupWeightMulSum]; ring
    _ ≤ _ := by linarith

end ZeroEstimates.Field.Quantitative2.LowerBound
