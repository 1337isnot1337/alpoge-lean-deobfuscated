/- Reading edition
Combines power estimates to establish fixed polar membership and bound the squared norm
plus fine digit entropy by T⁹ − T⁸.
-/

module
public import P.AuxiliaryBounds.C.CompositeModulusScaleSetup
import P.AuxiliaryBounds.P.PrimeComponentConstruction
import P.AuxiliaryBounds.P.PolarFixedTangentSets
import P.AuxiliaryBounds.G.GaloisApproximantEquivarianceAndNorms
import P.AuxiliaryBounds.B.BoxSumNormAndZeroProfileGram
import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
import P.AuxiliaryBounds.A.ApproximantFamilyMonotonicity
import P.ZeroEstimates.M.MixedRadixResidueSplitting
import P.Auxiliary.F.FiniteUniformEntropyInequalities
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

namespace PowerEstimates3

theorem add_le_pow_nine_sub_pow_eight {x a b : ℝ} (hx : 100 ≤ x) (ha : a ≤ 4 * x ^ 5) (hb : b ≤ x ^ 2) :
    a + b ≤ x ^ 9 - x ^ 8 := by
  have hx0 : 0 ≤ x := by linarith
  have step : ∀ m : ℕ, 100 * x ^ m ≤ x ^ (m + 1) := fun m => by
    rw [pow_succ]
    nlinarith [pow_nonneg hx0 m]
  have h2 : 100 * x ^ 2 ≤ x ^ 3 := step 2
  have h3 : 100 * x ^ 3 ≤ x ^ 4 := step 3
  have h4 : 100 * x ^ 4 ≤ x ^ 5 := step 4
  have h5 : 100 * x ^ 5 ≤ x ^ 6 := step 5
  have hHundredPowSixLe : 100 * x ^ 6 ≤ x ^ 7 := step 6
  have h7 : 100 * x ^ 7 ≤ x ^ 8 := step 7
  have hHundredPowEightLe : 100 * x ^ 8 ≤ x ^ 9 := step 8
  have hp : 0 ≤ x ^ 2 := pow_nonneg hx0 2
  linarith

theorem le_pow_of_le_mul_pow_add_one {T A : ℝ} {c₁ k : ℕ} (hT : 2 ≤ T) (hA : A ≤ T * (T ^ (20 * c₁) + 1)) (hk : 20 * c₁ + 2 ≤ k) :
    A ≤ T ^ k := by
  have hOneLeT : 1 ≤ T := by linarith
  have h1 : 1 ≤ T ^ (20 * c₁) := one_le_pow₀ hOneLeT
  have h2 : T * (T ^ (20 * c₁) + 1) ≤ T ^ (20 * c₁ + 2) := by
    rw [pow_add, pow_two]
    have h3 : T ^ (20 * c₁) * 2 ≤ T ^ (20 * c₁) * T := mul_le_mul_of_nonneg_left hT (by positivity)
    have h4 : 0 ≤ T * (T ^ (20 * c₁) * T - T ^ (20 * c₁) - 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  exact hA.trans (h2.trans (pow_le_pow_right₀ hOneLeT hk))

end PowerEstimates3

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {targetModulus : κ → ℕ} [∀ α, NeZero (targetModulus α)] {commonModulus : ℕ} [NeZero commonModulus]

namespace CompositeModulusEstimates

theorem composite_polar_and_energy_bound [NeZero w.m0] (D : CompositeModulusData w c c₁ k κ targetModulus commonModulus) (hc₁ : 1 ≤ c₁) (hk : 20 * c₁ + 2 ≤ k) {s : InfiniteDepthScaling}
    (hT : s.T = D.innerScale.T) (J : ∀ α, w.VanishingWeightsFamily s (D.M α) (fun τ' => (twoConjugateRectangles D.σ (D.g.intervalRect (D.iA α) (D.tA α)) ((D.hConstants2 α).towerRect (D.iA α)) τ').toBoundedStep))
    (X : κ × Fin D.N → SampleDomain → ResidueVector w.D commonModulus) (hX : Uniform2 (fun o i => X i o)) :
    InFixedPolar (w.combinedConjugateBoxSum (fun i : κ × Fin D.N => J i.1) (reduceToModulus D X) ⊞₂ partitionValue w.W (fun o i => D.fineDigits X i o)) ∧ (w.combinedConjugateBoxSum (fun i : κ × Fin D.N => J i.1) (reduceToModulus D X) ⊞₂ partitionValue w.W (fun o i => D.fineDigits X i o)).mean2 = 0 ∧
      Invariant2 (fun o i => X i o) (w.combinedConjugateBoxSum (fun i : κ × Fin D.N => J i.1) (reduceToModulus D X) ⊞₂ partitionValue w.W (fun o i => D.fineDigits X i o)) ∧
      norm2 (w.combinedConjugateBoxSum (fun i : κ × Fin D.N => J i.1) (reduceToModulus D X)) ^ 2 + H (fun o i => D.fineDigits X i o) ≤ D.innerScale.T ^ 9 - D.innerScale.T ^ 8 := by
  classical
  have hNondegX : ∀ i, Uniform2 (X i) := (nondegenerate_family_iff.mp hX).1
  have hWEq : ∀ α, targetModulus α = w.m0 * D.M α * D.v₁ := fun α => by
    rw [D.hModulusProduct α]
    simp only [CompositeModulusData.M, CompositeModulusData.N₀]
    ring
  have hmid : ∀ i : κ × Fin D.N, Uniform2 (reduceToModulus D X i) := fun i =>
    Locality.nondegenerate_fst_of_pair (nondegenerate_mid_outer_pair (hWEq i.1) (D.hQFactorization i.1) (hNondegX i))
  have hEachDeterminedByX : ∀ i : κ × Fin D.N, determinedBy (reduceToModulus D X i) (fun o i => X i o) := fun i o o' h => by
    show midResidues w.m0 (D.M i.1) (X i o) = midResidues w.m0 (D.M i.1) (X i o')
    rw [show X i o = X i o' from congrFun h i]
  have hDeterminedByX : determinedBy (fun o i => D.fineDigits X i o) (fun o i => X i o) := fun o o' h => by
    funext i
    show outerResidues w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (X i o) = outerResidues w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (X i o')
    rw [show X i o = X i o' from congrFun h i]
  have hLoc : Loc (fun o i => D.fineDigits X i o) := hX.1.of_determined hDeterminedByX
  have hk' : ∀ i : κ × Fin D.N, Invariant2 (reduceToModulus D X i) (w.sumVanishingWeights (J i.1) (reduceToModulus D X i)) ∧ InFixedPolar (w.sumVanishingWeights (J i.1) (reduceToModulus D X i)) :=
    fun i => (tangent_realization_stabilizer_slice2 w.toLocalExpansionData (reduceToModulus D X i)).coneSum fun τ' _ =>
      ⟨(Setup2.RationalApproximantFamily.symmetric2 w (J i.1 τ').toRationalApproximantFamily).eqv.perm_apply_eq_of_fixes_torsion (hmid i),
        (Setup2.RationalApproximantFamily.symmetric2 w (J i.1 τ').toRationalApproximantFamily).outputNode _ (hmid i)⟩
  have hY : w.combinedConjugateBoxSum (fun i : κ × Fin D.N => J i.1) (reduceToModulus D X) ∈ stabilizerSlice2 w.toLocalExpansionData (fun o i => X i o) :=
    (tangent_realization_stabilizer_slice2 w.toLocalExpansionData (fun o i => X i o)).coneSum fun i _ => ⟨(hk' i).1.mono (hEachDeterminedByX i), (hk' i).2⟩
  have hR : partitionValue w.W (fun o i => D.fineDigits X i o) ∈ stabilizerSlice2 w.toLocalExpansionData (fun o i => X i o) :=
    ⟨(partitionElement_fixedByStabilizer hLoc).mono hDeterminedByX, polar_partitionElement hLoc⟩
  have hS := (tangent_realization_stabilizer_slice2 w.toLocalExpansionData (fun o i => X i o)).box _ hY _ hR
  refine ⟨hS.2, hS.2.mean2, hS.1, ?_⟩
  set T : ℝ := D.sc.T with hTDef
  have hHundredLeT : (100 : ℝ) ≤ T := D.sc.hundred_le_T
  have hBaseTEqPow : D.innerScale.T = T ^ k := D.hInnerScale.2.2.2.2.1
  have hT' : D.sc'.T = T ^ 20 := D.inner'.2.2.2.2.1
  set d : ℝ := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) with hd
  have hDEqCard : d = (Fintype.card w.D : ℝ) := by
    rw [hd]
    norm_cast
    rw [w.card_index_eq_finrank2]
    convert IsGalois.card_aut_eq_finrank ℚ L
    exact Nat.card_eq_fintype_card.symm
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by
    have : 0 < Fintype.card w.D := by rw [w.card_index_eq_finrank2]; exact Module.finrank_pos
    exact_mod_cast this
  have hOneLeFactor : 1 ≤ w.supportedSet := hD1.trans w.card_index_le_scale
  have hDLeT : d ≤ T := by
    rw [hDEqCard]
    exact w.card_index_le_scale.trans ((le_self_pow₀ hOneLeFactor (by norm_num)).trans D.compat13.2.2.2)
  have hDNonneg : 0 ≤ d := by rw [hDEqCard]; linarith
  set A : ℝ := (Fintype.card (κ × Fin D.N) : ℝ) with hA
  have hANonneg : 0 ≤ A := Nat.cast_nonneg _
  have hALeTPow : A ≤ T ^ k := by
    refine PowerEstimates3.le_pow_of_le_mul_pow_add_one (by linarith) ?_ hk
    rw [hA, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have hN : (D.N : ℝ) ≤ T ^ (20 * c₁) + 1 := by
      have := D.count_le_pow_add_one
      rw [hT', ← pow_mul] at this
      exact this
    exact mul_le_mul D.card_le hN (Nat.cast_nonneg _) (by linarith)
  have hTLeTPow : T ≤ T ^ k := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ k := pow_le_pow_right₀ (by linarith) (by omega)
  set x : ℝ := D.innerScale.T with hx
  have hHundredLeX : (100 : ℝ) ≤ x := D.innerScale.hundred_le_T
  have hScaleTEqX : s.T = x := hT
  have hNormSumLe : norm2 (w.combinedConjugateBoxSum (fun i : κ × Fin D.N => J i.1) (reduceToModulus D X)) ≤ A * (d * (2 * √x)) := by
    unfold Setup2.combinedConjugateBoxSum
    refine (ZeroProfileEstimates.norm_finset_box_sum_le w _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => GaloisApproximantBounds.norm_galois_approximant_sum_le w (J i.1) (hmid i)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hScaleTEqX]
  have hsq : norm2 (w.combinedConjugateBoxSum (fun i : κ × Fin D.N => J i.1) (reduceToModulus D X)) ^ 2 ≤ 4 * x ^ 5 := by
    have h0 := normOf_nonneg (w.combinedConjugateBoxSum (fun i : κ × Fin D.N => J i.1) (reduceToModulus D X))
    have h1 : norm2 (w.combinedConjugateBoxSum (fun i : κ × Fin D.N => J i.1) (reduceToModulus D X)) ^ 2 ≤ (A * (d * (2 * √x))) ^ 2 :=
      pow_le_pow_left₀ h0 hNormSumLe 2
    have hsx : (√x) ^ 2 = x := Real.sq_sqrt (by linarith)
    have hAx : A ≤ x := by rw [hBaseTEqPow]; exact hALeTPow
    have hdx : d ≤ x := by rw [hBaseTEqPow]; exact hDLeT.trans hTLeTPow
    have h2 : (A * (d * (2 * √x))) ^ 2 = 4 * (A ^ 2 * d ^ 2) * x := by
      have e : (A * (d * (2 * √x))) ^ 2 = 4 * (A ^ 2 * d ^ 2) * (√x) ^ 2 := by ring
      rw [e, hsx]
    have h3 : A ^ 2 * d ^ 2 ≤ x ^ 2 * x ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ hANonneg hAx 2) (pow_le_pow_left₀ hDNonneg hdx 2) (by positivity) (by positivity)
    have h4 : 4 * (A ^ 2 * d ^ 2) * x ≤ 4 * (x ^ 2 * x ^ 2) * x := by
      have : 0 ≤ x := by linarith
      nlinarith
    calc _ ≤ _ := h1
      _ = _ := h2
      _ ≤ 4 * (x ^ 2 * x ^ 2) * x := h4
      _ = 4 * x ^ 5 := by ring
  have hcard : ∀ α : κ, Real.log (Fintype.card (D.ResiduePair α)) ≤ D.z := by
    intro α
    have hc : Fintype.card (D.ResiduePair α) ≤ commonModulus ^ Fintype.card w.D := by
      have e1 : Fintype.card (D.ResiduePair α) = (D.v₁ * D.v' α * w.m0) ^ Fintype.card w.D := by
        simp only [CompositeModulusData.ResiduePair, Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
      rw [e1]
      apply Nat.pow_le_pow_left
      have hProductEq : commonModulus = w.m0 * D.M α * D.v₁ * D.v' α := (D.hQFactorization α).trans (by rw [hWEq α])
      have hM : 1 ≤ D.M α := NeZero.one_le
      calc D.v₁ * D.v' α * w.m0 = D.v₁ * D.v' α * w.m0 * 1 := (mul_one _).symm
        _ ≤ D.v₁ * D.v' α * w.m0 * D.M α := Nat.mul_le_mul_left _ hM
        _ = w.m0 * D.M α * D.v₁ * D.v' α := by ring
        _ = commonModulus := hProductEq.symm
    have hpos : (0 : ℝ) < Fintype.card (D.ResiduePair α) := by exact_mod_cast Fintype.card_pos
    calc Real.log (Fintype.card (D.ResiduePair α)) ≤ Real.log ((commonModulus : ℝ) ^ Fintype.card w.D) :=
          Real.log_le_log hpos (by exact_mod_cast hc)
      _ = (Fintype.card w.D : ℝ) * Real.log commonModulus := by rw [Real.log_pow]
      _ ≤ D.z := D.hCardMulLogQLeZ
  have hH : H (fun o i => D.fineDigits X i o) ≤ A * T := by
    refine (ZeroEstimates.entropy_le_log_card hLoc).trans ?_
    rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod (fun i _ => by positivity)]
    calc ∑ i : κ × Fin D.N, Real.log (Fintype.card (D.ResiduePair i.1)) ≤ ∑ _i : κ × Fin D.N, T :=
          Finset.sum_le_sum fun i _ => (hcard i.1).trans D.hZLeT5
      _ = A * T := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hHeightLeXSq : H (fun o i => D.fineDigits X i o) ≤ x ^ 2 := by
    refine hH.trans ?_
    have hAx : A ≤ x := by rw [hBaseTEqPow]; exact hALeTPow
    have hTLeX : T ≤ x := by rw [hBaseTEqPow]; exact hTLeTPow
    rw [pow_two]
    exact mul_le_mul hAx hTLeX (by linarith) (by linarith)
  exact PowerEstimates3.add_le_pow_nine_sub_pow_eight hHundredLeX hsq hHeightLeXSq

end CompositeModulusEstimates
end ZeroEstimates.Field.Quantitative2
