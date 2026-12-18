/- Reading edition
Formulates and proves a comparison bound between a three point combination of a
vanishing weight stack and a second vanishing weight stack. The proof combines a
layer lift, a lift stack approximation, and a product distance estimate, under the
stated modulus and logarithm bounds.
Warning: the plain name `hQLeAux` is the lower bound on the first modulus. Suffixes
in shared names such as `Setup2`, `ScaleConditions2`, and `scaledHeight2` carry no
meaning.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.L.LayerFamilyLiftExistence
public import P.Zeta.L.LiftStackApproximation
public import P.Zeta.T.TwoModulusTransfer
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.B.BoxSumFoldIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.WideScaleStackReduction

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams

def WideScaleStackComparisonBound : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U radius3 US zc : ℝ} {modulus7 Q Q₂ : ℕ} [NeZero modulus7] [NeZero Q] [NeZero Q₂] {R₀ : ℕ},
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * Q ≤ modulus7 → h * sc.T ^ 2 * Q₂ ≤ Q → radius3 ≤ Real.log modulus7 →
    Real.log modulus7 ≤ US → 2 * Real.log modulus7 ≤ sc.T ^ (1 / 1000 : ℝ) → zc ≤ Real.log Q₂ → radius3 ≤ Real.log Q₂ → Real.log Q₂ ≤ US →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ →
    scaledHeight2 h * shiftedLevelCount β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : GridParameters Φ β r, w.VanishingWeights sc modulus7 ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η),
    ∀ J₂ : ∀ x : GridParameters Φ β r, w.VanishingWeights sc Q₂ ((excessWeightFamily (β := β) h η k₀ x).toBoundedStep h η),
      Le liftAdd (threePointCombination h Q R₀ (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)) (StructuralData.stack fun x => (J₂ x).toRationalApproximantFamily.toStructuralData)
        ((C * PrimePowerApproximation.lowDigitSum sc 6 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (GridParameters Φ β r)))

theorem wide_scale_stack_comparison_bound : WideScaleStackComparisonBound := by
  obtain ⟨c₁, hK1⟩ := averagedWeightProfile.exists_layer_lift_bound
  obtain ⟨c₂, hK2⟩ := averagedWeightProfile.exists_lift_stack_approx
  obtain ⟨distThreshold, C₅, hDistProdBound⟩ := averagedWeightProfile.dist_prod_place_map_le
  refine ⟨max c₁ (max c₂ distThreshold), |C₅| + 2, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc modulus7 Q Q₂ _ _ _ R₀ hN hR hQLeAux hQ hRadiusLeLogModulus hLogModulusLeUS hTwoLogModulusLe hZcLeLogQTwo hRadiusLeLogQTwo hLogQTwoLe
    hY hR₁ hR₂ J J₂
  have hR1 := hR.mono (le_max_left c₁ (max c₂ distThreshold))
  have hRForSecond := hR.mono ((le_max_left c₂ distThreshold).trans (le_max_right c₁ (max c₂ distThreshold)))
  have hRForDist := hR.mono ((le_max_right c₂ distThreshold).trans (le_max_right c₁ (max c₂ distThreshold)))
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hLowDigitSumNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 6 := Real.rpow_nonneg (by linarith) _
  have hΘ : 0 ≤ Θ := le_trans (Nat.cast_nonneg _) hR.hSizeLeTheta
  have hRThetaNonneg : 0 ≤ (r : ℝ) * Θ := mul_nonneg (Nat.cast_nonneg _) hΘ
  have hη : 0 ≤ η := hN.etaPos.le
  by_cases hCardEqZero : Fintype.card (GridParameters Φ β r) = 0
  · haveI : IsEmpty (GridParameters Φ β r) := Fintype.card_eq_zero_iff.mp hCardEqZero
    refine ⟨fun _ => ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨b, Subsingleton.elim _ _⟩⟩, fun A X _ => ?_⟩
    rw [show (fun o => liftAdd (A o) (X o)) = A from funext fun o => Subsingleton.elim _ _, dist_self]
    simp [hCardEqZero]
  have hM1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (GridParameters Φ β r)) :=
    Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hCardEqZero))
  have hOneLeH : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ hOneLeT) hR.env.threshold_le_half
  have hOneLeHTSq : (1 : ℝ) ≤ h * sc.T ^ 2 := one_le_mul_of_one_le_of_one_le hOneLeH (one_le_pow₀ hOneLeT)
  have hQTwoLeQ : (Q₂ : ℝ) ≤ Q := le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hOneLeHTSq) hQ
  have hYPowTSqLeTauQ : 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q := hY.trans (mul_le_mul_of_nonneg_left hQTwoLeQ sc.tauPos.le)
  have hS : averagedWeightProfile.ModulusBounds2 β r sc radius3 US modulus7 Q := ⟨hQLeAux, hRadiusLeLogModulus, hLogModulusLeUS, hTwoLogModulusLe, hYPowTSqLeTauQ⟩
  obtain ⟨weights, hWeights⟩ := hK1 hN hR1 hRadiusLeLogModulus hLogModulusLeUS J
  have hB := hK2 hN hRForSecond hS hR₁ hR₂ J weights hWeights
  have hL := fun α => hDistProdBound hN hRForDist hS hQ hZcLeLogQTwo hRadiusLeLogQTwo hLogQTwoLe hY weights J₂ α
  have hc := TransferCertificate.le_comap_equiv_left (TransferCertificate.le_comap_right (TransferCertificate.le_stack hL)
    (TransferCertificate.uniform_fibers_equiv (averagedWeightProfile.splitByRowEquiv β r Φ Q₂))) (averagedWeightProfile.splitByRowEquiv β r Φ Q)
  have hc' : Le liftAdd (TransferCertificate.comap2 (averagedWeightProfile.splitByRowEquiv β r Φ Q) (TransferCertificate.uniform_fibers_equiv (averagedWeightProfile.splitByRowEquiv β r Φ Q))
      (StructuralData.stack fun α => averagedWeightProfile.matrixBlock h η β r k₀ Q weights α))
      (TransferCertificate.comap2 (averagedWeightProfile.splitByRowEquiv β r Φ Q₂) (TransferCertificate.uniform_fibers_equiv (averagedWeightProfile.splitByRowEquiv β r Φ Q₂))
        (StructuralData.stack fun α => StructuralData.stack fun b : Unit × Fin (segmentDegree β r + 1) => (J₂ (α, b.2)).toRationalApproximantFamily.toStructuralData)) _ := hc
  have hn1 : ControlledApprox (TransferCertificate.comap2 (averagedWeightProfile.splitByRowEquiv β r Φ Q) (TransferCertificate.uniform_fibers_equiv (averagedWeightProfile.splitByRowEquiv β r Φ Q))
      (StructuralData.stack fun α => averagedWeightProfile.matrixBlock h η β r k₀ Q weights α))
      (threePointCombination h Q R₀ (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)) (PrimePowerApproximation.lowDigitSum sc 6) := fun X hX => by
    rw [dist_comm]; exact hB X hX
  have hn2 : ControlledApprox (TransferCertificate.comap2 (averagedWeightProfile.splitByRowEquiv β r Φ Q₂) (TransferCertificate.uniform_fibers_equiv (averagedWeightProfile.splitByRowEquiv β r Φ Q₂))
      (StructuralData.stack fun α => StructuralData.stack fun b : Unit × Fin (segmentDegree β r + 1) => (J₂ (α, b.2)).toRationalApproximantFamily.toStructuralData))
      (StructuralData.stack fun x => (J₂ x).toRationalApproximantFamily.toStructuralData) 0 := fun X hX => by
    rw [dist_comm]
    exact Full2.NodeCombination.stack_split_reindex_approx (q := fun _ : GridParameters Φ β r => Q₂) (fun x => (J₂ x).toRationalApproximantFamily.toStructuralData) X hX
  have hfin := TransferCertificate.le_of_close_right (TransferCertificate.le_of_close_left hc' hn1) hn2
  refine TransferCertificate.le_mono_error2 hfin ?_
  set errorTerm3 : ℝ := C₅ * PrimePowerApproximation.lowDigitSum sc 6 + C₅ * η * Real.sqrt (r * Θ * (segmentDegree β r + 1)) with hErrorTermEq
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with hN'
  have hMN : (Fintype.card (GridParameters Φ β r) : ℝ) = (N : ℝ) * ((segmentDegree β r : ℝ) + 1) := by
    simp only [hN', Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hsum : Real.sqrt (∑ _α : Φ × Fin (r + 1), errorTerm3 ^ 2) = Real.sqrt N * |errorTerm3| := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq_eq_abs]
  rw [hsum]
  have hu1 : (1 : ℝ) ≤ Real.sqrt ((segmentDegree β r : ℝ) + 1) :=
    Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) (segmentDegree β r)]))
  have hsq : Real.sqrt (r * Θ * (segmentDegree β r + 1)) = Real.sqrt (r * Θ) * Real.sqrt ((segmentDegree β r : ℝ) + 1) :=
    Real.sqrt_mul hRThetaNonneg _
  have hSqrtCardEq : Real.sqrt (Fintype.card (GridParameters Φ β r)) = Real.sqrt N * Real.sqrt ((segmentDegree β r : ℝ) + 1) := by
    rw [hMN, Real.sqrt_mul (Nat.cast_nonneg _)]
  have hSqrtNNonneg : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hNM : Real.sqrt N ≤ Real.sqrt (Fintype.card (GridParameters Φ β r)) := by
    rw [hSqrtCardEq]; exact le_mul_of_one_le_right hSqrtNNonneg hu1
  have ha0 : 0 ≤ Real.sqrt ((r : ℝ) * Θ) := Real.sqrt_nonneg _
  have habs : |errorTerm3| ≤ |C₅| * PrimePowerApproximation.lowDigitSum sc 6 + |C₅| * (η * (Real.sqrt (r * Θ) * Real.sqrt ((segmentDegree β r : ℝ) + 1))) := by
    have hpos : 0 ≤ PrimePowerApproximation.lowDigitSum sc 6 + η * (Real.sqrt (r * Θ) * Real.sqrt ((segmentDegree β r : ℝ) + 1)) := by positivity
    have : errorTerm3 = C₅ * (PrimePowerApproximation.lowDigitSum sc 6 + η * (Real.sqrt (r * Θ) * Real.sqrt ((segmentDegree β r : ℝ) + 1))) := by
      rw [hErrorTermEq, hsq]; ring
    rw [this, abs_mul, abs_of_nonneg hpos, mul_add]
  have f1 := mul_le_mul_of_nonneg_left habs hSqrtNNonneg
  have f2 : Real.sqrt N * (|C₅| * PrimePowerApproximation.lowDigitSum sc 6) ≤ Real.sqrt (Fintype.card (GridParameters Φ β r)) * (|C₅| * PrimePowerApproximation.lowDigitSum sc 6) :=
    mul_le_mul_of_nonneg_right hNM (mul_nonneg (abs_nonneg _) hLowDigitSumNonneg)
  have hSqrtNProductEq : Real.sqrt N * (|C₅| * (η * (Real.sqrt (r * Θ) * Real.sqrt ((segmentDegree β r : ℝ) + 1)))) =
      |C₅| * η * Real.sqrt (r * Θ) * Real.sqrt (Fintype.card (GridParameters Φ β r)) := by
    rw [hSqrtCardEq]; ring
  have hDigitSumLeScaled : PrimePowerApproximation.lowDigitSum sc 6 ≤ PrimePowerApproximation.lowDigitSum sc 6 * Real.sqrt (Fintype.card (GridParameters Φ β r)) := le_mul_of_one_le_right hLowDigitSumNonneg hM1
  have hEtaSqrtProdNonneg : 0 ≤ η * Real.sqrt (r * Θ) * Real.sqrt (Fintype.card (GridParameters Φ β r)) := by positivity
  have hScaledDigitSumNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 6 * Real.sqrt (Fintype.card (GridParameters Φ β r)) := by positivity
  nlinarith [f1, f2, hSqrtNProductEq, hDigitSumLeScaled, hEtaSqrtProdNonneg, hScaledDigitSumNonneg, abs_nonneg C₅]

end ZetaTheory.SieveParams.WideScaleStackReduction
