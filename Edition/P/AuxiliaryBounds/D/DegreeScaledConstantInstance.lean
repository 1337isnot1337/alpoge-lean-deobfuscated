/- Reading edition
Proves a quantitative statement holds with constant 300 times the degree of the Galois
number field, unpacking regularity, scale and modulus hypotheses.
-/

module
public import P.AuxiliaryBounds.P.PositivePathHypothesisStatementPart2
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.S.ScaledSupportFibresAndPairedDigitSums
public import P.AuxiliaryBounds.B.BranchBoxPrimePowerEstimates
public import P.AuxiliaryBounds.N.NumberFieldScaleAndDefectEstimates
public import P.AuxiliaryBounds.B.BranchCertificateShearCompatibility
public import P.AuxiliaryBounds.S.ShiftedHeightResidueRescaling
public import P.AuxiliaryBounds.B.BalancedLatticeSampling
public import P.AuxiliaryBounds.G.GeneralPositionDataExistence
public import P.AuxiliaryBounds.G.GeneralPositionFiberErrorBounds
public import P.AuxiliaryBounds.G.GeneralPositionCountingBounds
public import P.AuxiliaryBounds.M.MeanSquareAndTowerAssembly
public import P.AuxiliaryBounds.P.PartitionNormBounds
public import P.AuxiliaryBounds.P.PairVectorNondegeneracy

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.ProfileSteps

set_option maxHeartbeats 800000 in
theorem positivePathHypothesis_holds (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : positivePathHypothesis L := by
  refine ⟨300 * Module.finrank ℚ L, ?_⟩
  intro w β ω S G hR Y n N' _ hThin hq hlq hExpansion
  have hdc : Fintype.card w.D = Module.finrank ℚ L := w.card_index_eq_finrank2
  rw [← hdc] at hThin hExpansion ⊢
  set d := Fintype.card w.D with hdDef
  have hS : (100 : ℝ) ≤ S := hR.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hc : w.supportedSet ^ 10 ≤ S := hR.2.2
  have hIn : w.Support2 ω := hR.2.1
  have hc1 : 100 ≤ w.supportedSet := w.reduction8.hundred
  have hOneLeD : 1 ≤ d := w.one_le_card_index
  have hDegreeBound : (d : ℝ) ≤ w.supportedSet := w.card_index_le_scale
  have hD : 0 < d := hOneLeD
  have hSFifthLeY : S ^ 5 ≤ (Y : ℝ) := by
    refine le_trans (pow_le_pow_right₀ hS1 ?_) hExpansion
    omega
  have hTwoLeY : 2 ≤ Y := by
    have h1 : (2 : ℝ) ≤ Y := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 5]
    exact_mod_cast h1
  have hq' : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N' := by exact_mod_cast hq
  have hDMulLogLeHalf : (d : ℝ) * Real.log ((Y : ℝ) * N') ≤ S / 2 := by exact_mod_cast hlq
  have hN2 : 2 ≤ N' := by
    have hYPos5 : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
    have hOneLeTwoY2 : (1 : ℝ) ≤ 2 * Y := by
      have : (2 : ℝ) ≤ Y := by exact_mod_cast hTwoLeY
      linarith
    have h1 : 2 * (Y : ℝ) ≤ (2 * (Y : ℝ)) ^ (n + 6) := le_self_pow₀ hOneLeTwoY2 (by omega)
    have h2 : (2 : ℝ) ≤ N' := by nlinarith
    exact_mod_cast h2
  haveI : NeZero Y := ⟨by omega⟩
  haveI : NeZero N' := ⟨by omega⟩
  set T := hThin.exists_geometric_base_change with hT
  have hThinLeft := hThin.1
  refine ⟨T.V β N', T.branch_pair_condition_of_box_bound β hTwoLeY hN2 hS1 hSFifthLeY hIn hThinLeft (inv_le_one_of_one_le₀ (one_le_pow₀ hS1)) hq, ?_⟩
  intro t k B i₀ ht hk hKBound hTwoLe hBS hn om hom hle hStep _
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := ω.weightSum3
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have num := fun P (hP : P ∈ ω.S) =>
    w.branch_box_error_bounds hS hc hc1 hOneLeD hDegreeBound ht hk hKBound (hThinLeft P hP).1 (hThinLeft P hP).2 hq' hDMulLogLeHalf
  obtain ⟨-, ⟨hOneLeH, hKAux, -, h3, -, hOneLeTwoY, hζ⟩, -, -, -, -, -⟩ := num P₀ hP₀
  set e : ℝ := 1 / (2 * (B : ℝ)) with he
  have hB : (2 : ℝ) ≤ B := by exact_mod_cast hTwoLe
  have he0 : 0 < e := by positivity
  have hELeQuarter : e ≤ 1 / 4 := by
    rw [he]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hn1 : 1 ≤ n := by omega
  have hyps : ProfileHypotheses t ((k : ℝ) * t) e S k i₀ n om :=
    { t_pos := by nlinarith [one_le_pow₀ (n := 300 * d) hS1]
      k_pos := by
        have : (1 :  ℝ) ≤ k := le_trans (one_le_pow₀ hS1) hk
        exact_mod_cast this
      hLamEq7 := rfl
      tPowInvPos := he0
      power_bound := hELeQuarter
      hNBound5 := by
        have h1 : (1 : ℝ) / (2 * e) = B := by rw [he]; field_simp
        rw [h1]; exact_mod_cast hn
      toBoundedStep := hom
      omega_le := hle
      hOmegaStep := hStep }
  have h7 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) := fun P hP => by
    have h1 : (7 : ℝ) < Y := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 5]
    have h2 := (hThinLeft P hP).1
    have h3 : 7 < Y := by exact_mod_cast h1
    omega
  have hM2 : 2 ≤ w.cosetFiberSize Y N' := by
    unfold Setup2.cosetFiberSize
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc 2 * Y ≤ Y * N' := by nlinarith
      _ ≤ (Y * N') ^ d := Nat.le_self_pow (by omega) _
  have hex : ∀ P (hP : P ∈ ω.S), ∃ E : Fin 2 → SampleDomain → ZMod ((P : ℕ) ^ n),
      Uniform2 (pair2 (E 0) (E 1)) ∧ w.Bounds5 P n (tau2 S) E (T.V β N') ∧
      ∀ᶠ I in atTop, ∀ [Fintype (Lift.finiteStabilizer (restrictTo (w.branchIndexSet Y N')) I)],
        Nonempty (GeneralPosition2.GeneralPositionData (w.sys P (h7 P hP)) n (E 0) (T.rescale6 P n (E 1)) t ((k : ℝ) * t) e S k i₀ om
          (w.branchIndexSet Y N') (Lift.finiteStabilizer (restrictTo (w.branchIndexSet Y N')) I) (T.avoidingResidues β P n (w.branchBoxWidth Y S) k)
          (w.decodeTaggedCoefficients β (H' := w.branchBoxWidth Y S)) (w.taggedSample β (H' := w.branchBoxWidth Y S)) (T.shiftedBranchLabel β P (H' := w.branchBoxWidth Y S))
          (T.normalizedBranchResidue P n) (T.integerBranchValue β N') (LocalEstimates10.inverseSumScale S k) (1 / k) (S⁻¹ ^ 30) S (w.branchEntropyError S P n Y N')
          ((S⁻¹ ^ 30) ^ 2 / 4) (w.branchBoundaryError Y S) (1 / (w.branchBoxWidth Y S : ℝ))) := by
    intro P hP
    obtain ⟨⟨hnS, hnp, hNumAux, hKCube, hNumericalBound, -, hLogLt⟩, ⟨hEvalAux, -, hEval, hTLe, hProductAux, -, hζ'⟩, -,
      ⟨hPowLeN2, hQ, -, hTauPowBound, hNormBound34, -, hRatioLeOne4, -⟩, ⟨hErrorTermNonneg3, hDerivedEstimate, hδ1, -⟩, ⟨hZNonneg3, hDeltaLe19⟩, -⟩ := num P hP
    have hPrimeLower := (hThinLeft P hP).1
    have hPLeTwoY : (P : ℕ) ≤ 2 * Y := by
      have h1 := (hThinLeft P hP).2
      have hz : (S ^ (300 * d))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
      have hYPos5 : (0 : ℝ) ≤ Y := by positivity
      have h2 : (P : ℝ) ≤ 2 * Y := by nlinarith
      exact_mod_cast h2
    obtain ⟨E, hResidueE, -, hResidueBound⟩ := T.exists_nondegenerate_mod_approx2 β hTwoLeY hN2 (hIn hP) hPrimeLower hPowLeN2
    have hTransposeE : Uniform2 (fun o α => E α o) := by
      have h1 : (fun o α => E α o) = fun o α => ![E 0, E 1] α o := by
        funext o α; fin_cases α <;> rfl
      rw [h1]; exact nondegenerate_vec_iff_pair.2 hResidueE
    have hResidueCondition : w.Bounds5 P n (LocalEstimates10.totalLocalDefect P n N') E (T.V β N') :=
      ⟨hTransposeE, fun α => by unfold LocalEstimates10.totalLocalDefect; exact_mod_cast hResidueBound α⟩
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
    have hTauBound := T.bounds_digitPair β hIn hP hn1 hResidueCondition
    have hτ1 : w.branchResidueError S P n Y N' ≤ 1 :=
      hRatioLeOne4.trans (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1))
    have hSqrtLogLeS : Real.sqrt (2 * Real.log ((Y : ℝ) * w.cosetFiberSize Y N')) ≤ S :=
      le_trans (le_add_of_nonneg_right zero_le_one) hLogLt
    have hL := T.branch_local_condition_of_residues β (k := k) hIn hP hn1 hTwoLeY hN2 hPrimeLower hPLeTwoY hQ hS hc hc1 hDegreeBound hζ' hResidueCondition hτ1 hEvalAux hTLe hProductAux
      (by omega) hSqrtLogLeS
    obtain ⟨hcard, -⟩ := T.avoidingResidues_spec β P n (w.branchBoxWidth Y S) k (by omega)
    have hPartitionNormAddOneLeS : norm2 (partitionValue (w.core P).W' (restrictTo (w.branchIndexSet Y N'))) + 1 ≤ S := by
      have h1 := (partition_norms_le_sqrt_two_log (w.core P).W' hTwoLeY hM2).1
      change norm2 (partitionValue (w.core P).W' (restrictTo (ZeroEstimates.sourceDigitIndices Y (w.cosetFiberSize Y N')))) + 1 ≤ S
      exact le_trans (by linarith only [h1]) hLogLt
    refine ⟨E, hResidueE, ⟨hTransposeE, fun α => (hResidueCondition.2 α).trans hNormBound34⟩, ?_⟩
    exact GeneralPosition2.nonempty_general_position_data (w.sys P (h7 P hP)) w.uniform_zilber_pink_of_reduction hyps (nondegenerate_vec_iff_pair.1 hTauBound.1)
      (fun i => T.digitPair_dependsOn β hTwoLeY hN2 i) hTauBound hL hcard hS1 hnS hnp hPartitionNormAddOneLeS hNumAux (hDeltaLe19.trans
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1))) hZNonneg3 hKCube hNumericalBound hTauPowBound hErrorTermNonneg3 (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hDerivedEstimate hδ1
      (by positivity)
  choose E hResidueE hEq11 hI using hex
  have hEventuallyAllPrimes : ∀ᶠ I in atTop, ∀ P ∈ ω.S, ∀ hP : P ∈ ω.S,
      ∀ [Fintype (Lift.finiteStabilizer (restrictTo (w.branchIndexSet Y N')) I)],
        Nonempty (GeneralPosition2.GeneralPositionData (w.sys P (h7 P hP)) n (E P hP 0) (T.rescale6 P n (E P hP 1)) t ((k : ℝ) * t) e S k i₀
          om (w.branchIndexSet Y N') (Lift.finiteStabilizer (restrictTo (w.branchIndexSet Y N')) I) (T.avoidingResidues β P n (w.branchBoxWidth Y S) k)
          (w.decodeTaggedCoefficients β (H' := w.branchBoxWidth Y S)) (w.taggedSample β (H' := w.branchBoxWidth Y S)) (T.shiftedBranchLabel β P (H' := w.branchBoxWidth Y S))
          (T.normalizedBranchResidue P n) (T.integerBranchValue β N') (LocalEstimates10.inverseSumScale S k) (1 / k) (S⁻¹ ^ 30) S (w.branchEntropyError S P n Y N')
          ((S⁻¹ ^ 30) ^ 2 / 4) (w.branchBoundaryError Y S) (1 / (w.branchBoxWidth Y S : ℝ))) :=
    (eventually_all_finset ω.S).2 fun P hP => (hI P hP).mono fun I hx _ _ => hx
  obtain ⟨I, hI2⟩ := hEventuallyAllPrimes.exists
  haveI : Finite (Lift.finiteStabilizer (restrictTo (w.branchIndexSet Y N')) I) := Lift.finite_finiteStabilizer _ _
  letI : Fintype (Lift.finiteStabilizer (restrictTo (w.branchIndexSet Y N')) I) := Fintype.ofFinite _
  have hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0) := by positivity
  have hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ he0.le]
    linarith
  have hZetaEstimate := T.house_branch_le_sq β hc1 hDegreeBound hζ hS h3 hOneLeTwoY
  have hScaleEstimate := T.branch_ne_zero β hc1 hDegreeBound hS hc h3
  refine ⟨Fin k → (Bool × (w.D → Fin (w.branchBoxWidth Y S))) × Lift.finiteStabilizer (restrictTo (w.branchIndexSet Y N')) I, inferInstance,
    ⟨w.defaultIndexFamily hKAux⟩, T.branchTestFamily β N' t (1 / 2 + e.toNNReal) hTwoLeY hN2 hD hKAux hθ hθ₁ hZetaEstimate hScaleEstimate, ?_⟩
  intro P hP
  obtain ⟨F⟩ := hI2 P hP hP
  obtain ⟨-, -, -, -, -, -, ⟨hFinalLeft, hFinalRight⟩⟩ := num P hP
  have hs := AuxConstruction.fiber_average_estimate T β (h7 P hP) hIn hP hn1 (hResidueE P hP) F hTwoLeY hN2 hD hKAux hθ hθ₁ hZetaEstimate hScaleEstimate
    hFinalLeft hFinalRight hS1
  exact ⟨hs.1, E P hP, hEq11 P hP, hs.2⟩

end ZeroEstimates.Field.Quantitative2
