/- Reading edition
Shows that shifting a nondegenerate family by an independent variable stays nondegenerate
and independent, and uses symmetries swapping these shifts to bound how much the local
pairing can drop.
-/

module
public import P.AuxiliaryBounds.L.LocalPairingStabilizerProjection
public import P.AuxiliaryBounds.N.NondegenerateDigitsAndResiduePartitions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels
open AuxiliaryTheory.PrimeCoordinates.Locality

section IsEigen
variable {N : ℕ} {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {Y : SampleDomain → Γ} {familySeq : SampleDomain → Fin N → Γ}

omit [AddCommGroup Γ] in
theorem indep_coord_complement2 {T : SampleDomain → Fin N → Γ} (hT : Uniform2 T) (k : Fin N) :
    Indep (fun ω => T ω k) (fun ω (j : {j : Fin N // j ≠ k}) => T ω j) :=
  ((nondegenerate_pair_iff (E := fun ω => T ω k) (E' := fun ω (j : {j : Fin N // j ≠ k}) => T ω j)).1
    (nondegenerate_comp_equiv hT (Equiv.piSplitAt k fun _ => Γ))).2.2

theorem shifted_family_nondegenerate_indep (hYW : Uniform2 (pair2 Y familySeq)) :
    Uniform2 (fun ω j => Y ω + familySeq ω j) ∧ Indep (fun ω j => Y ω + familySeq ω j) Y := by
  obtain ⟨-, hW, hi⟩ := nondegenerate_pair_iff.1 hYW
  exact Indep.shearMatrix hW hi.symm fun y => Equiv.addLeft fun _ => y

theorem shifted_coord_nondegenerate_indep (hYW : Uniform2 (pair2 Y familySeq)) (k : Fin N) :
    Uniform2 (fun ω => Y ω + familySeq ω k) ∧ Indep (fun ω => Y ω + familySeq ω k) familySeq := by
  obtain ⟨hY, -, hi⟩ := nondegenerate_pair_iff.1 hYW
  exact Indep.shearMatrix hY hi fun w => Equiv.addRight (w k)

end IsEigen

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] (η : FrobeniusProjectiveFiltration p W.M) (s : OnePoint (PrimeFieldClosure p))

theorem localPairing_sub_le_of_symmetric_shifts {N : ℕ} (hN : 1 ≤ N) {Γ Γ' : Type} [Fintype Γ] [AddCommGroup Γ] {L : SampleDomain → Γ'} {Y : SampleDomain → Γ}
    {familySeq : SampleDomain → Fin N → Γ} (hYW : Uniform2 (pair2 Y familySeq)) (hLIndepPair : Indep L (pair2 Y familySeq)) {z : W.M.F} (hz : InFixedPolar z)
    (hZFixed2 : Invariant2 L z) {e : (SampleDomain → Γ) → W.M.F} (he : EquivariantPolarFamily e) (c : ℝ≥0) (σ : Fin N → RenamingGroup)
    (hRenameL : ∀ j, rename2 (σ j) L = L) (hRenameLPrime : ∀ j, rename2 (σ j) Y = fun ω => Y ω + familySeq ω j)
    (hSigmaFixesFiber : ∀ j s', σ j • η.eval2 s' = η.eval2 s') :
    ProjectiveFiltration.localPairing s (z ⊞₂ e Y) η - c * pairing2 (partitionValue W Y) (e Y) - norm2 (e Y) * dist η (ProjectiveFiltration.constantLift _ (c • partitionValue W familySeq)) / √(N : ℝ) ≤
      ProjectiveFiltration.localPairing s z η := by
  classical
  obtain ⟨hY, hW, hYWRel⟩ := nondegenerate_pair_iff.1 hYW
  have hLocY : Loc Y := hY.1
  have hLocShifted : Loc familySeq := hW.1
  have hT : Uniform2 (fun ω j => Y ω + familySeq ω j) := (shifted_family_nondegenerate_indep hYW).1
  have hSumIndepY : ∀ k : Fin N, Indep (fun ω => Y ω + familySeq ω k) Y := fun k =>
    (shifted_family_nondegenerate_indep hYW).2.mono (fun ω ω' h => congrFun h k) (factors_through_self Y)
  have hSumIndepShifted : ∀ k : Fin N, Indep (fun ω => Y ω + familySeq ω k) familySeq := fun k => (shifted_coord_nondegenerate_indep hYW k).2
  have hU : ∀ k (h : k < N), Indep (fun ω => Y ω + familySeq ω ⟨k, h⟩)
      (fun ω (j : {j : Fin N // (j : ℕ) < k}) => Y ω + familySeq ω j.1) := fun k h =>
    (indep_coord_complement2 hT ⟨k, h⟩).mono (factors_through_self _) fun ω ω' h' => funext fun j =>
      congrFun h' ⟨j.1, fun hj => by have hj2 := j.2; rw [hj] at hj2; exact lt_irrefl _ hj2⟩
  have hSumDependsOnPair : ∀ k : Fin N, determinedBy (fun ω => Y ω + familySeq ω k) (pair2 Y familySeq) := fun k ω ω' h => by
    have h1 : Y ω = Y ω' := congrArg Prod.fst h
    have h2 : familySeq ω = familySeq ω' := congrArg Prod.snd h
    show Y ω + familySeq ω k = Y ω' + familySeq ω' k
    rw [h1, h2]
  have hSmulEqSumImage : ∀ k, σ k • e Y = e (fun ω => Y ω + familySeq ω k) := fun k => by
    rw [he.eqv (σ k) Y hY, hRenameLPrime k]
  have hSmulInFixedPolar : ∀ k, InFixedPolar (σ k • e Y) := fun k => by
    rw [hSmulEqSumImage k]; exact he.outputNode _ (shifted_coord_nondegenerate_indep hYW k).1
  have hSmulFixedBySum : ∀ k, Invariant2 (fun ω => Y ω + familySeq ω k) (σ k • e Y) := fun k => by
    have h := (he.eqv.perm_apply_eq_of_fixes_torsion hY).smul (σ k)
    rwa [hRenameLPrime k] at h
  have hSmulNormEq : ∀ k, norm2 (σ k • e Y) = norm2 (e Y) := fun k => by
    have h := inner_smul_smul2 (σ k) (e Y) (e Y)
    rw [MetricCone.inner_self, MetricCone.inner_self] at h
    exact (pow_left_inj₀ (MetricCone.normOf_nonneg _) (MetricCone.normOf_nonneg _) two_ne_zero).1 h
  have hPairGramSmulEq : ∀ k, pairing2 (partitionValue W (pair2 Y familySeq)) (σ k • e Y) = pairing2 (partitionValue W Y) (e Y) := fun k => by
    have hc : partitionValue W (pair2 Y familySeq) = partitionValue W (pair2 (fun ω => Y ω + familySeq ω k) familySeq) := by
      refine partitionElement_eq_of_refines (fun ω ω' h => ?_) (fun ω ω' h => ?_)
      · have h1 : Y ω + familySeq ω k = Y ω' + familySeq ω' k := congrArg Prod.fst h
        have h2 : familySeq ω = familySeq ω' := congrArg Prod.snd h
        rw [h2] at h1
        exact Prod.ext (add_right_cancel h1) h2
      · have h1 : Y ω = Y ω' := congrArg Prod.fst h
        have h2 : familySeq ω = familySeq ω' := congrArg Prod.snd h
        exact Prod.ext (show Y ω + familySeq ω k = Y ω' + familySeq ω' k by rw [h1, h2]) h2
    rw [hc, MetricCone.inner_comm, (gram_partition_pair_of_indep (W := W) (hSumIndepShifted k) (hSmulFixedBySum k)).1, ← hRenameLPrime k, ← smul_partitionElement (σ k) hLocY, inner_smul_smul2,
      MetricCone.inner_comm]
  have hSmulInFixedPolar2 : ∀ (a : ℝ≥0) {y : W.M.F}, InFixedPolar y → InFixedPolar (a • y) := fun a y hy q hq => by
    rw [MetricCone.inner_smul_left2]; exact mul_nonpos_of_nonneg_of_nonpos a.coe_nonneg (hy q hq)
  have hZeroInFixedPolar : InFixedPolar (0 : W.M.F) := fun q _ => by rw [MetricCone.gram_zero_left4]
  have hZeroFixed : ∀ {Δ : Type} (Z : SampleDomain → Δ), Invariant2 Z (0 : W.M.F) := fun Z g _ => action_zero g
  obtain ⟨e', hExtensionEq⟩ : ∃ f : ℕ → W.M.F, ∀ k (h : k < N), f k = σ ⟨k, h⟩ • e Y :=
    ⟨fun k => if h : k < N then σ ⟨k, h⟩ • e Y else 0, fun k h => by simp [h]⟩
  have key : ∀ k, k ≤ N →
      Invariant2 (pair2 Y familySeq) (MetricCone.boxSum e' k) ∧
      Invariant2 (fun ω (j : {j : Fin N // (j : ℕ) < k}) => Y ω + familySeq ω j.1) (MetricCone.boxSum e' k) ∧
      norm2 (MetricCone.boxSum e' k) ^ 2 = k * norm2 (e Y) ^ 2 ∧
      pairing2 (partitionValue W (pair2 Y familySeq)) (MetricCone.boxSum e' k) = k * pairing2 (partitionValue W Y) (e Y) ∧
      MetricCone.boxSum (fun i => z ⊞₂ e' i) k = (k : ℝ≥0) • z ⊞₂ MetricCone.boxSum e' k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [MetricCone.boxSum, Nat.cast_zero, zero_mul, MetricCone.normOf_zero, MetricCone.inner_zero_right2, MetricCone.zero_smul2,
        MetricCone.box_zero]
      exact ⟨hZeroFixed _, hZeroFixed _, by norm_num, trivial, trivial⟩
    | succ k ih =>
      intro hk
      have h : k < N := hk
      obtain ⟨hOneLeITwo, hAlphaAddThreeLeTwoPowITwo, hOneLeSecondConstant, hScaledSecondConstantLeAux, hSecondCubicLeBlockSize⟩ := ih h.le
      have hExtensionAtK : e' k = σ ⟨k, h⟩ • e Y := hExtensionEq k h
      have hExtensionFixedByPair : Invariant2 (pair2 Y familySeq) (e' k) := hExtensionAtK ▸ (hSmulFixedBySum _).mono (hSumDependsOnPair _)
      show Invariant2 (pair2 Y familySeq) (MetricCone.boxSum e' k ⊞₂ e' k) ∧
        Invariant2 (fun ω (j : {j : Fin N // (j : ℕ) < k + 1}) => Y ω + familySeq ω j.1) (MetricCone.boxSum e' k ⊞₂ e' k) ∧
        norm2 (MetricCone.boxSum e' k ⊞₂ e' k) ^ 2 = ((k + 1 : ℕ) : ℝ) * norm2 (e Y) ^ 2 ∧
        pairing2 (partitionValue W (pair2 Y familySeq)) (MetricCone.boxSum e' k ⊞₂ e' k) = ((k + 1 : ℕ) : ℝ) * pairing2 (partitionValue W Y) (e Y) ∧
        MetricCone.boxSum (fun i => z ⊞₂ e' i) k ⊞₂ (z ⊞₂ e' k) = ((k + 1 : ℕ) : ℝ≥0) • z ⊞₂ (MetricCone.boxSum e' k ⊞₂ e' k)
      refine ⟨(stabilizer_fixed_closed_subcone _).1.box _ hOneLeITwo _ hExtensionFixedByPair, ?_, ?_, ?_, ?_⟩
      · refine (stabilizer_fixed_closed_subcone _).1.box _ (hAlphaAddThreeLeTwoPowITwo.mono fun ω ω' h' => funext fun j => ?_) _ ?_
        · exact congrFun h' ⟨j.1, Nat.lt_succ_of_lt j.2⟩
        · rw [hExtensionAtK]
          exact (hSmulFixedBySum _).mono fun ω ω' h' => congrFun h' ⟨⟨k, h⟩, Nat.lt_succ_self k⟩
      · have h0 : pairing2 (MetricCone.boxSum e' k) (e' k) = 0 := by
          rw [MetricCone.inner_comm, hExtensionAtK]
          exact gram_eq_zero_of_indep (hU k h) (hSmulInFixedPolar _) (hSmulFixedBySum _) hAlphaAddThreeLeTwoPowITwo
        rw [MetricCone.normOf_box_sq, hOneLeSecondConstant, h0, hExtensionAtK, hSmulNormEq]
        push_cast; ring
      · rw [gram_box_add (W := W) hYW hOneLeITwo hExtensionFixedByPair, hScaledSecondConstantLeAux, hExtensionAtK, hPairGramSmulEq]
        push_cast; ring
      · have hb := MetricCone.smul_box_smul_same (k : ℝ≥0) 1 z
        rw [one_smul] at hb
        have hN2 : InFixedPolar ((k : ℝ≥0) • z ⊞₂ z) := by rw [hb]; exact hSmulInFixedPolar2 _ hz
        have hp := (indep_product_formulas hLIndepPair (hSmulInFixedPolar2 k hz) hz hN2 ((stabilizer_fixed_closed_subcone L).1.smul _ _ hZFixed2) hZFixed2 hOneLeITwo hExtensionFixedByPair).2.2
        rw [hSecondCubicLeBlockSize, hp, hb]
        push_cast; rfl
  obtain ⟨hBoxSumFixed, -, hSn, hBoxSumAux, hbx⟩ := key N le_rfl
  have hNNeZeroNNReal : (N : ℝ≥0) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hNNeZeroReal : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hm : runningMean (fun k => z ⊞₂ e' k) (N - 1) = z ⊞₂ (N : ℝ≥0)⁻¹ • MetricCone.boxSum e' N := by
    rw [MetricCone.inductiveMean_eq_inv_smul_sum, show ((N - 1 : ℕ) : ℝ≥0) + 1 = N by
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hN],
      Nat.sub_add_cancel hN, hbx, MetricCone.smul_box, smul_smul, inv_mul_cancel₀ hNNeZeroNNReal, one_smul]
  have hcon : ProjectiveFiltration.localPairing s (z ⊞₂ e Y) η ≤ ProjectiveFiltration.localPairing s (z ⊞₂ (N : ℝ≥0)⁻¹ • MetricCone.boxSum e' N) η := by
    rw [← hm]
    have hK : isGeodesicConvex {w : W.M.F | ProjectiveFiltration.localPairing s (z ⊞₂ e Y) η ≤ ProjectiveFiltration.localPairing s w η} := by
      intro a ha b hb t ht
      have ha' : ProjectiveFiltration.localPairing s (z ⊞₂ e Y) η ≤ ProjectiveFiltration.localPairing s a η := ha
      have hb' : ProjectiveFiltration.localPairing s (z ⊞₂ e Y) η ≤ ProjectiveFiltration.localPairing s b η := hb
      show ProjectiveFiltration.localPairing s (z ⊞₂ e Y) η ≤ ProjectiveFiltration.localPairing s (interp a b t) η
      refine le_trans ?_ (ProjectiveFiltration.local_pairing_concave η s a b t ht)
      nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 ha'), mul_nonneg ht.1 (sub_nonneg.2 hb')]
    refine iterMean_mem_convex hK (N - 1) fun i hi => ?_
    have hi' : i < N := by omega
    show ProjectiveFiltration.localPairing s (z ⊞₂ e Y) η ≤ ProjectiveFiltration.localPairing s (z ⊞₂ e' i) η
    have hx : z ⊞₂ e' i = σ ⟨i, hi'⟩ • (z ⊞₂ e Y) := by rw [smul_box2, hZFixed2 _ (hRenameL _), hExtensionEq i hi']
    rw [hx, localPairing_smul_invariant η s (hSigmaFixesFiber _)]
  have hAverageFixedByPair : Invariant2 (pair2 Y familySeq) ((N : ℝ≥0)⁻¹ • MetricCone.boxSum e' N) := (stabilizer_fixed_closed_subcone _).1.smul _ _ hBoxSumFixed
  have hShiftedPartitionFixedByPair : Invariant2 (pair2 Y familySeq) (partitionValue W familySeq) := (partitionElement_fixedByStabilizer hLocShifted).mono (snd_factors_through_pair Y familySeq)
  have hdist : dist (z ⊞₂ (N : ℝ≥0)⁻¹ • MetricCone.boxSum e' N) z = norm2 (e Y) / √(N : ℝ) := by
    have h1 := (dist_box_and_assoc_of_indep hLIndepPair hz hZFixed2 hAverageFixedByPair (hZeroFixed _)).1
    rw [MetricCone.box_zero] at h1
    rw [h1]
    show norm2 ((N : ℝ≥0)⁻¹ • MetricCone.boxSum e' N) = _
    have hs : norm2 (MetricCone.boxSum e' N) = √(N : ℝ) * norm2 (e Y) := by
      rw [← Real.sqrt_sq (MetricCone.normOf_nonneg (MetricCone.boxSum e' N)), hSn, Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq (MetricCone.normOf_nonneg _)]
    have hSqrtNMulSelf : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hr0 : √(N : ℝ) ≠ 0 := fun h0 => hNNeZeroReal (by rw [← hSqrtNMulSelf, h0, zero_mul])
    rw [MetricCone.normOf_smul, hs, NNReal.coe_inv, NNReal.coe_natCast]
    generalize √(N : ℝ) = r at hSqrtNMulSelf hr0 ⊢
    rw [← hSqrtNMulSelf]
    field_simp
  have hGramZShiftedZero : pairing2 z (partitionValue W familySeq) = 0 := gram_eq_zero_of_indep hLIndepPair hz hZFixed2 hShiftedPartitionFixedByPair
  have hGramBoxEqAverage : pairing2 (z ⊞₂ (N : ℝ≥0)⁻¹ • MetricCone.boxSum e' N) (partitionValue W familySeq) = pairing2 ((N : ℝ≥0)⁻¹ • MetricCone.boxSum e' N) (partitionValue W familySeq) := by
    have hp := (indep_product_formulas hLIndepPair hz hZeroInFixedPolar (by rwa [MetricCone.box_zero]) hZFixed2 (hZeroFixed _) hAverageFixedByPair hShiftedPartitionFixedByPair).2.1
    rwa [MetricCone.zero_box, MetricCone.inner_zero_right2, zero_add] at hp
  have hGramYBoxSumNonneg : 0 ≤ pairing2 (partitionValue W Y) (MetricCone.boxSum e' N) := by
    refine le_trans (le_of_eq ?_) (MetricCone.sum_inner_le_inner_sum (partitionValue W Y) e' N)
    refine (Finset.sum_eq_zero fun i hi => ?_).symm
    have hi' := Finset.mem_range.1 hi
    rw [hExtensionEq i hi', MetricCone.inner_comm]
    exact gram_eq_zero_of_indep (hSumIndepY _) (hSmulInFixedPolar _) (hSmulFixedBySum _) (partitionElement_fixedByStabilizer hLocY)
  have hGramAverageLe : pairing2 ((N : ℝ≥0)⁻¹ • MetricCone.boxSum e' N) (partitionValue W familySeq) ≤ pairing2 (partitionValue W Y) (e Y) := by
    have hb := MetricCone.inner_box_left_of_compatible ((N : ℝ≥0)⁻¹ • MetricCone.boxSum e' N) (partitionValue W Y) (partitionValue W familySeq)
    rw [← (partitionElement_pair_of_indep (W := W) hYWRel).1, MetricCone.inner_comm _ (partitionValue W (pair2 Y familySeq)), MetricCone.inner_comm _ (partitionValue W Y),
      MetricCone.inner_smul_right2, MetricCone.inner_smul_right2, hBoxSumAux, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_cancel_left₀ hNNeZeroReal] at hb
    have : 0 ≤ (N : ℝ)⁻¹ * pairing2 (partitionValue W Y) (MetricCone.boxSum e' N) := mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) hGramYBoxSumNonneg
    linarith
  have hq := ProjectiveFiltration.local_pairing_mixed_diff_le η (ProjectiveFiltration.constantLift _ (c • partitionValue W familySeq)) s (z ⊞₂ (N : ℝ≥0)⁻¹ • MetricCone.boxSum e' N) z
  rw [ProjectiveFiltration.extension_basic, ProjectiveFiltration.extension_basic, MetricCone.inner_smul_right2, MetricCone.inner_smul_right2, hGramBoxEqAverage, hGramZShiftedZero, hdist] at hq
  have hc : (c : ℝ) * pairing2 ((N : ℝ≥0)⁻¹ • MetricCone.boxSum e' N) (partitionValue W familySeq) ≤ c * pairing2 (partitionValue W Y) (e Y) :=
    mul_le_mul_of_nonneg_left hGramAverageLe c.coe_nonneg
  have hr : norm2 (e Y) / √(N : ℝ) * dist η (ProjectiveFiltration.constantLift _ (c • partitionValue W familySeq)) =
      norm2 (e Y) * dist η (ProjectiveFiltration.constantLift _ (c • partitionValue W familySeq)) / √(N : ℝ) := by ring
  linarith

end ZeroEstimates.Cone
