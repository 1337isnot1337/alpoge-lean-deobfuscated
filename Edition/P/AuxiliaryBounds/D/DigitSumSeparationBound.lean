/- Reading edition
Shows cut-out weights are admissible, nondegeneracy survives invertible linear
combinations, and lower bounds the squared distance between digit sums after a unit twist
of the first labeling.
-/

module
public import P.AuxiliaryBounds.L.LayeredDigitSumIdentities
public import P.AuxiliaryBounds.C.ConeMomentBounds
public import P.AuxiliaryBounds.W.WeightedSupportSystemLinearity
public import P.PrimeCoordinates.T.TransportedProjectiveLinePairs
public import P.AuxiliaryBounds.T.TwoFormConeModel
public import P.AuxiliaryBounds.P.PAdicDigitSeparation
public import P.AuxiliaryBounds.W.WeightedSupportGramComputations
public import P.AuxiliaryBounds.M.MatrixInvariantFamilySumApproximations
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
public import P.AuxiliaryBounds.S.ShearUpdatesPreserveNondegeneracy
public import P.AuxiliaryBounds.N.NondegenerateFamiliesAndWeightedSupport
public import P.AuxiliaryBounds.P.PencilLiftMonotonicityAndShears
public import P.AuxiliaryBounds.D.DigitFlatSubconeForResidueFamilies
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3
public import P.AuxiliaryBounds.B.BoxSumControlledApproximation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.DigitSeparation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace ZeroEstimates.Cone


variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem isAdmissibleWeight_cutOut {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (i : ℕ) : isAdmissibleWeight p (ZeroEstimates.cut2 p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  refine ⟨(hm i).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (hB i μ)

theorem nondegenerate_digit_comp2 {m : ℕ} {E V : SampleDomain → ZMod (p ^ m)} (hE : Uniform2 (pair2 E V)) {i : ℕ} (hi : i < m) :
    Uniform2 (pair2 (slotCompression p i ∘ E) (slotCompression p i ∘ V)) := by
  have h := Uniform2.reindex3 (Uniform2.pair_digits hE) (i := fun α : Fin 2 => (α, (⟨i, hi⟩ : Fin m)))
    (fun α β h => (Prod.ext_iff.1 h).1)
  refine nondegenerate_fin_two_iff_pair.1 ?_
  convert h using 1
  funext ω α
  fin_cases α <;> rfl

theorem nondegenerate_linear_comb {e f : SampleDomain → ZMod p} (hE : Uniform2 (pair2 e f)) {b : ZMod p} (hb : b ≠ 0) (k : ZMod p) :
    Uniform2 fun ω => b * e ω + k * f ω := by
  have h := EffectiveMixedShimuraModelForm.SignedDigits.nondegenerate_update_unimodular (E := ![e, f]) (α := 0) (γ := 1) (Uniform2.fin_two_of_pair hE) (by decide)
    (Ne.isUnit hb) k
  simpa using Uniform2.one2 h 0

variable {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}
  {a c : ℕ → ℝ → ℝ≥0} {E₁ E₂ : SampleDomain → ZMod (p ^ (n + 1))}

theorem digitSum_dist_sq_lower (ha : IsDecreasingProfile (n + 1) a) (hc : IsDecreasingProfile n c) (hE : Uniform2 (pair2 E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    2 * ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (a (m + 1) - c m)) (ZeroEstimates.cut2 p (a (m + 1) - c m)) ≤
      dist (layeredDigitSum S (n + 1) a E₁ ⊞₂ layeredDigitSum S (n + 1) c E₂)
        (layeredDigitSum S (n + 1) a (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ layeredDigitSum S (n + 1) c E₂) ^ 2 := by
  have hp : 3 ≤ p := le_trans (by norm_num) S.hSevenLeP4
  obtain ⟨A, hA⟩ := ha.2.1
  set ϱ : ℝ≥0 := A + 1 with hRhoDef3
  have haZeroLeRho : ∀ μ ∈ admissibleInterval p, a 0 μ ≤ ϱ := fun μ _ => (hA 0 μ).trans (le_add_of_nonneg_right zero_le_one)
  have hc1 : IsDecreasingProfile (n + 1) c := ⟨hc.1, hc.2.1, hc.2.2.1, fun m hm => hc.2.2.2 m (by omega)⟩
  set T : SampleDomain → ZMod p := slotCompression p n ∘ E₂ with hT
  set R : SampleDomain → ZMod (p ^ n) := reduce2 p n ∘ E₂ with hR
  set V : SampleDomain → ZMod (p ^ (n + 1)) := fun ω => consDigit n (T ω) (R ω) with hV
  set L : SampleDomain → ZMod (p ^ (n + 1)) := fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω with hL
  set L' : SampleDomain → ZMod (p ^ (n + 1)) := fun ω => (β : ZMod (p ^ (n + 1))) * E₁ ω + κ * V ω with hL'
  set F : W.M.F := ϱ • partitionValue W T with hF
  set outputA := layeredDigitSum S (n + 1) a E₁ with hPa
  set outputC := layeredDigitSum S (n + 1) c E₂ with hPc
  set outputL := layeredDigitSum S (n + 1) a L with hAnalytic8
  set outputLPrime := layeredDigitSum S (n + 1) a L' with hOutputLPrimeEq
  have hEOneNondeg : Uniform2 E₁ := hE.of_pair_left
  have hETwoNondeg : Uniform2 E₂ := hE.snd
  have hJointFamily := nondeg_split_top_digit (n := n) hE
  have hExtendedFamily := nondeg_unit_combination_split (n := n) hE β κ
  have hBaseFamily := nondegenerate_of_compress_decomp (n := n) hE
  have hTNondeg : Uniform2 T := hJointFamily.snd
  have hRNondeg : Uniform2 R := hJointFamily.of_pair_left.snd
  have hVNondeg : Uniform2 V := hBaseFamily.snd
  have hLNondeg : Uniform2 L := (ExpansionData2.nondegenerate_update_unimodular hE β _).of_pair_left
  have hLPrimeNondeg : Uniform2 L' := hExtendedFamily.of_pair_left.of_pair_left
  have hFixedAdd : ∀ {Γ : Type} {Z : SampleDomain → Γ} {x y : W.M.F}, Invariant2 Z x → Invariant2 Z y → Invariant2 Z (x ⊞₂ y) :=
    fun hx hy g hg => by rw [smul_box2, hx g hg, hy g hg]
  have hOutputAFixedByEOne : Invariant2 E₁ outputA := (equivariant_polar_layered_digit_sum S ha).eqv.perm_apply_eq_of_fixes_torsion hEOneNondeg
  have hOutputCFixedByR : Invariant2 R outputC := (layered_digit_sum_truncate S hc (Nat.le_succ n) hETwoNondeg).1
  have hOutputLFixedByL : Invariant2 L outputL := (equivariant_polar_layered_digit_sum S ha).eqv.perm_apply_eq_of_fixes_torsion hLNondeg
  have hOutputLPrimeFixed : Invariant2 L' outputLPrime := (equivariant_polar_layered_digit_sum S ha).eqv.perm_apply_eq_of_fixes_torsion hLPrimeNondeg
  have hFFixedByT : Invariant2 T F := ((partition_equivariant_polar (W := W)).eqv.smul ϱ).perm_apply_eq_of_fixes_torsion hTNondeg
  have hFInFixedPolar : InFixedPolar F := ((partition_equivariant_polar (W := W)).eqv.smul ϱ |>.perm_apply_eq_of_fixes_torsion hTNondeg) |> fun _ => (partition_equivariant_polar.outputNode T hTNondeg).smul ϱ
  have hOutputAInFixedPolar : InFixedPolar outputA := (equivariant_polar_layered_digit_sum S ha).outputNode E₁ hEOneNondeg
  have hOutputCInFixedPolar : InFixedPolar outputC := (equivariant_polar_layered_digit_sum S hc1).outputNode E₂ hETwoNondeg
  have hEOneFromPair : determinedBy E₁ (pair2 E₁ R) := fun _ _ h => congrArg Prod.fst h
  have hRFromPair : determinedBy R (pair2 E₁ R) := fun _ _ h => congrArg Prod.snd h
  have hLFromPair : determinedBy L (pair2 E₁ R) := determined_by_low_part _ _
  have hTFromETwo : determinedBy T E₂ := fun _ _ h => by simp only [hT, Function.comp_apply, h]
  have hRFromETwo : determinedBy R E₂ := fun _ _ h => by simp only [hR, Function.comp_apply, h]
  have hLPrimeFromPair : determinedBy L' (pair2 L' T) := fun _ _ h => congrArg Prod.fst h
  have hTFromPair : determinedBy T (pair2 L' T) := fun _ _ h => congrArg Prod.snd h
  have hTIndepEOneR : Indep T (pair2 E₁ R) := hJointFamily.linear_independent_of_cover.symm
  have hRIndepLPrimeT : Indep R (pair2 L' T) := hExtendedFamily.linear_independent_of_cover.symm
  have hLIndepT : Indep L T := hJointFamily.linear_independent_of_cover.mono hLFromPair fun _ _ h => h
  have d0 : dist (F ⊞₂ (outputA ⊞₂ outputC)) (F ⊞₂ (outputL ⊞₂ outputC)) = dist (outputA ⊞₂ outputC) (outputL ⊞₂ outputC) :=
    (dist_box_and_assoc_of_indep hTIndepEOneR hFInFixedPolar hFFixedByT (hFixedAdd (hOutputAFixedByEOne.mono hEOneFromPair) (hOutputCFixedByR.mono hRFromPair)) (hFixedAdd (hOutputLFixedByL.mono hLFromPair) (hOutputCFixedByR.mono hRFromPair))).1
  have hSwapFOutputA : F ⊞₂ (outputA ⊞₂ outputC) = outputA ⊞₂ (F ⊞₂ outputC) := by
    rw [(dist_box_and_assoc_of_indep hTIndepEOneR hFInFixedPolar hFFixedByT (hOutputAFixedByEOne.mono hEOneFromPair) (hOutputCFixedByR.mono hRFromPair)).2, box_comm F outputA,
      ← (dist_box_and_assoc_of_indep hE.linear_independent_of_cover hOutputAInFixedPolar hOutputAFixedByEOne (hFFixedByT.mono hTFromETwo) (hOutputCFixedByR.mono hRFromETwo)).2]
  have hLPrimeFormula : (fun ω => L ω + (κ : ZMod (p ^ (n + 1))) * ((T ω).val : ZMod (p ^ (n + 1)))) = L' := by
    funext ω
    simp only [hL, hL', hV, consDigit]
    rw [show (p : ZMod (p ^ (n + 1))) * κ * E₂ ω = κ * ((p : ZMod (p ^ (n + 1))) * E₂ ω) by ring, p_mul_eq_up_reduce]
    simp only [hR, Function.comp_apply]
    ring
  have shift : outputL ⊞₂ F = outputLPrime ⊞₂ F := by
    have h := layeredDigitSum_shift_absorbed S (fun t : ZMod p => (κ : ZMod (p ^ (n + 1))) * (t.val : ZMod (p ^ (n + 1)))) ha haZeroLeRho hLNondeg hLIndepT
    rw [hLPrimeFormula] at h
    exact h.symm
  have hOutputLShift : F ⊞₂ (outputL ⊞₂ outputC) = outputLPrime ⊞₂ (F ⊞₂ outputC) := by
    rw [(dist_box_and_assoc_of_indep hTIndepEOneR hFInFixedPolar hFFixedByT (hOutputLFixedByL.mono hLFromPair) (hOutputCFixedByR.mono hRFromPair)).2, box_comm F outputL, shift]
    have h1 := (dist_box_and_assoc_of_indep hRIndepLPrimeT hOutputCInFixedPolar hOutputCFixedByR (hFFixedByT.mono hTFromPair) (hOutputLPrimeFixed.mono hLPrimeFromPair)).2
    calc (outputLPrime ⊞₂ F) ⊞₂ outputC = outputC ⊞₂ (F ⊞₂ outputLPrime) := by rw [box_comm, box_comm outputLPrime F]
      _ = (outputC ⊞₂ F) ⊞₂ outputLPrime := h1
      _ = outputLPrime ⊞₂ (F ⊞₂ outputC) := by rw [box_comm, box_comm        outputC F]
  set gammaAux : ℕ → ℝ → ℝ≥0 := fun i => if i = 0 then (fun _ => ϱ) else ZeroEstimates.cut2 p (c (i - 1)) with hSlotEq
  have hGammaAuxAdmis : ∀ i, isAdmissibleWeight p (gammaAux i) := by
    intro i
    rcases i with _ | i
    · simp only [hSlotEq, ite_true]
      exact ⟨measurable_const, ⟨ϱ, by rintro _ ⟨μ, -, rfl⟩; simp⟩⟩
    · simp only [hSlotEq, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      exact isAdmissibleWeight_cutOut hc i
  have hSlotZeroVEqT : slotCompression p 0 ∘ V = T := funext fun ω => digit_zero_consDigit _ _
  have hProjectionVEqR : down3 p n ∘ V = R := funext fun ω => down_consDigit _ _
  have hSlotSuccVEqSlotR : ∀ i, slotCompression p (i + 1) ∘ V = slotCompression p i ∘ R := fun i => funext fun ω => by
    simp only [Function.comp_apply, hV]
    rw [← digit_down, down_consDigit]
  have hEOneVFamilyNondeg : Uniform2 fun ω α => ![E₁, V] α ω := Uniform2.fin_two_of_pair hBaseFamily
  obtain ⟨𝒦, hKernelWitness⟩ := exists_digit_support_flat D hEOneVFamilyNondeg
  have hDigitSumShift : F ⊞₂ digitWeightedSum D n (fun i => ZeroEstimates.cut2 p (c i)) R = digitWeightedSum D (n + 1) gammaAux V := by
    have hb : ∀ i < n + 1, D.digitCone (gammaAux i) (slotCompression p i ∘ V) ∈ 𝒦 := fun i hi => by
      simpa using hKernelWitness.digitCone (hGammaAuxAdmis i) 1 i hi
    unfold digitWeightedSum
    rw [DigitPartitionGeometry.finset_box_sum_range_succ_head hKernelWitness.flat hb, hSlotZeroVEqT]
    congr 1
    · simp only [hF, hSlotEq, ite_true]
      rw [show (fun _ : ℝ => ϱ) = ϱ • (fun _ : ℝ => (1 : ℝ≥0)) by funext; simp,
        WeightedSupportData.smul D (γ := fun _ => 1) ⟨measurable_const, ⟨1, by rintro _ ⟨μ, -, rfl⟩; simp⟩⟩ hTNondeg]
      rw [show (fun _ : ℝ => (1 : ℝ≥0)) = 1 from rfl, D.one T hTNondeg]
    · refine finsetBoxSum_congr fun i _ => ?_
      rw [hSlotSuccVEqSlotR i]
      simp [hSlotEq]
  have hOutputCEq : outputC = layeredDigitSum S n c R := (layered_digit_sum_truncate S hc (Nat.le_succ n) hETwoNondeg).2
  have hTIndepR : Indep T R := (Indep.mono hJointFamily.linear_independent_of_cover hRFromPair fun _ _ h => h).symm
  have hOutputRFixedByR : Invariant2 R (layeredDigitSum S n c R) := by rw [← hOutputCEq]; exact hOutputCFixedByR
  have nb := DigitPartitionGeometry.controlled_approx_box_add_of_indep hTIndepR hFInFixedPolar hFFixedByT (prefix_partition_sum_polar_and_fixed hRNondeg).2 hOutputRFixedByR
    ((equivariant_polar_weighted_digit_sum (D := D) (isAdmissibleWeight_cutOut hc)).eqv.perm_apply_eq_of_fixes_torsion hRNondeg) ((n : ℝ≥0) / ϱ) (cone_construction_compatible S hc hRNondeg)
  have e1 : prefixPartitionSum W (n + 1) V = ((n : ℝ≥0) / ϱ) • F ⊞₂ prefixPartitionSum W n R := by
    rw [(prefix_partition_sum_succ hVNondeg).1, hSlotZeroVEqT, hProjectionVEqR, hF, smul_smul, div_mul_cancel₀ _ (by positivity : ϱ ≠ 0)]
  have n1 : PrimeCoordinates.ControlledApprox (prefixPartitionSum W (n + 1) V) (F ⊞₂ outputC) (digitWeightedSum D (n + 1) gammaAux V) := by
    rw [e1, hOutputCEq, ← hDigitSumShift]
    exact nb
  have : Fact (1 < p ^ (n + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero n) (Fact.out : p.Prime).one_lt⟩
  set g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (n + 1))) := !![(β : ZMod (p ^ (n + 1))), (κ : ZMod (p ^ (n + 1))); 0, 1]
    with hg
  set g₁ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (n + 1))) := !![1, 0; 0, 1] with hg₁
  have hgUnit : IsUnit g := (Matrix.isUnit_iff_isUnit_det _).2 (by simp [hg, Matrix.det_fin_two_of])
  have hgOneUnit : IsUnit g₁ := (Matrix.isUnit_iff_isUnit_det _).2 (by simp [hg₁, Matrix.det_fin_two_of])
  have hgFirstEqLPrime : ratio_scalar_descends (g 0) ![E₁, V] = L' := by funext ω; simp [ratio_scalar_descends, Fin.sum_univ_two, hg, hL']
  have hgSecondEqV : ratio_scalar_descends (g 1) ![E₁, V] = V := by funext ω; simp [ratio_scalar_descends, Fin.sum_univ_two, hg]
  have hgOneFirstEqEOne : ratio_scalar_descends (g₁ 0) ![E₁, V] = E₁ := by funext ω; simp [ratio_scalar_descends, Fin.sum_univ_two, hg₁]
  have hgOneSecondEqV : ratio_scalar_descends (g₁ 1) ![E₁, V] = V := by funext ω; simp [ratio_scalar_descends, Fin.sum_univ_two, hg₁]
  have hSlotZeroZero : slotCompression p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by simp [slotCompression]
  have hSlotZeroOne : slotCompression p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by simp [slotCompression, ZMod.val_one]
  have hgFirstDigitFormula : ∀ i, digitLinearCombination i (g 0) ![E₁, V] = fun ω => slotCompression p 0 (β : ZMod (p ^ (n + 1))) * slotCompression p i (E₁ ω) +
      slotCompression p 0 (κ : ZMod (p ^ (n + 1))) * slotCompression p i (V ω) := by
    intro i; funext ω; simp [digitLinearCombination, ratio_scalar_descends, Fin.sum_univ_two, hg]
  have hgSecondDigitEqV : ∀ i, digitLinearCombination i (g 1) ![E₁, V] = slotCompression p i ∘ V := by
    intro i; funext ω; simp [digitLinearCombination, ratio_scalar_descends, Fin.sum_univ_two, hg, hSlotZeroZero, hSlotZeroOne]
  have hgOneFirstDigitEqEOne : ∀ i, digitLinearCombination i (g₁ 0) ![E₁, V] = slotCompression p i ∘ E₁ := by
    intro i; funext ω; simp [digitLinearCombination, ratio_scalar_descends, Fin.sum_univ_two, hg₁, hSlotZeroZero, hSlotZeroOne]
  have hgOneSecondDigitEqV : ∀ i, digitLinearCombination i (g₁ 1) ![E₁, V] = slotCompression p i ∘ V := by
    intro i; funext ω; simp [digitLinearCombination, ratio_scalar_descends, Fin.sum_univ_two, hg₁, hSlotZeroZero, hSlotZeroOne]
  have hTFromV : determinedBy T V := fun ω ω' h => by
    have := congrArg (slotCompression p 0) h
    simpa [hV, digit_zero_consDigit] using this
  have hRFromV : determinedBy R V := fun ω ω' h => by
    have := congrArg (down3 p n) h
    simpa [hV, down_consDigit] using this
  have hSumFixedByV : Invariant2 V (F ⊞₂ outputC) := hFixedAdd (hFFixedByT.mono hTFromV) (hOutputCFixedByR.mono hRFromV)
  set γ : Fin 2 → ℕ → ℝ → ℝ≥0 := ![fun i => ZeroEstimates.cut2 p (a i), gammaAux] with hGammaDef2
  have hγ : ∀ α i, isAdmissibleWeight p (γ α i) := by
    intro α i
    fin_cases α
    · exact isAdmissibleWeight_cutOut ha i
    · exact hGammaAuxAdmis i
  have hTransformG := chart2 hEOneVFamilyNondeg g hgUnit γ hγ ![outputLPrime, F ⊞₂ outputC]
    (by intro α; fin_cases α
        · simpa [hgFirstEqLPrime] using hOutputLPrimeFixed
        · simpa [hgSecondEqV] using hSumFixedByV)
    (by intro α; fin_cases α
        · simpa [hgFirstEqLPrime, hGammaDef2] using cone_construction_compatible S ha hLPrimeNondeg
        · simpa [hgSecondEqV, hGammaDef2] using n1) hp
  have hTransformGOne := chart2 hEOneVFamilyNondeg g₁ hgOneUnit γ hγ ![outputA, F ⊞₂ outputC]
    (by intro α; fin_cases α
        · simpa [hgOneFirstEqEOne] using hOutputAFixedByEOne
        · simpa [hgOneSecondEqV] using hSumFixedByV)
    (by intro α; fin_cases α
        · simpa [hgOneFirstEqEOne, hGammaDef2] using cone_construction_compatible S ha hEOneNondeg
        · simpa [hgOneSecondEqV, hGammaDef2] using n1) hp
  rw [DigitPartitions.finsetBoxSum_split_pair, DigitPartitions.finsetBoxSum_split_pair] at hTransformGOne hTransformG
  simp only [hgFirstDigitFormula, hgSecondDigitEqV, hgOneFirstDigitEqEOne, hgOneSecondDigitEqV, hGammaDef2, Matrix.cons_val_zero, Matrix.cons_val_one] at hTransformGOne hTransformG
  set Y := coneSum (Finset.range (n + 1)) (fun i => D.digitCone (ZeroEstimates.cut2 p (a i)) (slotCompression p i ∘ E₁)) ⊞₂
    coneSum (Finset.range (n + 1)) (fun i => D.digitCone (gammaAux i) (slotCompression p i ∘ V)) with hY
  set Y' := coneSum (Finset.range (n + 1)) (fun i => D.digitCone (ZeroEstimates.cut2 p (a i)) fun ω =>
      slotCompression p 0 (β : ZMod (p ^ (n + 1))) * slotCompression p i (E₁ ω) + slotCompression p 0 (κ : ZMod (p ^ (n + 1))) * slotCompression p i (V ω)) ⊞₂
    coneSum (Finset.range (n + 1)) (fun i => D.digitCone (gammaAux i) (slotCompression p i ∘ V)) with hY'
  obtain ⟨B, hB⟩ := Uniform2.exists_signed_digit_expansion2 hEOneVFamilyNondeg
  obtain ⟨stepLevel, oppositeWitness, -, -, -, hOpposite⟩ := exists_opposite_family_prefix_sum (W := W) hEOneVFamilyNondeg hB
  have hSumCancelsOnSteps : ∀ (s : Finset ℕ) (u : ℕ → W.M.F), (∀ i ∈ s, Filtration2.CancelsOnSteps (familyResidueSum W (n + 1) ![E₁, V]) stepLevel (u i)) →
      Filtration2.CancelsOnSteps (familyResidueSum W (n + 1) ![E₁, V]) stepLevel (coneSum s u) := by
    intro s u hu
    unfold coneSum
    have key : ∀ l : List ℕ, (∀ i ∈ l, Filtration2.CancelsOnSteps (familyResidueSum W (n + 1) ![E₁, V]) stepLevel (u i)) →
        Filtration2.CancelsOnSteps (familyResidueSum W (n + 1) ![E₁, V]) stepLevel ((l.map u).foldr (· ⊞₂ ·) 0) := by
      intro l
      induction l with
      | nil => intro _; simpa using oppositeWitness.compatible_smul oppositeWitness.compatible_left 0
      | cons x l ih =>
        intro h
        simp only [List.map_cons, List.foldr_cons]
        exact oppositeWitness.compatible_box (h x (by simp)) (ih fun i hi => h i (by simp [hi]))
    exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)
  have hDigitCancellation : ∀ i < n + 1, ∀ (δ : ℝ → ℝ≥0), isAdmissibleWeight p δ → ∀ f : SampleDomain → ZMod p, Uniform2 f →
      determinedBy f (fun ω α => slotCompression p i (![E₁, V] α ω)) →
      Filtration2.CancelsOnSteps (familyResidueSum W (n + 1) ![E₁, V]) stepLevel (D.digitCone δ f) :=
    fun i hi δ hδ f hf hfo => hOpposite i hi _ (((D.symmetric2 hδ).eqv.perm_apply_eq_of_fixes_torsion hf).mono hfo)
  have hSlotPairNondeg : ∀ i < n + 1, Uniform2 (pair2 (slotCompression p i ∘ E₁) (slotCompression p i ∘ V)) := fun i hi => nondegenerate_digit_comp2 hBaseFamily hi
  have hEOneSlotFromFamily : ∀ i, determinedBy (slotCompression p i ∘ E₁) (fun ω α => slotCompression p i (![E₁, V] α ω)) := fun i ω ω' h => by
    simpa using congrFun h 0
  have hVSlotFromFamily : ∀ i, determinedBy (slotCompression p i ∘ V) (fun ω α => slotCompression p i (![E₁, V] α ω)) := fun i ω ω' h => by
    simpa using congrFun h 1
  have hSlotCombinationDetermined : ∀ i (b k : ZMod p), determinedBy (fun ω => b * slotCompression p i (E₁ ω) + k * slotCompression p i (V ω))
      (fun ω α => slotCompression p i (![E₁, V] α ω)) := fun i b k ω ω' h => by
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    simp only [h0, h1]
  have hCancelsOnSteps2 : Filtration2.CancelsOnSteps (familyResidueSum W (n + 1) ![E₁, V]) stepLevel
      (coneSum (Finset.range (n + 1)) fun i => D.digitCone (gammaAux i) (slotCompression p i ∘ V)) :=
    hSumCancelsOnSteps _ _ fun i hi => hDigitCancellation i (Finset.mem_range.1 hi) _ (hGammaAuxAdmis i) _ (hSlotPairNondeg i (Finset.mem_range.1 hi)).snd (hVSlotFromFamily i)
  have kY : Filtration2.CancelsOnSteps (familyResidueSum W (n + 1) ![E₁, V]) stepLevel Y :=
    oppositeWitness.compatible_box (hSumCancelsOnSteps _ _ fun i hi => hDigitCancellation i (Finset.mem_range.1 hi) _ (isAdmissibleWeight_cutOut ha i) _
      (hSlotPairNondeg i (Finset.mem_range.1 hi)).of_pair_left (hEOneSlotFromFamily i)) hCancelsOnSteps2
  have hYPrimeCancelsOnSteps : Filtration2.CancelsOnSteps (familyResidueSum W (n + 1) ![E₁, V]) stepLevel Y' :=
    oppositeWitness.compatible_box (hSumCancelsOnSteps _ _ fun i hi => hDigitCancellation i (Finset.mem_range.1 hi) _ (isAdmissibleWeight_cutOut ha i) _
      (nondegenerate_linear_comb (hSlotPairNondeg i (Finset.mem_range.1 hi)) (digit_zero_unit_ne_zero β) _) (hSlotCombinationDetermined i _ _)) hCancelsOnSteps2
  have hOutputDistEq : asymptoticDist (familyResidueSum W (n + 1) ![E₁, V]) (outputA ⊞₂ (F ⊞₂ outputC)) (outputLPrime ⊞₂ (F ⊞₂ outputC)) = dist Y Y' := by
    rw [hTransformGOne.asymptotic_dist_eq_map_dist, asymptotic_dist_comm, hTransformG.asymptotic_dist_eq_map_dist, asymptotic_dist_comm, asymptotic_dist_eq_of_cancellation oppositeWitness kY hYPrimeCancelsOnSteps]
  have key : dist Y Y' ^ 2 =
      ∑ i ∈ Finset.range (n + 1), 2 * ∫ μ, ((ZeroEstimates.cut2 p (a i) μ - gammaAux i μ : ℝ≥0) : ℝ) ^ 2 ∂D.m :=
    dist_sq_digit_slot_change D hBaseFamily (digit_zero_unit_ne_zero β) (digit_zero_unit_ne_zero κ) (isAdmissibleWeight_cutOut ha) hGammaAuxAdmis
  have arith : ∑ i ∈ Finset.range (n + 1), 2 * ∫ μ, ((ZeroEstimates.cut2 p (a i) μ - gammaAux i μ : ℝ≥0) : ℝ) ^ 2 ∂D.m =
      2 * ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (a (m + 1) - c m)) (ZeroEstimates.cut2 p (a (m + 1) - c m)) := by
    rw [WeightedSupportData.measure_eq_log_measure D hp, Finset.sum_range_succ', Finset.mul_sum]
    have h0 : ∫ μ, ((ZeroEstimates.cut2 p (a 0) μ - gammaAux 0 μ : ℝ≥0) : ℝ) ^ 2 ∂logMeasure p = 0 := by
      have : ∀ μ, ZeroEstimates.cut2 p (a 0) μ - gammaAux 0 μ = 0 := fun μ => by
        simp only [hSlotEq, ite_true]
        exact tsub_eq_zero_of_le ((Set.indicator_le_self _ _ μ).trans
          ((hA 0 μ).trans (le_add_of_nonneg_right zero_le_one)))
      simp [this]
    rw [h0, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    unfold weightInner
    congr 1
    funext μ
    simp only [hSlotEq, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    by_cases h : μ ∈ admissibleInterval p
    · simp [ZeroEstimates.cut2, Set.indicator_of_mem h, sq]
    · simp [ZeroEstimates.cut2, Set.indicator_of_notMem h]
  have hd : dist Y Y' ≤ dist (outputA ⊞₂ (F ⊞₂ outputC)) (outputLPrime ⊞₂ (F ⊞₂ outputC)) := hOutputDistEq ▸ asymptotic_dist_le_dist _ _ _
  calc 2 * ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (a (m + 1) - c m)) (ZeroEstimates.cut2 p (a (m + 1) - c m))
      = dist Y Y' ^ 2 := by rw [key, arith]
    _ ≤ dist (outputA ⊞₂ (F ⊞₂ outputC)) (outputLPrime ⊞₂ (F ⊞₂ outputC)) ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
    _ = dist (outputA ⊞₂ outputC) (outputL ⊞₂ outputC) ^ 2 := by rw [← hSwapFOutputA, ← hOutputLShift, d0]

end ZeroEstimates.DigitSeparation
