/- Reading edition
Solves a quadratic inequality to get v ≤ T^(−1/20). Uses it to show that, for weights
bounded by θ, cutting approximants at θ yields norm at most T^(−1/20) for some exponent c.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.S.ShiftInvariantApproximantBounds
public import P.Zeta.M.ModulusChangeForApproximants
public import P.Zeta.G.GramBoxEstimates
public import P.Zeta.N.NondegenerateFiniteExtension
import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
import P.PrimeCoordinates.C.CutOutWeightProjections
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
import P.PrimeCoordinates.G.GeneralPositionDigitPartitions
import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
import P.PrimeCoordinates.D.DigitPartitionGeometryLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.CutResidualEnergy

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

theorem le_of_quadratic_bound {T v N : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hNz2 : 0 ≤ v) (hNPos7 : 0 ≤ N)
    (hN : N ^ 2 ≤ T ^ (1 / 1000 : ℝ) + 1 / T)
    (hWitness : v ^ 2 ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) * (v + T ^ (-((1 / 3 : ℝ) ^ 2))) +
      N * T ^ (-((1 / 3 : ℝ) ^ 2))) :
    v ≤ T ^ (-(1 / 20 : ℝ)) := by
  have hNineteenPowLeT : (19 : ℝ) ^ (100 : ℕ) ≤ T :=
    ((show (19 : ℝ) ^ (100 : ℕ) ≤ 10 ^ (200 : ℕ) by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hT
  have hOneLeT5 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  clear hT
  have hTPos : (0 : ℝ) < T := lt_of_lt_of_le one_pos hOneLeT5
  have hNineteenLeTRpow : (19 : ℝ) ≤ T ^ (1 / 100 : ℝ) := by
    have h : ((19 : ℝ) ^ (100 : ℕ)) ^ (1 / 100 : ℝ) ≤ T ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hNineteenPowLeT (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  clear hNineteenPowLeT
  have hRpowProductLe : T ^ (1 / 100 : ℝ) * T ^ (-((1 / 3 : ℝ) ^ 2)) ≤ T ^ (-(1 / 20 : ℝ)) := by
    rw [← Real.rpow_add hTPos]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hTPowerProductLe : T ^ (1 / 100 : ℝ) * (T ^ (1 / 1000 : ℝ) * T ^ (-((1 / 3 : ℝ) ^ 2))) ≤
      (T ^ (-(1 / 20 : ℝ))) ^ 2 := by
    rw [show (T ^ (-(1 / 20 : ℝ))) ^ 2 = T ^ (-(1 / 10 : ℝ)) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]; norm_num]
    rw [← Real.rpow_add hTPos, ← Real.rpow_add hTPos]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  set e := T ^ (-((1 / 3 : ℝ) ^ 2)) with he
  set t := T ^ (-(1 / 20 : ℝ)) with ht
  set P := T ^ (1 / 1000 : ℝ) with hP
  set κ := T ^ (1 / 100 : ℝ) with hκ
  have he0 : 0 ≤ e := by positivity
  have htNonneg : 0 ≤ t := by positivity
  have hP1 : 1 ≤ P := Real.one_le_rpow hOneLeT5 (by norm_num)
  have he1 : e ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hOneLeT5 (by norm_num)
  have hInvTLeOne : 1 / T ≤ 1 := by rw [div_le_one hTPos]; exact hOneLeT5
  have hNLePAddOne : N ≤ P + 1 := by nlinarith
  have hPENonneg : 0 ≤ P * e := by positivity
  have hNineteenELeT : 19 * e ≤ t := le_trans (mul_le_mul_of_nonneg_right hNineteenLeTRpow he0) hRpowProductLe
  have hNineteenPELeTSq : 19 * (P * e) ≤ t ^ 2 := le_trans (mul_le_mul_of_nonneg_right hNineteenLeTRpow hPENonneg) hTPowerProductLe
  have hNe : N * e ≤ (P + 1) * e := mul_le_mul_of_nonneg_right hNLePAddOne he0
  have hee : e * e ≤ P * e := mul_le_mul_of_nonneg_right (he1.trans hP1) he0
  have hELePE : e ≤ P * e := le_mul_of_one_le_left he0 hP1
  have hEVLe : e * v ≤ t / 19 * v := mul_le_mul_of_nonneg_right (by linarith) hNz2
  have hv' : v ^ 2 ≤ t / 19 * v + 3 * t ^ 2 / 19 := by nlinarith
  by_contra hlt
  push_neg at hlt
  have hpos : 0 < (v - t) * (v + 18 * t / 19) := mul_pos (by linarith) (by linarith)
  nlinarith

theorem exists_exponent_cut_norm_small : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q']
    [NeZero Q] [NeZero Q₂] {b : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, isAdmissible2 sc → θ ≤ 1 → (∀ m μ, b m μ ≤ θ) → q' ∣ q →
    (q' : ℝ) * sc.T ^ c ≤ q → (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.VanishingWeights sc Q b) → Nonempty (w.VanishingWeights sc Q₂ b) → (∃ ζ' : CellStableFamily w sc q' b, CellApproximationBounds ζ') →
    ∀ {auxFamily : CellStableFamily w sc q b}, CellApproximationBounds auxFamily → ∀ X : SampleDomain → ZMod q, Uniform2 X →
      norm2 ((cutOutInWeight θ auxFamily.toStructuralData).Y X) ≤ sc.T ^ (-(1 / 20 : ℝ)) := by
  refine ⟨4, ?_⟩
  intro w sc q q' Q Q₂ _ _ _ _ b θ hT hθ hqAux _hdvd hq' hQ hLogQ hQ₂ hLogQTwoLe ⟨J⟩ ⟨J₂⟩ ⟨ζ', hζ'⟩ auxFamily hAuxFamily X hX
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have he0 : 0 ≤ lowDigitSum sc 2 := Real.rpow_nonneg (by linarith) _
  obtain ⟨X', hXPrimeSpec⟩ := ZetaTheory.ZeroDensityData2.ProfileTranslationEstimates.exists_nondegenerate_pair_extension (Θ := ZMod q') X hX
  have hPairNondegenerate3 : Uniform2 (pair2 X X') := hXPrimeSpec
  obtain ⟨Z, hZDef⟩ : ∃ Z : SampleDomain → ZMod q, Z = fun o => X o - (((X' o).val : ℕ) : ZMod q) := ⟨_, rfl⟩
  have hNondegPair : Uniform2 (pair2 Z X') := by
    convert Uniform2.pair_add_function_of_snd hPairNondegenerate3 (fun d : ZMod q' => -(((d.val : ℕ)) : ZMod q)) using 2
    rw [hZDef]
    funext o
    simp [sub_eq_add_neg]
  have hNondegZ : Uniform2 Z := hNondegPair.toPaired
  have hNondegXPrime : Uniform2 X' := hNondegPair.snd
  have hIndepZXPrime2 : AuxiliaryTheory.PrimeCoordinates.Indep Z X' := hNondegPair.linear_independent_of_cover
  have hIndepXXPrime : AuxiliaryTheory.PrimeCoordinates.Indep X X' := hPairNondegenerate3.linear_independent_of_cover
  have hXZ : (fun o => Z o + (((X' o).val : ℕ) : ZMod q)) = X := by
    funext o
    simp [hZDef]
  have hShiftZEqX : shift2 Z ((fun d : ZMod q' => ((d.val : ℕ) : ℤ)) ∘ X') = X := by
    funext o
    simp [shift2, hZDef]
  have hqPrimeLeQ : (q' : ℝ) ≤ q :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hOneLeT5)).trans hq'
  have hqLeQ : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hOneLeT5)).trans hQ
  have hqPrimePos : (0 : ℝ) < q' := Nat.cast_pos.2 (NeZero.pos q')
  have hH : H X' ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hNondegXPrime.H, ZMod.card]
    exact (Real.log_le_log hqPrimePos (hqPrimeLeQ.trans hqLeQ)).trans hLogQ
  have hκ : ∀ d : ZMod q', |(((fun d : ZMod q' => ((d.val : ℕ) : ℤ)) d : ℤ) : ℝ)| * sc.T ^ 4 ≤ q := by
    intro d
    have hd : (d.val : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt d).le
    simp only [Int.cast_natCast, Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_right hd (by positivity)).trans hq'
  have hfX : Invariant2 X (auxFamily.Y X) := auxFamily.fix X hX
  have hYFixedZ : Invariant2 Z (auxFamily.Y Z) := auxFamily.fix Z hNondegZ
  have hSmulPartitionFixed : Invariant2 X' (θ • partitionValue w.A.toEquivariantModel X') := (stabilizer_fixed_closed_subcone X').1.smul θ _ (partitionElement_fixedByStabilizer hNondegXPrime.1)
  have hfst : ∀ {Γ Δ : Type} (E : SampleDomain → Γ) (E' : SampleDomain → Δ), determinedBy E (pair2 E E') :=
    fun E E' ω ω' h => congrArg Prod.fst h
  have hsnd : ∀ {Γ Δ : Type} (E : SampleDomain → Γ) (E' : SampleDomain → Δ), determinedBy E' (pair2 E E') :=
    fun E E' ω ω' h => congrArg Prod.snd h
  have hXSumFixed : FixedByFiniteCoordStabilizer (auxFamily.Y X ⊞₂ θ • partitionValue w.A.toEquivariantModel X') :=
    Invariant2.fixed_by_finite_coord_stabilizer ((stabilizer_fixed_closed_subcone (pair2 X X')).1.box _ (hfX.mono (hfst X X')) _ (hSmulPartitionFixed.mono (hsnd X X'))) hPairNondegenerate3.1
  have hZSumFixed : FixedByFiniteCoordStabilizer (auxFamily.Y Z ⊞₂ θ • partitionValue w.A.toEquivariantModel X') :=
    Invariant2.fixed_by_finite_coord_stabilizer ((stabilizer_fixed_closed_subcone (pair2 Z X')).1.box _ (hYFixedZ.mono (hfst Z X')) _ (hSmulPartitionFixed.mono (hsnd Z X'))) hNondegPair.1
  have h1 := dist_shift_box_le_level_two (ζ := auxFamily) (θ := θ) hqAux hθ hQ hLogQ hT J hQ₂ hLogQTwoLe J₂ hAuxFamily hNondegXPrime.1 hNondegXPrime hH hNondegZ hIndepZXPrime2
    (fun d : ZMod q' => ((d.val : ℕ) : ℤ)) hκ
  rw [hShiftZEqX] at h1
  have hCutSumXEq : cut2 w.A.toEquivariantModel θ (auxFamily.Y X ⊞₂ θ • partitionValue w.A.toEquivariantModel X') =
      cut2 w.A.toEquivariantModel θ (auxFamily.Y X) := by
    rw [box_comm, weight_cut_scaled_partition_box hNondegXPrime hIndepXXPrime.symm hfX le_rfl, tsub_self, MetricCone.zero_smul2, box_comm, MetricCone.box_zero]
  have hCutSumZEq : cut2 w.A.toEquivariantModel θ (auxFamily.Y Z ⊞₂ θ • partitionValue w.A.toEquivariantModel X') =
      cut2 w.A.toEquivariantModel θ (auxFamily.Y Z) := by
    rw [box_comm, weight_cut_scaled_partition_box hNondegXPrime hIndepZXPrime2.symm hYFixedZ le_rfl, tsub_self, MetricCone.zero_smul2, box_comm, MetricCone.box_zero]
  have hCutDistLe : dist (cut2 w.A.toEquivariantModel θ (auxFamily.Y X)) (cut2 w.A.toEquivariantModel θ (auxFamily.Y Z)) ≤ lowDigitSum sc 2 := by
    have h := dist_weight_cut_le hXSumFixed hZSumFixed θ
    rw [hCutSumXEq, hCutSumZEq] at h
    exact h.trans h1
  have hfu : Invariant2 Z (cut2 w.A.toEquivariantModel θ (auxFamily.Y Z)) := weight_cut_preserves_fixed hNondegZ.1 hYFixedZ θ
  have hcell := dist_coarsen_modulus_le (ζ := auxFamily) (ζ' := ζ') hq' hQ hLogQ hT J hAuxFamily hζ' hNondegPair
  rw [hXZ] at hcell
  have hind : pairing2 (ζ'.Y X' ⊞₂ partitionValue w.A.toEquivariantModel Z) (cut2 w.A.toEquivariantModel θ (auxFamily.Y Z)) =
      pairing2 (partitionValue w.A.toEquivariantModel Z) (cut2 w.A.toEquivariantModel θ (auxFamily.Y Z)) :=
    DigitPartitionGeometry.gram_box_of_indep hIndepZXPrime2.symm (polar_of_mean_zero_of_dimensionProduct w.A.prod (ζ'.mean X' hNondegXPrime)) (ζ'.fix X' hNondegXPrime)
      (partitionElement_fixedByStabilizer hNondegZ.1) hfu
  have hCutZAux := inner_box_left_of_compatible (cut2 w.A.toEquivariantModel θ (auxFamily.Y Z)) (auxFamily.Y X) (partitionValue w.A.toEquivariantModel Z)
  rw [inner_comm _ (auxFamily.Y X), inner_comm _ (partitionValue w.A.toEquivariantModel Z), inner_comm _ (auxFamily.Y X ⊞₂ _)] at hCutZAux
  have hPartitionSumAux := inner_four_point_le (auxFamily.Y X ⊞₂ partitionValue w.A.toEquivariantModel Z) (ζ'.Y X' ⊞₂ partitionValue w.A.toEquivariantModel Z)
    (cut2 w.A.toEquivariantModel θ (auxFamily.Y Z)) 0
  rw [inner_zero_right2, inner_zero_right2] at hPartitionSumAux
  have hCutZDistNonneg : 0 ≤ dist (cut2 w.A.toEquivariantModel θ (auxFamily.Y Z)) 0 := dist_nonneg
  have hCellMulDistLe := mul_le_mul_of_nonneg_right hcell hCutZDistNonneg
  have h2 : pairing2 (auxFamily.Y X) (cut2 w.A.toEquivariantModel θ (auxFamily.Y Z)) ≤
      lowDigitSum sc 2 * dist (cut2 w.A.toEquivariantModel θ (auxFamily.Y Z)) 0 := by
    linarith
  obtain ⟨B, hB⟩ := DigitPartitionGeometry.exists_signed_digit_expansion2 hX
  have hfw : Invariant2 X (cut2 w.A.toEquivariantModel θ (auxFamily.Y X)) := weight_cut_preserves_fixed hX.1 hfX θ
  have hCutXSpec : FixedByFiniteCoordStabilizer (cut2 w.A.toEquivariantModel θ (auxFamily.Y X)) := Invariant2.fixed_by_finite_coord_stabilizer hfw hX.1
  have hpc := subcone_projection_estimates (stabilizer_fixed_closed_subcone X).1 (stabilizer_fixed_closed_subcone X).2 (auxFamily.Y X ⊞₂ θ • B.neg2 w.A.toEquivariantModel)
  have hGramNegCutEq : pairing2 (auxFamily.Y X ⊞₂ θ • B.neg2 w.A.toEquivariantModel) (cut2 w.A.toEquivariantModel θ (auxFamily.Y X)) =
      norm2 (cut2 w.A.toEquivariantModel θ (auxFamily.Y X)) ^ 2 := by
    rw [signedStep_eq hB hfX θ]
    exact hpc.2.1
  have hNegAddTopZero : B.neg2 w.A.toEquivariantModel ⊞₂ B.top w.A.toEquivariantModel = 0 := by
    rw [box_comm]
    exact SignedDigitExpansion.of_equiv2 B
  have hp : Orthogonal2 (B.neg2 w.A.toEquivariantModel) (B.top w.A.toEquivariantModel) (auxFamily.Y X) := by
    have h := DigitPartitions.orthogonal_top_neg (W := w.A.toEquivariantModel) (DigitPartitions.on_of_fixed hB hfX)
    show _ + _ = 0
    exact (add_comm _ _).trans h
  have hsplit := (Orthogonal2.box_smul_add_and_cancel hNegAddTopZero hp 0 θ).2
  rw [zero_add, MetricCone.zero_smul2, MetricCone.box_zero] at hsplit
  have hPartitionGramNonneg : 0 ≤ pairing2 (partitionValue w.A.toEquivariantModel X) (cut2 w.A.toEquivariantModel θ (auxFamily.Y X)) :=
    gram_nonneg_of_le_self partition_equivariant_polar partition_element_le_self hX hCutXSpec
  have h3 : norm2 (cut2 w.A.toEquivariantModel θ (auxFamily.Y X)) ^ 2 ≤ pairing2 (auxFamily.Y X) (cut2 w.A.toEquivariantModel θ (auxFamily.Y X)) := by
    have hb := inner_box_left_of_compatible (cut2 w.A.toEquivariantModel θ (auxFamily.Y X)) (auxFamily.Y X ⊞₂ θ • B.neg2 w.A.toEquivariantModel)
      (θ • B.top w.A.toEquivariantModel)
    rw [hsplit, inner_comm _ (auxFamily.Y X ⊞₂ θ • B.neg2 w.A.toEquivariantModel), hGramNegCutEq, inner_comm _ (θ • B.top w.A.toEquivariantModel),
      inner_smul_left2, SignedDigitExpansion.Is.top (W := w.A.toEquivariantModel) hB, inner_comm _ (auxFamily.Y X)] at hb
    nlinarith [mul_nonneg θ.coe_nonneg hPartitionGramNonneg]
  have hq3 := inner_four_point_le (auxFamily.Y X) 0 (cut2 w.A.toEquivariantModel θ (auxFamily.Y X)) (cut2 w.A.toEquivariantModel θ (auxFamily.Y Z))
  rw [gram_zero_left4, gram_zero_left4] at hq3
  have hCutZDistLe : dist (cut2 w.A.toEquivariantModel θ (auxFamily.Y Z)) 0 ≤
      dist (cut2 w.A.toEquivariantModel θ (auxFamily.Y X)) (cut2 w.A.toEquivariantModel θ (auxFamily.Y Z)) +
        dist (cut2 w.A.toEquivariantModel θ (auxFamily.Y X)) 0 := by
    linarith [dist_triangle (cut2 w.A.toEquivariantModel θ (auxFamily.Y Z)) (cut2 w.A.toEquivariantModel θ (auxFamily.Y X)) 0,
      dist_comm (cut2 w.A.toEquivariantModel θ (auxFamily.Y Z)) (cut2 w.A.toEquivariantModel θ (auxFamily.Y X))]
  have hNPos7 : 0 ≤ dist (auxFamily.Y X) 0 := dist_nonneg
  have hw0 : 0 ≤ dist (cut2 w.A.toEquivariantModel θ (auxFamily.Y X)) 0 := dist_nonneg
  have hNMulDistLe := mul_le_mul_of_nonneg_left hCutDistLe hNPos7
  have hEMulDistSumLe := mul_le_mul_of_nonneg_left (add_le_add_left hCutDistLe (dist (cut2 w.A.toEquivariantModel θ (auxFamily.Y X)) 0)) he0
  have hEMulBound := mul_le_mul_of_nonneg_left hCutZDistLe he0
  have hWitness : norm2 (cut2 w.A.toEquivariantModel θ (auxFamily.Y X)) ^ 2 ≤
      lowDigitSum sc 2 * (norm2 (cut2 w.A.toEquivariantModel θ (auxFamily.Y X)) + lowDigitSum sc 2) + norm2 (auxFamily.Y X) * lowDigitSum sc 2 := by
    show dist _ 0 ^ 2 ≤ lowDigitSum sc 2 * (dist _ 0 + lowDigitSum sc 2) + dist (auxFamily.Y X) 0 * lowDigitSum sc 2
    change norm2 _ ^ 2 ≤ _ at h3
    change dist _ 0 ^ 2 ≤ _ at h3
    linarith
  obtain ⟨Y₀, hYZeroSpec⟩ := ZetaTheory.ZeroDensityData2.ProfileTranslationEstimates.exists_nondegenerate_pair_extension (Θ := ZMod Q) X hX
  have hg := (ZetaTheory.PrimePowerApproximation.GramBoxEstimates.crossEnergy_self_le J (Uniform2.snd (hYZeroSpec : Uniform2 (pair2 X Y₀)))).trans hT.2.1
  have hN : norm2 (auxFamily.Y X) ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) + 1 / sc.T := by
    have := (abs_le.1 (hAuxFamily.norm_sq_eq_weighted_step_sum X hX)).2
    linarith
  exact le_of_quadratic_bound hT.1 (normOf_nonneg _) (normOf_nonneg _) hN hWitness

end ZetaTheory.PrimePowerApproximation.CutResidualEnergy
