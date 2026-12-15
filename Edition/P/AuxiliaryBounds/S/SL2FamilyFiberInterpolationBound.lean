/- Reading edition
For a family of determinant-one matrices over the ring of integers with bounded entries,
bounds the distance from a reduction to a fibre interpolation by summed distances plus
small errors.
-/

module
public import P.AuxiliaryBounds.H.HeightBoundsForProjectiveJets
public import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi
public import P.AuxiliaryBounds.G.GenericFiberHeightUpperBound
public import P.AuxiliaryBounds.D.DiscreteInterleavedApproximation
public import P.AuxiliaryBounds.I.IntegerRowRootsAndHeightBounds
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
public import P.AuxiliaryBounds.T.ThreePointChartDataAtSix
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.P.PrimePowerReductionOfIntegers
public import P.AuxiliaryBounds.N.NumberFieldProjectiveRowRoots
public import P.AuxiliaryBounds.H.HouseAndLogarithmicCutoffEstimates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


set_option maxHeartbeats 800000 in
open Classical in
theorem fiber_interp_dist_bound (w : Setup2 L) (ω : PrimeWeights2) {S δ : ℝ} (hS : 100 ≤ S) (hω : w.Support2 ω)
    (hc : w.supportedSet ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {k : ℕ} (hk : 1 ≤ k)
    (mappedLift : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (hDetOne5 : ∀ v, (mappedLift v).det = 1)
    (hap : Pairwise fun v v' => mappedLift v 0 0 * mappedLift v' 0 1 - mappedLift v 0 1 * mappedLift v' 0 0 ≠ 0) {Hn : ℕ} (hOneLeHn4 : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((mappedLift v i j : 𝓞 L) : L) ≤ Hn) (hLogBound28 : Real.log Hn ≤ S)
    (hoff : ∀ v, mappedLift v 0 1 ≠ 0) {u : w.W.M.F} (hFinite32 : w.isFiniteBasic u) {radius11 : ℝ} (hu : IsBoundedBy u radius11) {t ρ₀ : ℝ}
    (ht : 1 ≤ t) (hOneLeRho9 : 1 ≤ ρ₀) {y : Fin k → w.W.M.F} {R : ℝ} {B : Fin k → ℝ}
    (hy : ∀ v, w.IsRat (y v) R (B v))
    (hStepSandwich : ∀ v a, u.step (a / t + ρ₀) ≤ (y v).step a ∧ (y v).step a ≤ u.step (a / t - ρ₀))
    (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S) (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ x, w.IsRat x (k * (R + 3) + 2 * k)
        (∑ v, B v + 4 * w.supportedSet * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) +
          w.supportedSet * (k * t) * (radius11 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1))) ∧
      ω.ForMostGoodPrimes δ fun P => ∀ hP : P ∈ w.SubFamily, ∀ nd : Fin k → OnePoint (algClosureZMod P), Function.Injective nd →
        (∀ v, firstRowForm (w.ι P hP) (mappedLift v) (LocalModels.point2 (nd v)) = 0) → ∀ s : OnePoint (algClosureZMod P),
        s ∉ Set.range nd → (LocalModels.point2 s).1 = 0 → ∀ z : OnePoint (algClosureZMod P) → (w.A.res P).M.F,
          dist (w.reduce2 P x) (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (w.reduce2 P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).mean2| := by
  have hKRealPos : (0 : ℝ) < k := by exact_mod_cast hk
  have hUnitSubMass : mass2 (w.W.M.Sub Unit) = 1 := by rw [FiniteRankModel.lattice_unitDim_eq]; exact w.W.mass
  have hRNonneg : 0 ≤ R := RowRootEstimates.bound_nonneg_of_mass_one hUnitSubMass (hy ⟨0, hk⟩).range
  have hBaseParamNonneg : 0 ≤ radius11 := RowRootEstimates.bound_nonneg_of_mass_one hUnitSubMass hu
  have hS0 : 0 < S := by linarith
  have hDeltaPos : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hBoxParamNonneg : 0 ≤ w.supportedSet := by linarith [w.reduction8.hundred]
  have hCardDNonneg : (0 : ℝ) ≤ Fintype.card w.D := by positivity
  have hCardDLeS : (Fintype.card w.D : ℝ) ≤ S := w.card_index_le_scale.trans hc
  set R' : ℕ := ⌈R⌉₊ + 2 with hRPrimeDef2
  have hRAddTwoLe : R + 2 * 1 ≤ (R' : ℝ) := by
    have := Nat.le_ceil R
    rw [hRPrimeDef2]
    push_cast
    linarith
  have hRPrimeLeRAddThree : (R' : ℝ) ≤ R + 3 := by
    have := Nat.ceil_lt_add_one hRNonneg
    rw [hRPrimeDef2]
    push_cast
    linarith
  choose z hZSpec4 hZRat hHeightLe35 hVertexBound hLeTwo2 hPointwiseBounds using
    fun v => exists_discrete_interleaved_approx w (hy v) one_pos hRAddTwoLe
  simp only [mul_one] at hVertexBound hLeTwo2 hPointwiseBounds
  unfold IsInterleaved at hPointwiseBounds
  have hzint : ∀ v, LocalModels.IsIntegerStep (z v) R' := fun v => RowRootEstimates.isIntegerStep_of_discreteBounded (hZRat v)
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set nd : Fin k → OnePoint L := fun v => MappedRowRoots.firstRowRoot (algebraMap (𝓞 L) L) (mappedLift v) with hBranchDef
  have hnd : ∀ v, firstRowForm (algebraMap (𝓞 L) L) (mappedLift v) (LocalModels.point2 (nd v)) = 0 := fun v =>
    MappedRowRoots.mapped_first_row_vanishes_at_root _ (mappedLift v)
  have hNdInjective : Function.Injective nd := MappedRowRoots.first_row_root_injective hap
  set Z : OnePoint L → w.W.M.F := fun s => z (Function.invFun nd s) with hZDef
  have hZAtNode : ∀ v, Z (nd v) = z v := fun v => by simp only [hZDef, Function.leftInverse_invFun hNdInjective v]
  set s₀ : OnePoint L := ((0 : L) : OnePoint L) with hsZeroDef
  have hBasePointEq : LocalModels.point2 s₀ = (0, 1) := rfl
  have hFirstCoordNeZero : ∀ v, mappedLift v 0 0 * (0, 1).1 + mappedLift v 0 1 * (0, 1).2 ≠ 0 := fun v => by simpa using hoff v
  have hOneLeHn : (1 : ℝ) ≤ Hn := by exact_mod_cast hOneLeHn4
  have hHouseZeroLe : NumberField.house (((0 : 𝓞 L) : L)) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 0
    simp only [Int.cast_zero, abs_zero] at this
    simp only [map_zero, ZeroMemClass.coe_zero, this]
    positivity
  have hHouseOneLe : NumberField.house (((1 : 𝓞 L) : L)) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 1
    simp only [Int.cast_one, abs_one] at this
    have e1 : ((1 : 𝓞 L) : L) = 1 := map_one (algebraMap (𝓞 L) L)
    rw [e1, this]
    exact_mod_cast hOneLeHn4
  have hcop : IsCoprime ((0, 1) : 𝓞 L × 𝓞 L).1 ((0, 1) : 𝓞 L × 𝓞 L).2 := isCoprime_zero_left.2 isUnit_one
  obtain ⟨hFiniteBasic, hFBounded, hBasicBound2, reductionDefect, hDefectSpec, hDefectControl, hExtensionEstimate⟩ :=
    reduction_vectorJet_dist_sq_le w (p := (0, 1)) mappedLift hDetOne5 hap hOneLeHn4 hH hcop hHouseZeroLe hHouseOneLe hFirstCoordNeZero nd hnd Z
      (fun v => by rw [hZAtNode]; exact hZSpec4 v) (fun v => by rw [hZAtNode]; exact hzint v) s₀ (by simp [hBasePointEq])
  set F := vectorJet nd Z R' s₀ with hFEq5
  let E : w.ExpansionData k :=
    { gradedDataOfIntegralMatrices w mappedLift hDetOne5 hap z R' hzint with
      mappedLift := mappedLift
      cast := fun _ => rfl
      one := hDetOne5
      fin := hZSpec4
      H := Hn
      one_le := hOneLeHn4
      bound := hH }
  have hBasePoint : E.IsAdapted (0, 1) := by
    have h := isAdapted_of_coprime_off_rows w hDetOne5 hap hcop hFirstCoordNeZero z R' hzint
    simpa using h
  have hFE : F = E.eval2 (0, 1) := by
    have h := truncatedSupportFiber_eq_genericFiber w hDetOne5 hap hcop hFirstCoordNeZero (nd := nd) (fun v => hnd v) (N := Finset.univ.image nd)
      (fun u => by simp) Z (R := R') (fun v => by rw [hZAtNode]; exact hzint v) (s := s₀) (by simp [hBasePointEq])
    rw [hFEq5]
    unfold vectorJet
    rw [h]
    have key : ∀ (y₁ : Fin k → w.W.M.F) (h₁ : ∀ v, LocalModels.IsIntegerStep (y₁ v) R'), y₁ = z →
        (gradedDataOfIntegralMatrices w mappedLift hDetOne5 hap y₁ R' h₁).eval2 (((0 : 𝓞 L) : L), ((1 : 𝓞 L) : L)) = E.eval2 (0, 1) := by
      rintro y₁ h₁ rfl
      simp only [map_zero, map_one, ZeroMemClass.coe_zero, OneMemClass.coe_one]
      rfl
    exact key _ _ (funext hZAtNode)
  set t' : ℝ≥0 := ⟨t, by linarith⟩ with htPrimeDef3
  have hCastTEq : (t' : ℝ) = t := rfl
  have hScaleNeZero : t' ≠ 0 := by
    intro h
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    simp only [hCastTEq, NNReal.coe_zero] at this
    linarith
  have hTPos : 0 < t := by linarith
  set nCut : ℕ := ⌈t * ρ₀⌉₊ + 2 with hRhoEq7
  have hNCutLower : t * ρ₀ + 2 ≤ (nCut : ℝ) := by
    have := Nat.le_ceil (t * ρ₀)
    rw [hRhoEq7]
    push_cast
    linarith
  have hNCutUpper : (nCut : ℝ) ≤ 2 * t * (ρ₀ + 1) := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ t * ρ₀)
    rw [hRhoEq7]
    push_cast
    have := one_le_mul_of_one_le_of_one_le ht hOneLeRho9
    linarith
  have hSmulStep : ∀ a, (t' • u).step a = u.step (a / t) := fun a => Filtration2.smul_step_of_ne_zero hScaleNeZero u a
  have hScaledU : w.isFiniteBasic (t' • u) := by
    refine ⟨hFinite32.1.subset ?_, fun a => ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact ⟨a / t, (hSmulStep a).symm⟩
    · rw [hSmulStep]
      exact hFinite32.2 _
  have hlo : ∀ v a, ((t' • u).translate2 (-(nCut : ℝ))).step a ≤ (E.z v).step a := by
    intro v a
    rw [Filtration2.step_translate, hSmulStep]
    refine le_trans (u.anti ?_) (le_trans (hStepSandwich v (a + 2)).1 ((hPointwiseBounds v) a).1)
    have e : (a + 2) / t + ρ₀ = (a + 2 + t * ρ₀) / t := by field_simp
    rw [e, sub_neg_eq_add]
    exact div_le_div_of_nonneg_right (by linarith) hTPos.le
  have hhi : ∀ v a, (E.z v).step a ≤ ((t' • u).translate2 (nCut : ℝ)).step a := by
    intro v a
    rw [Filtration2.step_translate, hSmulStep]
    refine le_trans ((hPointwiseBounds v) a).2 (le_trans (hStepSandwich v (a - 2)).2 (u.anti ?_))
    have e : (a - 2) / t - ρ₀ = (a - 2 - t * ρ₀) / t := by field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) hTPos.le
  have hScaledEstimate := height_generic_fiber_le_sum w hk E hBasePoint (u := t' • u) (R := t * radius11) (ρ := nCut) (by rw [hRhoEq7]; omega)
    hScaledU (hu.smul t') hlo hhi
  have hDF : w.negativeDegreeIntegral F ≤ ∑ v, B v + 4 * w.supportedSet * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) +
      w.supportedSet * (k * t) * (radius11 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
    rw [hFE]
    refine hScaledEstimate.trans ?_
    have h1 : ∑ v, w.negativeDegreeIntegral (E.z v) ≤ ∑ v, B v := Finset.sum_le_sum fun v _ => hHeightLe35 v
    have h2 := HouseAndCutoffEstimates.log_cost_le_of_cutoff_bounds (c := w.supportedSet) (k := (k : ℝ)) (radius11 := radius11) (Hn := (Hn : ℝ)) hBoxParamNonneg
      (by exact_mod_cast hk) ht hOneLeRho9 hBaseParamNonneg hOneLeHn hNCutLower hNCutUpper
    change _ + w.supportedSet * ((k : ℝ) * nCut) ^ 2 * Real.log (2 * (Hn : ℝ)) +
      w.supportedSet * k * (t * radius11 + 4 * nCut) * Real.log (24 * k * nCut) ≤ _
    linarith
  have hAbsFirstMomentLe : |F.mean2| ≤ 2 * k := by
    rw [hBasicBound2]
    calc |∑ v, (Z (nd v)).mean2| ≤ ∑ v, |(Z (nd v)).mean2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 : ℝ) := Finset.sum_le_sum fun v _ => by rw [hZAtNode]; exact hLeTwo2 v
      _ = 2 * k := by simp [mul_comm]
  have hKMulRadiusLe : (k : ℝ) * R' ≤ k * (R + 3) := mul_le_mul_of_nonneg_left hRPrimeLeRAddThree hKRealPos.le
  refine ⟨F.center2, (Ext.IsRat.center2 hFiniteBasic hFBounded).mono (by linarith) hDF, ?_⟩
  set distinctPairs := (Finset.univ : Finset (Fin k × Fin k)).filter (fun ij4 => ij4.1 ≠ ij4.2) with hBlockEstimate2
  set cr : Fin k × Fin k → 𝓞 L := fun ij4 => mappedLift ij4.1 0 0 * mappedLift ij4.2 0 1 - mappedLift ij4.1 0 1 * mappedLift ij4.2 0 0 with hUpper2
  have hOneLeTwoHnSq : (1 : ℝ) ≤ 2 * (Hn : ℝ) ^ 2 := by nlinarith
  have hm1 := PrimeWeights2.forMostGoodPrimes_finset_conj ω distinctPairs (fun _ => (Fintype.card w.D : ℝ) * Real.log (2 * (Hn : ℝ) ^ 2) / ω.Λ)
    (fun ij4 P => ∀ hP : P ∈ w.SubFamily, w.ι P hP (cr ij4) ≠ 0)
    fun ij4 hvw => w.nonzero_mod_most_good_primes hω (hap (Finset.mem_filter.1 hvw).2)
      (HouseAndCutoffEstimates.house_first_row_det_le (hH ij4.1) (hH ij4.2)) hOneLeTwoHnSq
  have hUniformEstimate := PrimeWeights2.forMostGoodPrimes_finset_conj ω Finset.univ (fun _ => (Fintype.card w.D : ℝ) * Real.log Hn / ω.Λ)
    (fun v P => ∀ hP : P ∈ w.SubFamily, w.ι P hP (mappedLift v 0 1) ≠ 0) fun v _ => w.nonzero_mod_most_good_primes hω (hoff v) (hH v 0 1) hOneLeHn
  have hRadiusPos : (0 : ℝ) < R' := by linarith
  set K := δ ^ 2 / (4 * k * R') with hKEq
  have hK : 0 < K := by positivity
  have hDefectMostPrimes := w.forMostGoodPrimes_lt_of_sum_bound hω reductionDefect hDefectSpec hDefectControl hK
  have hm := PrimeWeights2.ForMostGoodPrimes.conj2 ω (PrimeWeights2.ForMostGoodPrimes.conj2 ω hm1 hUniformEstimate) hDefectMostPrimes
  refine PrimeWeights2.ForMostGoodPrimes.mono ω hm ?_ ?_
  · have hKLeS : (k : ℝ) ≤ S := by nlinarith [mul_nonneg hKRealPos.le hRNonneg]
    have hKMulRadiusLeS : (k : ℝ) * R' ≤ S := by linarith
    have hS1 : (1 : ℝ) ≤ S := by linarith
    have hSqLeSeventh : S ^ 2 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have hCubeLeSeventh : S ^ 3 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have hFourthLeSeventh : S ^ 4 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have hLogHnNonneg : 0 ≤ Real.log (Hn   : ℝ) := Real.log_nonneg hOneLeHn
    have hLogTwoHnSqLe : Real.log (2 * (Hn  : ℝ) ^ 2) ≤ 1 + 2 * S := by
      rw [Real.log_mul (by norm_num)  (by positivity), Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    have hLogTwoHnSqNonneg : 0 ≤ Real.log (2    * (Hn : ℝ) ^ 2) := Real.log_nonneg hOneLeTwoHnSq
    have e1 : ∑ pair4 ∈ distinctPairs, (Fintype.card w.D : ℝ) * Real.log (2 * (Hn : ℝ) ^ 2) / ω.Λ ≤ δ / 3 := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
      apply RowRootEstimates.div_scale_le_third hS hδ hΛ
      have hcard : (distinctPairs.card : ℝ) ≤ S ^ 2 := by
        have h1 : distinctPairs.card ≤ k * k := (Finset.card_filter_le _ _).trans (by simp)
        have h2 : (distinctPairs.card : ℝ) ≤ k * k := by exact_mod_cast h1
        nlinarith
      calc (distinctPairs.card : ℝ) * ((Fintype.card w.D : ℝ) * Real.log (2 * (Hn : ℝ) ^ 2))
          ≤ S ^ 2 * (S * (1 + 2 * S)) :=
            mul_le_mul hcard (mul_le_mul hCardDLeS hLogTwoHnSqLe hLogTwoHnSqNonneg hS0.le) (by positivity) (by positivity)
        _ = S ^ 3 + 2 * S ^ 4 := by ring
        _ ≤ 10 ^ 5 * S ^ 7 := by linarith [pow_pos hS0 7]
    have e2 : ∑ _v : Fin k, (Fintype.card w.D : ℝ) * Real.log Hn / ω.Λ ≤ δ / 3 := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
      apply RowRootEstimates.div_scale_le_third hS hδ hΛ
      rw [Finset.card_univ, Fintype.card_fin]
      calc (k : ℝ) * ((Fintype.card w.D : ℝ) * Real.log Hn) ≤ S * (S * S) :=
            mul_le_mul hKLeS (mul_le_mul hCardDLeS hLogBound28 hLogHnNonneg hS0.le) (by positivity) hS0.le
        _ = S ^ 3 := by ring
        _ ≤ 10 ^ 5 * S ^ 7 := by linarith [pow_pos hS0 7]
    have hD : ∑ v, w.negativeDegreeIntegral (Z (nd v)) ≤ S := by
      simp only [hZAtNode]
      exact (Finset.sum_le_sum fun v _ => hHeightLe35 v).trans hB
    have hKMulRadiusPos : (0 : ℝ) < k * R' := mul_pos hKRealPos hRadiusPos
    have hLogProductNonneg : 0 ≤ Real.log (2 * Hn * k * R') := by
      apply Real.log_nonneg
      have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h2 : (1 : ℝ) ≤ R' := by linarith
      have := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith : (1 : ℝ) ≤ 2 * Hn) h1) h2
      linarith
    have hL : Real.log (2 * Hn * k * R') ≤ 2 * S + 1 := by
      rw [show (2 : ℝ) * Hn * k * R' = (2 * Hn) * (k * R') by ring,
        Real.log_mul (by positivity) hKMulRadiusPos.ne', Real.log_mul (by norm_num) (by positivity)]
      have := Real.log_le_sub_one_of_pos hKMulRadiusPos
      linarith [Real.log_two_lt_d9]
    have hX : ∑ v, w.negativeDegreeIntegral (Z (nd v)) + w.supportedSet * ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') ≤
        5 * S ^ 4 := by
      have hsq : ((k : ℝ) * R') ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hKMulRadiusPos.le hKMulRadiusLeS 2
      have h1 : ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') ≤ S ^ 2 * (2 * S + 1) :=
        mul_le_mul hsq hL hLogProductNonneg (by positivity)
      have h2 : w.supportedSet * (((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R')) ≤ S * (S ^ 2 * (2 * S + 1)) :=
        mul_le_mul hc h1 (by positivity) hS0.le
      have hSLeFourth : S ≤ S ^ 4 := by
        calc S = S ^ 1 := (pow_one S).symm
          _ ≤ S ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
      have hSCubeLeFourth : S ^ 3 ≤ S ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
      have e : S * (S ^ 2 * (2 * S + 1)) = 2 * S ^ 4 + S ^ 3 := by ring
      have e' : w.supportedSet * ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') =
          w.supportedSet * (((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R')) := by ring
      linarith
    have hAuxEstimate := HouseAndCutoffEstimates.scaled_error_le_third hS hδ hΛ hKMulRadiusPos hKMulRadiusLeS hCardDNonneg hCardDLeS hX
    have hCardMulEstimate : (Fintype.card w.D : ℝ) * (2 * k * R' * (∑ v, w.negativeDegreeIntegral (Z (nd v)) +
        w.supportedSet * ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R'))) / (K * ω.Λ) ≤ δ / 3 := by
      rw [hKEq]
      have hFourMulAssoc : (4 : ℝ) * k * R' = 4 * (k * R') := by ring
      rw [hFourMulAssoc]
      have ee' : (2 : ℝ) * k * R' = 2 * (k * R') := by ring
      rw [ee']
      exact hAuxEstimate
    linarith
  · rintro P - ⟨⟨hP1, hP2⟩, hPowLe⟩ hP newNodes hinj hTensorHeightLe s hs hs1 traceOrthogonalCenter
    have hPairwiseDetNeZero : Pairwise fun v v' => (w.primePoint P hP).1.ι (mappedLift v 0 0 * mappedLift v' 0 1 - mappedLift v 0 1 * mappedLift v' 0 0) ≠ 0 :=
      fun v v' hNodesNe => hP1 (v, v') (Finset.mem_filter.2 ⟨Finset.mem_univ _, hNodesNe⟩) hP
    have hReducedFirstCoordNeZero : ∀ v, (w.primePoint P hP).1.ι (mappedLift v 0 0 * (0, 1).1 + mappedLift v 0 1 * (0, 1).2) ≠ 0 := fun v => by
      show w.ι P hP (mappedLift v 0 0 * (0, 1).1 + mappedLift v 0 1 * (0, 1).2) ≠ 0
      simpa using hP2 v (Finset.mem_univ v) hP
    set extend : OnePoint (algClosureZMod P) → (w.A.res P).M.F := fun x => w.reduce2 P (z (Function.invFun newNodes x))
      with hInterpDef
    have hExtendAtNode : ∀ v, extend (newNodes v) = w.reduce2 P (z v) := fun v => by
      simp only [hInterpDef, Function.leftInverse_invFun hinj v]
    have hExtendEqReduction : ∀ v, extend (newNodes v) = w.restrictValue (w.primePoint P hP) (Z (nd v)) := fun v => by
      rw [hExtendAtNode, hZAtNode, w.prime_reduction_eq_reduce_filtration hP]
    have hExtensionBound := hExtensionEstimate (w.primePoint P hP) hPairwiseDetNeZero hReducedFirstCoordNeZero newNodes hTensorHeightLe extend hExtendEqReduction s
      (by show (LocalModels.point2 s).1 * w.ι P hP 1 = (LocalModels.point2 s).2 * w.ι P hP 0; rw [hs1]; simp)
    have hReductionJetDistSqLe : dist (w.restrictValue (w.primePoint P hP) F) (vectorJet newNodes extend R' s) ^ 2 ≤
        4 * k * R' * reductionDefect (w.primePoint P hP) := hExtensionBound
    have hint : supportFiberLimit (P : ℕ) (Finset.univ.image newNodes) extend s = vectorJet newNodes extend R' s := by
      unfold vectorJet
      refine supportFiberLimit_eq_truncated (P : ℕ) _ extend s fun x hx => ?_
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
      rw [hExtendAtNode]
      exact w.isIntegerStep_reduceAt hP (hzint v)
    have hReductionJetDistLe : dist (w.restrictValue (w.primePoint P hP) F) (vectorJet newNodes extend R' s) ≤ δ := by
      have hlt : 4 * k * R' * reductionDefect (w.primePoint P hP) < δ ^ 2 := by
        have h := hPowLe hP
        rw [hKEq, lt_div_iff₀ (by positivity)] at h
        linarith
      by_contra hgt
      push Not at hgt
      have := pow_lt_pow_left₀ hgt hDeltaPos.le two_ne_zero
      linarith
    have hJetDistLeDelta : dist (w.reduce2 P F) (vectorJet newNodes extend R' s) ≤ δ := by
      rw [w.prime_reduction_eq_reduce_filtration hP]
      exact hReductionJetDistLe
    set G := supportFiberLimit (P : ℕ) (Finset.univ.image newNodes) traceOrthogonalCenter s with hGEq2
    have hJetDistGLe : dist (vectorJet newNodes extend R' s) G ≤ ∑ v, dist (w.reduce2 P (y v)) (traceOrthogonalCenter (newNodes v)) + 2 * k := by
      rw [← hint]
      refine (dist_supportFiberLimit_le (P : ℕ) _ extend traceOrthogonalCenter s).trans ?_
      rw [Finset.sum_image fun v _ v' _ h => hinj h]
      calc ∑ v, dist (extend (newNodes v)) (traceOrthogonalCenter (newNodes v)) ≤ ∑ v, (dist (w.reduce2 P (y v)) (traceOrthogonalCenter (newNodes v)) + 2) := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [hExtendAtNode]
            have h1 := w.dist_reduceAt_le P (z v) (y v)
            have h2 := dist_triangle (w.reduce2 P (z v)) (w.reduce2 P (y v)) (traceOrthogonalCenter (newNodes v))
            linarith [hVertexBound v]
        _ = ∑ v, dist (w.reduce2 P (y v)) (traceOrthogonalCenter (newNodes v)) + 2 * k := by
            rw [Finset.sum_add_distrib]
            simp [mul_comm]
    have hFirstMomentSum : G.mean2 = ∑ v, (traceOrthogonalCenter (newNodes v)).mean2 := by
      rw [hGEq2, firstMoment_supportFiberLimit, Finset.sum_image fun v _ v' _ h => hinj h]
    have hReducedMass : mass2 ((w.A.res P).M.Sub Unit) = 1 := (w.A.res P).mass
    rw [w.reduceAt_centered P]
    calc dist (w.reduce2 P F).center2 G ≤ dist (w.reduce2 P F).center2 G.center2 + dist G.center2 G := dist_triangle _ _ _
      _ ≤ dist (w.reduce2 P F) G + |G.mean2| :=
          add_le_add (Filtration2.dist_truncation_le hReducedMass _ _) (le_of_eq (Lift.dist_centered_eq_abs_first_moment hReducedMass G))
      _ ≤ dist (w.reduce2 P F) (vectorJet newNodes extend R' s) + dist (vectorJet newNodes extend R' s) G + |G.mean2| := by
          gcongr
          exact dist_triangle _ _ _
      _ ≤ _ := by
          rw [hFirstMomentSum]
          linarith

end ZeroEstimates.Field.Quantitative2
