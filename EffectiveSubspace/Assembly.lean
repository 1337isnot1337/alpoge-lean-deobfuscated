import EffectiveSubspace.Basic
import EffectiveSubspace.SeriesBounds
import EffectiveSubspace.WittAuxiliary
import EffectiveSubspace.Reduction
import EffectiveSubspace.SubspaceWittSetup
import EffectiveSubspace.SubspaceBranchA
import EffectiveSubspace.SubspaceBranchB
import EffectiveSubspace.SpineA
import EffectiveSubspace.SpineB
import EffectiveSubspace.EliminationWittLift
import EffectiveSubspace.MultivariateSpecialization
import EffectiveSubspace.LinearFormReduction
import EffectiveSubspace.SubspaceFiltrationCore
import EffectiveSubspace.SubspaceSeparation
import EffectiveSubspace.BranchA1
import EffectiveSubspace.BranchA2
import EffectiveSubspace.BranchB1
import EffectiveSubspace.BranchB2
import EffectiveSubspace.SpineC
import EffectiveSubspace.BranchC1
import EffectiveSubspace.BranchC2Unit
import EffectiveSubspace.BranchC2Multi
import EffectiveSubspace.CrossSpineHelpers
import EffectiveSubspace.CrossSpineReductions
import EffectiveSubspace.FinalBranches
import MordellPlaneCurves.Arith.NumberFieldPrimeBridge

/-!
# Final Assembly of the Effective Subspace Theorem (`P.M12257` + `P.M21481`)

Assembles all 191 subspace-specific modules of project 11 into:
1. `P.M12257` (existential, explicit, and computable bounds for the Subspace Theorem,
   Archimedean subspace bounds, decoupled bounds, logarithmic subspace bounds, unit-sum
   bounds, and general-position proximity bounds), parameterized only by the two shared
   `RationalAbc` inputs `RationalAbcReading.Certificates.Elimination` and
   `UniformFiniteBound (PrimeSelection terminalVanishing) (heightEnvelope explicitGrowth)`.
2. `P.M21481` (explicit single-cutoff assembly `subspaceCoreBound_of_specs`),
   combined with `EffectiveSubspace.Reduction.effective_subspace_of_core` (`P.M50883`) to prove
   `effective_subspace_of_elimination_and_uniform_selection : EffectiveSubspaceStatement`
   (matching `Statements.EffectiveSubspace.Statement` by `rfl`) with zero subspace-specific
   hypotheses remaining.
-/

noncomputable section

namespace EffectiveSubspaceReading

open RationalAbcReading
open RationalAbcReading.Certificates
open RationalAbcReading.WeightedPoint
open MordellPlaneCurvesReading.Arith

/-! ## Shared Bridges from `MordellPlaneCurves` and `RationalAbc` (`P.M68965`, `P.M69720`, `P.M37572`) -/

/-- Exact `PrimeDegreeShiftBound` discharged unconditionally via `MordellPlaneCurves`'s
`number_field_bridge` (`P.M78569`). -/
theorem primeDegreeShiftBound_holds : PrimeDegreeShiftBound nfBridgeCutoff := by
  refine ⟨number_field_bridge.1, fun d ι κ _ _ n s k J₀ Q hι hκ hd hn hnk hs hSel => ?_⟩
  exact number_field_bridge.2 d ι κ n s k J₀ Q hι hκ hd hn hnk hs hSel

-- Project 11 · P.M68965 · lines 8–30
/-- Single-scale uniform cutoff `2 ^ (k + 2) ^ 80` (`P.M68965.w658245`). -/
def subspaceSingleScaleCutoff (k : ℕ) : ℕ := 2 ^ (k + 2) ^ 80

theorem heightEnvelope_le_subspaceSingleScaleCutoff {s n k : ℕ} (hn : 0 < n) (hnk : n ≤ k)
    (hs : s ≤ k) :
    heightEnvelope explicitGrowth k s n k ≤ subspaceSingleScaleCutoff k := by
  have ha : k ≤ 2 ^ 15 * (k + 2) ^ 3 :=
    le_trans (by omega : k ≤ k + 2)
      ((Nat.le_self_pow (by norm_num) (k + 2)).trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have hn' : 4 * n ≤ 2 ^ (800 * (k + 2)) := by
    have h1 : 4 * n ≤ 2 ^ (4 * n) := Nat.lt_two_pow_self.le
    exact h1.trans (Nat.pow_le_pow_right two_pos (by omega))
  have hk' : k ≤ 2 ^ (2 ^ 17 * ((k + 2) * n)) := by
    have h1 : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
    have h2 : k ≤ (k + 2) * n := (by omega : k ≤ k + 2).trans (Nat.le_mul_of_pos_right _ hn)
    exact h1.trans (Nat.pow_le_pow_right two_pos (h2.trans (Nat.le_mul_of_pos_left _ (by norm_num))))
  have hBound := BranchA1.heightEnvelope_explicitGrowth_le
    (a := k) (s := s) (n := n) (k := k) (P := k + 2) (by omega) (by omega) ha hn hn' hk'
  refine hBound.trans (Nat.pow_le_pow_right two_pos ?_)
  have h₁ : n ≤ k + 2 := by omega
  have h₂ : 2 ^ 85 ≤ (k + 2) ^ 70 := le_trans (by norm_num)
    (Nat.pow_le_pow_left (show 3 ≤ k + 2 by omega) 70)
  generalize k + 2 = x at h₁ h₂
  exact (Nat.mul_le_mul h₂ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ 2))
    h₁)).trans_eq (by ring)

private theorem primeSelection_mono {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]
    {n s k J₀ Q J₀' Q' : ℕ}
    (h : PrimeSelection terminalVanishing ι κ φ n s k J₀ Q) (hJ : J₀ ≤ J₀') (hQ : Q ≤ Q') :
    PrimeSelection terminalVanishing ι κ φ n s k J₀' Q' := by
  have hPb : ∀ {P : MvPolynomial ι ℤ} {J : ℝ}, PolynomialBound k Q' J P → PolynomialBound k Q J P := by
    intro P J hP
    refine ⟨hP.1, fun a => le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hQ) ?_) (hP.2 a)⟩
    unfold integerLogHeight
    exact Real.log_nonneg (le_max_left 1 _)
  intro J z ρ u g τ γ M hJ' hz hρ hγ hM hMJ
  refine h J z ρ u g τ γ M (le_trans (Nat.cast_le.mpr hJ) hJ') hz
    (fun i => ⟨hPb (hρ i).1, (hρ i).2⟩)
    (fun j hj => ?_) hM hMJ
  obtain ⟨hu, hcop, hγ0, hγsum⟩ := hγ j hj
  exact ⟨fun f => ⟨hPb (hu f).1, (hu f).2⟩, hcop, hγ0, hγsum⟩

theorem uniformPrimeSelectionBound_of_uniform
    (hUniform : UniformFiniteBound (PrimeSelection terminalVanishing)
      (heightEnvelope explicitGrowth)) :
    UniformPrimeSelectionBound subspaceSingleScaleCutoff := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs
  exact primeSelection_mono
    (hUniform ι κ φ n s k k hι hκ hφ (hn.trans_le hnk) le_rfl hn hnk hs)
    (heightEnvelope_le_subspaceSingleScaleCutoff hn hnk hs)
    (heightEnvelope_le_subspaceSingleScaleCutoff hn hnk hs)

theorem primrec_subspaceSingleScaleCutoff : Primrec subspaceSingleScaleCutoff :=
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  pow.comp (.const 2) (pow.comp (Primrec.nat_add.comp .id (.const 2)) (.const 80))

theorem computable_nfBridgeCutoff : Computable nfBridgeCutoff := by
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have h1 : Primrec fun k : ℕ => k + 1 := Primrec.nat_add.comp .id (.const 1)
  have h2 : Primrec fun k : ℕ => k + 2 := Primrec.nat_add.comp .id (.const 2)
  have hPrim : Primrec nfBridgeCutoff :=
    Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (.const 32) (pow.comp h1 (.const 2)))
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp
            (Primrec.nat_mul.comp (.const 128) (pow.comp h2 (.const 2)))
            (pow.comp h2 (.const 5)))
          (Primrec.nat_mul.comp (.const 16) (pow.comp h2 (.const 5))))
        (Primrec.nat_mul.comp (.const 16) (pow.comp h1 (.const 3))))
  exact hPrim.to_comp

/-! ## Tower-Bound Calculus (`P.M26213` lines 8–45) -/

section TowerCalculus

private def towerHeight : ℕ → ℕ → ℕ
  | 0, y => y
  | h + 1, y => 2 ^ towerHeight h y

private theorem towerHeight_add_le (h y c : ℕ) : towerHeight h y + c ≤ towerHeight h (y + c) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos ih)
    have h1 : c < 2 ^ c := Nat.lt_two_pow_self
    have h2 : 0 < 2 ^ towerHeight h y := Nat.two_pow_pos _
    rw [towerHeight, pow_add]
    nlinarith

private theorem towerHeight_mono (h : ℕ) {y y' : ℕ} (hy : y ≤ y') :
    towerHeight h y ≤ towerHeight h y' := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hy
  exact (Nat.le_add_right _ c).trans (towerHeight_add_le h y c)

private theorem le_towerHeight (h y : ℕ) : y ≤ towerHeight h y := by
  simpa using (Nat.le_add_left y _).trans (towerHeight_add_le h 0 y)

private def TowerBound (h y c a : ℕ) : Prop := a ≤ 2 ^ 2 ^ towerHeight h (y + c)

private theorem TowerBound.mono {h y c c' a : ℕ} (ha : TowerBound h y c a) (hc : c ≤ c') :
    TowerBound h y c' a :=
  ha.trans (towerHeight_mono (h + 2) (Nat.add_le_add_left hc y))

private theorem TowerBound.of_le {h y c a b : ℕ} (ha : TowerBound h y c a) (hb : b ≤ a) :
    TowerBound h y c b := hb.trans ha

private theorem towerBound_of_le_two_pow {h y c a : ℕ} (ha : a ≤ 2 ^ (y + c)) :
    TowerBound h y c a :=
  ha.trans (Nat.pow_le_pow_right two_pos (le_towerHeight (h + 1) _))

private theorem towerBound_const {h y : ℕ} (hy : 20 ≤ y) (a : ℕ) (ha : a ≤ 2 ^ 20 := by norm_num) :
    TowerBound h y 0 a :=
  towerBound_of_le_two_pow (ha.trans (Nat.pow_le_pow_right two_pos hy))

private theorem TowerBound.pow {h y c a : ℕ} (ha : TowerBound h y c a) (e : ℕ) :
    TowerBound h y (c + e) (a ^ e) := by
  refine (Nat.pow_le_pow_left ha e).trans ?_
  rw [← pow_mul, ← add_assoc]
  refine Nat.pow_le_pow_right two_pos (le_trans ?_ (Nat.pow_le_pow_right two_pos (towerHeight_add_le h _ e)))
  rw [pow_add]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le

private theorem TowerBound.mul {h y c c' a b : ℕ} (ha : TowerBound h y c a) (hb : TowerBound h y c' b) :
    TowerBound h y (max c c' + 2) (a * b) :=
  (TowerBound.pow (a := 2 ^ 2 ^ towerHeight h (y + max c c')) le_rfl 2).of_le
    ((Nat.mul_le_mul (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans (sq _).ge)

private theorem TowerBound.add {h y c c' a b : ℕ} (ha : TowerBound h y c a) (hb : TowerBound h y c' b) :
    TowerBound h y (max c c' + 2) (a + b) := by
  refine (TowerBound.pow (a := 2 ^ 2 ^ towerHeight h (y + max c c')) le_rfl 2).of_le
    ((Nat.add_le_add (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans ?_)
  rw [sq, ← two_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.two_pow_pos _).ne' 2)

private theorem towerBound_zero_of_exp {x a y : ℕ} (h : x ≤ 2 ^ a) (ha : a ≤ 2 ^ y) :
    TowerBound 0 y 0 x :=
  h.trans (Nat.pow_le_pow_right two_pos ha)

end TowerCalculus

/-! ## Multi-Unit Assembly and Corollaries (`P.M12257`) -/

-- Project 11 · P.M12257 · lines 60–68
def multiUnitFinalExcessBound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  excessBoundShift (multiUnitCombinedCutoff (combinedPrimeBound subspaceSingleScaleCutoff nfBridgeCutoff)
    multiUnitExplicitCutoff)

def multiUnitFinalOrthogonalBound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  orthogonalBoundShift multiUnitFinalExcessBound

def subspaceLogFinalBound (n R d t : ℕ) : ℕ :=
  max (composedSubspaceBound multiUnitFinalExcessBound exceptionalGapConst
    (perturbedBasisConst approxExpConst) (augmentedProductConst exceptionalGapConst)
    (fun _ _ d => d) pointScalingConst n R d t) (rigidExponentConstant n)

-- Project 11 · P.M12257 · lines 70–87
theorem multiUnit_binaryFormCertExistence (hElim : Elimination) :
    MultiUnitBinaryFormCertExistence :=
  multiUnit_binaryFormCertAssembly frameAuxiliaryPolySpec monomialShiftDerivativeSpec
    frameDerivativeSpec (minorEliminationIdealSpec hElim)
    multiUnit_liftedRelationsMembership multiUnit_weightedEvalReduction
    multiUnit_exactWeightEvalReduction

theorem multiUnit_witnessExistence : MultiUnitWitnessExistence multiUnitExplicitCutoff :=
  multiUnitWitnessAssemblySpec _ _ _ multiUnitArchimedeanExistence
    (multiUnit_finitePlaceExistence_of_bezout
      (bezoutHeightBound_of_specs integerRoundingSpec normAndPlaceLowerBoundsSpec)
      placeRescalingSumSpec)
    (multiUnitMinorExistence_of_specs cofactorProportionalSpec twoCoordHeightSpec twoTermGcdReductionSpec)
    multiUnit_stageZeroSlackSpec multiUnit_higherStageSlackSpec normAndPlaceLowerBoundsSpec

theorem perturbed_basis_bound_explicit : PerturbedBasisBound (perturbedBasisConst approxExpConst) :=
  perturbed_basis_bound exists_perm_mulVec_norm_bound integral_approximation_bound

theorem successive_minima_product_bound_explicit :
    SuccessiveMinimaProductBound exceptionalGapConst :=
  successive_minima_product_bound exists_perm_mulVec_norm_bound

theorem exceptional_gap_criterion_explicit :
    ExceptionalGapCriterion (augmentedProductConst exceptionalGapConst) :=
  exceptional_gap_criterion successive_minima_product_bound_explicit

-- Project 11 · P.M12257 · lines 91–171
theorem multiUnit_algebraicMembership (hElim : Elimination) : MultiUnitAlgebraicMembership :=
  multiUnit_productClosureAssembly (multiUnit_binaryFormCertExistence hElim)
    multivariateSpecializationSpec multiUnit_halfWeightBudgetBounds
    multiUnit_liftedRelationsMembership

theorem multiUnit_excessIntegralOrthogonalBound
    (hElim : Elimination)
    (hUniform : UniformFiniteBound (PrimeSelection terminalVanishing)
      (heightEnvelope explicitGrowth)) :
    ExcessIntegralOrthogonalBound multiUnitFinalExcessBound :=
  volumeFilteredExcess_of_multiUnit_prime_specs
    (uniformPrimeSelectionBound_of_uniform hUniform)
    primeDegreeShiftBound_holds
    uniformNFPrimeSelectionReduction nfPrimeDegreeRelaxation
    multiUnitParamBounds integralOverheadLowerBound multiUnit_witnessExistence
    (multiUnit_algebraicMembership hElim) normalizedToExcessReduction

theorem multiUnit_integralOrthogonalVectorBound
    (hElim : Elimination)
    (hUniform : UniformFiniteBound (PrimeSelection terminalVanishing)
      (heightEnvelope explicitGrowth)) :
    IntegralOrthogonalVectorBound multiUnitFinalOrthogonalBound :=
  excessToIntegralOrthogonalReduction _ (multiUnit_excessIntegralOrthogonalBound hElim hUniform)

theorem subspace_explicit_bound_of_inputs
    (hElim : Elimination)
    (hUniform : UniformFiniteBound (PrimeSelection terminalVanishing)
      (heightEnvelope explicitGrowth)) :
    SubspaceExplicitBound (composedSubspaceBound multiUnitFinalOrthogonalBound exceptionalGapConst
      (perturbedBasisConst approxExpConst) (augmentedProductConst exceptionalGapConst)
      (fun _ _ d => d) pointScalingConst) :=
  subspace_explicit_bound_of_specs (multiUnit_integralOrthogonalVectorBound hElim hUniform)
    wedge_height_bound_assembly bounded_normal_of_scaled_forms
    BranchB1.exists_successive_minima_family successive_minima_product_bound_explicit
    perturbed_basis_bound_explicit BranchB1.compound_matrix_action_laws
    BranchB2.det_le_factorial_weighted_bound BranchB2.det_le_prod_row_bounds_ultrametric
    exists_complementary_wedge_system exceptional_gap_criterion_explicit
    BranchB2.rigid_subspace_height_le exists_annihilator_height_le
    explicit_constants_first_form integralPointScalingBound

theorem subspace_existential_bound_of_inputs
    (hElim : Elimination)
    (hUniform : UniformFiniteBound (PrimeSelection terminalVanishing)
      (heightEnvelope explicitGrowth)) :
    SubspaceExistentialBound :=
  fun n R d t hn => ⟨_, subspace_explicit_bound_of_inputs hElim hUniform n R d t hn⟩

theorem archimedean_explicit_bound_of_inputs
    (hElim : Elimination)
    (hUniform : UniformFiniteBound (PrimeSelection terminalVanishing)
      (heightEnvelope explicitGrowth)) :
    ArchimedeanExplicitBound (composedArchimedeanBound multiUnitFinalOrthogonalBound
      exceptionalGapConst (perturbedBasisConst approxExpConst)
      (augmentedProductConst exceptionalGapConst) (fun _ _ d => d) pointScalingConst
      galoisDiscrConst) :=
  archimedean_explicit_bound_of_specs (multiUnit_integralOrthogonalVectorBound hElim hUniform)
    wedge_height_bound_assembly bounded_normal_of_scaled_forms
    BranchB1.exists_successive_minima_family successive_minima_product_bound_explicit
    perturbed_basis_bound_explicit BranchB1.compound_matrix_action_laws
    BranchB2.det_le_factorial_weighted_bound BranchB2.det_le_prod_row_bounds_ultrametric
    exists_complementary_wedge_system exceptional_gap_criterion_explicit
    BranchB2.rigid_subspace_height_le exists_annihilator_height_le
    explicit_constants_first_form integralPointScalingBound
    integer_relation_descent_bound galois_closure_bound
    affine_height_field_embedding affine_height_field_automorphism integer_relation_height_bound

theorem archimedean_existential_bound_of_inputs
    (hElim : Elimination)
    (hUniform : UniformFiniteBound (PrimeSelection terminalVanishing)
      (heightEnvelope explicitGrowth)) :
    ArchimedeanExistentialBound :=
  fun n R d t hn => ⟨_, archimedean_explicit_bound_of_inputs hElim hUniform n R d t hn⟩

theorem subspace_decoupled_bound_of_inputs
    (hElim : Elimination)
    (hUniform : UniformFiniteBound (PrimeSelection terminalVanishing)
      (heightEnvelope explicitGrowth)) :
    SubspaceDecoupledBound (composedSubspaceBound multiUnitFinalOrthogonalBound exceptionalGapConst
      (perturbedBasisConst approxExpConst) (augmentedProductConst exceptionalGapConst)
      (fun _ _ d => d) pointScalingConst) decoupledFactor :=
  subspace_decoupled_bound_of_specs (multiUnit_integralOrthogonalVectorBound hElim hUniform)
    wedge_height_bound_assembly exceptional_subspace_of_minima_gap
    BranchB1.exists_successive_minima_family successive_minima_product_bound_explicit
    perturbed_basis_bound_explicit BranchB1.compound_matrix_action_laws
    BranchB2.det_le_factorial_weighted_bound BranchB2.det_le_prod_row_bounds_ultrametric
    exists_complementary_wedge_system exceptional_gap_criterion_explicit
    subspace_height_le_list_height_bound exists_annihilator_height_le
    explicit_constants_first_form integralPointScalingBound
    BranchB2.height_and_frame_norm_properties

theorem subspace_log_decoupled_bound_of_inputs
    (hElim : Elimination)
    (hUniform : UniformFiniteBound (PrimeSelection terminalVanishing)
      (heightEnvelope explicitGrowth)) :
    SubspaceLogDecoupledBound (composedSubspaceBound multiUnitFinalExcessBound exceptionalGapConst
      (perturbedBasisConst approxExpConst) (augmentedProductConst exceptionalGapConst)
      (fun _ _ d => d) pointScalingConst) rigidExponentConstant :=
  subspaceLogDecoupledBound_composed (multiUnit_excessIntegralOrthogonalBound hElim hUniform)
    (show WedgeHeightBoundAssembly from log_gap_height_reduction)
    (show SubspaceExponentStatement from subspace_log_decoupled_reduction)
    BranchB1.exists_successive_minima_family successive_minima_product_bound_explicit
    perturbed_basis_bound_explicit BranchB1.compound_matrix_action_laws
    BranchB2.det_le_factorial_weighted_bound BranchB2.det_le_prod_row_bounds_ultrametric
    exists_complementary_wedge_system exceptional_gap_criterion_explicit
    subspace_height_le_list_height_bound exists_annihilator_height_le
    explicit_constants_first_form integralPointScalingBound

theorem subspace_log_explicit_bound_of_inputs
    (hElim : Elimination)
    (hUniform : UniformFiniteBound (PrimeSelection terminalVanishing)
      (heightEnvelope explicitGrowth)) :
    SubspaceLogExplicitBound subspaceLogFinalBound :=
  subspaceLogBound_composed_max (multiUnit_excessIntegralOrthogonalBound hElim hUniform)
    (show WedgeHeightBoundAssembly from log_gap_height_reduction)
    (show SubspaceExponentStatement from subspace_log_decoupled_reduction)
    BranchB1.exists_successive_minima_family successive_minima_product_bound_explicit
    perturbed_basis_bound_explicit BranchB1.compound_matrix_action_laws
    BranchB2.det_le_factorial_weighted_bound BranchB2.det_le_prod_row_bounds_ultrametric
    exists_complementary_wedge_system exceptional_gap_criterion_explicit
    subspace_height_le_list_height_bound exists_annihilator_height_le
    explicit_constants_first_form integralPointScalingBound
    BranchB2.height_and_frame_norm_properties

theorem unit_sum_log_explicit_bound_of_inputs
    (hElim : Elimination)
    (hUniform : UniformFiniteBound (PrimeSelection terminalVanishing)
      (heightEnvelope explicitGrowth)) :
    UnitSumLogExplicitBound (reducedSubspaceBound multiUnitFinalExcessBound exceptionalGapConst
      (perturbedBasisConst approxExpConst) (augmentedProductConst exceptionalGapConst)
      pointScalingConst) :=
  unitSumLogBound_reduced (multiUnit_excessIntegralOrthogonalBound hElim hUniform)
    (show WedgeHeightBoundAssembly from log_gap_height_reduction)
    (show UnitEquationReduction from unit_sum_log_reduction)
    BranchB1.exists_successive_minima_family successive_minima_product_bound_explicit
    perturbed_basis_bound_explicit BranchB1.compound_matrix_action_laws
    BranchB2.det_le_factorial_weighted_bound BranchB2.det_le_prod_row_bounds_ultrametric
    exists_complementary_wedge_system exceptional_gap_criterion_explicit
    integralPointScalingBound (show RigidNoVanishingSubsum from unit_sum_not_exceptional)

theorem unit_sum_height_explicit_bound_of_inputs
    (hElim : Elimination)
    (hUniform : UniformFiniteBound (PrimeSelection terminalVanishing)
      (heightEnvelope explicitGrowth)) :
    UnitSumHeightExplicitBound (unitSumBoundParam (reducedSubspaceBound multiUnitFinalExcessBound
      exceptionalGapConst (perturbedBasisConst approxExpConst)
      (augmentedProductConst exceptionalGapConst) pointScalingConst)) :=
  unit_sum_height_of_unit_sum_log (unit_sum_log_explicit_bound_of_inputs hElim hUniform)
    unit_sum_reduction unit_sum_tail_height unit_sum_overhead overhead_nonneg_spec

theorem general_position_proximity_explicit_bound_of_inputs
    (hElim : Elimination)
    (hUniform : UniformFiniteBound (PrimeSelection terminalVanishing)
      (heightEnvelope explicitGrowth)) :
    GeneralPositionProximityExplicitBound
      (generalPositionParam subspaceLogFinalBound generalPositionOverheadConst) :=
  general_position_proximity_of_subspace_log (subspace_log_explicit_bound_of_inputs hElim hUniform)
    general_position_proximity_reduction truncated_proximity_nonneg
    general_position_nonzero overhead_nonneg_spec

/-! ## Explicit Single-Cutoff Assembly (`P.M21481`) -/

def unitFormExplicitCutoff : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  unitFormWitnessCutoff unitFormArchimedeanCutoff unitFormFinitePlaceCutoff minorCutoff

-- Project 11 · P.M21481 · lines 24–38
theorem unitForm_witnessExistence : UnitFormWitnessExistence unitFormExplicitCutoff :=
  unitFormWitnessAssemblySpec _ _ _ unitForm_archimedeanExistence
    (unitForm_finitePlaceExistence_of_bezout
      (bezoutHeightBound_of_specs integerRoundingSpec normAndPlaceLowerBoundsSpec))
    (unitFormMinorExistence_of_specs cofactorProportionalSpec twoCoordHeightSpec twoTermGcdReductionSpec)
    unitForm_stageZeroSlackSpec unitForm_higherStageSlackSpec normAndPlaceLowerBoundsSpec

theorem unitForm_algebraicMembership (hElim : Elimination)
    (aux : AuxiliarySpec) (ps : PowerSeriesSpec) : UnitFormAlgebraicMembership :=
  unitForm_productClosureAssembly
    (unitForm_binaryFormReductionAssembly aux ps frameDerivativeSpec
      (minorEliminationIdealSpec hElim) unitForm_liftedRelationMembership
      unitForm_weightedEvalReduction unitForm_evalDivisibilityReduction)
    multivariateSpecializationSpec unitForm_halfWeightBudgetBounds
    unitForm_liftedRelationMembership

def unitFormFinalOrthogonalBound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  volumeFilteredOrthogonalShift (excessBoundShift fun N q d t u =>
    (2 ^ unitFormFinalExponent N q d t u + 1) * (unitFormExplicitCutoff N q d t u + 1))

-- Project 11 · P.M21481 · lines 40–62
theorem unitForm_integralOrthogonalVectorBound
    (hUniform : UniformFiniteBound (PrimeSelection terminalVanishing)
      (heightEnvelope explicitGrowth))
    (alg : UnitFormAlgebraicMembership) :
    IntegralOrthogonalVectorBound unitFormFinalOrthogonalBound := by
  refine volumeFilteredExcessReduction _ (volumeFilteredNormalizedReduction _
    (volumeFilteredNormalized_of_unitForm_specs (fun N q d t u hN hd => ?_)
      nfPrimeDegreeRelaxation unitForm_paramBounds integralOverheadLowerBound
      unitForm_witnessExistence alg))
  obtain ⟨hL, hR, hs, hm, -⟩ := unitForm_paramBounds N q d t u hN hd
  have bound := heightEnvelope_unitFormCutoff_le (N := N) (q := q) (d := d) (t := t) (u := u) (by omega)
  have card : Fintype.card (ElimEqIdx N q d) < Fintype.card (ElimVar N q d) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have h : auxPrimeCutoff N q d t u ≤ 5 * auxPrimeCutoff N q d t u ^ 2 :=
    (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  generalize 5 * auxPrimeCutoff N q d t u ^ 2 = k at bound h ⊢
  have sq : k * k ≤ nfBridgeCutoff k :=
    sq k ▸ primeDegreeShiftBound_holds.1 k
  have hk := (Nat.le_mul_self k).trans sq
  have pos := Nat.mul_pos ((Nat.zero_le _).trans_lt card) hd
  have hSel : PrimeSelection terminalVanishing (ElimVar N q d × Fin d) (ElimEqIdx N q d × Fin d)
      Unit (auxWittDepth N q t + 1) (d + 1) (nfBridgeCutoff k)
      (heightEnvelope explicitGrowth (Fintype.card (ElimVar N q d) * d) (d + 1)
        (auxWittDepth N q t + 1) (nfBridgeCutoff k))
      (heightEnvelope explicitGrowth (Fintype.card (ElimVar N q d) * d) (d + 1)
        (auxWittDepth N q t + 1) (nfBridgeCutoff k)) := by
    refine hUniform (ElimVar N q d × Fin d) (ElimEqIdx N q d × Fin d) Unit
      (auxWittDepth N q t + 1) (d + 1) (Fintype.card (ElimVar N q d) * d) (nfBridgeCutoff k)
      (by rw [Fintype.card_prod, Fintype.card_fin])
      (by rw [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_le_mul_right d card.le)
      pos pos
      ((Nat.mul_le_mul (by omega) (by omega)).trans sq)
      (Nat.succ_pos _) (by omega) (by omega)
  have hNf := primeDegreeShiftBound_holds.2 d (ElimVar N q d) (ElimEqIdx N q d)
    (auxWittDepth N q t + 1) (d + 1) k _ _ (by omega) (by omega) (by omega)
    (Nat.succ_pos _) (by omega) (by omega) hSel
  have hkpos : 0 < nfBridgeCutoff k := lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) sq
  change (heightEnvelope explicitGrowth (Fintype.card (ElimVar N q d) * d) (d + 1)
      (auxWittDepth N q t + 1) (nfBridgeCutoff k) + 1) * nfBridgeCutoff k ≤
      2 ^ unitFormFinalExponent N q d t u at bound
  exact numberFieldPrimeSelection_mono hNf
    (((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hkpos)).trans bound) bound

-- Project 11 · P.M21481 · lines 67–82
set_option maxHeartbeats 800000 in
private theorem unitFormFinalOrthogonalBound_tower {N q d t u y : ℕ} (hN : 1 ≤ N) (hy : 20 ≤ y)
    (h : unitFormFinalExponent N q d (2 * t + 1) u ≤ 2 ^ y) :
    TowerBound 0 y 14 (unitFormFinalOrthogonalBound N q d t u) := by
  have s := unitFormBinaryBounds_of_logScale (q := q) (d := d) (t := 2 * t + 1) (u := u) hN
  obtain ⟨s₁, s₂⟩ := unitFormDepthScale_mul_le (q := q) (d := d) (t := 2 * t + 1) (u := u) hN
  have c := @towerBound_const 0 y hy
  have hQ := towerBound_zero_of_exp le_rfl h
  rw [unitFormFinalExponent] at h
  have hC := towerBound_zero_of_exp (y := y)
    (s.cutoff_le unitFormLogScale_mul_le_depthScale).2 (by omega)
  have hu := towerBound_zero_of_exp (y := y) s.u_le (by omega)
  have hd := towerBound_zero_of_exp (y := y) ((Nat.le_succ d).trans s.d_succ_le) (by omega)
  have hN' := towerBound_zero_of_exp (y := y) s.n_le (by omega)
  have hr := towerBound_zero_of_exp (y := y) s.r_le (by omega)
  have ht := (towerBound_zero_of_exp (y := y) s.t_le (by omega)).add (c 1)
  have hGoal := TowerBound.mono ((((((hQ.add (c 1)).mul (hC.add (c 1))).add (hu.add (c 1))).add
      (((c 6).mul (hd.pow 2)).mul (hN'.pow 2))).add (ht.of_le (show 2 * (t + 1) ≤ (2 * t + 1) + 1 by omega))).add
      ((((c 8).mul hN').mul hr).mul ht)) (by decide : _ ≤ 14)
  exact hGoal

-- Project 11 · P.M21481 · lines 84–151
set_option maxHeartbeats 800000 in
theorem composedSubspaceBound_le_singleBound {n R d t : ℕ} (hn : 2 ≤ n) :
    composedSubspaceBound unitFormFinalOrthogonalBound exceptionalGapConst
      (perturbedBasisConst approxExpConst) (augmentedProductConst exceptionalGapConst)
      (fun _ _ d => d) pointScalingConst n R d t ≤ singleBound n R d t := by
  obtain ⟨W, hW⟩ : ∃ W, W = (d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7 :=
    ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = (16 * (n + R + 1)) ^ (3 * n + 38) * W := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 109 + (Nat.log 2 G + 1) := ⟨_, rfl⟩
  have W₁ : (d + 1) * (t + 1) ≤ W := hW ▸ (Nat.mul_le_mul (Nat.le_self_pow (by norm_num) _)
    (Nat.le_self_pow (by norm_num) _)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have W₂ : d + t + 1 ≤ W := le_trans (by nlinarith only [Nat.zero_le (d * t)]) W₁
  have g₁ : (n + R + 1) ^ 2 ≤ G := hG ▸ ((Nat.pow_le_pow_left (by omega) 2).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (Nat.le_mul_of_pos_right _ (by omega))
  have g₂ : W ≤ G := hG ▸ Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have g₃ : n * n + R * n + 2 * n + R ≤ (n + R + 1) ^ 2 := by
    nlinarith only [Nat.zero_le (R * R), Nat.zero_le (R * n)]
  have s₁ : n ^ 2 * (t + 1) - 1 + 1 = n ^ 2 * (t + 1) :=
    Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))
  have s₂ := Nat.sub_add_cancel (show 1 ≤ 2 * (n + R + 1) * (n ^ 2 * (t + 1)) from
    Nat.succ_le_of_lt (by positivity))
  have G₁ : 2 ^ 109 * G ≤ 2 ^ y := by
    rw [hy, pow_add]
    exact Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self one_lt_two G).le
  have h : ∀ N t' u, 1 ≤ N → N ≤ 2 ^ n → t' + 1 ≤ 2 * (n + R + 1) * (n ^ 2 * (t + 1)) →
      u ≤ 2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) →
      TowerBound 0 y 14 (unitFormFinalOrthogonalBound N (R ^ n) d t' u) :=
    fun N t' u h₁ h₂ h₃ h₄ => unitFormFinalOrthogonalBound_tower h₁ (by omega)
      ((unitFormFinalExponent_le hn h₁ h₂ (by linarith only [h₃]) h₄).trans (by rwa [← hW, ← hG]))
  generalize unitFormFinalOrthogonalBound = B at h
  have sum := Finset.sum_le_card_nsmul (Finset.range n) _ _ fun k hk => h (n.choose k)
    (2 * (n + R + 1) * (n ^ 2 * (t + 1) - 1 + 1) - 1) _ (Nat.choose_pos (Finset.mem_range.1 hk).le)
    (Nat.choose_le_two_pow n k) (by rw [s₁, s₂]) (Nat.sub_le _ 1)
  rw [Finset.card_range, smul_eq_mul] at sum
  have c := @towerBound_const 0 y (by omega)
  have two : ∀ x : ℕ, x ≤ 2 ^ x := fun _ => Nat.lt_two_pow_self.le
  have pow : ∀ x : ℕ, x ^ n ≤ 2 ^ (x * n) := fun x =>
    (Nat.pow_le_pow_left (two x) n).trans_eq (pow_mul 2 x n).symm
  have hn' := towerBound_zero_of_exp (y := y) (two n) (by omega)
  have hR := towerBound_zero_of_exp (y := y) (two R) (by omega)
  have ht := towerBound_zero_of_exp (y := y) (two t) (by omega)
  have hd := towerBound_zero_of_exp (y := y) (two d) (by omega)
  have hq := towerBound_zero_of_exp (y := y) (pow R) (by omega)
  have h₂ := towerBound_zero_of_exp (y := y) (pow 2) (by omega)
  have h₄ := towerBound_zero_of_exp (y := y) (pow 4) (by omega)
  have hF := towerBound_zero_of_exp (y := y) ((Nat.factorial_le_pow n).trans (pow n)) (by omega)
  have hS := ((hn'.pow 2).mul (ht.add (c 1))).of_le (Nat.sub_le _ 1)
  have hX := (hn'.mul (show TowerBound 0 y 14 _ from le_rfl)).of_le sum
  have hM : TowerBound 0 y 12 (exceptionalGapConst n R d) := TowerBound.mono
    ((c 6).mul ((((hn'.add (c 1)).pow 2).mul ((hd.add (c 1)).pow 2)).mul ((hq.add hd).add (c 2))))
    (by decide)
  have hΓ := TowerBound.mono (c' := 30)
    (((((((hM.add (((h₂.mul hn').add (hn'.pow 2)).add
        (hn'.mul (((c 2).mul hd).mul (hd.add (c 1)))))).add (c 1)).mul
    (((hn'.add hR).add (c 2)).pow 2)).mul (hd.add (c 1))).mul (hF.add (c 1))).mul
        (hS.add (c 1))).mul ((c 1).add hX)) (by decide)
  refine le_trans (TowerBound.mono (c' := 40)
    ((((((c 8).mul (hn'.pow 2)).mul (ht.add (c 1))).mul
        (((((((hM.add ((hn'.mul hM).add ((((c 16).mul (hq.add (c 1))).mul h₂).mul
          ((hn'.add (c 1)).pow 3)))).add (((c 2).mul hd).add (c 2))).add (c 1)).mul
        (hd.add (c 1))).mul
    ((hn'.add hR).add (c 1))).mul (hd.add (c 1))).mul (hq.add (c 1)))).mul (hΓ.add (c 1))).add
        ((h₄.mul hn').mul ((((c 2).mul hd).add hn').add (c 1)))) (by decide))
    (Nat.pow_le_pow_right two_pos ?_)
  calc 2 ^ (y + 40) = (2 ^ 5) ^ 30 * 2 ^ Nat.log 2 G := by rw [hy]; ring
    _ ≤ (16 * (n + R + 1)) ^ 32 * G := Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) 30).trans
        (Nat.pow_le_pow_right (by omega) (by norm_num))) (Nat.pow_log_le_self 2 (by omega))
    _ = _ := by rw [hG, hW, ← mul_assoc, ← pow_add, add_comm 32]

-- Project 11 · P.M21481 · lines 153–162
theorem subspaceCoreBound_of_specs
    (hElim : Elimination)
    (hUniform : UniformFiniteBound (PrimeSelection terminalVanishing)
      (heightEnvelope explicitGrowth))
    (aux : AuxiliarySpec) (ps : PowerSeriesSpec) :
    SubspaceCoreBound :=
  fun n R d t hn K _ _ hd L T fI fF hF x hx h₁ h₂ =>
    subspace_decoupled_bound_of_specs
      (unitForm_integralOrthogonalVectorBound hUniform (unitForm_algebraicMembership hElim aux ps))
      wedge_height_bound_assembly exceptional_subspace_of_minima_gap
      BranchB1.exists_successive_minima_family successive_minima_product_bound_explicit
      perturbed_basis_bound_explicit BranchB1.compound_matrix_action_laws
      BranchB2.det_le_factorial_weighted_bound BranchB2.det_le_prod_row_bounds_ultrametric
      exists_complementary_wedge_system exceptional_gap_criterion_explicit
      subspace_height_le_list_height_bound exists_annihilator_height_le
      explicit_constants_first_form integralPointScalingBound
      BranchB2.height_and_frame_norm_properties
      n R d t hn K hd L T fI fF hF x hx h₁
      (lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (composedSubspaceBound_le_singleBound hn))
          (zero_le_one.trans (BranchB2.height_and_frame_norm_properties.2.2.2.2.2.2.1 K n R L T).2.2.2))
        h₂)

-- Project 11 · P.M50883 + P.M21481
/-- Complete reduction of the verbatim public `EffectiveSubspaceStatement` (equal to
`Statements.EffectiveSubspace.Statement` by `rfl`) strictly to the two shared `RationalAbc`
hypotheses (`Elimination` and `UniformFiniteBound`), with zero subspace-specific hypotheses
remaining. -/
theorem effective_subspace_of_elimination_and_uniform_selection
    (hElim : Elimination)
    (hUniform : UniformFiniteBound (PrimeSelection terminalVanishing)
      (heightEnvelope explicitGrowth)) :
    EffectiveSubspaceStatement :=
  effective_subspace_of_core (subspaceCoreBound_of_specs hElim hUniform)

end EffectiveSubspaceReading
