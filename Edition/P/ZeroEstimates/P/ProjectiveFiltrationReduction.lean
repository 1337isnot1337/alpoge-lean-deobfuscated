/- Reading edition
Constructs prime-characteristic Frobenius data and projective filtrations from reduced
saturated filtrations, identifying their fibers and local pairings, bounding their
degrees, and proving invariance of their associated scalar invariants across nonzero
points.
-/

module
public import P.ZeroEstimates.R.ReducedFiberInvariantEquality
public import P.Auxiliary.G.GenericFibersOfProjectiveFiltrations
public import P.Auxiliary.J.JointMeasureTranslationAndIndicators

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels

def primeFrobeniusData (P : Nat.Primes) : FrobeniusData (algClosureZMod P) :=
  haveI : Fact P.1.Prime := ⟨P.2⟩
  FrobeniusData.iterateFrobenius2 (algClosureZMod P) P.1

theorem primeFrobeniusData_Q_zero (P : Nat.Primes) : (primeFrobeniusData P).Q 0 = 1 := by
  simp [FrobeniusData.Q]

namespace ReductionData6
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}
  (Z : ReductionData6 B ι R)

def projectiveReduction (c : SaturatedFiltration M) : ProjectiveFiltration (primeFrobeniusData P) R := (Z.reduceSaturatedFiltration c).generatedFiltration (primeFrobeniusData P) 0

theorem genericFiber_projectiveReduction (c : SaturatedFiltration M) (s : OnePoint (algClosureZMod P)) : (Z.projectiveReduction c).eval2 s = Z.filtrationFiber c (point2 s) := by
  unfold projectiveReduction
  rw [SaturatedFiltration.genericFiber_generatedFiltration]
  cases s <;> rfl

theorem localPairing_projectiveReduction (c : SaturatedFiltration M) (s : OnePoint (algClosureZMod P)) (z : R.F) :
    ProjectiveFiltration.localPairing s z (Z.projectiveReduction c) = (Z.reduceSaturatedFiltration c).localPairing (chartMatrix s) z := by
  unfold projectiveReduction
  rw [SaturatedFiltration.localPairing_generatedFiltration, primeFrobeniusData_Q_zero, one_smul, NNReal.coe_one, div_one]
  cases s <;> rfl

theorem projectiveReduction_finite_degree_le (c : SaturatedFiltration M) : (Z.projectiveReduction c).HasFiniteDegree2 ∧ (Z.projectiveReduction c).degree4 ≤ (Z.reduceSaturatedFiltration c).degree4 := by
  have h := (Z.reduceSaturatedFiltration c).generatedFiltration_finite_degree_le (Λ := primeFrobeniusData P) 0
  rw [primeFrobeniusData_Q_zero, NNReal.coe_one, div_one] at h
  exact h

theorem pointToModel_ne_zero (s : OnePoint (algClosureZMod P)) : point2 s ≠ 0 := by
  cases s <;> simp [point2]

theorem measure_projectiveReduction (c : SaturatedFiltration M) {p : 𝔽 × 𝔽} (hp : p ≠ 0) : (Z.projectiveReduction c).extendedGroupLaw = (c.eval2 p).extendedGroupLaw := by
  rw [← ProjectiveFiltration.measure_genericFiber (Z.projectiveReduction c) OnePoint.infty, genericFiber_projectiveReduction]
  exact Z.reducedFiltration_groupLaw_eq c (pointToModel_ne_zero _) hp

theorem normFromZero_projectiveReduction (c : SaturatedFiltration M) {p : 𝔽 × 𝔽} (hp : p ≠ 0) : norm2 (Z.projectiveReduction c) = norm2 (c.eval2 p) := by
  rw [← ProjectiveFiltration.normFromZero_genericFiber (Z.projectiveReduction c) OnePoint.infty]
  have h : norm2 ((Z.projectiveReduction c).eval2 OnePoint.infty) ^ 2 = norm2 (c.eval2 p) ^ 2 := by
    rw [Filtration2.norm_sq_eq_integral_sq, Filtration2.norm_sq_eq_integral_sq, ProjectiveFiltration.measure_genericFiber, Z.measure_projectiveReduction c hp]
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h

end ReductionData6
end ZeroEstimates.Field
