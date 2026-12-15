/- Reading edition
Shows how iterated Frobenius scales filtration degrees and transforms generic fibers and
local pairings while preserving norms and Gram pairings with constant lifts.
-/

module
public import P.PrimeCoordinates.F.FrobeniusProjectiveFiltrationLimitPart2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates.Field.LowerBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem up_coe_eq_pow (a b : ℕ) (s : OnePoint K) :
    (FrobeniusData.iterateFrobenius2 K p).up (a + b) s = (FrobeniusData.iterateFrobenius2 K p).up a ((FrobeniusData.iterateFrobenius2 K p).up b s) := by
  unfold FrobeniusData.up
  rw [Function.iterate_add, OnePoint.map_comp]
  rfl

@[simp] theorem up_zero (s : OnePoint K) : (FrobeniusData.iterateFrobenius2 K p).up 0 s = s := by
  simp [FrobeniusData.up]

theorem frobenius_q_eq_p : (FrobeniusData.iterateFrobenius2 K p).q = p := by
  rfl

variable (j : ℕ)

theorem extendedDegree_iterate_frobenius (ξ : FrobeniusProjectiveFiltration p M) :
    ((ProjectiveFiltration.iterateFrobenius2 (Λ := FrobeniusData.iterateFrobenius2 K p) (M := M))^[j] ξ).extendedDegree = ((FrobeniusData.iterateFrobenius2 K p).q : ENNReal) ^ j * ξ.extendedDegree := by
  induction j generalizing ξ with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, (ProjectiveFiltration.frobenius_pairing_formulas ξ ξ OnePoint.infty 0).2.1, pow_succ, mul_assoc]

theorem finiteDegree_iterate_frobenius {ξ : FrobeniusProjectiveFiltration p M} (hξ : ξ.HasFiniteDegree2) : ((ProjectiveFiltration.iterateFrobenius2 (Λ := FrobeniusData.iterateFrobenius2 K p) (M := M))^[j] ξ).HasFiniteDegree2 := by
  simp only [ProjectiveFiltration.HasFiniteDegree2] at hξ ⊢
  rw [extendedDegree_iterate_frobenius]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) hξ

theorem pull_degree_eq {ξ : FrobeniusProjectiveFiltration p M} (hξ : ξ.HasFiniteDegree2) : ((ProjectiveFiltration.iterateFrobenius2 (Λ := FrobeniusData.iterateFrobenius2 K p) (M := M))^[j] ξ).degree4 = ((FrobeniusData.iterateFrobenius2 K p).q : ℝ) ^ j * ξ.degree4 := by
  simp only [ProjectiveFiltration.degree4]
  rw [extendedDegree_iterate_frobenius, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast]

theorem up_add_eq_up_comp (ξ : FrobeniusProjectiveFiltration p M) (s : OnePoint K) : ((ProjectiveFiltration.iterateFrobenius2 (Λ := FrobeniusData.iterateFrobenius2 K p) (M := M))^[j] ξ).eval2 s = ξ.eval2 ((FrobeniusData.iterateFrobenius2 K p).up j s) := by
  induction j generalizing ξ with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ProjectiveFiltration.generic_fiber_iterate_frobenius, ← up_coe_eq_pow, show 1 + j = j + 1 from add_comm 1 j]

theorem localPairing_scaled_iterate_frobenius (ξ : FrobeniusProjectiveFiltration p M) (s : OnePoint K) (z : M.F) :
    ProjectiveFiltration.localPairing s ((((FrobeniusData.iterateFrobenius2 K p).q ^ j : ℕ) : ℝ≥0) • z) ((ProjectiveFiltration.iterateFrobenius2 (Λ := FrobeniusData.iterateFrobenius2 K p) (M := M))^[j] ξ) =
      ((FrobeniusData.iterateFrobenius2 K p).q : ℝ) ^ j * ProjectiveFiltration.localPairing ((FrobeniusData.iterateFrobenius2 K p).up j s) z ξ := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    have hz : (((FrobeniusData.iterateFrobenius2 K p).q ^ (j + 1) : ℕ) : ℝ≥0) • z =
        ((FrobeniusData.iterateFrobenius2 K p).q : ℝ≥0) • ((((FrobeniusData.iterateFrobenius2 K p).q ^ j : ℕ) : ℝ≥0) • z) := by
      rw [smul_smul]
      congr 1
      push_cast
      ring
    have h := (ProjectiveFiltration.frobenius_pairing_formulas ((ProjectiveFiltration.iterateFrobenius2 (Λ := FrobeniusData.iterateFrobenius2 K p) (M := M))^[j] ξ) ξ s
      ((((FrobeniusData.iterateFrobenius2 K p).q ^ j : ℕ) : ℝ≥0) • z)).2.2
    rw [Function.iterate_succ_apply', hz, h, ih, ← up_coe_eq_pow]
    ring

theorem frobenius_constantLift (y : M.F) : ProjectiveFiltration.iterateFrobenius2 (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 K p) y) = ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 K p) y := by
  apply ProjectiveFiltration.ext_genericFiber
  intro s
  rw [ProjectiveFiltration.generic_fiber_iterate_frobenius, ProjectiveFiltration.genericFiber_constantLift, ProjectiveFiltration.genericFiber_constantLift]

theorem gram_iterate_frobenius_constantLift (ξ : FrobeniusProjectiveFiltration p M) (y : M.F) : pairing2 ((ProjectiveFiltration.iterateFrobenius2 (Λ := FrobeniusData.iterateFrobenius2 K p) (M := M))^[j] ξ) (ProjectiveFiltration.constantLift _ y) = pairing2 ξ (ProjectiveFiltration.constantLift _ y) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h := (ProjectiveFiltration.frobenius_pairing_formulas ((ProjectiveFiltration.iterateFrobenius2 (Λ := FrobeniusData.iterateFrobenius2 K p) (M := M))^[j] ξ) (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 K p) y)
      OnePoint.infty 0).1
    rw [frobenius_constantLift] at h
    rw [Function.iterate_succ_apply', h, ih]

theorem norm_iterate_frobenius (ξ : FrobeniusProjectiveFiltration p M) : norm2 ((ProjectiveFiltration.iterateFrobenius2 (Λ := FrobeniusData.iterateFrobenius2 K p) (M := M))^[j] ξ) = norm2 ξ := by
  rw [← ProjectiveFiltration.normFromZero_genericFiber ((ProjectiveFiltration.iterateFrobenius2 (Λ := FrobeniusData.iterateFrobenius2 K p) (M := M))^[j] ξ) OnePoint.infty, up_add_eq_up_comp, ProjectiveFiltration.normFromZero_genericFiber]

theorem frobenius_up_infty : (FrobeniusData.iterateFrobenius2 K p).up j OnePoint.infty = OnePoint.infty := by
  rfl

theorem iterate_up_coe_eq_pow (a : K) : (FrobeniusData.iterateFrobenius2 K p).up j (a : OnePoint K) = ((a ^ (p ^ j) : K) : OnePoint K) := by
  simp only [FrobeniusData.up, OnePoint.map_some]
  congr 1
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul]
    exact (FrobeniusData.iterateFrobenius2 K p).hPointwiseEq3 _

end ZeroEstimates.Field.LowerBound
