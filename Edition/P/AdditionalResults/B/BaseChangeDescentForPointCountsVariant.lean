/- Reading edition
A duplicate presentation showing dehomogenization and related constructions commute with
base change, so point-count hypotheses descend from an algebraic closure to the base
field.
-/

import P.AdditionalResults.D.DynamicalHeightDescentFramework
import P.AdditionalResults.H.HypersurfaceModelStatementsGeneric
import P.AdditionalResults.G.GradedKernelUnderBaseChange

set_option autoImplicit false
noncomputable section
namespace ValuationHeights3.PeriodDomainPowers
end ValuationHeights3.PeriodDomainPowers
namespace DynamicalHeightDescent.PeriodDomainPowers
open ValuationHeights3 ValuationHeights3.PeriodDomainPowers
variable [HeightEliminationData]
open MvPolynomial DynamicalHeightDescent.M
open DerivationHeights (FinSuccPolynomial)
open SupplementaryConsequences.C (polynomialFromCoefficients)
variable {M κ δ : ℕ} {K L : Type} [Field K] [Field L] [Algebra K L] (fr : AnalyticFrameCoordinates) (σ : TaggedSlotIndex M κ δ) (b : Fin σ.s → K)

theorem dehomogenize_map3 (P : FinSuccPolynomial (κ + 1) K) : dehomogenize11 (map (algebraMap K L) P) = map (algebraMap K L) (dehomogenize11 P) := by
  rw [dehomogenize11, dehomogenize11, map_bind₁]
  exact congrArg (bind₁ · _) (_root_.funext (Fin.cases (by simp) fun j => by simp))
theorem map_stack_block_diagonal (P : FinSuccPolynomial (κ + 1) K) : σ.π (algebraMap K L ∘ b) (map (algebraMap K L) P) = map (algebraMap K L) (σ.π b P) := by
  rw [TaggedSlotIndex.π, TaggedSlotIndex.π, blockProjectionMatrix, blockProjectionMatrix, map_bind₁]
  exact congrArg (bind₁ · _) (_root_.funext (Fin.cases (by simp) (Fin.cases (by simp) fun j => by simp)))
include fr
theorem coordForm {N d : ℕ} (u : ExponentVector N d → Fin σ.s) : polynomialFromCoefficients ((algebraMap K L ∘ b) ∘ u) = map (algebraMap K L) (polynomialFromCoefficients (b ∘ u)) :=
  (((fr K N d).1 _).2 L _).symm
theorem mem_map2 {P : FinSuccPolynomial M K} {Q} (e : Q = map (algebraMap K L) P) : σ.IsMember2 (algebraMap K L ∘ b) Q ↔ σ.IsMember2 b P := by
  simp only [e, TaggedSlotIndex.IsMember2, coordForm fr, dehomogenize_map3, ← map_bind₁, map_dvd_map_iff]
theorem bind_map_algebra_map (P : FinSuccPolynomial M K) : bind₁ (σ.F (algebraMap K L ∘ b)) (map (algebraMap K L) P) = map (algebraMap K L) (bind₁ (σ.F b) P) := by
  rw [map_bind₁]
  exact congrArg (bind₁ · _) (_root_.funext fun i => coordForm fr σ b _)
theorem hyperUltrafilter (h : σ.PresentationConditions (algebraMap K L ∘ b)) : σ.PresentationConditions b where
  one := (algebraMap K L).injective (h.one.trans (map_one _).symm)
  dehomogenization_irreducible := (prime_of_irreducible_map (L := L) (by rw [← dehomogenize_map3, ← coordForm fr]; exact h.dehomogenization_irreducible)).irreducible
  del := (mem_map2 fr σ b (map_X _ _).symm).not.1 h.del
  boundedPolyCount_bound j := map_dvd_map_iff (L := L).1 (by simpa only [map_sub, map_mul, map_X, coordForm fr, dehomogenize_map3] using h.boundedPolyCount_bound j)
  on := (mem_map2 fr σ b (by rw [← bind_map_algebra_map fr, ← map_stack_block_diagonal, ← coordForm fr])).1 h.on
  eq i := (mem_map2 fr σ b (by rw [← bind_map_algebra_map fr, map_sub (map _), map_mul (map _), map_mul (map _), map_X, map_X, ← map_stack_block_diagonal, ← map_stack_block_diagonal, ← coordForm fr, ← coordForm fr])).1 (h.eq i)
  off := (mem_map2 fr σ b (by rw [← bind_map_algebra_map fr, map_mul (map _), map_X, ← map_stack_block_diagonal, ← coordForm fr])).not.1 h.off
  bounded_integral_coefficient_space i := (mem_map2 fr σ b (by simp only [TaggedSlotIndex.squareSlot, TaggedSlotIndex.F, map_sub, map_pow, map_sum, map_mul, map_X, coordForm fr])).1 (h.bounded_integral_coefficient_space i)
theorem interp : ExistsGeometricallyPrimeInvariantIdeal := fun M κ δ σ Ω _ _ β hInput => by
  have h := hyperUltrafilter fr σ β (hInput (AlgebraicClosure Ω))
  have p := h.dehomogenization_irreducible.prime
  have f := fun N d u => ((fr Ω N d).1 u).1
  refine ⟨RingHom.ker (homogenizingEval (dehomogenize11 (σ.H β)) fun i => dehomogenize11 (σ.A β i)), ⟨fun _ => hom, fun _ _ => mem_ker_iff_dvd_of_homogeneous⟩, fun L _ _ => ?_,
    trdeg_quotient_ker_eq2 p (fun z => σ.pos (Nat.le_zero.1 ?_)) (fun k => h.del ?_) h.boundedPolyCount_bound,
    fun P => bind_mem_ker p (f _ _ _) (fun _ => f _ _ _) (fun _ => f _ _ _) rfl (fun _ => rfl) rfl h.on h.eq h.off,
    fun i => (mem_ker_iff_dvd_of_homogeneous ((isHomogeneous_X_pow _ _).sub (.sum _ _ _ fun _ _ => (f _ _ _).mul (f _ _ _)))).2 (h.bounded_integral_coefficient_space i)⟩
  · rw [ker_map_baseChange, ← dehomogenize_map3, ← coordForm fr]
    refine is_prime (hyperUltrafilter (L := AlgebraicClosure L) fr σ _ ?_).dehomogenization_irreducible.prime
    rw [← Function.comp_assoc, ← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]
    exact hInput _
  · exact (monomial_le_degreeOf 0 (mem_support_iff.2 (((((fr Ω κ σ.d).2.2.2 _).2.1 σ.μ σ.deg).trans h.one).trans_ne one_ne_zero))).trans_eq z
  · rwa [TaggedSlotIndex.IsMember2, bind₁_X_right]

end DynamicalHeightDescent.PeriodDomainPowers
