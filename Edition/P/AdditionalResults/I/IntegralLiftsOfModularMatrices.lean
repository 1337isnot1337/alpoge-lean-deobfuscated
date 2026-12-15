/- Reading edition
Constructs integral lifts of modular matrix reductions and proves entrywise divisibility
of differences of integral matrices with equal reductions.
-/

import P.AdditionalResults.P.PreliminaryMatrixHeightHypotheses
import P.AdditionalResults.K.KroneckerStacksAndDenominatorControl
import P.PureShimura.G.GaloisConjugatesAndFieldDegreeBounds
import P.Siegel.C.ComplexStructureOfSiegelPoints
import P.Siegel.R.RationalSymplecticActionOnSiegelSpace

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P.IntegralMatrixLifts
open Matrix PureShimura2.HasPermutationExpansion
variable {a b c : Type}
theorem dvd_sub_entry_of_cast_eq {N : ℕ+} {A B : Matrix a b ℤ} (k : intMatrixCast4 (ZMod N) A = intMatrixCast4 (ZMod N) B) (i : a) (j : b) : ((N : ℕ) : ℤ) ∣ (A - B) i j :=
  (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrFun k i) j).symm
def prob (N : ℕ+) : ProfiniteIntegers →+* ZMod N := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) N).comp ProfiniteIntegers.subtype
theorem reduceMod_mul6 [Fintype b] (N : ℕ+) (A : Matrix a b ProfiniteIntegers) (B : Matrix b c ProfiniteIntegers) : reduceMod4 N (A * B) = reduceMod4 N A * reduceMod4 N B := Matrix.map_mul (f := prob N)
theorem reduceMod_intCast2 (N : ℕ+) (A : Matrix a b ℤ) : reduceMod4 N (intMatrixCast4 ProfiniteIntegers A) = intMatrixCast4 (ZMod N) A := by ext i j; exact map_intCast (prob N) _
theorem exists_int_lift_of_reduction (N : ℕ+) (A : Matrix a b ProfiniteIntegers) : ∃ r, intMatrixCast4 (ZMod N) r = reduceMod4 N A := ⟨(reduceMod4 N A).map ZMod.cast, by ext i j; exact ZMod.intCast_zmod_cast _⟩
theorem rat_to_real_int_matrix (A : Matrix a b ℤ) : local_rules (height_mul2 A) = intMatrixCast4 ℝ A := by ext i j; exact Rat.cast_intCast _
end TorsionPoints2.P.IntegralMatrixLifts

open Matrix PureShimura2.HasPermutationExpansion TorsionPoints2.P.IntegralMatrixLifts in
theorem TorsionPoints2.P.base_witness_of_siegel_input (_ : TorsionPoints2.ApproximationStatement) (a1 : Siegel2.NormalizedThetaGaloisExistence) : TorsionPoints2.PeriodSetupExists := by
  rintro k ι _ _ L ⟨h, τ, E, φ, rfl, hτ, hE, hPhiSpec, hj, hm⟩
  obtain ⟨α, sp, ⟨a, b, hab, f⟩, N₀, o, g⟩ := exists_symplectic_conjugate_integral rfl hE hPhiSpec
  obtain ⟨s1, s2⟩ := Siegel2.GaloisActionOnDomainPoints.periodComplexStructure_action Siegel2.gram_bounds sp hτ
  simp only [rat_to_real_int_matrix] at f
  refine ⟨_, ⟨s1, fun σ fx => ?_⟩, a, b, hab, f _ _ _ hj (by rw [mul_neg, neg_mul]; exact congrArg Neg.neg s2)⟩
  obtain ⟨s, rfl⟩ : ∃ s : FixingAutomorphisms k, s.1 = σ := ⟨⟨σ, (mem_fixingSubgroup_iff _).2 fx⟩, rfl⟩
  obtain ⟨u, ⟨u', mk, hu⟩, hφ⟩ := hm s
  refine PureShimura2.HasPermutationExpansion.first_joint_of_inputs Siegel2.complex_structure_properties Siegel2.gram_bounds a1 mk sp o fun N hThetaBounds hNormAux => ?_
  obtain ⟨N, rfl⟩ : ∃ N' : ℕ+, N' = N := ⟨⟨N, hThetaBounds⟩, rfl⟩
  obtain ⟨r, hr⟩ := exists_int_lift_of_reduction N (L.ρ s)
  obtain ⟨r', hr'⟩ := exists_int_lift_of_reduction N (L.ρ s⁻¹)
  obtain ⟨c, -, hc⟩ := mk.mul N hThetaBounds
  refine g N hNormAux (u' N) r r' c (fun i => dvd_sub_entry_of_cast_eq ?_) hc (dvd_sub_entry_of_cast_eq ?_)
  · rw [int_matrix_cast_mul, int_matrix_cast_mul, hr, ← hu, ← reduceMod_intCast2, ← reduceMod_mul6, ← reduceMod_mul6, hφ]
  · rw [int_matrix_cast_mul, hr, hr', ← reduceMod_mul6, ← map_mul, mul_inv_cancel, map_one, ← reduceMod_intCast2]
    exact congrArg (reduceMod4 N) (Matrix.map_one _ Int.cast_zero Int.cast_one).symm
