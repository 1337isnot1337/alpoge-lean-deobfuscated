/- Reading edition
Shows that the rational function variable generates the field and forms a transcendence
basis, then uses dual derivations to construct the cone extension.
-/

import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.D.DegreeBoundFromInvertedCoordinate
import P.Arithmetic.V.ValuativeTracePolynomiality
import P.Arithmetic.I.InvertingIndependentCoordinates
import P.GeometricBounds.C.ConeValuationsAndCoefficientDescent

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone

open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm
open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm

namespace cone_extension_of_dual_derivations
open Polynomial

variable (K : Type) [Field K]

theorem aeval_rat_func_X_eq_algebra_map (p : K[X]) :
    aeval (R := K) (RatFunc.X : RatFunc K) p = algebraMap K[X] (RatFunc K) p := by
  rw [← RatFunc.algebraMap_X, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_X_left_apply]

theorem algebra_map_polynomial_mem_adjoin_X (p : K[X]) :
    algebraMap K[X] (RatFunc K) p ∈ Algebra.adjoin K {(RatFunc.X : RatFunc K)} := by
  rw [← aeval_rat_func_X_eq_algebra_map]
  exact Polynomial.aeval_mem_adjoin_singleton K RatFunc.X

theorem adjoin_rat_func_X_eq_top : IntermediateField.adjoin K {(RatFunc.X : RatFunc K)} = ⊤ := by
  rw [eq_top_iff]
  intro f _
  rw [← RatFunc.num_div_denom f]
  exact div_mem (IntermediateField.algebra_adjoin_le_adjoin K _ (algebra_map_polynomial_mem_adjoin_X K _))
    (IntermediateField.algebra_adjoin_le_adjoin K _ (algebra_map_polynomial_mem_adjoin_X K _))

theorem rat_func_X_transcendence_basis : IsTranscendenceBasis K (fun _ : Unit => (RatFunc.X : RatFunc K)) := by
  have hind : AlgebraicIndependent K (fun _ : Unit => (RatFunc.X : RatFunc K)) :=
    algebraicIndependent_unique_type_iff.mpr (RatFunc.transcendental_X (K := K))
  rw [hind.isTranscendenceBasis_iff_isAlgebraic]
  have hr : Set.range (fun _ : Unit => (RatFunc.X : RatFunc K)) = {RatFunc.X} := Set.range_const
  rw [hr]
  constructor
  intro f
  have hq : algebraMap K[X] (RatFunc K) f.denom ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero (RatFunc.denom_ne_zero f))
  have key : IsAlgebraic (Algebra.adjoin K {(RatFunc.X : RatFunc K)})
      (algebraMap K[X] (RatFunc K) f.num / algebraMap K[X] (RatFunc K) f.denom) := by
    refine IsAlgebraic.of_mul (y := algebraMap K[X] (RatFunc K) f.denom)
      (mem_nonZeroDivisors_of_ne_zero hq)
      (isAlgebraic_algebraMap (⟨algebraMap K[X] (RatFunc K) f.denom, algebra_map_polynomial_mem_adjoin_X K f.denom⟩ :
        ↥(Algebra.adjoin K {(RatFunc.X : RatFunc K)}))) ?_
    rw [mul_div_cancel₀ _ hq]
    exact isAlgebraic_algebraMap (⟨algebraMap K[X] (RatFunc K) f.num, algebra_map_polynomial_mem_adjoin_X K f.num⟩ :
      ↥(Algebra.adjoin K {(RatFunc.X : RatFunc K)}))
  rwa [RatFunc.num_div_denom] at key

end cone_extension_of_dual_derivations

theorem cone_extension_of_dual_derivations : ConeExtensionFromDualDerivations := by
  intro hField hDE n X
  have : CharZero (RatFunc X.K) :=
    charZero_of_injective_algebraMap (algebraMap X.K (RatFunc X.K)).injective
  let T : Unit ⊕ Fin n → RatFunc X.K :=
    Sum.elim (fun _ => RatFunc.X) (algebraMap X.K (RatFunc X.K) ∘ X.τ)
  have hT : IsTranscendenceBasis ℚ T := X.basis.sumElim_comp (cone_extension_of_dual_derivations.rat_func_X_transcendence_basis X.K)
  have : Algebra.IsIntegral ℚ (⊥ : IntermediateField ℚ (RatFunc X.K)) :=
    Algebra.IsIntegral.of_finite ℚ _
  have hT' : IsTranscendenceBasis (⊥ : IntermediateField ℚ (RatFunc X.K)) T :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ _).mp hT
  obtain ⟨D', -, hDPrimeSpec⟩ := hField (RatFunc X.K) ⊥ _ T hT'
  have : Algebra.IsIntegral ℚ (⊥ : IntermediateField ℚ X.K) := Algebra.IsIntegral.of_finite ℚ _
  have hτ : IsTranscendenceBasis (⊥ : IntermediateField ℚ X.K) X.τ :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ _).mp X.basis
  have hbot : ∀ (d : Derivation ℚ X.K (RatFunc X.K)), ∀ x ∈ (⊥ : IntermediateField ℚ X.K),
      d x = 0 := by
    intro d x hx
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hx
    exact d.map_algebraMap q
  have h0 : ∀ a : X.K, D' (Sum.inl ()) (algebraMap X.K (RatFunc X.K) a) = 0 := by
    intro a
    have h := hDE X.K ⊥ (RatFunc X.K) (Fin n) X.τ hτ ((D' (Sum.inl ())).compAlgebraMap X.K)
      (hbot _) (fun i => by
        have := hDPrimeSpec (Sum.inl ()) (Sum.inr i)
        simpa [T] using this)
    have := congrArg (fun d : Derivation ℚ X.K (RatFunc X.K) => d a) h
    simpa using this
  have hS : ∀ (j : Fin n) (a : X.K),
      D' (Sum.inr j) (algebraMap X.K (RatFunc X.K) a) = algebraMap X.K (RatFunc X.K) (X.D j a) := by
    intro j a
    have h := hDE X.K ⊥ (RatFunc X.K) (Fin n) X.τ hτ
      ((D' (Sum.inr j)).compAlgebraMap X.K -
        (Algebra.linearMap X.K (RatFunc X.K)).compDer (X.D j))
      (hbot _) (fun i => by
        have h1 := hDPrimeSpec (Sum.inr j) (Sum.inr i)
        have h2 := X.dual j i
        simp [T] at h1
        simp [h1, h2])
    have := congrArg (fun d : Derivation ℚ X.K (RatFunc X.K) => d a) h
    simpa [sub_eq_zero] using this
  refine ⟨EulerExtension.mk (Ω := RatFunc X.K) RatFunc.X
    (Fin.cons ((RatFunc.X : RatFunc X.K) • D' (Sum.inl ())) (fun j => D' (Sum.inr j)))
    (RatFunc.transcendental_X (K := X.K)) (cone_extension_of_dual_derivations.adjoin_rat_func_X_eq_top X.K) ⟨?_, ?_⟩
    (fun j => ⟨?_, ?_⟩)⟩
  · have := hDPrimeSpec (Sum.inl ()) (Sum.inl ())
    simp only [T, Sum.elim_inl] at this
    simp [this]
  · intro a
    simp only [Fin.cons_zero, Derivation.smul_apply, h0 a, smul_zero]
  · have := hDPrimeSpec (Sum.inr j) (Sum.inl ())
    simpa [T] using this
  · exact hS j

end ArithmeticCore.MilnorWood2.Cone
