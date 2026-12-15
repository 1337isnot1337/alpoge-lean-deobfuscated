/- Reading edition
Defines exponential sums over sphere lattice points and states higher moment bounds, a
pointwise Cauchy–Schwarz bound, fourth moment versus energy, and interpolation reductions.
-/

module
public import P.Arithmetic.S.SphereAdditiveEnergyCaseSplit
public import Mathlib.Analysis.Fourier.AddCircleMulti

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.LevelBounds
open UnitAddTorus MeasureTheory ArithmeticCore.IntegralPointCounting2.HasFourVertexRepresentation

def sphereFourierSum (d n : ℕ) (a : (Fin d → ℤ) → ℂ) (t : UnitAddTorus (Fin d)) : ℂ :=
  ∑ x ∈ spherePoints d n, a x * mFourier x t

def sphereMomentBound (K : ℝ → ℝ) : Prop := ∀ p : ℝ, 4 ≤ p → ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ), 1 ≤ n →
  ∫ t, ‖sphereFourierSum 4 n a t‖ ^ p ≤
    (625 * K ε) ^ ((p - 4) / 4) * K ε * (n : ℝ) ^ ((p - 4) / 2 + p * ε / 4) * sphereL2NormSq 4 n a ^ (p / 2)

def FourthMomentEnergyBound : Prop := ∀ (d n : ℕ) (a : (Fin d → ℤ) → ℂ), ∫ t, ‖sphereFourierSum d n a t‖ ^ 4 ≤ sphereAdditiveEnergy d n a

def sphereSumPointwiseBound : Prop := ∀ (d n : ℕ) (a : (Fin d → ℤ) → ℂ) (t : UnitAddTorus (Fin d)),
  ‖sphereFourierSum d n a t‖ ^ 2 ≤ (spherePoints d n).card * sphereL2NormSq d n a

def SphereEnergyLowerBound : Prop := ∀ n : ℕ, 1 ≤ n →
  ((spherePoints 4 n).card : ℝ) ^ 4 ≤ 625 * (n : ℝ) ^ 2 * sphereAdditiveEnergy 4 n (fun _ => 1)

def MomentInterpolation : Prop := ∀ (p : ℝ), 4 ≤ p → ∀ (d n : ℕ) (a : (Fin d → ℤ) → ℂ),
  ∫ t, ‖sphereFourierSum d n a t‖ ^ p ≤
    ((spherePoints d n).card * sphereL2NormSq d n a) ^ ((p - 4) / 2) * ∫ t, ‖sphereFourierSum d n a t‖ ^ (4 : ℝ)

def EnergyConstantAtLeastOne : Prop := ∀ K : ℝ → ℝ, sphereEnergyBound K → ∀ ε > (0 : ℝ), 0 ≤ K ε

def HigherMomentBound : Prop := ∀ K : ℝ → ℝ, (∀ ε > (0 : ℝ), 0 ≤ K ε) → sphereEnergyBound K → sphereMomentBound K

end ArithmeticCore.IntegralPointCounting2.LevelBounds
