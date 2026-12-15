/- Reading edition
Defines weighted homogeneity through the degrees of polynomial coefficients and proves
that multiplication adds the weights of homogeneous factors.
-/

import Mathlib
import P.AdditionalResults.A.AbcAndEffectiveNumberFieldVariantsPart2

noncomputable section
namespace ArithmeticCore.D
open NumberField Polynomial

abbrev BinaryPolynomial (F : Type) [Field F] := MvPolynomial (Fin 2) F

section Defs
variable {F : Type} [Field F]

end Defs

section EffectiveMixedShimuraModelForm
variable {F : Type} [Field F] [NumberField F]
def multivariateCoeffHeightSum {σ : Type} (P : MvPolynomial σ F) : ℝ := ∑ m ∈ P.support, StatementData.ht (P.coeff m)
end EffectiveMixedShimuraModelForm

end ArithmeticCore.D

end

noncomputable section
namespace ArithmeticCore.D
open Polynomial

section Weight
variable {K : Type} [Field K]

def WeightedHomogeneousPoly (a : ℕ) (n : ℤ) (u : (BinaryPolynomial K)[X]) : Prop :=
  ∀ i : ℕ, (u.coeff i).IsWeightedHomogeneous (fun _ => (1 : ℤ)) (n - a * i)

namespace WeightedHomogeneousPoly
variable {a : ℕ}

private theorem mem_weighted_homogeneous_submodule_iff (m : ℤ) (p : BinaryPolynomial K) :
    p ∈ MvPolynomial.weightedHomogeneousSubmodule K (fun _ => (1 : ℤ)) m ↔
      p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) m :=
  MvPolynomial.mem_weightedHomogeneousSubmodule K _ m p

theorem topPath (n : ℤ) : WeightedHomogeneousPoly a n (0 : (BinaryPolynomial K)[X]) := by
  intro i d hd
  simp at hd

theorem mul {n m : ℤ} {u v : (BinaryPolynomial K)[X]} (hu : WeightedHomogeneousPoly a n u) (hWitness : WeightedHomogeneousPoly a m v) :
    WeightedHomogeneousPoly a (n + m) (u * v) := by
  intro k
  rw [coeff_mul, ← mem_weighted_homogeneous_submodule_iff]
  refine Submodule.sum_mem _ fun x hx => ?_
  have hxk : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have he : n + m - a * (k : ℤ) = (n - a * (x.1 : ℤ)) + (m - a * (x.2 : ℤ)) := by
    rw [← hxk]; push_cast; ring
  rw [mem_weighted_homogeneous_submodule_iff, he]
  exact (hu x.1).mul (hWitness x.2)

end WeightedHomogeneousPoly

end Weight

end ArithmeticCore.D

end
