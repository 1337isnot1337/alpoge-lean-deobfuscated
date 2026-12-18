/- Reading edition
Combines discriminant and branch separation hypotheses to deduce genus zero normalization
and conductor containment when root multiplicity plus local branch count equals d + 1.
-/

import P.GeometricBounds.N.NormalizationConductorSupport

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

variable {k d g : ℕ}

theorem eq_of_both {u : WeightedPlaneAndMonicCoefficients k d} {β : ℂ} {n n' : ℕ} (h : u.HasLocalBranchCount β n) (h' : u.HasLocalBranchCount β n') :
    n = n' :=
  let ⟨_, h₁, h₂⟩ := (h.and h').exists
  h₁.symm.trans h₂

theorem plane_relation_of_inclusion {A B : Subalgebra ℂ ℂ⸨X⸩} (i : A ≤ B) {c : BelowDiagonalPairs k → ℂ} {φ f : A} (h : residualTerm c φ f = 0) :
    residualTerm c (Subalgebra.inclusion i φ) (Subalgebra.inclusion i f) = 0 := by
  have := congrArg (Subalgebra.inclusion i) h
  simpa only [residualTerm, map_add, map_sub, map_pow, map_sum, map_smul, map_mul, map_zero] using this

theorem genus_zero_and_conductor_of_branch_eq (hGap9 : GenusGapProperties) (dl : DiscriminantFacts) (hBranchSep : LocalBranchSeparation) {A B : Subalgebra ℂ ℂ⸨X⸩}
    (hA : HasGapCount A g) (hB : IsNormalization A B) (hk : 0 < k) (hd : d + 1 = 2 * g + k) {φ f : A} {u : WeightedPlaneAndMonicCoefficients k d}
    (hu : IsPlaneModel2 φ f u) {β : ℂ} {n : ℕ} (h₂ : u.HasLocalBranchCount β n)
    (h₃ : (monicPolyOfCoeffs u.2).rootMultiplicity β + n = d + 1) :
    HasGapCount B 0 ∧ ∀ y ∈ B, ((φ - algebraMap ℂ A β) ^ g : A).1 * y ∈ A := by
  obtain ⟨i, hn, γ', hγ⟩ := hB.le_isIntegrallyClosed_exists_gapCount hGap9 hA
  obtain ⟨hφ, hf, he, hD⟩ := hu
  obtain ⟨D', η, hD', hd', hη, hmul, hProductSpec, hmem⟩ := dl.exists_discr_square_factor_conductor hA hγ i hk hφ hf (monicPolynomial_monic _) hD
  obtain ⟨hb, hm, -⟩ := hBranchSep B γ' k d _ _ u D' β hγ hk hφ hf (plane_relation_of_inclusion i he) hn hd'
  have hProdNe : D' * (η * η) ≠ 0 := (hD'.mul (hη.mul hη)).ne_zero
  rw [hmul, pow_two, rootMultiplicity_mul hProdNe, rootMultiplicity_mul (right_ne_zero_of_mul hProdNe),
    eq_of_both h₂ hb] at h₃
  have hdvd : (X - C β) ^ g ∣ η := by
    rw [show g = η.rootMultiplicity β by omega]
    exact pow_rootMultiplicity_dvd η β
  have hg : ((X - C β) ^ g).natDegree = g := by rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hle := natDegree_le_of_dvd hdvd hη.ne_zero
  obtain rfl : γ' = 0 := by omega
  obtain rfl := eq_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C β).pow g) hη hdvd (by omega)
  refine ⟨hγ, fun y hy => ?_⟩
  simpa using hmem y hy

end ArithmeticCore.MilnorWood2.LaurentBasics
