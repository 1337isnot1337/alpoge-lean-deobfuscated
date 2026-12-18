/- Reading edition
Uses the square factor relating discriminants under algebra inclusion to obtain a
conductor element and prove that the normalization has finite conductor support.
-/

import P.GeometricBounds.L.LaurentPoleOrderToolkit

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

variable {A B : Subalgebra ℂ ℂ⸨X⸩} {γ k : ℕ}

theorem IsNormalization.le_isIntegrallyClosed_exists_gapCount (hGap9 : GenusGapProperties) (hA : HasGapCount A γ) (hB : IsNormalization A B) :
    A ≤ B ∧ IsIntegrallyClosed B ∧ ∃ γ', HasGapCount B γ' := by
  obtain ⟨B', γ', h₁, h₂, h₃, h₄, -⟩ := (hGap9.2 A γ hA).2.2.2
  obtain rfl : B' = B := SetLike.ext fun y => (h₁ y).trans (hB y).symm
  exact ⟨h₂, h₄, γ', h₃⟩

theorem DiscriminantFacts.exists_discr_square_factor_conductor (dl : DiscriminantFacts) {γ' : ℕ} (hA : HasGapCount A γ) (hB : HasGapCount B γ') (i : A ≤ B)
    (hk : 0 < k)
    {φ f : A} (hφ : IsMonicPole k φ.1) (hf : IsMonicPole (k + 1) f.1) {D : ℂ[X]} (hD : D.Monic) (hd : DetectsGeometricGoodReduction k φ D) :
    ∃ D' η : ℂ[X], D'.Monic ∧ DetectsGeometricGoodReduction k (Subalgebra.inclusion i φ) D' ∧ η.Monic ∧ D = D' * η ^ 2 ∧
      γ' + η.natDegree = γ ∧ ∀ y ∈ B, aeval φ.1 η * y ∈ A := by
  obtain ⟨D', ⟨h₁, h₂⟩, -⟩ := (dl B γ' k (Subalgebra.inclusion i φ) (Subalgebra.inclusion i f) hB hk hφ hf).1
  obtain ⟨η, h⟩ := (dl A γ k φ f hA hk hφ hf).2.2.2 B γ' i D D' hB hD h₁ hd h₂
  exact ⟨D', η, h₁, h₂, h⟩

theorem conductorSupport_finite (hGap9 : GenusGapProperties) (fl : PlaneEquationFacts) (dl : DiscriminantFacts) (hA : HasGapCount A γ) (hB : IsNormalization A B) :
    (conductorSupport A B).Finite := by
  obtain ⟨i, -, γ', hB'⟩ := hB.le_isIntegrallyClosed_exists_gapCount hGap9 hA
  obtain ⟨φ, hφA, hφ⟩ := (hGap9.2 A γ hA).1 (2 * γ + 1) (by omega)
  obtain ⟨f, hfA, hf⟩ := (hGap9.2 A γ hA).1 (2 * γ + 1 + 1) (by omega)
  have hk : 0 < 2 * γ + 1 := by omega
  obtain ⟨D, ⟨hD, hd⟩, -⟩ := (dl A γ _ ⟨φ, hφA⟩ ⟨f, hfA⟩ hA hk hφ hf).1
  obtain ⟨-, η, -, -, hη, -, -, h⟩ := dl.exists_discr_square_factor_conductor hA hB' i hk (φ := ⟨φ, hφA⟩) (f := ⟨f, hfA⟩) hφ hf hD hd
  refine ((η.finite_setOfPred_isRoot hη.ne_zero).biUnion fun T _ =>
    (fl A γ _ ⟨φ, hφA⟩ ⟨f, hfA⟩ hA hk hφ hf).2.2.1 T).subset fun x hx => ?_
  refine mem_biUnion (x := x ⟨φ, hφA⟩) ?_ rfl
  have h0 := hx (aeval (⟨φ, hφA⟩ : A) η) fun z hz => by rw [coe_aeval2]; exact h z hz
  rwa [algHom_aeval_eq_eval] at h0

end ArithmeticCore.MilnorWood2.LaurentBasics
