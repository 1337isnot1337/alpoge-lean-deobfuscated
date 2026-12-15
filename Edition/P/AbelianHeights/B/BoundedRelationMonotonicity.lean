/- Reading edition
Proves that bounded integer polynomials stay bounded under larger bounds, variable
renaming and weighted homogeneous components, and that exceptional sets, theta relation
bounds and Fourier vanishing conditions are monotone.
-/

module
public import P.AbelianHeights.T.ThetaRelationBudgets

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.BoundedDifferenceChartEquations

open MvPolynomial

variable {g M : ℕ}

theorem Bounded2.mono {s s' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : s ≤ s') (hP : Bounded2 s P) :
    Bounded2 s' P := by
  exact ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem Bounded2.rename_equiv {s : ℕ} {σ τ : Type} (e : σ ≃ τ) {P : MvPolynomial σ ℤ} (hP : Bounded2 s P) :
    Bounded2 s (rename e P) := by
  classical
  refine ⟨(totalDegree_rename_le _ _).trans hP.1, ?_⟩
  rw [support_rename_of_injective e.injective,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective e.injective hab]
  simp only [coeff_rename_mapDomain _ e.injective]
  exact hP.2

theorem Bounded2.weightedHomogeneousComponent2 {s : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hP : Bounded2 s P)
    (w : σ → ℕ) (j : ℕ) : Bounded2 s (weightedHomogeneousComponent w j P) := by
  have hsub : (MvPolynomial.weightedHomogeneousComponent w j P).support ⊆ P.support := by
    intro d hd
    rw [mem_support_iff, coeff_weightedHomogeneousComponent] at hd
    rw [mem_support_iff]
    split_ifs at hd
    · exact hd
    · exact absurd rfl hd
  refine ⟨(totalDegree_le_of_support_subset hsub).trans hP.1, le_trans ?_ hP.2⟩
  refine (Finset.sum_le_sum_of_subset hsub).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

theorem HasBoundedPolynomialRelation.mono {s s' : ℕ} {ι D : Type} {H : Set D} {F : ι → D → ℂ} (h : s ≤ s') (hF : HasBoundedPolynomialRelation s H F) :
    HasBoundedPolynomialRelation s' H F := by
  obtain ⟨P, hP0, hPb, hPProp⟩ := hF
  exact ⟨P, hP0, hPb.mono h, hPProp⟩

theorem hasBoundedThetaRelation.mono {s s' k : ℕ} {u : Matrix (Fin g) (Fin g) ℂ → ℂ} (h : s ≤ s') (hu : hasBoundedThetaRelation s M k u) :
    hasBoundedThetaRelation s' M k u := by
  exact fun f => (hu f).mono h

theorem lowFourierVanishingImpliesZero.mono {C C' : ℕ} (h : C ≤ C') (hC : lowFourierVanishingImpliesZero g M C) : lowFourierVanishingImpliesZero g M C' := by
  intro d F hF hCond
  refine hC d F hF fun Γ G hG hΓ m hm => hCond Γ G hG hΓ m (hm.trans ?_)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)

end ArithmeticCore.AbelianHeights2.BoundedDifferenceChartEquations
