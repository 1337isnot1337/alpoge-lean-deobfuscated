/- Reading edition
Proves that exponents of degree-D monomials have degree D, that coefficient functionals of
a spanning family span everything, and that some square selection has nonzero coefficient
determinant.
-/

import P.Arithmetic.H.HomogeneousHeightLowerBoundSetup

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.MapsToProj

open MvPolynomial Module

namespace ExistsNonsingularSelection

def degreeCoeffMap (F : Type) [Field F] (q D : ℕ) : MvPolynomial (Fin q) F →ₗ[F] (degreeExponents3 q D → F) :=
  LinearMap.pi fun ν => lcoeff F ν.1

theorem degree_eq_of_mem_degreeExponents {q D : ℕ} {ν : Fin q →₀ ℕ} (h : ν ∈ degreeExponents3 q D) : ν.degree = D := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp h
  rw [Finset.Nat.mem_antidiagonalTuple] at ht
  rw [Finsupp.degree_eq_sum]
  simpa using ht

theorem span_coeffFunctional_eq_top {F : Type} [Field F] {q D : ℕ} {β : Type} (e : β → MvPolynomial (Fin q) F)
    (hHomogeneousMemSpan : ∀ g : MvPolynomial (Fin q) F, g.IsHomogeneous D → g ∈ Submodule.span F (Set.range e)) :
    Submodule.span F (Set.range (degreeCoeffMap F q D ∘ e)) = ⊤ := by
  rw [Set.range_comp, Submodule.span_image, eq_top_iff, ← (Pi.basisFun F (degreeExponents3 q D)).span_eq,
    Submodule.span_le]
  rintro _ ⟨ν, rfl⟩
  refine ⟨monomial ν.1 1, hHomogeneousMemSpan _ (isHomogeneous_monomial _ (degree_eq_of_mem_degreeExponents ν.2)), ?_⟩
  ext ν'
  change (monomial ν.1 (1 : F)).coeff ν'.1 = Pi.basisFun F (degreeExponents3 q D) ν ν'
  rw [coeff_monomial, Pi.basisFun_apply, Pi.single_apply]
  split_ifs with hValEq63 hsub hsub
  · rfl
  · exact absurd (Subtype.ext hValEq63.symm) hsub
  · exact absurd (congrArg Subtype.val hsub).symm hValEq63
  · rfl

end ExistsNonsingularSelection

open ExistsNonsingularSelection in
theorem nonsingular_selection_exists : ExistsNonsingularSelection := by
  intro F _ q D β e _ hHomogeneousMemSpan
  obtain ⟨κ, a, -, hSpan2, hli⟩ := exists_linearIndependent' F (degreeCoeffMap F q D ∘ e)
  have htop : Submodule.span F (Set.range ((degreeCoeffMap F q D ∘ e) ∘ a)) = ⊤ :=
    hSpan2.trans (span_coeffFunctional_eq_top e hHomogeneousMemSpan)
  let σ := (Pi.basisFun F (degreeExponents3 q D)).indexEquiv (Basis.mk hli htop.ge)
  refine ⟨a ∘ σ, ?_⟩
  have hrows : LinearIndependent F (Matrix.of fun μ ν : degreeExponents3 q D => (e ((a ∘ σ) μ)).coeff ν).row :=
    hli.comp σ σ.injective
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hrows
  exact hrows

end ArithmeticCore.WeightedCopyFamily.MapsToProj
