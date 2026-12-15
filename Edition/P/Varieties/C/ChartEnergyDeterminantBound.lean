/- Reading edition
Combines the form laws, Gram determinant estimates and normalized derivative growth bounds
to control the energy determinant of analytic charts, using a finite local model supplied
by the form laws.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Varieties.L.LocalizationAwaySubalgebra
import P.Hypersurfaces.S.SubalgebraModelsAndGradientCertificates

set_option autoImplicit false
namespace ProjectiveVarieties2
open SmoothHypersurfaces2.SubalgebraGradientModels MvPolynomial

theorem bounds_of_smooth_form_witness : FormLaws → SmoothHypersurfaces2.GramDeterminantEstimates → NormalizedDerivativeGrowthBound → ChartEnergyDeterminantBound := by
  intro input gb lb s N n d a b p c θ k E _ _ _ _ F₀ hθ hF
  obtain ⟨T, fin, hT⟩ := input.hLocalModel N n d a b E _ _ hF
  obtain ⟨ε, -, hEpsSpec⟩ := (input.components3 s N d).1
  have hRepSpec := fun (A : Type) [CommRing A] [Algebra k A] (F : MultiForm s N A) D => ((input.linearSubst4 s N A F).2.2.2.2.2.2.2.2.2 k D).1
  refine ⟨(Set.range fun α => F₀.coeff α) ∪ T, (finite_range_coeff2 _).union fin, ?_⟩
  rintro A' A e D δ M F ⟨fg, eA, e0, hA, hD⟩ le hi hBound hM
  have mem : ∀ t, e * t ∈ A' → t ∈ PrincipalOpen.awaySubalgebra A' eA := fun t h => ⟨1, by rwa [pow_one]⟩
  obtain ⟨G, hG⟩ := exists_map_eq_of_coeff_mem (PrincipalOpen.awaySubalgebra A' eA) F₀ fun α => mem _ (hA _ (Or.inl ⟨α, rfl⟩))
  have cG : ∀ α, F₀.coeff α = ((G.coeff α : PrincipalOpen.awaySubalgebra A' eA) : E) := fun α => by rw [← hG, coeff_map]; rfl
  have cF : ∀ α, F₀.coeff α = ((F.coeff α : A) : E) := fun α => by rw [← hBound, coeff_map]; rfl
  have hTA := hT _ (PrincipalOpen.awaySubalgebra A' eA).val.toRingHom (components3 d G) Subtype.val_injective (fun t ht => ⟨⟨t, mem _ (hA _ (Or.inr ht))⟩, rfl⟩)
    (_root_.funext fun β => MvPolynomial.ext _ _ fun α => by rw [quarterMin, coeff_map, hEpsSpec, hEpsSpec, cG]; rfl)
  obtain ⟨q, y, hyMem, hy⟩ := exists_generators_head_one_of_fg A' fg
  let _ := (Subalgebra.inclusion (PrincipalOpen.le A' eA)).toRingHom.toAlgebra
  have : IsScalarTower k A' (PrincipalOpen.awaySubalgebra A' eA) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := PrincipalOpen.isLocalization_away_awaySubalgebra A' eA e0
  choose m B hB using fun j => lb s N n d a b c θ k A' (PrincipalOpen.awaySubalgebra A' eA) _ y ⟨e, eA⟩ ⟨_, (hD j).2⟩ (restrictDerivation3 A' (D j) (hD j).1)
    (restrictDerivation3 _ (D j) (PrincipalOpen.bounded_images_form_sublattice A' eA e0 _ (hD j).1 (hD j).2)) G hθ hy (Subtype.ext (mul_div_cancel₀ (D j e) e0).symm) (fun _ => rfl) hTA
  refine ⟨q + 1, fun i => Subalgebra.inclusion le (y i ^ ((∑ j, m j) * p)), p.factorial * (∑ j, |B j|) ^ (2 * p),
    fun i => (y i ^ ((∑ j, m j) * p)).2, fun φ => ?_⟩
  have le' := PrincipalOpen.awaySubalgebra_le A' eA le e0 hi
  have h1 : quarterMin (φ.comp (Subalgebra.inclusion le') : PrincipalOpen.awaySubalgebra A' eA →+* ℂ) (components3 d G) = quarterMin (φ : A →+* ℂ) (components3 d F) :=
    _root_.funext fun β => MvPolynomial.ext _ _ fun α => by
      rw [quarterMin, quarterMin, coeff_map, coeff_map, hEpsSpec, hEpsSpec]
      exact congrArg φ (Subtype.ext ((cG _).symm.trans (cF _)))
  have h2 : ∀ j, quarterMin (φ.comp (Subalgebra.inclusion le') : PrincipalOpen.awaySubalgebra A' eA →+* ℂ) (components3 d (derivCoeffs2 (restrictDerivation3 _ (D j) (PrincipalOpen.bounded_images_form_sublattice A' eA e0 _ (hD j).1 (hD j).2)) G)) =
      ∑ i, φ (M j i) • quarterMin (φ : A →+* ℂ) (components3 d (derivCoeffs2 (δ i) F)) := fun j => _root_.funext fun β => MvPolynomial.ext _ _ fun α => by
    have h3 : ((∑ i, φ (M j i) • quarterMin (φ : A →+* ℂ) (components3 d (derivCoeffs2 (δ i) F))) β).coeff α = φ (∑ i, M j i * δ i (F.coeff (ε β α))) := by
      rw [Finset.sum_apply, coeff_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, coeff_smul, quarterMin, coeff_map, hEpsSpec, hRepSpec, map_mul, smul_eq_mul]
      rfl
    have h4 : ((∑ i, M j i * δ i (F.coeff (ε β α)) : A) : E) = D j (F.coeff (ε β α) : A) := by
      rw [hM j]; push_cast; rfl
    rw [h3, quarterMin, coeff_map, hEpsSpec, hRepSpec]
    exact congrArg φ (Subtype.ext ((congrArg (D j) ((cG _).symm.trans (cF _))).trans h4.symm))
  have h5 := (gb p _ fun i => derivationPairing d θ F φ (δ i)).2.2.1 (M.map φ)
  have hMapDet : φ M.det = (M.map φ).det := φ.map_det M
  rw [derivativeGramDet, mul_comm, hMapDet, ← h5]
  have h7 := bound m B (fun i => φ.comp (Subalgebra.inclusion le) (y i)) (by rw [hyMem, map_one]) _ _
    (fun R hR hy j => hB j (φ.comp (Subalgebra.inclusion le')) R hR hy) (gb p _ _).2.2.2
  simp only [← map_pow] at h7
  refine le_trans (le_of_eq (congrArg SmoothHypersurfaces2.gramDet (_root_.funext fun j => ?_))) h7
  simp only [derivationPairing]
  rw [h1, h2, map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm

end ProjectiveVarieties2
