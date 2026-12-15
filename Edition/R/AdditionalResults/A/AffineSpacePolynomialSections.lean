/- Reading edition
Constructs the ring equivalence between multivariate polynomials and global sections of
affine space over a field and identifies coordinates, constants, and basic opens.
-/

import Mathlib
import R.AdditionalResults.A.AffineSpaceCoordinateExtensions

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

abbrev affineSpaceSpecIso2 (k : Type u) [Field k] (v : Type u) :
    affineSpaceOverField k v ≅ Spec (CommRingCat.of (MvPolynomial v k)) :=
  AffineSpace.SpecIso v (CommRingCat.of k)

def polynomialToSection (k : Type u) [Field k] (v : Type u) :
    MvPolynomial v k →+* Γ(affineSpaceOverField k v, ⊤) :=
  ((affineSpaceSpecIso2 k v).hom.appTop).hom.comp
    ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv).hom

def sectionToPolynomial (k : Type u) [Field k] (v : Type u) :
    Γ(affineSpaceOverField k v, ⊤) →+* MvPolynomial v k :=
  ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).hom).hom.comp
    ((affineSpaceSpecIso2 k v).inv.appTop).hom

private theorem inv_appTop_hom_appTop {X Y : Scheme.{u}} (e : X ≅ Y) (s : Γ(Y, ⊤)) :
    e.inv.appTop (e.hom.appTop s) = s := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, e.inv_hom_id]
  simp

private theorem hom_appTop_inv_appTop {X Y : Scheme.{u}} (e : X ≅ Y) (s : Γ(X, ⊤)) :
    e.hom.appTop (e.inv.appTop s) = s := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, e.hom_inv_id]
  simp

private theorem polynomial_to_section_apply (k : Type u) [Field k] (v : Type u)
    (p : MvPolynomial v k) :
    polynomialToSection k v p =
      (affineSpaceSpecIso2 k v).hom.appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv p) := rfl

private theorem section_to_polynomial_apply (k : Type u) [Field k] (v : Type u)
    (s : Γ(affineSpaceOverField k v, ⊤)) :
    sectionToPolynomial k v s =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).hom
        ((affineSpaceSpecIso2 k v).inv.appTop s) := rfl

theorem section_to_polynomial_left_inverse (k : Type u) [Field k] (v : Type u) :
    Function.LeftInverse ⇑(sectionToPolynomial k v) ⇑(polynomialToSection k v) := by
  intro p
  rw [polynomial_to_section_apply, section_to_polynomial_apply, inv_appTop_hom_appTop]
  simp

theorem section_to_polynomial_right_inverse (k : Type u) [Field k] (v : Type u) :
    Function.RightInverse ⇑(sectionToPolynomial k v) ⇑(polynomialToSection k v) := by
  intro s
  rw [section_to_polynomial_apply, polynomial_to_section_apply, Iso.hom_inv_id_apply,
    hom_appTop_inv_appTop]

def polynomialSectionEquiv (k : Type u) [Field k] (v : Type u) :
    MvPolynomial v k ≃+* Γ(affineSpaceOverField k v, ⊤) where
  toFun := polynomialToSection k v
  invFun := sectionToPolynomial k v
  left_inv := section_to_polynomial_left_inverse k v
  right_inv := section_to_polynomial_right_inverse k v
  map_mul' := map_mul (polynomialToSection k v)
  map_add' := map_add (polynomialToSection k v)

theorem polynomial_section_equiv_apply (k : Type u) [Field k] (v : Type u) (p : MvPolynomial v k) :
    polynomialSectionEquiv k v p =
      (affineSpaceSpecIso2 k v).hom.appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv p) := rfl

theorem polynomial_section_equiv_symm_apply (k : Type u) [Field k] (v : Type u)
    (s : Γ(affineSpaceOverField k v, ⊤)) :
    (polynomialSectionEquiv k v).symm s =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).hom
        ((affineSpaceSpecIso2 k v).inv.appTop s) := rfl

private theorem affine_space_spec_iso_inv_app_top_coord (k : Type u) [Field k] (v : Type u) (i : v) :
    (affineSpaceSpecIso2 k v).inv.appTop (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv (MvPolynomial.X i) := by
  rw [AlgebraicGeometry.AffineSpace.SpecIso_inv_appTop_coord]

@[simp]
theorem polynomial_section_equiv_X (k : Type u) [Field k] (v : Type u) (i : v) :
    polynomialSectionEquiv k v (MvPolynomial.X i) = AffineSpace.coord (Spec (CommRingCat.of k)) i := by
  rw [polynomial_section_equiv_apply, ← affine_space_spec_iso_inv_app_top_coord k v i, hom_appTop_inv_appTop]

@[simp]
theorem polynomial_section_equiv_symm_coord (k : Type u) [Field k] (v : Type u) (i : v) :
    (polynomialSectionEquiv k v).symm (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
      MvPolynomial.X i := by
  rw [← polynomial_section_equiv_X k v i, RingEquiv.symm_apply_apply]

theorem polynomial_section_equiv_C (k : Type u) [Field k] (v : Type u) (c : k) :
    polynomialSectionEquiv k v (MvPolynomial.C c) =
      (affineSpaceProjection k v).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) := by
  rw [polynomial_section_equiv_apply]
  have h2 : (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial v k)) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial v k))).appTop :=
    Scheme.ΓSpecIso_inv_naturality _
  have key : (affineSpaceSpecIso2 k v).inv.appTop
      ((affineSpaceProjection k v).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv (MvPolynomial.C c) := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
    simp
    rw [← CommRingCat.comp_apply, ← h2, CommRingCat.comp_apply]
    simp
  rw [← key, hom_appTop_inv_appTop]

theorem basic_open_eq_preimage_spec_basic_open (k : Type u) [Field k] (v : Type u) (p : MvPolynomial v k) :
    (affineSpaceOverField k v).basicOpen (polynomialSectionEquiv k v p) =
      (affineSpaceSpecIso2 k v).hom ⁻¹ᵁ
        (Spec (CommRingCat.of (MvPolynomial v k))).basicOpen
          ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv p) := by
  rw [polynomial_section_equiv_apply, Scheme.preimage_basicOpen]
  rfl

theorem basic_open_eq_preimage_prime_basic_open (k : Type u) [Field k] (v : Type u)
    (p : MvPolynomial v k) :
    (affineSpaceOverField k v).basicOpen (polynomialSectionEquiv k v p) =
      (affineSpaceSpecIso2 k v).hom ⁻¹ᵁ
        (PrimeSpectrum.basicOpen p : Opens (PrimeSpectrum (MvPolynomial v k))) := by
  rw [basic_open_eq_preimage_spec_basic_open, basicOpen_eq_of_affine]

end SchemeGeometry

end
