/- Reading edition
Collects descent results along field embeddings: transcendence bases from degree,
descending homogeneous generators with coefficients in the image, primeness, composition
of coefficient maps and smooth canonical properties.
-/

import P.Varieties.P.ProjectiveIdealSaturationAndSmoothness

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ProjectiveVarieties2.C.BaseFieldDescent

theorem exists_fin_transcendenceBasis {k R : Type} [Field k] [Field R] [Algebra k R] {n : ℕ} (h : Algebra.trdeg k R = n) :
    ∃ z : Fin n → R, IsTranscendenceBasis k z := by
  obtain ⟨ι, z, b⟩ := exists_isTranscendenceBasis' k R
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (b.cardinalMk_eq_trdeg.trans h)
  exact ⟨z ∘ e.symm, b.comp_equiv e.symm⟩

variable {N d : ℕ} {K L J : Type} [Field K] [Field L]

theorem dropUnit (φ : K →+* L) (G : J → Poly2 N L) (h : ∀ j α, (G j).coeff α ∈ Set.range φ) (hG : ∀ j, (G j).IsHomogeneous d) :
    ∃ G₀ : J → Poly2 N K, quarterMin φ G₀ = G ∧ ∀ j, (G₀ j).IsHomogeneous d := by
  have : ∀ j, G j ∈ Set.range (map φ) := fun j => mem_range_map_iff_coeffs_subset.2 fun c m => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 m
    exact h j α
  choose G₀ e using this
  exact ⟨G₀, _root_.funext e, fun j => IsHomogeneous.of_map φ.injective (e j ▸ hG j)⟩

theorem prob [Fintype J] (fb : FieldExtensionLaws) (gb : GeneratorLaws) (φ : K →+* L) (G : J → Poly2 N K) (h : (hom_isSaturated (gen (quarterMin φ G))).IsPrime) :
    (hom_isSaturated (gen G)).IsPrime := by
  let _ := φ.toAlgebra
  rw [((gb N K J G).2.2.2 L φ).1] at h
  have h1 : ((hom_isSaturated (gen G)).map (map (algebraMap K L))).IsPrime := (fb N K L _).2.1 ▸ h
  rw [← (fb N K L (hom_isSaturated (gen G))).1]
  exact Ideal.comap_isPrime _ _

theorem coeffMap_comp {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] (f : A →+* B) (g : B →+* B') (G : J → Poly2 N A) :
    quarterMin g (quarterMin f G) = quarterMin (g.comp f) G := _root_.funext fun j => map_map f g (G j)

theorem weightedColumnBlocks [CharZero K] [Fintype J] (hExistsUnit2 : GenericSmoothLift) {n a b : ℕ} (φ : K →+* L) (G : J → Poly2 N K)
    (hG : ∀ j, (G j).IsHomogeneous d) (h : IsSmoothCanonical n d a b (quarterMin φ G)) : IsSmoothCanonical n d a b G := by
  obtain ⟨u, u0, hu⟩ := hExistsUnit2 N n d a b K K J G hG
  have h1 := hu L φ ((map_ne_zero φ).2 u0) h
  rwa [show quarterMin (algebraMap K K) G = G from _root_.funext fun j => map_id (G j)] at h1

theorem lift [Algebra K ℂ] : ∃ φ : AlgebraicClosure K →+* ℂ, φ.comp (algebraMap K _) = algebraMap K ℂ :=
  ⟨(IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ), (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).comp_algebraMap⟩

end ProjectiveVarieties2.C.BaseFieldDescent
