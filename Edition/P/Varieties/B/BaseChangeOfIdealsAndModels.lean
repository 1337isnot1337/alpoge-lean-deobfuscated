/- Reading edition
Shows generated ideals and polar data commute with ring homomorphisms, extends complex
embeddings to number field extensions, and builds integral models over valuation rings
where a chosen denominator is a unit.
-/

import P.Varieties.E.EquationAndFormLawImplications

set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField

namespace ProjectiveVarieties2.E.BaseChangeOfModels

theorem span_mapFamily {N : ℕ} {A B J : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (G : J → Poly2 N A) :
    gen (quarterMin ψ G) = (gen G).map (map ψ) := by
  rw [gen, gen, Ideal.map_span, ← Set.range_comp]
  rfl

theorem mapFamily_comp {N : ℕ} {A B B' J : Type} [CommRing A] [CommRing B] [CommRing B'] (f : A →+* B) (g : B →+* B')
    (G : J → Poly2 N A) : quarterMin g (quarterMin f G) = quarterMin (g.comp f) G := _root_.funext fun j => map_map f g (G j)

theorem mapFamily_derivedFamily (k : SlicePolynomialLaws) {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (F : MultiForm s N A) :
    quarterMin f (components3 d F) = components3 d (map f F) := by
  obtain ⟨e, -, he⟩ := (k s N d).1
  funext β
  refine MvPolynomial.ext _ _ fun α => ?_
  unfold quarterMin
  rw [coeff_map, he, he, coeff_map]

theorem ext {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (φ : K →+* ℂ) :
    ∃ ψ : L →+* ℂ, ∀ x, ψ (algebraMap K L x) = φ x := by
  let _ : Algebra K ℂ := φ.toAlgebra
  exact ⟨(IsAlgClosed.lift : L →ₐ[K] ℂ), (IsAlgClosed.lift : L →ₐ[K] ℂ).commutes⟩

theorem map_mem_of_isIntegral_int {K L : Type} [Field K] [Field L] (f : K →+* L) (O : ValuationSubring L) {x : K} (h : IsIntegral ℤ x) :
    f x ∈ O := by
  have h1 : IsIntegral O (f x) := h.map_of_comp_eq (Int.castRingHom O) f (Subsingleton.elim _ _)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h1
  exact hy ▸ y.2

theorem goodReduction_map_of_integral {s N : ℕ} {K L : Type} [Field K] [Field L] (f : K →+* L) (O : ValuationSubring L) (F : MultiForm s N K) (D : ℕ)
    (h : ∀ α, IsIntegral ℤ (F.coeff α)) (h' : ∃ α, F.coeff α ≠ 0 ∧ IsIntegral ℤ (D / F.coeff α))
    (hD : O.valuation (D : L) = 1) : IsPrimitive6 O (map f F) := by
  obtain ⟨α, h0, h1⟩ := h'
  refine ⟨fun β => by rw [coeff_map]; exact map_mem_of_isIntegral_int f O (h β), α, ?_⟩
  rw [coeff_map]
  refine le_antisymm ((O.valuation_le_one_iff _).2 (map_mem_of_isIntegral_int f O (h α))) ?_
  rw [← hD, ValuationSubring.valuation_le_iff]
  refine ⟨⟨_, map_mem_of_isIntegral_int f O h1⟩, ?_⟩
  show f _ * f _ = _
  rw [← map_mul, div_mul_cancel₀ _ h0, map_natCast]

theorem ring {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (φ : K →+* ℂ)
    (O : ValuationSubring L) (D : ℕ) (hD : O.valuation (D : L) = 1) : ∃ (j : 𝓞 K →+* O) (ι : O →+* ℂ),
      Function.Injective ι ∧ ι.comp j = φ.comp (algebraMap (𝓞 K) K) ∧
      O.subtype.comp j = (algebraMap K L).comp (algebraMap (𝓞 K) K) ∧
        ∀ t : ℂ, (∃ x : 𝓞 K, φ x = D * t) → t ∈ Set.range ι := by
  obtain ⟨ψ, hψ⟩ := ext (L := L) φ
  have h0 : (D : L) ≠ 0 := fun h => by simp [h] at hD
  have h1 : (D : L)⁻¹ ∈ O := by rw [← O.valuation_le_one_iff, map_inv₀, hD, inv_one]
  refine ⟨((algebraMap K L).comp (algebraMap (𝓞 K) K)).codRestrict O fun x => map_mem_of_isIntegral_int _ O x.isIntegral_coe,
    ψ.comp O.subtype, ψ.injective.comp Subtype.val_injective, RingHom.ext fun x => hψ _, RingHom.ext fun _ => rfl, ?_⟩
  rintro t ⟨x, hx⟩
  refine ⟨⟨(D : L)⁻¹ * algebraMap K L x, mul_mem h1 (map_mem_of_isIntegral_int _ O x.isIntegral_coe)⟩, ?_⟩
  show ψ (_ * _) = t
  rw [map_mul, hψ, hx, map_inv₀, map_natCast, inv_mul_cancel_left₀]
  exact_mod_cast h0

theorem saturation_map_eq_defectIdeal (k : SlicePolynomialLaws) {s N d : ℕ} {A K L J : Type} [CommRing A] [Field K] [Field L] (O : ValuationSubring L)
    (i : A →+* K) (f : K →+* L) (j : A →+* O) (h : O.subtype.comp j = f.comp i) (G : J → Poly2 N A) (F : MultiForm s N K)
    (hG : gen (quarterMin i G) = gen (components3 d F)) : hom_isSaturated ((gen (quarterMin j G)).map (map O.subtype)) = defectIdeal d (map f F) := by
  rw [← span_mapFamily, mapFamily_comp, h, ← mapFamily_comp, span_mapFamily, hG, ← span_mapFamily, mapFamily_derivedFamily k]
  rfl

end ProjectiveVarieties2.E.BaseChangeOfModels
