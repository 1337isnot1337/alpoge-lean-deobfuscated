/- Reading edition
Develops saturation of polynomial ideals by coordinate variables together with directional
derivatives and tangent spaces, showing these notions and canonical and model properties
are preserved by saturation and base change.
-/

import P.Varieties.P.ProjectiveIdealSaturationAndSmoothness
set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace ProjectiveVarieties2.TangentIdeal

variable {N : ℕ}

theorem mem_saturation_iff {A : Type} [CommRing A] {I : Ideal (Poly2 N A)} {f : Poly2 N A} : f ∈ hom_isSaturated I ↔ IsSaturated2 I f := Iff.rfl

theorem le_saturation2 {A : Type} [CommRing A] (I : Ideal (Poly2 N A)) : I ≤ hom_isSaturated I :=
  fun f hf => mem_saturation_iff.2 fun _ => ⟨0, by simpa using hf⟩

theorem saturation_idem2 {A : Type} [CommRing A] (I : Ideal (Poly2 N A)) : hom_isSaturated (hom_isSaturated I) = hom_isSaturated I := by
  refine le_antisymm (fun f hf => mem_saturation_iff.2 fun l => ?_) (le_saturation2 _)
  obtain ⟨u, hu⟩ := mem_saturation_iff.1 hf l
  obtain ⟨v, hvEq⟩ := mem_saturation_iff.1 hu l
  exact ⟨v + u, by rw [pow_add, mul_assoc]; exact hvEq⟩

theorem saturation_mono2 {A : Type} [CommRing A] {I I' : Ideal (Poly2 N A)} (h : I ≤ I') : hom_isSaturated I ≤ hom_isSaturated I' :=
  fun _ hf => mem_saturation_iff.2 fun l => (mem_saturation_iff.1 hf l).imp fun _ hu => h hu

theorem map_saturation_le {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (Poly2 N A)) :
    (hom_isSaturated I).map (map ψ) ≤ hom_isSaturated (I.map (map ψ)) :=
  Ideal.map_le_iff_le_comap.2 fun f hf => Ideal.mem_comap.2 (mem_saturation_iff.2 fun l =>
    (mem_saturation_iff.1 hf l).imp fun u hu => by simpa using Ideal.mem_map_of_mem (map ψ) hu)

theorem saturation_map_saturation {B C : Type} [CommRing B] [CommRing C] (φ : B →+* C) (M : Ideal (Poly2 N B)) :
    hom_isSaturated ((hom_isSaturated M).map (map φ)) = hom_isSaturated (M.map (map φ)) :=
  le_antisymm ((saturation_mono2 (map_saturation_le φ M)).trans (saturation_idem2 _).le) (saturation_mono2 (Ideal.map_mono (le_saturation2 M)))

def directionalDeriv5 {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) (f : Poly2 N R) : k :=
  ∑ i, eval₂ φ x (pderiv i f) * w i

theorem lineDeriv_mul {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) (g f : Poly2 N R) :
    directionalDeriv5 φ x w (g * f) = eval₂ φ x g * directionalDeriv5 φ x w f + eval₂ φ x f * directionalDeriv5 φ x w g := by
  unfold directionalDeriv5
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, eval₂_add, eval₂_mul, eval₂_mul]
  ring

theorem lineDeriv_add {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) (g f : Poly2 N R) :
    directionalDeriv5 φ x w (g + f) = directionalDeriv5 φ x w g + directionalDeriv5 φ x w f := by
  unfold directionalDeriv5
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, eval₂_add]
  ring

theorem lineDeriv_map {R S k : Type} [CommRing R] [CommRing S] [Field k] (ψ : R →+* S) (φ : S →+* k) (x w : Fin N → k)
    (f : Poly2 N R) : directionalDeriv5 φ x w (map ψ f) = directionalDeriv5 (φ.comp ψ) x w f := by
  simp only [directionalDeriv5, pderiv_map, eval₂_map]

def tangentVanishingIdeal2 {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) : Ideal (Poly2 N R) where
  carrier := {f | eval₂ φ x f = 0 ∧ directionalDeriv5 φ x w f = 0}
  add_mem' := fun {f g} hf hg => ⟨by rw [eval₂_add, hf.1, hg.1, add_zero], by rw [lineDeriv_add, hf.2, hg.2, add_zero]⟩
  zero_mem' := ⟨by simp, by simp [directionalDeriv5]⟩
  smul_mem' := fun c f hf => ⟨by rw [smul_eq_mul, eval₂_mul, hf.1, mul_zero],
    by rw [smul_eq_mul, lineDeriv_mul, hf.1, hf.2]; simp⟩

theorem mem_tangentIdeal_iff {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) (f : Poly2 N R) :
    f ∈ tangentVanishingIdeal2 φ x w ↔ eval₂ φ x f = 0 ∧ directionalDeriv5 φ x w f = 0 := Iff.rfl

theorem mem_tangent_iff {R k : Type} [CommRing R] [Field k] (I : Ideal (Poly2 N R)) (φ : R →+* k) (x w : Fin N → k) :
    w ∈ tangent2 I φ x ↔ ∀ f ∈ I, directionalDeriv5 φ x w f = 0 := Iff.rfl

theorem on_saturation_iff {A : Type} [CommRing A] (I : Ideal (Poly2 N A)) {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k) :
    On2 (hom_isSaturated I) φ x ↔ On2 I φ x := by
  refine ⟨fun h => ⟨h.1, fun f hf => h.2 f (le_saturation2 I hf)⟩, fun h => ⟨h.1, fun f hf => ?_⟩⟩
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h.1
  have hl' : x l ≠ 0 := by simpa using hl
  obtain ⟨u, hu⟩ := mem_saturation_iff.1 hf l
  have := h.2 _ hu
  rw [eval₂_mul, eval₂_X_pow] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hl')

theorem tangent_saturation_eq {A : Type} [CommRing A] (I : Ideal (Poly2 N A)) {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k)
    (h : On2 I φ x) : tangent2 (hom_isSaturated I) φ x = tangent2 I φ x := by
  have hs := (on_saturation_iff I φ x).2 h
  ext w
  rw [mem_tangent_iff, mem_tangent_iff]
  refine ⟨fun hw f hf => hw f (le_saturation2 I hf), fun hw f hf => ?_⟩
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h.1
  have hl' : x l ≠ 0 := by simpa using hl
  obtain ⟨u, hu⟩ := mem_saturation_iff.1 hf l
  have := hw _ hu
  rw [lineDeriv_mul, hs.2 f hf, zero_mul, add_zero, eval₂_X_pow] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hl')

theorem on_map_iff {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (Poly2 N A)) {k : Type} [Field k]
    (φ : B →+* k) (x : Fin N → k) : On2 (I.map (map ψ)) φ x ↔ On2 I (φ.comp ψ) x := by
  refine ⟨fun h => ⟨h.1, fun f hf => ?_⟩, fun h => ⟨h.1, fun g hg => ?_⟩⟩
  · rw [← eval₂_map]
    exact h.2 _ (Ideal.mem_map_of_mem _ hf)
  · have : I.map (map ψ) ≤ RingHom.ker (eval₂Hom φ x) := Ideal.map_le_iff_le_comap.2 fun f hf => by
      rw [Ideal.mem_comap, RingHom.mem_ker, coe_eval₂Hom, eval₂_map]
      exact h.2 f hf
    simpa [RingHom.mem_ker] using this hg

theorem tangent_map_eq {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (Poly2 N A)) {k : Type} [Field k]
    (φ : B →+* k) (x : Fin N → k) (h : On2 I (φ.comp ψ) x) :
    tangent2 (I.map (map ψ)) φ x = tangent2 I (φ.comp ψ) x := by
  ext w
  rw [mem_tangent_iff, mem_tangent_iff]
  refine ⟨fun hw f hf => ?_, fun hw g hg => ?_⟩
  · rw [← lineDeriv_map]
    exact hw _ (Ideal.mem_map_of_mem _ hf)
  · have : I.map (map ψ) ≤ tangentVanishingIdeal2 φ x w := Ideal.map_le_iff_le_comap.2 fun f hf => by
      rw [Ideal.mem_comap, mem_tangentIdeal_iff, eval₂_map, lineDeriv_map]
      exact ⟨h.2 f hf, hw f hf⟩
    exact ((mem_tangentIdeal_iff φ x w g).1 (this hg)).2

theorem isCanonical_of_same_points_tangents {A : Type} [CommRing A] {n a b e : ℕ} {I I' : Ideal (Poly2 N A)} (γ : ChartPolynomialFamily N n a A)
    (hon : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), On2 I φ x ↔ On2 I' φ x)
    (htan : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), On2 I' φ x → tangent2 I φ x = tangent2 I' φ x) :
    DeterminantChartData n a b e I γ → DeterminantChartData n a b e I' γ := by
  rintro ⟨h1, h2⟩
  refine ⟨h1, fun k _ φ x hx hI' => ?_⟩
  have hGoodPt : On2 I' φ x := ⟨hx, hI'⟩
  obtain ⟨w, c, hw, hTangentEq, hc, hSpec67⟩ := h2 k φ x hx ((hon k φ x).2 hGoodPt).2
  exact ⟨w, c, hw, hTangentEq.trans (htan k φ x hGoodPt), hc, hSpec67⟩

theorem isCanonical_saturation_iff {A : Type} [CommRing A] {n a b e : ℕ} (I : Ideal (Poly2 N A)) (γ : ChartPolynomialFamily N n a A) :
    DeterminantChartData n a b e (hom_isSaturated I) γ ↔ DeterminantChartData n a b e I γ :=
  ⟨isCanonical_of_same_points_tangents γ (fun _ _ φ x => on_saturation_iff I φ x) (fun _ _ φ x h => tangent_saturation_eq I φ x h),
    isCanonical_of_same_points_tangents γ (fun _ _ φ x => (on_saturation_iff I φ x).symm) (fun _ _ φ x h => (tangent_saturation_eq I φ x ((on_saturation_iff I φ x).1 h)).symm)⟩

theorem isCanonical_map {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) {n a b e : ℕ} (I : Ideal (Poly2 N A))
    (γ : ChartPolynomialFamily N n a A) (h : DeterminantChartData n a b e I γ) :
    DeterminantChartData n a b e (I.map (map ψ)) fun l S => map ψ (γ l S) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun l S => (h1 l S).map ψ, fun k _ φ x hx hI => ?_⟩
  have hon : On2 I (φ.comp ψ) x := (on_map_iff ψ I φ x).1 ⟨hx, hI⟩
  obtain ⟨w, c, hw, hTangentEq, hc, hSpec67⟩ := h2 k (φ.comp ψ) x hx hon.2
  refine ⟨w, c, hw, hTangentEq.trans (tangent_map_eq ψ I φ x hon).symm, hc, fun l S => ?_⟩
  rw [eval₂_map]
  exact hSpec67 l S

theorem hasPointExpansion_map {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (Poly2 N A)) (h : IsNondegenerate3 I) :
    IsNondegenerate3 (I.map (map ψ)) := fun k _ _ φ l hl =>
  h k (φ.comp ψ) l fun x hx => hl x ((on_map_iff ψ I φ x).2 hx)

theorem isModel_saturation_map {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (Poly2 N A)) {n d a b : ℕ}
    (h : importedIsModel n d a b I) : importedIsModel n d a b (hom_isSaturated (I.map (map ψ))) := by
  obtain ⟨hBase, hint, ⟨e, γ, hcan⟩⟩ := h
  refine ⟨fun f => ?_, fun k _ φ => ?_, ⟨e, _, (isCanonical_saturation_iff (I.map (map ψ)) _).2 (isCanonical_map ψ I γ hcan)⟩⟩
  · have h1 : hom_isSaturated (Ideal.span {g | g ∈ hom_isSaturated (I.map (map ψ)) ∧ g.IsHomogeneous d}) ≤ hom_isSaturated (I.map (map ψ)) :=
      (saturation_mono2 (Ideal.span_le.2 fun g hg => hg.1)).trans (saturation_idem2 _).le
    have h0 : I ≤ hom_isSaturated (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := fun f hf => mem_saturation_iff.2 ((hBase f).1 hf)
    have h2 : I.map (map ψ) ≤ hom_isSaturated (Ideal.span {g | g ∈ hom_isSaturated (I.map (map ψ)) ∧ g.IsHomogeneous d}) := by
      refine (Ideal.map_mono h0).trans ((map_saturation_le ψ _).trans (saturation_mono2 ?_))
      rw [Ideal.map_span]
      refine Ideal.span_le.2 ?_
      rintro _ ⟨g, hg, rfl⟩
      exact Ideal.subset_span ⟨le_saturation2 _ (Ideal.mem_map_of_mem _ hg.1), hg.2.map ψ⟩
    have h3 := (saturation_mono2 h2).trans (saturation_idem2 _).le
    exact ⟨fun hf => mem_saturation_iff.1 (h3 hf), fun hf => h1 (mem_saturation_iff.2 hf)⟩
  · obtain ⟨P, hP, hiff, hPSpec⟩ := hint k (φ.comp ψ)
    refine ⟨P, hP, fun f => (hiff f).trans ?_, hPSpec⟩
    have hc : (map φ).comp (map ψ) = (map (φ.comp ψ) : Poly2 N A →+* Poly2 N k) :=
      RingHom.ext fun p => by simp [MvPolynomial.map_map]
    rw [← mem_saturation_iff, ← mem_saturation_iff, saturation_map_saturation, Ideal.map_map, hc]

theorem null {A : Type} [CommRing A] (I : Ideal (Poly2 N A)) (f : Poly2 N A)
    (hf : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), On2 I φ x → eval₂ φ x f = 0) (l : Fin N) :
    ∃ e : ℕ, (X l * f) ^ e ∈ I := by
  have hr : X l * f ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro (P : Ideal (Poly2 N A)) ⟨hIP, hP⟩
    haveI : P.IsPrime := hP
    let ρ : Poly2 N A →+* FractionRing (Poly2 N A ⧸ P) :=
      (algebraMap (Poly2 N A ⧸ P) (FractionRing (Poly2 N A ⧸ P))).comp (Ideal.Quotient.mk P)
    have hρ : ∀ g, ρ g = 0 ↔ g ∈ P := fun g => by
      constructor
      · intro h
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        exact IsFractionRing.injective (Poly2 N A ⧸ P) (FractionRing (Poly2 N A ⧸ P)) (h.trans (map_zero _).symm)
      · intro h
        simp [ρ, Ideal.Quotient.eq_zero_iff_mem.2 h]
    have hEvalEq : ∀ g, eval₂ (ρ.comp MvPolynomial.C) (⇑ρ ∘ X) g = ρ g := fun g => by
      conv_rhs => rw [← eval₂_eta g]
      rw [eval₂_comp_left]
    by_cases hx : (⇑ρ ∘ X : Fin N → FractionRing (Poly2 N A ⧸ P)) = 0
    · have h0 : ρ (X l) = 0 := congrFun hx l
      exact P.mul_mem_right f ((hρ _).1 h0)
    · have hon : On2 I (ρ.comp MvPolynomial.C) (⇑ρ ∘ X) := ⟨hx, fun g hg => by rw [hEvalEq]; exact (hρ g).2 (hIP hg)⟩
      have h1 := hf _ (ρ.comp MvPolynomial.C) _ hon
      rw [hEvalEq] at h1
      exact P.mul_mem_left _ ((hρ f).1 h1)
  exact hr

end ProjectiveVarieties2.TangentIdeal

theorem ProjectiveVarieties2.saturationLaws_holds : ProjectiveVarieties2.SaturationLaws := by
  intro N A _ I
  exact ⟨ProjectiveVarieties2.TangentIdeal.le_saturation2 I, ProjectiveVarieties2.TangentIdeal.saturation_idem2 I, fun _ h => ProjectiveVarieties2.TangentIdeal.saturation_mono2 h,
    fun _ _ φ x => ⟨ProjectiveVarieties2.TangentIdeal.on_saturation_iff I φ x, ProjectiveVarieties2.TangentIdeal.tangent_saturation_eq I φ x⟩, fun f hf l => ProjectiveVarieties2.TangentIdeal.null I f hf l,
    fun _ _ _ _ γ => ProjectiveVarieties2.TangentIdeal.isCanonical_saturation_iff I γ,
    fun _ _ ψ => ⟨ProjectiveVarieties2.TangentIdeal.map_saturation_le ψ I, fun _ _ φ x => ⟨ProjectiveVarieties2.TangentIdeal.on_map_iff ψ I φ x, ProjectiveVarieties2.TangentIdeal.tangent_map_eq ψ I φ x⟩,
      fun _ _ _ _ γ h => ProjectiveVarieties2.TangentIdeal.isCanonical_map ψ I γ h, ProjectiveVarieties2.TangentIdeal.hasPointExpansion_map ψ I, fun _ _ _ _ h => ProjectiveVarieties2.TangentIdeal.isModel_saturation_map ψ I h⟩⟩
