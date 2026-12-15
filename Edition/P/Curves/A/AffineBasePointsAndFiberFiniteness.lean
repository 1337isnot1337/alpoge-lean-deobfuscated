/- Reading edition
Constructs base points from affine section homomorphisms, proves injectivity and basic
open membership, and applies these facts to a fiber finiteness argument.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



namespace AffineFiberFiniteness
open CategoryTheory AlgebraicGeometry

def fieldPoint (hSectionLaws2 : SectionEvaluationProperties) (Φ : NodalFamily2) (P : Φ.AffineChartData) {K : Type} [Field K]
    (φ : P.A →+* K) :
    Spec (.of K) ⟶ Φ.T :=
  ((hSectionLaws2 Φ.T P.V K).2 P.affineV φ).exists.choose

theorem has_section_value_at_point_of_ring_hom (hSectionLaws2 : SectionEvaluationProperties) (Φ : NodalFamily2) (P : Φ.AffineChartData) {K : Type} [Field K]
    (φ : P.A →+* K) (a : P.A) : HasSectionValueAt (fieldPoint hSectionLaws2 Φ P φ) (V := P.V) a (φ a) :=
  ((hSectionLaws2 Φ.T P.V K).2 P.affineV φ).exists.choose_spec a

theorem affine_base_point_injective (hSectionLaws2 : SectionEvaluationProperties) (Φ : NodalFamily2) (P : Φ.AffineChartData) (K : Type) [Field K] :
    Function.Injective (fieldPoint hSectionLaws2 Φ P (K := K)) := by
  intro φ ψ h
  have h1 := has_section_value_at_point_of_ring_hom hSectionLaws2 Φ P φ
  have h2 := has_section_value_at_point_of_ring_hom hSectionLaws2 Φ P ψ
  rw [h] at h1
  obtain ⟨hV, -⟩ := h1 0
  obtain ⟨χ, hχ⟩ := ((hSectionLaws2 Φ.T P.V K).1 (fieldPoint hSectionLaws2 Φ P ψ)).1 hV
  ext a
  exact (((hχ a).1 _).1 (h1 a)).symm.trans (((hχ a).1 _).1 (h2 a))

theorem point_image_mem_basic_open_of_ne_zero (hSectionLaws2 : SectionEvaluationProperties) (Φ : NodalFamily2) (P : Φ.AffineChartData) {K : Type} [Field K]
    (φ : P.A →+* K) (g : P.A) (hg : φ g ≠ 0) :
    pointImage (fieldPoint hSectionLaws2 Φ P φ) ∈ Φ.T.basicOpen (U := P.V) g := by
  have h1 := has_section_value_at_point_of_ring_hom hSectionLaws2 Φ P φ
  obtain ⟨hV, -⟩ := h1 0
  obtain ⟨χ, hχ⟩ := ((hSectionLaws2 Φ.T P.V K).1 (fieldPoint hSectionLaws2 Φ P φ)).1 hV
  rw [← (hχ g).2, ((hχ g).1 _).1 (h1 g)]
  exact hg

end AffineFiberFiniteness

theorem affine_fiber_finiteness : ChartRigidityStep := by
  intro G hSectionLaws2 hNormLe hF2 Φ P g hMod hS K L _ _ _ _ hTRpow
  have fib : ∀ φ ∈ {t : P.A →+* K | t g ≠ 0 ∧ ∃ ρ : P.B →+* L, IsGeneratingFiberMap t ρ},
      ∃ F : Φ.RelativeHeightBounds K, F.t = AffineFiberFiniteness.fieldPoint hSectionLaws2 Φ P φ ∧
        Nonempty (F.C.field ≃ₐ[K] L) := by
    rintro φ ⟨hg, ρ, hρ⟩
    obtain ⟨F, hF⟩ := hNormLe Φ K _ (hS _ (AffineFiberFiniteness.point_image_mem_basic_open_of_ne_zero hSectionLaws2 Φ P φ g hg))
    refine ⟨F, hF, hF2 Φ K F P L φ ρ ?_ hρ hTRpow⟩
    intro a
    rw [hF]
    exact AffineFiberFiniteness.has_section_value_at_point_of_ring_hom hSectionLaws2 Φ P φ a
  rcases Set.eq_empty_or_nonempty
      {t : P.A →+* K | t g ≠ 0 ∧ ∃ ρ : P.B →+* L, IsGeneratingFiberMap t ρ} with h | ⟨φ₀, h₀⟩
  · rw [h]
    exact Set.finite_empty
  obtain ⟨F₀, -, ⟨e₀⟩⟩ := fib φ₀ h₀
  refine (Set.Finite.preimage (AffineFiberFiniteness.affine_base_point_injective hSectionLaws2 Φ P K).injOn
    (hMod K F₀.C)).subset ?_
  intro φ hφ
  obtain ⟨F, hF, ⟨e⟩⟩ := fib φ hφ
  obtain ⟨i, hi⟩ := (G.hEquivInput K F.C F₀.C).2 ⟨e.trans e₀.symm⟩
  refine ⟨CategoryTheory.CategoryStruct.comp i.inv F.i, ?_⟩
  show CategoryTheory.IsPullback _ _ _ (AffineFiberFiniteness.fieldPoint hSectionLaws2 Φ P φ)
  rw [← hF]
  exact F.isPullback.of_iso i (CategoryTheory.Iso.refl _) (CategoryTheory.Iso.refl _)
    (CategoryTheory.Iso.refl _) (by simp) (by simp [hi]) (by simp) (by simp)

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
