/- Reading edition
Transports extension degrees, pole spaces, genus conditions, valuation data, and algebras
of functions regular away from an expansion through a field algebra equivalence.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace coordinate_change_transport

open IntermediateField
open scoped LaurentSeries

variable {k K K' : Type} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K']

theorem map_simple_intermediate_field (e : K ≃ₐ[k] K') (φ : K) :
    IntermediateField.map (e : K →ₐ[k] K') k⟮φ⟯ = k⟮e φ⟯ := by
  rw [IntermediateField.adjoin_map, Set.image_singleton]
  rfl

theorem finite_dimensional_simple_map (e : K ≃ₐ[k] K') (φ : K) [FiniteDimensional k⟮φ⟯ K] :
    FiniteDimensional k⟮e φ⟯ K' := by
  let i : k⟮φ⟯ ≃+* k⟮e φ⟯ := ((IntermediateField.equivMap k⟮φ⟯ (e : K →ₐ[k] K')).trans
    (IntermediateField.equivOfEq (map_simple_intermediate_field e φ))).toRingEquiv
  exact Module.Finite.of_equiv_equiv i e.toRingEquiv (by ext x; rfl)

theorem finrank_adjoin_map_alg_equiv (e : K ≃ₐ[k] K') (φ : K) :
    Module.finrank k⟮e φ⟯ K' = Module.finrank k⟮φ⟯ K := by
  let i : k⟮φ⟯ ≃+* k⟮e φ⟯ := ((IntermediateField.equivMap k⟮φ⟯ (e : K →ₐ[k] K')).trans
    (IntermediateField.equivOfEq (map_simple_intermediate_field e φ))).toRingEquiv
  exact (Algebra.finrank_eq_of_equiv_equiv i e.toRingEquiv (by ext x; rfl)).symm

theorem finite_dimensional_simple_map_iff (e : K ≃ₐ[k] K') (φ : K) :
    FiniteDimensional k⟮e φ⟯ K' ↔ FiniteDimensional k⟮φ⟯ K := by
  constructor
  · intro h
    have := finite_dimensional_simple_map e.symm (e φ)
    rw [AlgEquiv.symm_apply_apply] at this
    exact this
  · intro h
    exact finite_dimensional_simple_map e φ

theorem transcendental_map_iff (e : K ≃ₐ[k] K') (φ : K) :
    Transcendental k (e φ) ↔ Transcendental k φ :=
  (isAlgebraic_algHom_iff e.toAlgHom e.injective).not

theorem map_mem_constants_iff2 (e : K ≃ₐ[k] K') (φ : K) :
    e φ ∈ (algebraMap k K').range ↔ φ ∈ (algebraMap k K).range := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, e.injective (by rw [e.commutes, ha])⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, (e.commutes a).symm⟩

theorem is_integral_adjoin_map_alg_equiv (e : K ≃ₐ[k] K') (x f : K) (h : IsIntegral (Algebra.adjoin k {x}) f) :
    IsIntegral (Algebra.adjoin k {e x}) (e f) := by
  have hmem : ∀ y : Algebra.adjoin k {x}, e y ∈ Algebra.adjoin k {e x} := by
    intro y
    rw [show Algebra.adjoin k {e x} = (Algebra.adjoin k {x}).map e.toAlgHom by
      rw [← Algebra.adjoin_image, Set.image_singleton]; rfl]
    exact ⟨y, y.2, rfl⟩
  let φ' := (e.toAlgHom.comp (Algebra.adjoin k {x}).val).codRestrict _ hmem
  exact IsIntegral.map_of_comp_eq (φ' : Algebra.adjoin k {x} →+* Algebra.adjoin k {e x})
    (e : K →+* K') (by ext y; rfl) h

theorem image_integral_pole_conditions (e : K ≃ₐ[k] K') (φ : K) (m : ℕ) :
    (e : K → K') '' {f | IsIntegral (Algebra.adjoin k {φ}) f ∧
      IsIntegral (Algebra.adjoin k {φ⁻¹}) (f / φ ^ m)} =
    {f | IsIntegral (Algebra.adjoin k {e φ}) f ∧
      IsIntegral (Algebra.adjoin k {(e φ)⁻¹}) (f / e φ ^ m)} := by
  ext f'
  constructor
  · rintro ⟨f, ⟨h1, h2⟩, rfl⟩
    refine ⟨is_integral_adjoin_map_alg_equiv e φ f h1, ?_⟩
    have := is_integral_adjoin_map_alg_equiv e φ⁻¹ (f / φ ^ m) h2
    rw [map_inv₀, map_div₀, map_pow] at this
    exact this
  · rintro ⟨h1, h2⟩
    refine ⟨e.symm f', ⟨?_, ?_⟩, by simp⟩
    · have := is_integral_adjoin_map_alg_equiv e.symm (e φ) f' h1
      rw [AlgEquiv.symm_apply_apply] at this
      exact this
    · have := is_integral_adjoin_map_alg_equiv e.symm (e φ)⁻¹ (f' / e φ ^ m) h2
      rw [map_inv₀, map_div₀, map_pow, AlgEquiv.symm_apply_apply] at this
      exact this

theorem pole_bounded_space_map (e : K ≃ₐ[k] K') (φ : K) (m : ℕ) :
    polePowerSpace k (e φ) m = (polePowerSpace k φ m).map e.toLinearEquiv.toLinearMap := by
  unfold polePowerSpace
  rw [Submodule.map_span]
  congr 1
  exact (image_integral_pole_conditions e φ m).symm

theorem finrank_pole_bounded_space_map (e : K ≃ₐ[k] K') (φ : K) (m : ℕ) :
    Module.finrank k (polePowerSpace k (e φ) m) = Module.finrank k (polePowerSpace k φ m) := by
  rw [pole_bounded_space_map e φ m, LinearEquiv.finrank_map_eq]

theorem genus_condition_of_equiv (e : K ≃ₐ[k] K') (g : ℕ) (h : HasRiemannRochGenus k K' g) : HasRiemannRochGenus k K g := by
  obtain ⟨⟨φ', hφ'⟩, h2⟩ := h
  refine ⟨⟨e.symm φ', fun hm => hφ' ?_⟩, fun φ hφ => ?_⟩
  · simpa using (map_mem_constants_iff2 e (e.symm φ')).2 hm
  · obtain ⟨ht, hf, hRealization⟩ := h2 (e φ) (fun hm => hφ ((map_mem_constants_iff2 e φ).1 hm))
    refine ⟨(transcendental_map_iff e φ).1 ht, (finite_dimensional_simple_map_iff e φ).1 hf, ?_⟩
    filter_upwards [hRealization] with m hm
    rwa [finrank_pole_bounded_space_map, finrank_adjoin_map_alg_equiv] at hm

def valuationComapHom (e : K ≃ₐ[k] K') (V' : ValuationSubring K') : V'.comap (e : K →+* K') →+* V' where
  toFun x := ⟨e x, x.2⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem symm_mem_valuation_comap (e : K ≃ₐ[k] K') (V' : ValuationSubring K') (y : V') :
    e.symm y.1 ∈ V'.comap (e : K →+* K') := by
  rw [ValuationSubring.mem_comap]
  simp

theorem valuation_comap_hom_apply_symm (e : K ≃ₐ[k] K') (V' : ValuationSubring K') (y : V') :
    valuationComapHom e V' ⟨e.symm y.1, symm_mem_valuation_comap e V' y⟩ = y := by
  ext
  simp [valuationComapHom]

theorem valuation_comap_hom_surjective (e : K ≃ₐ[k] K') (V' : ValuationSubring K') :
    Function.Surjective (valuationComapHom e V') := by
  intro y
  exact ⟨_, valuation_comap_hom_apply_symm e V' y⟩

theorem valuation_comap_image_constants (e : K ≃ₐ[k] K') (V' : ValuationSubring K') :
    valuationComapHom e V' '' {f | f.1 ∈ (algebraMap k K).range} = {f | f.1 ∈ (algebraMap k K').range} := by
  ext f'
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact (map_mem_constants_iff2 e f.1).2 hf
  · rintro ⟨a, ha⟩
    refine ⟨⟨algebraMap k K a, ?_⟩, ⟨a, rfl⟩, ?_⟩
    · rw [ValuationSubring.mem_comap]
      simp [ha]
    · ext
      simp [valuationComapHom, ha]

theorem reduction_condition_of_equiv (e : K ≃ₐ[k] K') (g : ℕ) (w : AbsoluteValue k ℝ) (h : HasGoodGenusReduction K' g w) :
    HasGoodGenusReduction K g w := by
  obtain ⟨V', κ, L, _, _, _, ρ', φ', hw, hs, hc, hg, hφ, hd⟩ := h
  refine ⟨V'.comap (e : K →+* K'), κ, L, inferInstance, inferInstance, inferInstance,
    ρ'.comp (valuationComapHom e V'), ⟨e.symm φ'.1, symm_mem_valuation_comap e V' φ'⟩, fun a => ?_,
    hs.comp (valuation_comap_hom_surjective e V'), ?_, hg, ?_, ?_⟩
  · rw [ValuationSubring.mem_comap, ← hw a]
    simp
  · rw [RingHom.coe_comp, Set.image_comp, valuation_comap_image_constants, hc]
  · rwa [RingHom.comp_apply, valuation_comap_hom_apply_symm]
  · rw [RingHom.comp_apply, valuation_comap_hom_apply_symm, hd, ← finrank_adjoin_map_alg_equiv e, AlgEquiv.apply_symm_apply]

theorem image_regular_off_generators (e : K ≃ₐ[k] K') (j : K' →ₐ[k] k⸨X⸩) :
    (e : K → K') '' {f | ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) →
      (∃ y ∈ P, ((j.comp (e : K →ₐ[k] K')) y).order < 0) → f ∈ P} =
    {f | ∀ P : ValuationSubring K', (∀ a, algebraMap k K' a ∈ P) →
      (∃ y ∈ P, (j y).order < 0) → f ∈ P} := by
  ext f'
  constructor
  · rintro ⟨f, hf, rfl⟩ P' hP' ⟨y', hyAux2, hy'⟩
    have := hf (P'.comap (e : K →+* K'))
      (fun a => by rw [ValuationSubring.mem_comap]; simpa using hP' a)
      ⟨e.symm y', by rw [ValuationSubring.mem_comap]; simpa using hyAux2, by simpa using hy'⟩
    rwa [ValuationSubring.mem_comap] at this
  · intro hf'
    refine ⟨e.symm f', ?_, by simp⟩
    rintro P hP ⟨y, hyAux2, hy⟩
    have := hf' (P.comap (e.symm : K' →+* K))
      (fun a => by rw [ValuationSubring.mem_comap]; simpa using hP a)
      ⟨e y, by rw [ValuationSubring.mem_comap]; simpa using hyAux2, by simpa using hy⟩
    rw [ValuationSubring.mem_comap] at this
    simpa using this

end coordinate_change_transport

theorem coordinate_change_transport : AlgEquivInvariance := by
  intro k K K' _ _ _ _ _ e g
  refine ⟨coordinate_change_transport.genus_condition_of_equiv e g, fun w => coordinate_change_transport.reduction_condition_of_equiv e g w, fun j => ?_⟩
  unfold regularOff2
  congr 1
  rw [← coordinate_change_transport.image_regular_off_generators e j, ← Set.image_comp]
  rfl

end ArithmeticCore.SmoothCurveData
