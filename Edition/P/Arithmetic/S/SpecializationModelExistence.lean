/- Reading edition
Constructs a finitely generated subalgebra containing the coordinates and forms whose
specializations keep a given element nonzero and avoid the exceptional locus, using
algebraic independence.
-/

module
public import P.Arithmetic.F.FiniteBoundedIntegerPolynomials
public import P.Vojta.F.FiniteSubalgebraLocalization
public import P.Arithmetic.E.EffectiveHeightBoundFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights.HeightBoundSpecialization

open StatementData MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta

private theorem aeval_algHom_comp {σ A F : Type} [CommRing A] [CommRing F] [Algebra ℚ A] [Algebra ℚ F]
    (φ : A →ₐ[ℚ] F) (y : σ → A) (p : MvPolynomial σ ℤ) :
    aeval (fun i => φ (y i)) p = φ (aeval y p) :=
  (comp_aeval_apply y φ.toRingHom.toIntAlgHom p).symm

private theorem coe_aeval_subalgebra {σ K : Type} [CommRing K] [Algebra ℚ K] {S : Subalgebra ℚ K} (y : σ → S)
    (p : MvPolynomial σ ℤ) : ((aeval y p : S) : K) = aeval (fun i => (y i : K)) p :=
  (aeval_algHom_comp S.val y p).symm

private theorem algHom_ne_zero_of_unit {A F : Type} [CommRing A] [Field F] [Algebra ℚ A] [Algebra ℚ F]
    (φ : A →ₐ[ℚ] F) {a b : A} (hab : a * b = 1) : φ a ≠ 0 := by
  intro h
  have := congrArg φ hab
  rw [map_mul, h, zero_mul, map_one] at this
  exact zero_ne_one this

theorem specialises_of_model_hom (P : Pair) {N : ℕ} {f : Fin N → P.K} (U : P.SpecializationModel f) {F : Type}
    [CommRing F] [Algebra ℚ F] (φ : U.A →ₐ[ℚ] F) :
    Specialises2 P.x fun i => φ ⟨P.x i, U.mapped_mem_singleton_field i⟩ := by
  intro p hp
  rw [aeval_algHom_comp φ (fun i => (⟨P.x i, U.mapped_mem_singleton_field i⟩ : U.A)) p]
  have h0 : aeval (fun i => (⟨P.x i, U.mapped_mem_singleton_field i⟩ : U.A)) p = 0 := by
    apply Subtype.val_injective
    rw [coe_aeval_subalgebra]
    exact hp
  rw [h0, map_zero]

private theorem aeval_int_ne_zero_of_algebraic_independent5 {σ K : Type} [Field K] [CharZero K] {y : σ → K}
    (hy : AlgebraicIndependent ℚ y) {H : MvPolynomial σ ℤ} (hH : H ≠ 0) : aeval y H ≠ 0 := by
  rw [← aeval_map_algebraMap ℚ]
  intro h
  refine hH (map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _) ?_)
  exact hy (by rw [h, map_zero, map_zero])

theorem exists_model_avoiding_exceptional (P : Pair) {N : ℕ} (f : Fin N → P.K) {n : ℕ}
    (T : Fin n → Fin (P.M + 1))
    (hT : AlgebraicIndependent ℚ (P.x ∘ T)) (e : ℕ) {q : P.K} (hq : q ≠ 0) :
    ∃ (U : P.SpecializationModel f) (hSizeEstimate : q ∈ U.A), ∀ (F : Type) [Field F] [Algebra ℚ F] (φ : U.A →ₐ[ℚ] F),
      φ ⟨q, hSizeEstimate⟩ ≠ 0 ∧ ¬ Exceptional2 e fun i => φ ⟨P.x (T i), U.mapped_mem_singleton_field (T i)⟩ := by
  classical
  set S := {H : MvPolynomial (Fin n) ℤ | Bounded2 e H}
  have hS : S.Finite := finite_set_of_bounded2 (Fin n) e
  set v : MvPolynomial (Fin n) ℤ → P.K := fun H => aeval (P.x ∘ T) H
  set G : Set P.K := {q, q⁻¹} ∪ Set.range f ∪ v '' S ∪ (fun H => (v H)⁻¹) '' S
  have hG : G.Finite :=
    (((Set.toFinite _).union (Set.finite_range f)).union (hS.image v)).union (hS.image _)
  obtain ⟨g, -, hle⟩ := ArithmeticCore.V.Bounded2.fg_subalgebra_le_localization P (Algebra.adjoin ℚ G) ⟨hG.toFinset, by simp⟩
  have mem : ∀ a ∈ G, a ∈ P.adjoinCoordinatesAndInv g := fun a ha => hle (Algebra.subset_adjoin ha)
  refine ⟨Pair.SpecializationModel.evalChartPolynomial P g fun i => mem _ (by simp [G]), mem q (by simp [G]),
    fun F _ _ φ => ⟨?_, ?_⟩⟩
  · exact algHom_ne_zero_of_unit φ (b := ⟨q⁻¹, mem _ (by simp [G])⟩) (Subtype.ext (mul_inv_cancel₀ hq))
  · rintro ⟨H, hHNonneg, hHNonneg2, hH⟩
    have hInitial3 : v H ∈ P.adjoinCoordinatesAndInv g := mem _ (Or.inl (Or.inr ⟨H, hHNonneg2, rfl⟩))
    have hInvMem17 : (v H)⁻¹ ∈ P.adjoinCoordinatesAndInv g := mem _ (Or.inr ⟨H, hHNonneg2, rfl⟩)
    have hy : aeval (fun i => (⟨P.x (T i), P.coordinate_mem_space g (T i)⟩ : P.adjoinCoordinatesAndInv g)) H = ⟨v H, hInitial3⟩ := by
      apply Subtype.val_injective
      rw [coe_aeval_subalgebra]
      rfl
    refine algHom_ne_zero_of_unit φ (a := ⟨v H, hInitial3⟩) (b := ⟨(v H)⁻¹, hInvMem17⟩)
      (Subtype.ext (mul_inv_cancel₀ (aeval_int_ne_zero_of_algebraic_independent5 hT hHNonneg))) ?_
    exact (congrArg φ hy.symm).trans ((aeval_algHom_comp φ _ H).symm.trans hH)

end ArithmeticCore.EffectiveHeights.HeightBoundSpecialization
