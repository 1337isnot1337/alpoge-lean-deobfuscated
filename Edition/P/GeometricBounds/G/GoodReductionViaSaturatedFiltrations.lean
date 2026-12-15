/- Reading edition
Combines cell decomposition with good reduction of normal filtrations to obtain good
reduction at all sufficiently large residue characteristics and outside finitely many
places.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework

noncomputable section

open NumberField
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights
open Genus2 Genus2.LaurentFiltrations

private theorem saturatedFiltration_map_comp {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}
    (C : SaturatedFiltration R g) (φ : R →+* R') (ψ : R' →+* R'') : C.map (ψ.comp φ) = (C.map φ).map ψ := by
  simp only [SaturatedFiltration.map]
  congr 1

private def valuationIntegers {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : Subring F where
  carrier := {a | w a ≤ 1}
  mul_mem' {a b} ha hb := by
    change w a ≤ 1 at ha
    change w b ≤ 1 at hb
    change w (a * b) ≤ 1
    rw [map_mul]
    nlinarith [apply_nonneg w a, apply_nonneg w b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (w.add_le a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by
    change w (-a) ≤ 1
    rw [map_neg_eq_map]
    exact ha

private theorem isUnit_of_place_eq_one {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (a : valuationIntegers w)
    (ha : w (a : F) = 1) : IsUnit a := by
  have h0 : (a : F) ≠ 0 := by
    intro h
    rw [h, map_zero] at ha
    exact zero_ne_one ha
  have hinv : (a : F)⁻¹ ∈ valuationIntegers w := by
    change w (a : F)⁻¹ ≤ 1
    rw [map_inv₀, ha, inv_one]
  have h : a * ⟨_, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h0)
  exact ⟨⟨a, ⟨_, hinv⟩, h, (mul_comm _ _).trans h⟩, rfl⟩

theorem good_reduction_from_filtrations : GoodReductionFromFiltrations := by
  intro cells cellAux F _ _ g A hg hA
  obtain ⟨C, Φ, hStd, -, hnLarge, hCProp, hΦ, hAC, -⟩ := cells.hModelReduction F g A hg hA
  set T : Set F := insert ((small g : F)⁻¹) ((fun p : ℕ × ℤ => C.c p.1 p.2) '' (coordinateBox g : Set (ℕ × ℤ)))
    with hT
  set S : Subring F := Subring.closure T with hS
  have hSmallNeZero : (small g : F) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  have hSmallUnit : IsUnit (small g : S) := by
    have hmem : (small g : F)⁻¹ ∈ S := Subring.subset_closure (Set.mem_insert _ _)
    have h : (small g : S) * ⟨_, hmem⟩ = 1 := Subtype.ext (by simp [hSmallNeZero])
    exact ⟨⟨_, ⟨_, hmem⟩, h, (mul_comm _ _).trans h⟩, rfl⟩
  have hcoeff : ∀ j w, C.c j w ∈ S :=
    (cells.order_zero_constant_coeff.generate F S g C hg hSmallUnit hStd).2 hnLarge
      (fun p hp => Subring.subset_closure (Set.mem_insert_of_mem _ ⟨p, hp, rfl⟩))
  obtain ⟨C₀, hC0Spec, hC0Prop, -, -⟩ := (cells.order_zero_constant_coeff.hReduce F g C hStd).2.2.2.2.2.2 S S.subtype
    Subtype.val_injective (fun j w => ⟨⟨_, hcoeff j w⟩, rfl⟩)
  obtain ⟨r, δ, hδ⟩ := cells.hModelEstimates S g C₀ hg hSmallUnit hC0Spec
  obtain ⟨l, hl⟩ : ∃ l, ((δ l : S) : F) ≠ 0 := by
    let ρ := algebraMap F (AlgebraicClosure F)
    have hic : IsIntegrallyClosed (C.map ρ).ring := (hCProp _ ρ).mp ⟨(), by simp⟩
    have h := hδ (AlgebraicClosure F) (ρ.comp S.subtype)
    rw [saturatedFiltration_map_comp, hC0Prop] at h
    obtain ⟨l, hl⟩ := h.mpr hic
    refine ⟨l, fun h0 => hl ?_⟩
    simp [h0]
  set Z : Set F := ({(small g : F), ((δ l : S) : F)} ∪
    (fun p : ℕ × ℤ => C.c p.1 p.2) '' (coordinateBox g : Set (ℕ × ℤ))) \ {0} with hDataZ
  have hZFinite : Z.Finite :=
    ((Set.toFinite _).union ((coordinateBox g).finite_toSet.image _)).subset Set.sdiff_subset
  refine (hZFinite.biUnion fun x hx => FinitePlace.hasFiniteMulSupport (K := F) hx.2).subset ?_
  intro w hw
  by_contra hout
  apply hw
  simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hout
  have hNonzeroCases : ∀ x : F, x ≠ 0 → (x = (small g : F) ∨ x = ((δ l : S) : F) ∨
      x ∈ (fun p : ℕ × ℤ => C.c p.1 p.2) '' (coordinateBox g : Set (ℕ × ℤ))) → w x = 1 := by
    intro x hx0 hx
    refine hout x ⟨?_, hx0⟩
    rcases hx with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hwSmall : w (small g : F) = 1 := hNonzeroCases _ hSmallNeZero (Or.inl rfl)
  have hwDelta : w ((δ l : S) : F) = 1 := hNonzeroCases _ hl (Or.inr (Or.inl rfl))
  have hSLe : S ≤ valuationIntegers w := by
    rw [hS, Subring.closure_le]
    rintro x (rfl | ⟨p, hp, rfl⟩)
    · change w (small g : F)⁻¹ ≤ 1
      rw [map_inv₀, hwSmall, inv_one]
    · change w (C.c p.1 p.2) ≤ 1
      by_cases h0 : C.c p.1 p.2 = 0
      · simp [h0]
      · exact (hNonzeroCases _ h0 (Or.inr (Or.inr ⟨p, hp, rfl⟩))).le
  set ι := Subring.inclusion hSLe with hι
  have hsub : (valuationIntegers w).subtype.comp ι = S.subtype := by
    ext x
    rfl
  have hD := (cells.order_zero_constant_coeff.hReduce S g C₀ hC0Spec).2.2.2.2.2.1 (valuationIntegers w) ι
  refine cellAux F g A w (valuationIntegers w) (C₀.map ι) 1 Φ hg (fun a => Iff.rfl) hwSmall hD.1 ?_ hΦ ?_
  · intro L _ _ ρ
    constructor
    · intro _
      have h := hδ L (ρ.comp ι)
      rw [saturatedFiltration_map_comp] at h
      refine h.mp ⟨l, ?_⟩
      exact (isUnit_of_place_eq_one w (ι (δ l)) hwDelta).map ρ |>.ne_zero
    · intro _
      exact ⟨(), by simp⟩
  · rw [← saturatedFiltration_map_comp, hsub, hC0Prop, hAC]

end ArithmeticCore.MilnorWood2.PlaneCurveHeights
