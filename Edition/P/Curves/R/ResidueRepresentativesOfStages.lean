/- Reading edition
Proves that elements close to constants in a valuation ring are integral units with unique
residues, computes residues of quotients, and assembles stage representatives from residue
data.
-/

import P.Curves.A.AuxiliaryNonvanishingDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace stage_representatives_of_residues

open ArithmeticCore.MilnorWood2.Field (IsRegularAwayFromCenter)

theorem valuation_algebra_map_eq_one9 {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (c : F) (hc : c ≠ 0) :
    W.valuation (algebraMap F K c) = 1 := by
  have hu : IsUnit (⟨algebraMap F K c, hW c⟩ : W) := by
    refine ⟨⟨⟨_, hW c⟩, ⟨_, hW c⁻¹⟩, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext
      change algebraMap F K c * algebraMap F K c⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]
    · apply Subtype.ext
      change algebraMap F K c⁻¹ * algebraMap F K c = 1
      rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  exact (W.valuation_eq_one_iff _).mp hu

theorem valuation_eq_one_of_sub_const_lt_one {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (s : K) (c : F) (hc : c ≠ 0)
    (h : W.valuation (s - algebraMap F K c) < 1) : W.valuation s = 1 := by
  have h1 := valuation_algebra_map_eq_one9 W hW c hc
  have h2 := Valuation.map_add_eq_of_lt_right (v := W.valuation) (x := s - algebraMap F K c)
    (y := algebraMap F K c) (by rwa [h1])
  rwa [sub_add_cancel, h1] at h2

theorem mem_of_close_to_constant {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (s : K) (c : F)
    (h : W.valuation (s - algebraMap F K c) < 1) : s ∈ W := by
  have := add_mem ((W.valuation_le_one_iff _).1 h.le) (hW c)
  rwa [sub_add_cancel] at this

theorem valuation_algebraMap_eq_one7 {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (s : K) (c d : F)
    (hc : W.valuation (s - algebraMap F K c) < 1)
    (hd : W.valuation (s - algebraMap F K d) < 1) : c = d := by
  by_contra hNonzero
  have h := Valuation.map_sub_lt W.valuation hd hc
  have e : s - algebraMap F K d - (s - algebraMap F K c) = algebraMap F K (c - d) := by
    rw [map_sub]; ring
  rw [e, valuation_algebra_map_eq_one9 W hW _ (sub_ne_zero.mpr hNonzero)] at h
  exact lt_irrefl _ h

theorem residue_of_product_close {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (s g : K) (a b : F) (ha : a ≠ 0)
    (hs : W.valuation s = 1) (hsa : W.valuation (s - algebraMap F K a) < 1)
    (hValLt23 : W.valuation (s * g - algebraMap F K b) < 1) :
    W.valuation (g - algebraMap F K (b / a)) < 1 := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have ha' : algebraMap F K a ≠ 0 := (map_ne_zero _).mpr ha
  have key : g - algebraMap F K (b / a) = s⁻¹ * ((s * g - algebraMap F K b) -
      algebraMap F K (b / a) * (s - algebraMap F K a)) := by
    rw [map_div₀]; field_simp; ring
  rw [key, map_mul, map_inv₀, hs, inv_one, one_mul]
  refine Valuation.map_sub_lt _ hValLt23 ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le ((W.valuation_le_one_iff _).2 (hW _))).trans_lt hsa

end stage_representatives_of_residues

theorem stage_representatives_of_residues : StageRepresentativesOfResidueData := by
  intro hB hValHyp hV F _ _ C x j hx
  classical
  obtain ⟨hFuncField, -, hG, e0, he0⟩ := hB.words' F C
  have hOneVarField : IsOneVariableFunctionField F C.field := hFuncField.1
  have ht : ∃ t, (j t).order = 1 := hx.1
  have hPL := (hB.place_properties F C.field C.genus2 j hG ht).1
  obtain ⟨genElem, hy0, hGenLt⟩ := hB.closureBound F C.field C.genus2 j hG ht
  obtain ⟨n, hn, hNPos⟩ : ∃ n : ℕ, (j genElem).order = -(n : ℤ) ∧ 0 < n :=
    ⟨(-(j genElem).order).toNat, by omega, by omega⟩
  obtain ⟨integralRing, -, hA⟩ := hValHyp F C.field C.genus2 j hG ht genElem n hy0 hn hNPos
  have hGenProp := (hB.hGeneratorData2 F C.field hOneVarField genElem integralRing).1.1
  have hClosureProp := hB.hNormalize4 C.field (integralClosureAdjoin F genElem).toSubring hGenProp.isDedekind hGenProp.fraction
  have hJInj : Function.Injective j := j.toRingHom.injective
  have mem : ∀ f, Field.IsRegularAwayFromCenter j f → j f ∈ regularOff2 j :=
    fun f hf => Algebra.subset_adjoin ⟨f, hf, rfl⟩
  have off : ∀ f (a : regularOff2 j), j f = a.1 → Field.IsRegularAwayFromCenter j f := by
    intro f a h
    obtain ⟨f', hf', h'⟩ := (hPL a.1).1 a.2
    rwa [hJInj (h'.trans h.symm)] at hf'
  have hPx : ∀ f, f ∈ (e0 x).1 ↔ 0 ≤ (j f).order := by
    intro f
    rw [hx.2 f, ← he0 x]
    rfl
  have hGenNotMem : genElem ∉ (e0 x).1 := by rw [hPx]; exact not_le.mpr hGenLt
  have hNeTop : ∀ W ∈ rationalValuationRings F C.field, W ≠ ⊤ := by
    rintro W ⟨-, hAllMem⟩ rfl
    obtain ⟨c, hc⟩ := hAllMem genElem (ValuationSubring.mem_top _)
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at hc
    rcases hc with hc | hc
    · rw [sub_eq_zero] at hc
      rw [hc] at hGenNotMem
      exact hGenNotMem ((e0 x).2.1 c)
    · exact hc (ValuationSubring.mem_top _)
  have key : ∀ W : ValuationSubring C.field, (∀ f, Field.IsRegularAwayFromCenter j f → f ∈ W) →
      ∀ g ∈ W, ∃ s, Field.IsRegularAwayFromCenter j s ∧ W.valuation s = 1 ∧ Field.IsRegularAwayFromCenter j (s * g) := by
    intro W hW g hg
    obtain ⟨s, hs, hs1, hsg⟩ :=
      (hClosureProp.2.2 W (fun f hf => hW f ((hA f).1 hf))).1 g hg
    exact ⟨s, (hA s).1 hs, hs1, (hA _).1 hsg⟩
  have hValueIff : ∀ (y : C.RationalPoint2) (χ : regularOff2 j →ₐ[F] F), IsValue2 j y χ ↔
      ∀ f (hf : Field.IsRegularAwayFromCenter j f),
        (e0 y).1.valuation (f - algebraMap F _ (χ ⟨j f, mem f hf⟩)) < 1 := by
    intro y χ
    have hPlaceSpec := (hV F C y.centre2 (e0 y).1 (he0 y)).1
    constructor
    · intro h f hf
      exact (hPlaceSpec _).1 (h f ⟨j f, mem f hf⟩ rfl)
    · intro h f a hfEq7
      have hf := off f a hfEq7
      obtain rfl : a = ⟨j f, mem f hf⟩ := Subtype.ext hfEq7.symm
      exact (hPlaceSpec _).2 (h f hf)
  have hValueUnique : ∀ (y : C.RationalPoint2) (χ χ' : regularOff2 j →ₐ[F] F),
      IsValue2 j y χ → IsValue2 j y χ' → χ = χ' := by
    intro y χ χ' h h'
    rw [hValueIff] at h h'
    refine AlgHom.ext fun a => ?_
    obtain ⟨f, hf, hfEq7⟩ := (hPL a.1).1 a.2
    obtain rfl : a = ⟨j f, mem f hf⟩ := Subtype.ext hfEq7.symm
    exact stage_representatives_of_residues.valuation_algebraMap_eq_one7 _ (e0 y).2.1 f _ _ (h f hf) (h' f hf)
  have le_of_upper_bound : ∀ (W W' : ValuationSubring C.field) (χ : regularOff2 j →ₐ[F] F),
      (∀ c : F, algebraMap F _ c ∈ W) → (∀ c : F, algebraMap F _ c ∈ W') →
      (∀ f (hf : Field.IsRegularAwayFromCenter j f), W.valuation (f - algebraMap F _ (χ ⟨j f, mem f hf⟩)) < 1) →
      (∀ f (hf : Field.IsRegularAwayFromCenter j f), W'.valuation (f - algebraMap F _ (χ ⟨j f, mem f hf⟩)) < 1) →
      W ≤ W' := by
    intro W W' χ hW hW' h h' g hg
    obtain ⟨s, hs, hs1, hsg⟩ :=
      key W (fun f hf => stage_representatives_of_residues.mem_of_close_to_constant W hW f _ (h f hf)) g hg
    have ha : χ ⟨j s, mem s hs⟩ ≠ 0 := by
      intro h0
      have := h s hs
      rw [h0, map_zero, sub_zero, hs1] at this
      exact lt_irrefl _ this
    have hMemProp := stage_representatives_of_residues.valuation_eq_one_of_sub_const_lt_one W' hW' s _ ha (h' s hs)
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs1
    have hMulMem12 : s * g ∈ W' := stage_representatives_of_residues.mem_of_close_to_constant W' hW' _ _ (h' _ hsg)
    rw [← W'.valuation_le_one_iff] at hMulMem12 ⊢
    have e : g = s * g * s⁻¹ := by
      rw [mul_comm s g, mul_assoc, mul_inv_cancel₀ hs0, mul_one]
    rw [e, map_mul, map_inv₀, hMemProp, inv_one, mul_one]
    exact hMulMem12
  let ψ : integralClosureAdjoin F genElem →ₐ[F] regularOff2 j :=
    (j.comp (integralClosureAdjoin F genElem).val).codRestrict (regularOff2 j)
      (fun a => mem a.1 ((hA a.1).1 a.2))
  have hPsiBij : Function.Bijective ψ := by
    refine ⟨fun a b h => Subtype.ext (hJInj (a₁ := a.1) (a₂ := b.1) (congrArg Subtype.val h)),
      fun a => ?_⟩
    obtain ⟨f, hf, hfEq7⟩ := (hPL a.1).1 a.2
    exact ⟨⟨f, (hA f).2 hf⟩, Subtype.ext hfEq7⟩
  let psiEquiv := AlgEquiv.ofBijective ψ hPsiBij
  have hValueExists : ∀ y : C.RationalPoint2, y ≠ x → ∃ χ, IsValue2 j y χ := by
    intro y hyx
    have hConstMem : ∀ c : F, algebraMap F _ c ∈ (e0 y).1 := (e0 y).2.1
    have hPlaceProp := (e0 y).2.2
    have hNonzero : (e0 y).1 ≠ (e0 x).1 := fun h => hyx (e0.injective (Subtype.ext h))
    have hPlaceNotLe := ((hB.hLocalData9 F C.field hOneVarField).2.2.2 (e0 y).1 hConstMem).1 (hNeTop _ (e0 y).2)
    have hnle : ¬ (e0 y).1 ≤ (e0 x).1 :=
      fun h => hNeTop _ (e0 x).2 (hPlaceNotLe.2.2 _ (lt_of_le_of_ne h hNonzero))
    obtain ⟨z, hzMem, hzx⟩ := SetLike.not_le_iff_exists.mp hnle
    have hz : (j z).order < 0 := by rw [hPx] at hzx; exact not_le.mp hzx
    have hsub : ∀ f, Field.IsRegularAwayFromCenter j f → f ∈ (e0 y).1 := fun f hf => hf _ hConstMem ⟨z, hzMem, hz⟩
    let W := (e0 y).1
    let ι : F →+* W := (algebraMap F C.field).codRestrict W hConstMem
    let r := IsLocalRing.residue W
    have hbij : Function.Bijective (r.comp ι) := by
      refine ⟨(r.comp ι).injective, fun q => ?_⟩
      obtain ⟨w, rfl⟩ := IsLocalRing.residue_surjective q
      obtain ⟨c, hc⟩ := hPlaceProp w.1 w.2
      refine ⟨c, Ideal.Quotient.eq.2 ?_⟩
      rw [W.valuation_lt_one_iff]
      change W.valuation (algebraMap F _ c - w.1) < 1
      rw [Valuation.map_sub_swap]
      exact hc
    let σ := RingEquiv.ofBijective (r.comp ι) hbij
    let ρ : W →+* F := σ.symm.toRingHom.comp r
    have hρ : ∀ w : W, W.valuation (w.1 - algebraMap F _ (ρ w)) < 1 := by
      intro w
      have h1 : r (ι (ρ w)) = r w := σ.apply_symm_apply (r w)
      have h2 := (W.valuation_lt_one_iff _).1 (Ideal.Quotient.eq.1 h1)
      rw [Valuation.map_sub_swap]
      exact h2
    let inc : integralClosureAdjoin F genElem →+* W :=
      ((integralClosureAdjoin F genElem).val : integralClosureAdjoin F genElem →+* C.field).codRestrict W
        (fun a => hsub a.1 ((hA a.1).1 a.2))
    let rhoHom : regularOff2 j →+* F := ρ.comp (inc.comp psiEquiv.symm.toAlgHom.toRingHom)
    let χ : regularOff2 j →ₐ[F] F :=
      { rhoHom with
        commutes' := fun c => by
          change ρ (inc (psiEquiv.symm (algebraMap F _ c))) = c
          rw [AlgEquiv.commutes]
          exact σ.symm_apply_apply c }
    refine ⟨χ, (hValueIff y χ).2 fun f hf => ?_⟩
    have e : psiEquiv.symm ⟨j f, mem f hf⟩ = ⟨f, (hA f).2 hf⟩ := by
      rw [AlgEquiv.symm_apply_eq]; rfl
    change W.valuation (f - algebraMap F _ (ρ (inc (psiEquiv.symm ⟨j f, mem f hf⟩)))) < 1
    rw [e]
    exact hρ ⟨f, hsub f hf⟩
  have E2 : ∀ χ : regularOff2 j →ₐ[F] F, ∃ y : C.RationalPoint2, y ≠ x ∧ IsValue2 j y χ := by
    intro χ
    let composedHom : integralClosureAdjoin F genElem →ₐ[F] F := χ.comp ψ
    obtain ⟨B, hAB, hNonunits⟩ := Ideal.image_subset_nonunits_valuationSubring
      (A := (integralClosureAdjoin F genElem).toSubring) (RingHom.ker (composedHom : integralClosureAdjoin F genElem →+* F))
      (RingHom.ker_ne_top _)
    have hConstInB : ∀ c : F, algebraMap F _ c ∈ B :=
      fun c => hAB ((integralClosureAdjoin F genElem).algebraMap_mem c)
    have hValLtOne : ∀ f (hf : Field.IsRegularAwayFromCenter j f),
        B.valuation (f - algebraMap F _ (χ ⟨j f, mem f hf⟩)) < 1 := by
      intro f hf
      rw [← ValuationSubring.mem_nonunits_iff]
      refine hNonunits ⟨(⟨f, (hA f).2 hf⟩ - algebraMap F (integralClosureAdjoin F genElem) (χ ⟨j f, mem f hf⟩) :
        integralClosureAdjoin F genElem), ?_, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub]
      change composedHom ⟨f, _⟩ - composedHom (algebraMap F _ _) = 0
      rw [AlgHom.commutes, sub_eq_zero]
      rfl
    have hResidueApprox : ∀ g ∈ B, ∃ c : F, B.valuation (g - algebraMap F _ c) < 1 := by
      intro g hg
      obtain ⟨s, hs, hs1, hsg⟩ :=
        key B (fun f hf => stage_representatives_of_residues.mem_of_close_to_constant B hConstInB f _ (hValLtOne f hf)) g hg
      have ha : χ ⟨j s, mem s hs⟩ ≠ 0 := by
        intro h0
        have := hValLtOne s hs
        rw [h0, map_zero, sub_zero, hs1] at this
        exact lt_irrefl _ this
      exact ⟨_, stage_representatives_of_residues.residue_of_product_close B hConstInB s g _ _ ha hs1 (hValLtOne s hs) (hValLtOne _ hsg)⟩
    let y := e0.symm ⟨B, hConstInB, hResidueApprox⟩
    have hy : (e0 y).1 = B := by simp [y]
    refine ⟨y, fun h => ?_, (hValueIff y χ).2 (by rw [hy]; exact hValLtOne)⟩
    have : genElem ∈ (e0 x).1 := by
      rw [← h, hy]; exact hAB ((hA genElem).2 hy0)
    exact hGenNotMem this
  have hValueSep : ∀ (y y' : C.RationalPoint2) (χ : regularOff2 j →ₐ[F] F),
      IsValue2 j y χ → IsValue2 j y' χ → y = y' := by
    intro y y' χ h h'
    rw [hValueIff] at h h'
    exact e0.injective (Subtype.ext (le_antisymm (le_of_upper_bound _ _ χ (e0 y).2.1 (e0 y').2.1 h h')
      (le_of_upper_bound _ _ χ (e0 y').2.1 (e0 y).2.1 h' h)))
  choose fwd hPlaceExt using fun y : {y : C.RationalPoint2 // y ≠ x} => hValueExists y.1 y.2
  refine ⟨Equiv.ofBijective fwd ⟨fun a b hab => Subtype.ext
    (hValueSep _ _ _ (hPlaceExt a) (by rw [hab]; exact hPlaceExt b)), fun χ => ?_⟩,
    fun y χ => ⟨fun h => hValueUnique _ _ _ h (hPlaceExt y), fun h => by rw [h]; exact hPlaceExt y⟩⟩
  obtain ⟨y, hyx, hy⟩ := E2 χ
  exact ⟨⟨y, hyx⟩, hValueUnique _ _ _ (hPlaceExt _) hy⟩

end ArithmeticCore.SmoothCurveData
