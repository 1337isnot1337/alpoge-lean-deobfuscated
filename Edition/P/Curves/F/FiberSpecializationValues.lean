/- Reading edition
Develops the value relation for rational functions at points, including multiplicativity,
powers, uniqueness and inverses, and rescales differential sections along curves to prove
the fiber specialization step.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



section

open CategoryTheory AlgebraicGeometry KaehlerDifferential NodalFamily2

section
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] (p : Spec (.of L) ⟶ X)

theorem mem_localRing_of_hasValueAt {f : X.functionField} {a : L} (h : HasValueAt p f a) :
    f ∈ localRing2 (pointImage p) := by
  obtain ⟨a', h1, -⟩ := h
  exact ⟨a', h1⟩

theorem hasValueAt_mul {f g : X.functionField} {a b : L} (hf : HasValueAt p f a)
    (hg : HasValueAt p g b) :
    HasValueAt p (f * g) (a * b) := by
  obtain ⟨a', rfl, rfl⟩ := hf
  obtain ⟨b', rfl, rfl⟩ := hg
  exact ⟨a' * b', map_mul _ _ _, map_mul _ _ _⟩

theorem hasValueAt_pow {f : X.functionField} {a : L} (hf : HasValueAt p f a) (m : ℕ) :
    HasValueAt p (f ^ m) (a ^ m) := by
  obtain ⟨a', rfl, rfl⟩ := hf
  exact ⟨a' ^ m, map_pow _ _ _, map_pow _ _ _⟩

theorem hasValueAt_unique4 (hPlaceResidue5 : PointEvaluationProperties) {f : X.functionField} {a b : L}
    (ha : HasValueAt p f a) (hb : HasValueAt p f b) : a = b := by
  obtain ⟨⟨ψ, hψ, -⟩, -⟩ := hPlaceResidue5 X L p
  obtain ⟨h, rfl⟩ := (hψ f a).1 ha
  obtain ⟨h', rfl⟩ := (hψ f b).1 hb
  rfl

theorem hasValueAt_inv (hPlaceResidue5 : PointEvaluationProperties) {f : X.functionField} {a : L} (ha : HasValueAt p f a)
    (ha0 : a ≠ 0) :
    HasValueAt p f⁻¹ a⁻¹ := by
  obtain ⟨⟨ψ, hψ, hPsiNeZeroIff⟩, -⟩ := hPlaceResidue5 X L p
  obtain ⟨h, rfl⟩ := (hψ f _).1 ha
  have hu := (hPsiNeZeroIff ⟨f, h⟩).1 ha0
  refine (hψ _ _).2 ⟨hu.2.2, ?_⟩
  have : ψ ⟨f⁻¹, hu.2.2⟩ * ψ ⟨f, h⟩ = 1 := by
    rw [← map_mul, ← map_one ψ]
    congr 1
    exact Subtype.ext (inv_mul_cancel₀ hu.1)
  exact eq_inv_of_mul_eq_one_left this

end

theorem power_smul5 {k K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ) (a : K)
    (ω : Ω[K⁄k]) :
    power2 k m (a • ω) = a ^ m • power2 k m ω := by
  unfold power2
  rw [MultilinearMap.map_smul_univ (PiTensorProduct.tprod K) (fun _ => a) (fun _ => ω)]
  simp

theorem hasValueAt_rescaled_restriction (hPlaceResidue5 : PointEvaluationProperties) (hChartProps3 : RestrictionProperty) (SL : NodalLocalWeightProperties)
    {Φ : NodalFamily2} {E : Type} [Field E] (φ : Φ.RelativeHeightBounds E) (m : ℕ) (η : Φ.K) (η' : φ.C.field)
    (y : φ.C.X)
    (κ : φ.C.field) (hKappaNe11 : κ ≠ 0) (hκ : HasValueAt φ.q (Φ.c (φ.i y) / Φ.c (pointImage φ.q)) κ)
    (hη : HasValueAt φ.q (η / Φ.c (pointImage φ.q) ^ m) η')
    (hreg : η / Φ.c (φ.i y) ^ m ∈ localRing2 (φ.i y)) :
    η' * (κ⁻¹) ^ m ∈ localRing2 y ∧ ∀ (L : Type) [Field L] (p : Spec (.of L) ⟶ φ.C.X) a,
      pointImage p = y → (HasValueAt (p ≫ φ.i) (η / Φ.c (φ.i y) ^ m) a ↔ HasValueAt p (η' * (κ⁻¹) ^ m) a) := by
  obtain ⟨-, hR⟩ := hChartProps3 φ.C.X Φ.X φ.i
  obtain ⟨f', hfMem8, hfReg, -, hiff⟩ := hR y _ hreg
  have h1 := (SL Φ (φ.i y)).1
  have h2 := (SL Φ (pointImage φ.q)).1
  have hg : HasValueAt φ.q (η / Φ.c (φ.i y) ^ m) (η' * (κ⁻¹) ^ m) := by
    have := hasValueAt_mul _ hη
      (hasValueAt_pow _ (hasValueAt_inv _ hPlaceResidue5 hκ hKappaNe11) m)
    convert this using 1
    rw [inv_div, div_pow]
    field_simp
  obtain rfl := hasValueAt_unique4 _ hPlaceResidue5 hfMem8 hg
  exact ⟨hfReg, hiff⟩

end


theorem fiber_specialization_step : FiberSpecializationStep := by
  intro G _ hPlaceResidue5 hChartProps3 hCurveProp hLocalLemma SL hExistsTheta hExistsLocal Φ E _ _ φ x
  obtain ⟨τ, hτ, -⟩ := (G.parameter_and_mass_invariance E φ.C 0).1 x
  obtain ⟨-, hTauProp, hExistsFactor⟩ := hLocalLemma E φ.C x τ hτ
  obtain ⟨ϑ, hTheta⟩ := hExistsTheta Φ E φ
  obtain ⟨weight12, hwNe, hwReg, hreg, fx, hfx, e0, he0, heLocal⟩ := hExistsLocal Φ E φ ϑ hTheta x.centre2
  obtain ⟨e2, hLocal, heSpec⟩ := hreg τ hTauProp
  obtain ⟨e1, heProp, heOneLocal⟩ := hExistsFactor fx hfx
  have he : e0 = e1 * e2 := by
    have h := heLocal.symm.trans heOneLocal
    rw [heSpec, smul_smul] at h
    have h' := smul_left_injective φ.C.field hTheta.1 h
    exact mul_right_cancel₀ hwNe (by rw [h']; ring)
  have he1 : e1 ≠ 0 := fun h => he0.1 (by rw [he, h, zero_mul])
  have heNeZero : e2 ≠ 0 := fun h => he0.1 (by rw [he, h, mul_zero])
  have hInvLocal : e2⁻¹ ∈ localRing2 x.centre2 := by
    have : e2⁻¹ = e1 * e0⁻¹ := by rw [he, mul_inv, ← mul_assoc, mul_inv_cancel₀ he1, one_mul]
    rw [this]
    exact mul_mem heProp he0.2.2
  obtain ⟨⟨ψ, hPsiIff, hPsiNeZeroIff2⟩, -⟩ := hPlaceResidue5 φ.C.X E x.1
  obtain ⟨l, hl⟩ : ∃ l, ψ ⟨e2⁻¹, hInvLocal⟩ = l := ⟨_, rfl⟩
  have hInvRel : HasValueAt x.1 e2⁻¹ l := (hPsiIff _ _).2 ⟨hInvLocal, hl⟩
  have hlNeZero : l ≠ 0 :=
    hl ▸ (hPsiNeZeroIff2 ⟨e2⁻¹, hInvLocal⟩).2 ⟨inv_ne_zero heNeZero, hInvLocal, by rw [inv_inv]; exact hLocal⟩
  have hw0 : e2 * weight12 ≠ 0 := mul_ne_zero heNeZero hwNe
  refine ⟨τ, (e2 * weight12)⁻¹, l, hτ, hlNeZero, ?_, ?_⟩
  · rw [heSpec, smul_smul, inv_mul_cancel₀ hw0, one_smul]
    exact hTheta
  intro T m η η' α hT hHyp hα hα0
  have hCompCentre : pointImage (CategoryTheory.CategoryStruct.comp x.1 φ.i) = φ.i x.centre2 := rfl
  rw [hCompCentre] at hα
  refine ⟨?_, ?_, mul_ne_zero hα0 (pow_ne_zero _ hlNeZero)⟩
  · simp only [pluriforms2, Submodule.mem_iInf]
    intro y hy
    obtain ⟨weight, hWeightNe, hWeightReg, -, fy, hfy, ey, hey, heyLocal⟩ := hExistsLocal Φ E φ ϑ hTheta y
    have hR := (hasValueAt_rescaled_restriction hPlaceResidue5 hChartProps3 SL φ m η η' y weight hWeightNe hWeightReg hHyp
      (hT y hy)).1
    have hThetaEq11 : ϑ = (ey * weight)⁻¹ • KaehlerDifferential.D E φ.C.field fy := by
      rw [heyLocal, smul_smul, inv_mul_cancel₀ (mul_ne_zero hey.1 hWeightNe), one_smul]
    have hs : (η' * (e2 * weight12)⁻¹ ^ m) • power2 E m (KaehlerDifferential.D E φ.C.field τ)
        = (η' * weight⁻¹ ^ m * ey⁻¹ ^ m) • power2 E m (KaehlerDifferential.D E φ.C.field fy) := by
      rw [mul_smul, ← power_smul5, heSpec, smul_smul, inv_mul_cancel₀ hw0,
        one_smul, hThetaEq11, power_smul5, smul_smul]
      congr 1
      ring
    rw [hs]
    exact Submodule.subset_span
      ⟨_, mul_mem hR (pow_mem hey.2.2 m), fun _ => fy, fun _ => hfy, rfl⟩
  · have hR := hasValueAt_rescaled_restriction hPlaceResidue5 hChartProps3 SL φ m η η' x.centre2 weight12 hwNe hwReg hHyp
      (by have h := mem_localRing_of_hasValueAt _ hα; rwa [hCompCentre] at h)
    have hRAlpha := (hR.2 E x.1 α rfl).1 hα
    have hStep := hasValueAt_mul _ hRAlpha (hasValueAt_pow _ hInvRel m)
    refine ((hCurveProp E φ.C).2.2 x _ _).1 ?_
    convert hStep using 1
    ring

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
