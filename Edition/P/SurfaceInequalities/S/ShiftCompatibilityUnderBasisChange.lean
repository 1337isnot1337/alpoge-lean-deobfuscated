/- Reading edition
Transports every ingredient of the growth function, including admissibility, vanishing
weights, pencil spans, drop bounds and counts, along an invertible matrix change of
coordinates.
-/

import P.SurfaceInequalities.L.LocalDropStatementInterfaces
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

namespace GrowthFunctionChangeOfBasis

def vecMulLinearEquiv (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) : (Fin ρ → Ω) ≃ₗ[Ω] (Fin ρ → Ω) :=
  { Matrix.vecMulLinear m with
    invFun := (· ᵥ* m⁻¹)
    left_inv := fun v => by
      simp [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hm)]
    right_inv := fun v => by
      simp [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hm)] }

theorem vecMulEquiv_apply (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (v : Fin ρ → Ω) :
    vecMulLinearEquiv m hm v = v ᵥ* m := rfl

theorem vecMulEquiv_symm_apply (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (v : Fin ρ → Ω) :
    (vecMulLinearEquiv m hm).symm v = v ᵥ* m⁻¹ := rfl

theorem scalarPart_image_select (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (GeneratorDatum Ω F ρ)) :
    supScalarValuation (d.image (GeneratorDatum.changeBasis m)) = supScalarValuation d := by
  funext V; simp [supScalarValuation, Finset.sup_image, Function.comp_def, GeneratorDatum.changeBasis]

theorem signMatrix_image_select (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (GeneratorDatum Ω F ρ)) :
    supSecondValuation (d.image (GeneratorDatum.changeBasis m)) = supSecondValuation d := by
  funext V; simp [supSecondValuation, Finset.sup_image, Function.comp_def, GeneratorDatum.changeBasis]

theorem vectors_image_select (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (GeneratorDatum Ω F ρ)) :
    hNegS (d.image (GeneratorDatum.changeBasis m)) = (hNegS d).image (· ᵥ* m) := by
  simp [hNegS, Finset.image_image, Function.comp_def, GeneratorDatum.changeBasis]

theorem equalityExponent_image_select (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (GeneratorDatum Ω F ρ)) :
    auxiliaryImage (d.image (GeneratorDatum.changeBasis m)) = (auxiliaryImage d).image fun g => (g.1 ᵥ* m.map (algebraMap Ω F), g.2) := by
  simp [auxiliaryImage, Finset.image_image, Function.comp_def, GeneratorDatum.changeBasis]

theorem integralSet_image_select (b : Valuation Ω ℝ≥0) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0)
    (d : Finset (GeneratorDatum Ω F ρ)) : coefficientLattice b (d.image (GeneratorDatum.changeBasis m)) = (· ᵥ* m) '' coefficientLattice b d := by
  have hs : Submodule.span b.integer (hNegS (d.image (GeneratorDatum.changeBasis m)) : Set (Fin ρ → Ω)) =
      (Submodule.span b.integer (hNegS d : Set (Fin ρ → Ω))).map
        (((vecMulLinearEquiv m hm).restrictScalars b.integer : (Fin ρ → Ω) ≃ₗ[b.integer] (Fin ρ → Ω)) :
          (Fin ρ → Ω) →ₗ[b.integer] (Fin ρ → Ω)) := by
    rw [← Submodule.span_image, vectors_image_select, Finset.coe_image]; rfl
  ext v
  simp only [coefficientLattice, Set.mem_ofPred_eq, Set.mem_image, Finset.forall_mem_image, hs, Submodule.mem_map_equiv]
  constructor
  · intro h
    refine ⟨v ᵥ* m⁻¹, fun i hi => ?_, ?_⟩
    · simpa [GeneratorDatum.changeBasis, LinearEquiv.restrictScalars_symm_apply, vecMulEquiv_symm_apply, Matrix.smul_vecMul]
        using h hi
    · simp [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hm)]
  · rintro ⟨w, hw, rfl⟩ i hi
    simpa [GeneratorDatum.changeBasis, vecMulEquiv_symm_apply, Matrix.smul_vecMul, Matrix.vecMul_vecMul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hm)] using hw i hi

theorem local_correction_change_basis_vec_mul (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (V : ValuationSubring F) :
    (E.changeBasis m).localCorrection2 V ᵥ* m.map (algebraMap Ω F) = E.localCorrection2 V := by
  by_cases hx : E.X.x ∈ V
  · have h1 : (E.changeBasis m).localCorrection2 V = 0 := funext fun j => by simp [Ext.localCorrection2, Ext.changeBasis, hx]
    have h2 : E.localCorrection2 V = 0 := funext fun j => by simp [Ext.localCorrection2, hx]
    rw [h1, h2, Matrix.zero_vecMul]
  · have h1 : (E.changeBasis m).localCorrection2 V = E.h ᵥ* m⁻¹.map (algebraMap Ω F) := funext fun j => by simp [Ext.localCorrection2, Ext.changeBasis, hx]
    have h2 : E.localCorrection2 V = E.h := funext fun j => by simp [Ext.localCorrection2, hx]
    rw [h1, h2, Matrix.vecMul_vecMul, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hm),
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.vecMul_one]

theorem admissible_image_select (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (n : ℕ)
    (d : Finset (GeneratorDatum Ω F ρ)) (h : PreservesConstantsAndValuation (E.changeBasis m) n d) : PreservesConstantsAndValuation E n (d.image (GeneratorDatum.changeBasis m)) := by
  obtain ⟨⟨⟨i, hi, hc⟩, hSpan⟩, hAllV⟩ := h
  refine ⟨⟨⟨GeneratorDatum.changeBasis m i, Finset.mem_image_of_mem _ hi, hc⟩, ?_⟩, fun V hV => ?_⟩
  · have e : ((· ᵥ* m) '' (hNegS d : Set (Fin ρ → Ω))) =
        ((vecMulLinearEquiv m hm : (Fin ρ → Ω) →ₗ[Ω] (Fin ρ → Ω)) '' (hNegS d : Set (Fin ρ → Ω))) := rfl
    rw [vectors_image_select, Finset.coe_image, e, Submodule.span_image, hSpan, Submodule.map_top, LinearEquiv.range]
  obtain ⟨h1, h2, h3⟩ := hAllV V hV
  refine ⟨by rw [scalarPart_image_select]; exact h1, by rw [signMatrix_image_select]; exact h2, ?_⟩
  rw [Finset.forall_mem_image]
  intro i hi j
  rw [scalarPart_image_select]
  have hw : ∀ k, V.valuation (i.g.1 k - i.g.2 * (E.changeBasis m).localCorrection2 V k) ≤ supScalarValuation d V := h3 i hi
  have key : (GeneratorDatum.changeBasis m i).g.1 j - (GeneratorDatum.changeBasis m i).g.2 * E.localCorrection2 V j =
      ∑ k, (i.g.1 k - i.g.2 * (E.changeBasis m).localCorrection2 V k) * algebraMap Ω F (m k j) := by
    rw [← local_correction_change_basis_vec_mul E m hm V]
    simp only [GeneratorDatum.changeBasis, Matrix.vecMul, dotProduct, Matrix.map_apply]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [key]
  refine Valuation.map_sum_le _ fun k _ => ?_
  rw [map_mul]
  calc _ ≤ supScalarValuation d V * 1 := mul_le_mul' (hw k) ((V.valuation_le_one_iff _).2 (hV _))
    _ = supScalarValuation d V := mul_one _

theorem rho_vecMul_map (κ : Fin ρ → Ω) (m : Matrix (Fin ρ) (Fin ρ) Ω) (g : SubFamily F ρ) :
    contractPair κ (g.1 ᵥ* m.map (algebraMap Ω F), g.2) = contractPair (m *ᵥ κ) g := by
  simp only [contractPair, Prod.mk.injEq, and_true]
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Algebra.smul_def, map_mul]
  ring

theorem rectangleRep_vecMul_image (m : Matrix (Fin ρ) (Fin ρ) Ω) (E P : Set (Fin ρ → Ω)) (G : Set (SubFamily F ρ))
    (V : ValuationSubring F) (u x σ : F) (h : LocalSpanPresentation E P G V u x σ) :
    LocalSpanPresentation ((· ᵥ* m) '' E) ((· ᵥ* m) '' P)
      ((fun g : SubFamily F ρ => (g.1 ᵥ* m.map (algebraMap Ω F), g.2)) '' G) V u x σ := by
  obtain ⟨p, hp, ⟨c, p₀, hp₀, rfl⟩, w, hw⟩ := h
  let T₀ : SubFamily F ρ →ₗ[F] SubFamily F ρ := (Matrix.vecMulLinear (m.map (algebraMap Ω F))).prodMap LinearMap.id
  let T : SubFamily F ρ →ₗ[V] SubFamily F ρ := T₀.restrictScalars V
  have hT : ∀ (w : Fin ρ → F) (σ : F), T (w, σ) = (w ᵥ* m.map (algebraMap Ω F), σ) := fun _ _ => rfl
  have hTSmul : ∀ (u : F) (g : SubFamily F ρ), T (u • g) = u • T g := fun u g => T₀.map_smul u g
  have hTUp : ∀ e : Fin ρ → Ω, T (up F e) = up F (e ᵥ* m) := by
    intro e
    rw [up, hT]
    simp only [up, Prod.mk.injEq, and_true]
    funext j
    simp [Matrix.vecMul, dotProduct, map_sum, map_mul]
  refine ⟨(c • p₀) ᵥ* m, Set.mem_image_of_mem _ hp,
    ⟨c, p₀ ᵥ* m, Set.mem_image_of_mem _ hp₀, Matrix.smul_vecMul _ _ _⟩, w ᵥ* m.map (algebraMap Ω F), ?_⟩
  have e1 : (fun g : SubFamily F ρ => (g.1 ᵥ* m.map (algebraMap Ω F), g.2)) '' G = T '' G := rfl
  have e2 : T '' ((fun e => u • up F e) '' E ∪ {(u / x) • up F (c • p₀), (w, σ)}) =
      (fun e => u • up F e) '' ((· ᵥ* m) '' E) ∪
        {(u / x) • up F ((c • p₀) ᵥ* m), (w ᵥ* m.map (algebraMap Ω F), σ)} := by
    rw [Set.image_union, Set.image_insert_eq, Set.image_singleton, Set.image_image, Set.image_image, hTSmul, hTUp, hT]
    congr 1
    exact Set.image_congr fun e _ => by rw [hTSmul, hTUp]
  rw [e1, Submodule.span_image, hw, ← Submodule.span_image, e2]

theorem local_condition_image_of_change_basis (t : Ω) (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0)
    (b : Valuation Ω ℝ≥0) (d : Finset (GeneratorDatum Ω F ρ)) (V : ValuationSubring F) (h : LocalSpanValuationCondition t (E.changeBasis m) b d V) :
    LocalSpanValuationCondition t E b (d.image (GeneratorDatum.changeBasis m)) V := by
  obtain ⟨u, x, σ, hu, hx, hσ, hSigmaProp, hxV, hS, heq⟩ := h
  refine ⟨u, x, σ, hu, hx, hσ, by rw [scalarPart_image_select]; exact hSigmaProp, hxV, ?_, heq⟩
  rw [integralSet_image_select b m hm, vectors_image_select, equalityExponent_image_select]
  simp only [Finset.coe_image]
  exact rectangleRep_vecMul_image m _ _ _ V u x σ hS

theorem pencilSpan_image_select (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (GeneratorDatum Ω F ρ))
    (V : ValuationSubring F) (h : logFormSpanCondition (E.changeBasis m) d V) : logFormSpanCondition E (d.image (GeneratorDatum.changeBasis m)) V := by
  rw [logFormSpanCondition, Finset.forall_mem_image]
  intro i hi
  have e : contractPair E.κ (GeneratorDatum.changeBasis m i).g = contractPair (E.changeBasis m).κ i.g := rho_vecMul_map E.κ m i.g
  rw [e]
  refine Submodule.span_mono ?_ (h i hi)
  rintro ω ⟨i', hi', i'', hi'', rfl⟩
  exact ⟨GeneratorDatum.changeBasis m i', Finset.mem_image_of_mem _ hi', GeneratorDatum.changeBasis m i'', Finset.mem_image_of_mem _ hi'', rfl⟩

theorem uniform_drop_image_select (t : Ω) (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0)
    (b : Valuation Ω ℝ≥0) (d : Finset (GeneratorDatum Ω F ρ))
    (h : ∃ c : L, ∀ v ∈ coefficientLattice b d, b ((E.changeBasis m).κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1) :
    ∃ c : L, ∀ v ∈ coefficientLattice b (d.image (GeneratorDatum.changeBasis m)), b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1 := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  rw [integralSet_image_select b m hm]
  rintro _ ⟨v, hWitness, rfl⟩
  have e : E.κ ⬝ᵥ (v ᵥ* m) = (E.changeBasis m).κ ⬝ᵥ v := by
    show E.κ ⬝ᵥ (v ᵥ* m) = (m *ᵥ E.κ) ⬝ᵥ v
    rw [dotProduct_comm, ← Matrix.dotProduct_mulVec]
    exact dotProduct_comm _ _
  rw [e]
  exact hc v hWitness

theorem det_ne_zero_of_rows_mem_span (O : Subring Ω) (mm m' : Matrix (Fin ρ) (Fin ρ) Ω)
    (h : ∀ j, m' j ∈ Submodule.span O (Set.range mm)) (h' : m'.det ≠ 0) : mm.det ≠ 0 := by
  have hc : ∀ j, ∃ c : Fin ρ → Ω, ∑ k, c k • mm k = m' j := by
    intro j
    have hj : m' j ∈ Submodule.span Ω (Set.range mm) :=
      (Submodule.span_le (p := (Submodule.span Ω (Set.range mm)).restrictScalars O)).2
        Submodule.subset_span (h j)
    exact (Submodule.mem_span_range_iff_exists_fun _).1 hj
  choose C hC using hc
  have e : m' = Matrix.of C * mm := by
    ext j k
    rw [← hC j]
    simp [Matrix.mul_apply, Finset.sum_apply]
  intro h0
  apply h'
  rw [e, Matrix.det_mul, h0, mul_zero]

theorem neg_log_mul (b : Valuation Ω ℝ≥0) {x c : Ω} (hx : x ≠ 0) (hc : c ≠ 0) :
    size2 (b (x * c)) = size2 (b x) + size2 (b c) := by
  simp only [size2, map_mul, NNReal.coe_mul]
  rw [Real.log_mul (NNReal.coe_ne_zero.2 ((Valuation.ne_zero_iff b).2 hx))
    (NNReal.coe_ne_zero.2 ((Valuation.ne_zero_iff b).2 hc))]
  ring

theorem drop_bound_image_select (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0)
    (b : Valuation Ω ℝ≥0) (d : Finset (GeneratorDatum Ω F ρ)) (z y : ℝ) (h : determinantDropBound (E.changeBasis m) b d z y) :
    determinantDropBound E b (d.image (GeneratorDatum.changeBasis m)) z y := by
  obtain ⟨mm, m', h1, h2, h3, h4⟩ := h
  have hmm : mm.det ≠ 0 := det_ne_zero_of_rows_mem_span b.integer mm m' (fun j => h1 _ (h2 j).1) h3
  let f : (Fin ρ → Ω) →ₗ[b.integer] (Fin ρ → Ω) := (Matrix.vecMulLinear m).restrictScalars b.integer
  refine ⟨mm * m, m' * m, ?_, fun j => ⟨?_, fun a => ?_⟩, ?_, ?_⟩
  · rw [integralSet_image_select b m hm]
    rintro _ ⟨v, hWitness, rfl⟩
    have hr : Set.range (fun j => (mm * m) j) = f '' Set.range mm := by
      ext v
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨mm j, ⟨j, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨j, rfl⟩
    rw [hr, Submodule.span_image]
    exact Submodule.mem_map_of_mem (h1 v hWitness)
  · rw [integralSet_image_select b m hm]
    exact ⟨m' j, (h2 j).1, rfl⟩
  · have e : E.Ξ *ᵥ (m' * m) j = (E.changeBasis m).Ξ *ᵥ m' j := by
      show E.Ξ *ᵥ (m' j ᵥ* m) = (E.Ξ * mᵀ) *ᵥ m' j
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
    rw [e]
    exact (h2 j).2 a
  · rw [Matrix.det_mul]
    exact mul_ne_zero h3 hm
  · rw [Matrix.det_mul, Matrix.det_mul, neg_log_mul b h3 hm, neg_log_mul b hmm hm]
    linarith

theorem count_image_select (t : Ω) (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (n : ℕ) (b : Valuation Ω ℝ≥0)
    (d : Finset (GeneratorDatum Ω F ρ)) (μ : Place5 Ω F → ℝ) (𝒱 : Finset (ValuationSubring F)) (z : ℝ)
    (h : Count2 t (E.changeBasis m) n b d μ 𝒱 z) : Count2 t E n b (d.image (GeneratorDatum.changeBasis m)) μ 𝒱 z := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, ?_, ?_, ?_, h5⟩
  · unfold depthCondition
    rw [scalarPart_image_select, signMatrix_image_select]
    exact h2
  · rw [signMatrix_image_select]
    exact h3
  · rw [scalarPart_image_select]
    exact h4

end GrowthFunctionChangeOfBasis

open GrowthFunctionChangeOfBasis in
theorem shift_compatible_holds : ShiftCompatibleStep := by
  intro _ L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE m hm n b d y hG
  obtain ⟨⟨hadm, hAgreeUpper, hHoloLog, hLog3⟩, z, μ, 𝒱, hP, hC⟩ := hG
  exact ⟨⟨admissible_image_select E m hm n d hadm, fun V hV => local_condition_image_of_change_basis t E m hm b.1 d V (hAgreeUpper V hV),
    fun V hV => pencilSpan_image_select E m d V (hHoloLog V hV), uniform_drop_image_select t E m hm b.1 d hLog3⟩,
    z, μ, 𝒱, drop_bound_image_select E m hm b.1 d z y hP, count_image_select t E m n b.1 d μ 𝒱 z hC⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
