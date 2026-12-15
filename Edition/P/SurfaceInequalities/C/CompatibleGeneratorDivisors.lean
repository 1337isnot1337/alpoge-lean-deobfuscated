/- Reading edition
Studies compatible local generators, proving swap invariance, order and component size
identities, divisor formulas and a section space characterisation, and shows the section
norm defines a unit subobject.
-/

import P.SurfaceInequalities.V.ValuationAndCurveModelConsequences
import P.SurfaceInequalities.P.ProjectiveLineToolkitInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

namespace compatible_generators_holds

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]
  {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S}

theorem over_swap_iff2 (x : Place5 Ω F) (β : S.ComponentPlace) : M.Over x (S.other4 β) ↔ M.Over x β := by
  unfold GaussianRayAgreement.Over
  rw [S.mapEq]
  exact or_comm

theorem local_ring_swap_eq (β : S.ComponentPlace) : M.CoordPolynomial (S.other4 β) = M.CoordPolynomial β := by
  ext a
  simp only [GaussianRayAgreement.CoordPolynomial, Set.mem_ofPred_eq, over_swap_iff2, S.mapEq]
  tauto

theorem slot_optional_label_card_le (k : GaloisBasis) (i : S.ι) : Nonempty (Place5 L (S.K i)) := by
  have := k.saturated_of_lift_base.liftExt L (S.K i)
  infer_instance

theorem valuation_eq_one_of_inv_le_one3 {w : Valuation F ℝ≥0} {a : F} (ha : a ≠ 0) (h1 : w a ≤ 1) (h2 : w a⁻¹ ≤ 1) :
    w a = 1 := by
  rw [map_inv₀] at h2
  have hNonzero : w a ≠ 0 := (Valuation.ne_zero_iff w).mpr ha
  refine le_antisymm h1 ?_
  calc (1 : ℝ≥0) = w a * (w a)⁻¹ := (mul_inv_cancel₀ hNonzero).symm
    _ ≤ w a * 1 := by gcongr
    _ = w a := mul_one _

theorem ord_eq_zero_of_local_unit (k : GaloisBasis) {β : S.ComponentPlace} {a : F} (ha : a ≠ 0) (h1 : a ∈ M.CoordPolynomial β) (h2 : a⁻¹ ∈ M.CoordPolynomial β)
    (x : Place5 Ω F) (hx : M.Over x β) : x.order3 a = 0 := by
  have e1 := h1.1 x hx
  have e2 := h2.1 x hx
  rw [x.upperTail_iff_of_ne_zero ha] at e1
  rw [x.upperTail_iff_of_ne_zero (inv_ne_zero ha), x.valuation_order_inv k.saturated_of_lift_base.existence3 ha] at e2
  omega

theorem ratio_swap_unit {G : S.ComponentPlace → F} (hG : CompatibleLocalGenerators M G) (β : S.ComponentPlace) :
    G (S.other4 β) / G β ≠ 0 ∧ G (S.other4 β) / G β ∈ M.CoordPolynomial β ∧ (G (S.other4 β) / G β)⁻¹ ∈ M.CoordPolynomial β ∧
      G (S.other4 β) = G β * (G (S.other4 β) / G β) := by
  refine ⟨div_ne_zero (hG.ne _) (hG.ne _), hG.other4 β, ?_, (mul_div_cancel₀ _ (hG.ne β)).symm⟩
  have h := hG.other4 (S.other4 β)
  rw [S.mapEq, local_ring_swap_eq] at h
  rwa [inv_div]

theorem order_gen_sp_eq (k : GaloisBasis) {G : S.ComponentPlace → F} (hG : CompatibleLocalGenerators M G) {x : Place5 Ω F} {β : S.ComponentPlace}
    (hx : M.Over x β) : x.order3 (G (M.sp x)) = x.order3 (G β) := by
  rcases hx with h | h
  · rw [h]
  · obtain ⟨hu0, hu1, hu2, hu⟩ := ratio_swap_unit hG β
    rw [h, hu, k.saturated_of_lift_base.existence3 Ω F x _ _ (hG.ne β) hu0,
      ord_eq_zero_of_local_unit k hu0 hu1 hu2 x (Or.inr h), add_zero]

theorem genDivisor_apply {G : S.ComponentPlace → F} (hG : CompatibleLocalGenerators M G) (x : Place5 Ω F) :
    negativeWeightDivisor M G x = -x.order3 (G (M.sp x)) := by
  unfold negativeWeightDivisor
  rw [Divisor2.assemble_apply]
  exact hG.fin.subset fun y hy => by simpa using hy

theorem componentSize_eq {G : S.ComponentPlace → F} (hG : CompatibleLocalGenerators M G) (i : S.ι) (P : Place5 L (S.K i)) :
    componentGeneratorSize M G i = M.v i (G ⟨i, P⟩) := by
  have h : (fun P' => M.v i (G ⟨i, P'⟩)) = fun _ => M.v i (G ⟨i, P⟩) :=
    funext fun P' => hG.size i P' P
  have : Nonempty (Place5 L (S.K i)) := ⟨P⟩
  show iSup _ = _
  rw [h, ciSup_const]

theorem componentSize_eq_at {G : S.ComponentPlace → F} (hG : CompatibleLocalGenerators M G) (β : S.ComponentPlace) : componentGeneratorSize M G β.1 = M.v β.1 (G β) :=
  componentSize_eq hG β.1 β.2

theorem componentSize_swap {G : S.ComponentPlace → F} (hG : CompatibleLocalGenerators M G) (β : S.ComponentPlace) :
    componentGeneratorSize M G (S.other4 β).1 = M.v (S.other4 β).1 (G β) := by
  obtain ⟨hu0, hu1, hu2, hu⟩ := ratio_swap_unit hG β
  rw [componentSize_eq_at hG (S.other4 β), hu, map_mul, valuation_eq_one_of_inv_le_one3 hu0 hu1.2.2 hu2.2.2, mul_one]

theorem componentSize_ne_zero (k : GaloisBasis) {G : S.ComponentPlace → F} (hG : CompatibleLocalGenerators M G) (i : S.ι) : componentGeneratorSize M G i ≠ 0 := by
  obtain ⟨P⟩ := slot_optional_label_card_le k (S := S) i
  rw [componentSize_eq hG i P]
  exact (Valuation.ne_zero_iff _).mpr (hG.ne _)

theorem branch_order_eq_zero_of_avoids_support (k : GaloisBasis) {t : Ω} (ht : FunctionFieldBase L t) {b : NormalizedPlace L t} (hM : IsPreModel b.1 M)
    {G : S.ComponentPlace → F} (hG : CompatibleLocalGenerators M G) {β : S.ComponentPlace} (hβ : β ∉ S.nodeSupport2)
    (hs : ∀ x : Place5 Ω F, x.order3 (G (M.sp x)) ≠ 0 → M.sp x ≠ β) : M.normalizedReductionOrder Ω β (G β) = 0 := by
  have h := k.finsum_over_eq_certificateBoxes ht hM β (hG.ne β)
  rw [if_neg hβ, add_zero] at h
  rw [← h]
  have hFixed : S.other4 β = β := by
    by_contra hNonzero
    exact hβ (by simp [NodalConfiguration.nodeSupport2, hNonzero])
  refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
  rw [finsum_eq_if]
  split_ifs with hx
  swap
  · rfl
  have hx' : M.sp x = β := by
    rcases hx with h' | h'
    · exact h'
    · rwa [hFixed] at h'
  by_contra hNonzero
  exact hs x (by rwa [hx']) hx'

theorem finite_fibre_points {T : Set S.ComponentPlace} (hT : T.Finite) (i : S.ι) :
    {P : Place5 L (S.K i) | (⟨i, P⟩ : S.ComponentPlace) ∈ T}.Finite :=
  Set.Finite.of_finite_image (f := fun P => (⟨i, P⟩ : S.ComponentPlace))
    (hT.subset (by rintro _ ⟨P, hP, rfl⟩; exact hP)) (fun P _ Q _ h => by simpa using h)

theorem componentDivisor_apply (k : GaloisBasis) {t : Ω} (ht : FunctionFieldBase L t) {b : NormalizedPlace L t} (hM : IsPreModel b.1 M)
    {G : S.ComponentPlace → F} (hG : CompatibleLocalGenerators M G) (i : S.ι) (P : Place5 L (S.K i)) :
    componentDivisor M G i P = -M.normalizedReductionOrder Ω ⟨i, P⟩ (G ⟨i, P⟩) := by
  unfold componentDivisor
  rw [Divisor2.assemble_apply]
  refine ((finite_fibre_points S.nodeSupport2.finite_toSet i).union (finite_fibre_points (hG.fin.image M.sp) i)).subset
    fun Q hQ => ?_
  simp only [Function.mem_support, ne_eq, neg_eq_zero] at hQ
  by_contra hno
  simp only [Set.mem_union, Finset.mem_coe, Set.mem_image, Set.mem_ofPred_eq,
    not_or, not_exists, not_and] at hno
  exact hQ (branch_order_eq_zero_of_avoids_support k ht hM hG hno.1 fun x hx hxMem => hno.2 x hx hxMem)

theorem componentDivisor_at (k : GaloisBasis) {t : Ω} (ht : FunctionFieldBase L t) {b : NormalizedPlace L t} (hM : IsPreModel b.1 M)
    {G : S.ComponentPlace → F} (hG : CompatibleLocalGenerators M G) (β : S.ComponentPlace) : componentDivisor M G β.1 β.2 = -M.normalizedReductionOrder Ω β (G β) :=
  componentDivisor_apply k ht hM hG β.1 β.2

theorem branch_order_eq_zero_of_unit (k : GaloisBasis) {t : Ω} (ht : FunctionFieldBase L t) {b : NormalizedPlace L t} (X : Frame Ω F)
    (hM : IsPreModel b.1 M) (hR : LocalRingProperties2) {γ : S.ComponentPlace} {a : F} (ha : a ≠ 0) (h1 : a ∈ M.CoordPolynomial γ)
    (h2 : a⁻¹ ∈ M.CoordPolynomial γ) : M.normalizedReductionOrder Ω γ a = 0 := by
  have hV := k.underlying_model_of_model ht hM
  have hValOne : M.v γ.1 a = 1 := valuation_eq_one_of_inv_le_one3 ha h1.2.1 h2.2.1
  have hr := (hR L Ω F t ht X b S M hM).2 γ
  have g1 := ((hr.1 a).mp (hr.2.2.2 a h1).1).2
  have g2 := ((hr.1 a⁻¹).mp (hr.2.2.2 a⁻¹ h2).1).2
  have hRedNeZero : M.red γ.1 a ≠ 0 := fun h0 => by
    have h3 := (hM.regularMem γ.1 a h1.2.1).mp h0
    rw [hValOne] at h3
    exact lt_irrefl _ h3
  rw [hV.inv γ.1 a hValOne] at g2
  rw [hV.reduceUnit γ a 1 (by rw [one_smul]; exact hValOne), one_smul]
  rw [γ.2.upperTail_iff_of_ne_zero hRedNeZero] at g1
  rw [γ.2.upperTail_iff_of_ne_zero (inv_ne_zero hRedNeZero), γ.2.valuation_order_inv k.saturated_of_lift_base.existence3 hRedNeZero] at g2
  omega

theorem mem_sectionSpace_iff (k : GaloisBasis) {G : S.ComponentPlace → F} (hG : CompatibleLocalGenerators M G) (φ : F) :
    φ ∈ integralSections M G ↔ φ ∈ riemannRochSpace2 Ω (negativeWeightDivisor M G) ∧ normalizedSectionSize M G φ ≤ 1 := by
  have hn : normalizedSectionSize M G φ ≤ 1 ↔ ∀ i, M.v i φ ≤ componentGeneratorSize M G i := by
    unfold normalizedSectionSize
    rw [Finset.sup_le_iff]
    simp only [Finset.mem_univ, true_imp_iff]
    exact forall_congr' fun i => div_le_one₀ (pos_iff_ne_zero.mpr (componentSize_ne_zero k hG i))
  have hq : ∀ (i : S.ι) (g : F), g ≠ 0 → (M.v i (φ / g) ≤ 1 ↔ M.v i φ ≤ M.v i g) :=
    fun i g hg => by
      rw [map_div₀]
      exact div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hg))
  have ho : ∀ (x : Place5 Ω F) (g : F), g ≠ 0 → (x.OrderAtLeast3 0 (φ / g) ↔ x.OrderAtLeast3 (x.order3 g) φ) :=
    fun x g hg => by
      by_cases h0 : φ = 0
      · subst h0
        simp [Place5.OrderAtLeast3]
      · rw [x.upperTail_iff_of_ne_zero (div_ne_zero h0 hg), x.upperTail_iff_of_ne_zero h0, x.order_div9 k.saturated_of_lift_base.existence3 h0 hg]
        omega
  rw [k.saturated_of_lift_base.spaceMono Ω F, hn]
  constructor
  · intro h
    refine ⟨fun x => ?_, fun i => ?_⟩
    · rw [genDivisor_apply hG, neg_neg]
      exact (ho x _ (hG.ne _)).mp ((h (M.sp x)).1 x (Or.inl rfl))
    · obtain ⟨P⟩ := slot_optional_label_card_le k (S := S) i
      rw [componentSize_eq hG i P]
      exact (hq i _ (hG.ne _)).mp (h ⟨i, P⟩).2.1
  · rintro ⟨h1, h2⟩ β
    refine ⟨fun x hx => ?_, ?_, ?_⟩
    · have h3 := h1 x
      rw [genDivisor_apply hG, neg_neg, order_gen_sp_eq k hG hx] at h3
      exact (ho x _ (hG.ne _)).mpr h3
    · exact (hq _ _ (hG.ne _)).mpr (componentSize_eq_at hG β ▸ h2 β.1)
    · exact (hq _ _ (hG.ne _)).mpr (componentSize_swap hG β ▸ h2 (S.other4 β).1)

theorem unitSubmodule {X : Frame Ω F} {b : Valuation Ω ℝ≥0} (k : GaloisBasis) (hMod : IsAdaptedModel X b M)
    {G : S.ComponentPlace → F} (hG : CompatibleLocalGenerators M G) (W : Submodule Ω F) (hW : Module.Finite Ω W) :
    HasOrthogonalBasis b (normalizedSectionSize M G) W := by
  have hc : ∀ i, ∃ c : Ω, componentGeneratorSize M G i = b c := fun i => by
    obtain ⟨P⟩ := slot_optional_label_card_le k (S := S) i
    rw [componentSize_eq hG i P]
    exact hMod.group i _
  choose c hc using hc
  have hc0 : ∀ i, c i ≠ 0 := fun i h => componentSize_ne_zero k hG i (by rw [hc i, h, map_zero])
  let s : S.ι → F := fun i => algebraMap Ω F (c i)⁻¹
  have hs : s ≠ 0 := fun h => by
    have h3 := congrFun h S.pos.some
    simp [s, hc0] at h3
  convert hMod.dim s W hs hW using 1
  funext q
  unfold normalizedSectionSize
  congr 1
  funext i
  simp only [s, map_mul, hMod.ext, map_inv₀, hc i, div_eq_mul_inv]

end compatible_generators_holds

theorem compatible_generators_holds : GeneratorBasicsReduction := by
  intro k hR L Ω F _ _ _ _ _ _ t ht X b S M hM G hG
  have hV := k.underlying_model_of_model ht hM
  refine ⟨fun x β hx => ?_, fun β => ?_, fun i => compatible_generators_holds.componentSize_ne_zero k hG i,
    fun φ => compatible_generators_holds.mem_sectionSpace_iff k hG φ, fun c φ => ?_,
    fun W hW => compatible_generators_holds.unitSubmodule k (k.frame_property_of_model ht X hM) hG W hW⟩
  · rw [compatible_generators_holds.genDivisor_apply hG, compatible_generators_holds.order_gen_sp_eq k hG hx]
  · obtain ⟨hu0, hu1, hu2, hu⟩ := compatible_generators_holds.ratio_swap_unit hG β
    refine ⟨compatible_generators_holds.componentDivisor_at k ht hM hG β, ?_, compatible_generators_holds.componentSize_eq_at hG β, compatible_generators_holds.componentSize_swap hG β⟩
    have hRatioMem : G (S.other4 β) / G β ∈ M.CoordPolynomial (S.other4 β) := by rw [compatible_generators_holds.local_ring_swap_eq]; exact hu1
    have hRatioInvMem : (G (S.other4 β) / G β)⁻¹ ∈ M.CoordPolynomial (S.other4 β) := by rw [compatible_generators_holds.local_ring_swap_eq]; exact hu2
    rw [compatible_generators_holds.componentDivisor_at k ht hM hG (S.other4 β), hu, hV.addMul _ _ _ (hG.ne β) hu0,
      compatible_generators_holds.branch_order_eq_zero_of_unit k ht X hM hR hu0 hRatioMem hRatioInvMem, add_zero]
  · unfold normalizedSectionSize
    rw [NNReal.mul_finset_sup]
    congr 1
    funext i
    rw [hV.smul, mul_div_assoc]

end ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness
