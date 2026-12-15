/- Reading edition
Proves the frames step by combining block bounds and point bounds with the tower mean
hypothesis for a frame attached to the curve extension.
-/

import P.SurfaceInequalities.L.LocalDropStatementInterfaces
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts
import P.SurfaceInequalities.R.ResidueFunctionalBounds

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness FramesExistence
open scoped NNReal Classical Matrix

theorem frames_step_proof : FramesStep := by
  intro k hIgnore hBlockBound hPointBounds L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA
  set X := E.X with hX
  have hC := k.saturated_of_lift_base
  have hM : IsAdaptedModel X b.1 M := hP.model
  have hpre := hM.pre
  have hF : GoodLocalFrame X b.1 M := good_frame_of_is_model k hB X b M hM
  have hsub : P ⊆ S.nodeSupport2 := hP.sub
  have := hB.char
  have hb2 : b.1 2 = 1 := by
    have h := b.valuation_algebra_map_eq_one15 (a := (2 : L)) two_ne_zero
    rwa [map_ofNat] at h
  have hUpperZero : ∀ y, X.residue4 y 0 = 0 := fun y => by simpa using (hC.basisData3 Ω F X y 0 0 0).2
  have := hC.liftExt Ω F
  choose! Y Y' hNeBot3 hFrobLe hRegular25 hValEq19 hFrobProp hBranch4 using
    fun β (hβ : β ∈ P) => hBlockBound L Ω F t hB X b S M hpre β (hsub hβ) _ (hA.width β hβ)
  obtain ⟨D, hDSub, hinj, hD⟩ := hPointBounds L Ω F t hB hg X b S M hM
  have hx0 : X.x ≠ 0 := fun h => by
    have := X.hD
    rw [h, map_zero] at this
    exact zero_ne_one this
  set supportPlaces := (hC.finiteSupport2 Ω F X.x hx0).toFinset with hSx
  have hLogHeightZero : ∀ y j, y ∉ supportPlaces → E.localCorrection2 y.R j = 0 := by
    intro y j hy
    have h0 : y.order3 X.x = 0 := by simpa [supportPlaces] using hy
    have hmem : X.x ∈ y.R := (hC.hMemIff Ω F y X.x).2 (Or.inr h0.ge)
    exact ite_eq_left hmem
  set pairPlaces := P.biUnion fun β => ({Y β, Y' β} : Finset (Place5 Ω F)) with hProductAux4
  have hMemPlaceSet : ∀ y, y ∈ pairPlaces ↔ ∃ β ∈ P, y = Y β ∨ y = Y' β := by
    intro y
    simp [pairPlaces]
  have hNotMemPlaceSet : ∀ y, y ∉ pairPlaces → ∀ β ∈ P, y ≠ Y β ∧ y ≠ Y' β := fun y hy β hβ =>
    ⟨fun e => hy ((hMemPlaceSet y).2 ⟨β, hβ, Or.inl e⟩), fun e => hy ((hMemPlaceSet y).2 ⟨β, hβ, Or.inr e⟩)⟩
  have hUpperTail : ∀ q ∈ X.R 2 0, ∀ y : Place5 Ω F, y.OrderAtLeast3 (-(2 * X.K y)) q := by
    intro q hq y
    have := (hC.spaceMono Ω F _ q).1 hq y
    simpa [Frame.R] using this
  have hw0 : ∀ k, w k ≠ 0 := fun k h => by
    have h1 := hA.on.apply k
    simp only [h, inv_zero, zero_smul] at h1
    rw [hA.on.apply_zero2] at h1
    exact zero_ne_one h1
  let ψ : Fin ρ → F →ₗ[Ω] Ω := fun j => ∑ y ∈ supportPlaces, residuePairing X hC y (E.localCorrection2 y.R j) -
    ∑ β ∈ P, if j = io β then residuePairing X hC (Y β) (nodeCorrectionTerm X M β) + residuePairing X hC (Y' β) (nodeCorrectionTerm X M β) else 0
  have hψ : ∀ j q, ψ j q = ∑ y ∈ supportPlaces, X.residue4 y (E.localCorrection2 y.R j * q) - ∑ β ∈ P,
      if j = io β then X.residue4 (Y β) (nodeCorrectionTerm X M β * q) + X.residue4 (Y' β) (nodeCorrectionTerm X M β * q) else 0 := by
    intro j q
    simp only [ψ, LinearMap.sub_apply, LinearMap.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    split_ifs <;> simp [residueFunctional_apply]
  have hDualBasis : ∀ j k, ∑ y ∈ supportPlaces, X.residue4 y (E.localCorrection2 y.R j * η k) = if j = k then 1 else 0 := by
    intro j k
    rw [← hE.dual j k, finsum_eq_sum_of_support_subset _ (s := supportPlaces) ?_]
    intro y hy
    by_contra h
    exact (Function.mem_support.1 hy) (by rw [hLogHeightZero y j h, zero_mul, hUpperZero])
  have hbound : ∀ j k, b.1 (ψ j (η k)) ≤ b.1 (w k) := by
    intro j k
    rw [hψ, hDualBasis]
    by_cases hj : ∃ β ∈ P, io β = j
    · obtain ⟨β, hβ, rfl⟩ := hj
      have hsum : (∑ β' ∈ P, if io β = io β' then X.residue4 (Y β') (nodeCorrectionTerm X M β' * η k) +
          X.residue4 (Y' β') (nodeCorrectionTerm X M β' * η k) else 0) =
          X.residue4 (Y β) (nodeCorrectionTerm X M β * η k) + X.residue4 (Y' β) (nodeCorrectionTerm X M β * η k) := by
        rw [Finset.sum_eq_single_of_mem β hβ]
        · exact ite_eq_left rfl
        · intro β' hβ' hNonzero
          exact ite_eq_right fun e => hNonzero (hA.inj hβ' hβ e.symm)
      rw [hsum]
      refine val_sub_residue_sum_le X M hC hF hb2 (hsub hβ) (hw0 _) (hFrobLe β hβ) (hRegular25 β hβ) (hBranch4 β hβ)
        (fun a ha h => (hFrobProp β hβ a ha).1 h) (hw0 k) ?_ ?_
      · by_cases hk : io β = k
        · exact Or.inr ⟨by rw [hk], ite_eq_left hk⟩
        · exact Or.inl (ite_eq_right hk)
      · obtain ⟨a, ha, a', ha', he⟩ := hA.value β hβ k
        refine ⟨a, ha, a', ha', ?_⟩
        rw [← he]
        congr 1
        by_cases hk : io β = k
        · simp [hk]
        · simp [hk, Ne.symm hk]
    · simp only [not_exists, not_and] at hj
      have hsum : (∑ β ∈ P, if j = io β then X.residue4 (Y β) (nodeCorrectionTerm X M β * η k) +
          X.residue4 (Y' β) (nodeCorrectionTerm X M β * η k) else 0) = 0 :=
        Finset.sum_eq_zero fun β hβ => ite_eq_right fun e => hj β hβ e.symm
      rw [hsum, sub_zero]
      by_cases hk : j = k
      · subst hk
        rw [ite_eq_left rfl, hA.one j hj]
      · rw [ite_eq_right hk, map_zero]
        exact zero_le
  have hBoundLe : ∀ j (q : X.R 2 0), b.1 ((ψ j).domRestrict (X.R 2 0) q) ≤ gaussSupNorm X 2 b.1 q.1 := fun j q => by
    rw [LinearMap.domRestrict_apply]
    exact functional_le_norm_on_span b.1 _ hA.on (ψ j) (hbound j) (by rw [hE.span]; exact q.2)
  choose cs hVanish14 hcs using fun j => hD ((ψ j).domRestrict (X.R 2 0)) (hBoundLe j)
  have hCompanionSub : ∀ y (f g : F), X.residue4 y (f - g) = X.residue4 y f - X.residue4 y g := by
    intro y f g
    have e : f - g = f + algebraMap Ω F (-1) * g := by simp [sub_eq_add_neg]
    rw [e, (hC.basisData3 Ω F X y _ _ 0).1, (hC.basisData3 Ω F X y _ 0 (-1)).2]
    ring
  have hdisj : (P : Set S.ComponentPlace).PairwiseDisjoint fun β => ({Y β, Y' β} : Finset (Place5 Ω F)) := by
    intro β hβ β' hβ' hNonzero
    refine Finset.disjoint_left.2 fun y hy hy' => ?_
    have ho : M.Over y β := by
      rcases Finset.mem_insert.1 hy with e | e
      · exact e ▸ hFrobLe β hβ
      · exact (Finset.mem_singleton.1 e) ▸ hRegular25 β hβ
    have ho' : M.Over y β' := by
      rcases Finset.mem_insert.1 hy' with e | e
      · exact e ▸ hFrobLe β' hβ'
      · exact (Finset.mem_singleton.1 e) ▸ hRegular25 β' hβ'
    rcases M.eq_or_eq_partner_of_over ho ho' with e | e
    · exact hNonzero e.symm
    · exact hA.edge β hβ (e ▸ hβ')
  have hSpMem2 : ∀ y ∈ pairPlaces, M.sp y ∈ S.nodeSupport2 := by
    intro y hy
    obtain ⟨β, hβ, e⟩ := (hMemPlaceSet y).1 hy
    have ho : M.Over y β := by
      rcases e with e | e
      · exact e ▸ hFrobLe β hβ
      · exact e ▸ hRegular25 β hβ
    rcases ho with e | e
    · exact e ▸ hsub hβ
    · exact e ▸ S.swap_mem_branches_iff.2 (hsub hβ)
  have hDisjoint19 : Disjoint pairPlaces D := Finset.disjoint_left.2 fun y hy hyNotD => hDSub y hyNotD (hSpMem2 y hy)
  set allPlaces := supportPlaces ∪ pairPlaces ∪ D with hSBasic
  have hOrthogonal6 : ∀ j, ∀ q ∈ X.R 2 0,
      ∑ y ∈ allPlaces, X.residue4 y ((E.localCorrection2 y.R j - correctedGenerator X M P io D cs (M.sp y) j) * q) = 0 := by
    intro j q hq
    have hqSpec := hUpperTail q hq
    simp only [sub_mul, hCompanionSub, Finset.sum_sub_distrib]
    have h1 : ∑ y ∈ allPlaces, X.residue4 y (E.localCorrection2 y.R j * q) = ∑ y ∈ supportPlaces, X.residue4 y (E.localCorrection2 y.R j * q) := by
      refine (Finset.sum_subset (fun y hy => ?_) fun y _ hy => ?_).symm
      · simp [allPlaces, hy]
      · rw [hLogHeightZero y j hy, zero_mul, hUpperZero]
    have h2 : ∑ y ∈ allPlaces, X.residue4 y (correctedGenerator X M P io D cs (M.sp y) j * q) =
        ∑ y ∈ pairPlaces ∪ D, X.residue4 y (correctedGenerator X M P io D cs (M.sp y) j * q) := by
      refine (Finset.sum_subset (fun y hy => ?_) fun y _ hy => ?_).symm
      · rcases Finset.mem_union.1 hy with h | h <;> simp [allPlaces, h]
      · have hyNotMem5 : y ∉ pairPlaces := fun h => hy (Finset.mem_union_left _ h)
        have hyNotD : y ∉ D := fun h => hy (Finset.mem_union_right _ h)
        exact hC.basisSpec Ω F X y _ (y.bounded_mono232 (le_of_eq (by ring)) (y.bounded_mul67 hC.existence3
          (frameFunction_order_ge_away X M hC hF hsub cs hValEq19 y (hNotMemPlaceSet y hyNotMem5) hyNotD j) (hqSpec y)))
    have h3 : ∑ y ∈ D, X.residue4 y (correctedGenerator X M P io D cs (M.sp y) j * q) = ψ j q := by
      have := hcs j ⟨q, hq⟩
      rw [LinearMap.domRestrict_apply] at this
      rw [this]
      exact Finset.sum_congr rfl fun y hy => residue_frameFunction_at_polar X M hC hF hsub hDSub hinj cs hy j (hqSpec y)
    have h4 : ∑ y ∈ pairPlaces, X.residue4 y (correctedGenerator X M P io D cs (M.sp y) j * q) = ∑ β ∈ P,
        if j = io β then X.residue4 (Y β) (nodeCorrectionTerm X M β * q) + X.residue4 (Y' β) (nodeCorrectionTerm X M β * q) else 0 := by
      rw [hProductAux4, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun β hβ => ?_
      rw [Finset.sum_pair (hNeBot3 β hβ), residue_frameFunction_at_node X M hC hF hsub hA.other4 hDSub cs hβ (hFrobLe β hβ) j (hqSpec _),
        residue_frameFunction_at_node X M hC hF hsub hA.other4 hDSub cs hβ (hRegular25 β hβ) j (hqSpec _)]
      split_ifs <;> simp
    rw [h1, h2, Finset.sum_union hDisjoint19, h3, h4, hψ]
    ring
  have hR : X.R 1 (-(-X.K)) = X.R 2 0 := by
    simp only [Frame.R, neg_neg, one_smul, two_smul, add_zero]
  have hf : ∀ j, ∃ f : F, ∀ y : Place5 Ω F, y.OrderAtLeast3 (X.K y) (f - (E.localCorrection2 y.R j - correctedGenerator X M P io D cs (M.sp y) j)) := by
    intro j
    obtain ⟨f, hfMem, hout⟩ := (hC.diffAux Ω F X (-X.K) allPlaces
      (fun y => E.localCorrection2 y.R j - correctedGenerator X M P io D cs (M.sp y) j)).2 fun q hq => hOrthogonal6 j q (hR ▸ hq)
    refine ⟨f, fun y => ?_⟩
    by_cases hy : y ∈ allPlaces
    · simpa using hfMem y hy
    · have hyx : y ∉ supportPlaces := fun h => hy (by simp [allPlaces, h])
      have hyNotMem5 : y ∉ pairPlaces := fun h => hy (by simp [allPlaces, h])
      have hyNotD : y ∉ D := fun h => hy (by simp [allPlaces, h])
      rw [hLogHeightZero y j hyx, zero_sub, sub_neg_eq_add]
      exact hC.dualSpan Ω F y _ _ _ (by simpa using hout y hy)
        (frameFunction_order_ge_away X M hC hF hsub cs hValEq19 y (hNotMemPlaceSet y hyNotMem5) hyNotD j)
  choose f hf using hf
  refine ⟨f, fun β j => f j + correctedGenerator X M P io D cs β j, ⟨?_, ?_, ?_⟩⟩
  ·
    intro β y hy j
    have hg0 := hF.genNeZero β
    have hinv : y.OrderAtLeast3 (-(X.K y)) (M.gen X β)⁻¹ := by
      rw [y.upperTail_iff_of_ne_zero (inv_ne_zero hg0), y.valuation_order_inv hC.existence3 hg0, hF.coneGenerators β y hy]
    have hsplit : (E.localCorrection2 y.R j - (f j + correctedGenerator X M P io D cs β j)) / M.gen X β =
        -(f j - (E.localCorrection2 y.R j - correctedGenerator X M P io D cs (M.sp y) j)) * (M.gen X β)⁻¹ +
          (correctedGenerator X M P io D cs (M.sp y) j - correctedGenerator X M P io D cs β j) / M.gen X β := by
      field_simp
      ring
    rw [hsplit]
    refine hC.dualSpan Ω F y _ _ _ ?_ ?_
    · have := y.bounded_mul67 hC.existence3 (y.bounded_neg7 hC.existence3 (hf j y)) hinv
      simpa using this
    · rcases M.eq_or_eq_partner_of_over hy (M.over_sp y) with e | e
      · rw [e, sub_self, zero_div]
        exact y.upperTail_zero2 _
      · rw [e, frameFunction_swap X M hsub hA.other4 hDSub cs hF.node β j, add_sub_cancel_left]
        split_ifs with h
        · have hBetaMem15 : β ∈ S.nodeSupport2 := h.1.elim (fun h => hsub h) fun h => S.swap_mem_branches_iff.1 (hsub h)
          obtain ⟨-, hx, hy', -⟩ := hF.node β hBetaMem15
          have hxy := mul_ne_zero hx hy'
          have e2 : M.gen X β / (M.par β * M.par (S.other4 β)) / M.gen X β = (M.par β * M.par (S.other4 β))⁻¹ := by
            field_simp
          rw [e2, y.upperTail_iff_of_ne_zero (inv_ne_zero hxy), y.valuation_order_inv hC.existence3 hxy, hC.existence3 Ω F y _ _ hx hy',
            hF.clear β hBetaMem15 y hy, hF.clear _ (S.swap_mem_branches_iff.2 hBetaMem15) y (M.over_swap_iff.2 hy)]
          simp
        · rw [zero_div]
          exact y.upperTail_zero2 _
  ·
    intro β j
    rw [add_sub_cancel_left]
    unfold correctedGenerator
    rw [add_div]
    refine (M.v β.1).map_add_le ?_ ?_
    · split_ifs with h
      · have hBetaMem15 : β ∈ S.nodeSupport2 := h.1.elim (fun h => hsub h) fun h => S.swap_mem_branches_iff.1 (hsub h)
        obtain ⟨-, hx, -, hxy⟩ := hF.node β hBetaMem15
        have e2 : nodeCorrectionTerm X M β / M.gen X β = (M.par β * (M.par β - M.par (S.other4 β)))⁻¹ := by
          unfold nodeCorrectionTerm
          have := hF.genNeZero β
          field_simp
        rw [e2, map_inv₀, map_mul, hF.parValOne β,
          Valuation.map_sub_eq_of_lt_left _ (by rw [hF.parValOne β]; exact hF.otherParValLtOne β hBetaMem15), hF.parValOne β]
        simp
      · rw [zero_div, map_zero]
        exact zero_le
    · rw [polarSumTerm, Finset.sum_div]
      refine (M.v β.1).map_sum_le fun y hy => ?_
      obtain ⟨-, hyProp⟩ := Finset.mem_filter.1 hy
      have hOver : M.Over y β := by
        rw [← hyProp]
        exact M.over_sp y
      have hlt : M.v β.1 (algebraMap Ω F (y.val (M.par β))) < M.v β.1 (M.par β) := by
        rw [hF.ext, hF.parValOne β]
        exact hF.mid β y hOver
      have hz : M.v β.1 (M.par β - algebraMap Ω F (y.val (M.par β))) = 1 := by
        rw [Valuation.map_sub_eq_of_lt_left _ hlt, hF.parValOne β]
      have hParSubNeZero : M.par β - algebraMap Ω F (y.val (M.par β)) ≠ 0 := fun h => by
        rw [h, map_zero] at hz
        exact zero_ne_one hz
      have e2 : algebraMap Ω F (cs j y) * (M.gen X β / (M.par β - algebraMap Ω F (y.val (M.par β)))) /
          M.gen X β = algebraMap Ω F (cs j y) * (M.par β - algebraMap Ω F (y.val (M.par β)))⁻¹ := by
        have := hF.genNeZero β
        field_simp
      rw [e2, map_mul, map_inv₀, hz, inv_one, mul_one, hF.ext]
      exact hVanish14 j y
  ·
    intro β j
    rw [frameFunction_swap X M hsub hA.other4 hDSub cs hF.node β j]
    ring

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
