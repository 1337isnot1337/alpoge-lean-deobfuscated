/- Reading edition
Combines chain, base-change, and Galois-compatibility hypotheses about a plane self-map to
derive the orbit closedness statement, using that algebra maps preserve coordinate ratios.
-/

import P.AdditionalResults.O.OrbitChainTransportSteps
import P.AdditionalResults.B.BaseConditionAndAlgebraicClosure
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConditions.LocalDivisibility2
open MvPolynomial IntermediateField ArithmeticBackground Matrix SupplementaryConditions.TraceForms SupplementaryConditions.W
open BoundContext (embed2 translateWitt defectIdeal)
open SupplementaryConditions.ThetaHeights (Support2 IsRelAlgClosed2 ConjugateDefinedOver Lift SpecializationProperty LiftDescentStatement IterateDescentStatement)
noncomputable section

theorem algHom_ratio_eq_of_smul {κ W : Type} [Field κ] [Field W] [Algebra κ W] {Ψ : W →ₐ[κ] W} {w y : Fin 2 → W} {c : W} (c0 : c ≠ 0)
    (h : Ψ ∘ w = c • y) : Ψ (w 0 / w 1) = y 0 / y 1 :=
  (map_div₀ Ψ _ _).trans ((congrArg₂ (· / ·) (congrFun h 0) (congrFun h 1)).trans (mul_div_mul_left _ _ c0))

theorem orbit_closedness_assembly : FrameGluingFromCoordinates := by
  intro _ hBaseSpec hWidthGeodesic base hRoot root κ Ω _ _ _ _ _ _ f d2 kt baseField3 b m ι q φ n exists_eq_of_isIntegralElem g ⟨M₀, h0, h3⟩
  haveI := charZero_of_injective_algebraMap (algebraMap κ Ω).injective
  haveI := isAlgClosed_of_relAlgClosed g.exists_eq_of_isIntegralElem
  choose φ' hφ using fun j => exists_descent_of_coeffs_mem2 (φ j) (g.exists_smul_bounded_of_eventually_height_le j)
  obtain rfl := _root_.funext hφ
  obtain ⟨W, _, _, _, w, hw⟩ := BoundContext.D.trivialAbelianVariety (k := Ω) (ι := Fin 2) Ideal.isPrime_bot
  replace hw : AlgebraicIndependent Ω w := (RingHom.injective_iff_ker_eq_bot _).2 hw
  letI : Algebra κ W := ((algebraMap Ω W).comp (algebraMap κ Ω)).toAlgebra
  haveI : IsScalarTower κ Ω W := .of_algebraMap_eq' rfl
  haveI := charZero_of_injective_algebraMap (algebraMap Ω W).injective
  obtain ⟨t, ht⟩ : ∃ t : Fin 2 → W, t = (ratio_scalar_descends M₀ h0).map_mem2 w := ⟨_, rfl⟩
  have it : AlgebraicIndependent Ω t := ht ▸ algebraicIndependent_map _ hw
  have K := exists_descended_selfMap_conjugate hBaseSpec baseField3.subtype g.familySpec h0 h3 hw ht
  have p0 := (g.familySpec.pr 0).2
  have mem : IsMember2 f b (map (algebraMap Ω W) (q 0)) := isMember_of_chain (map_algHom hBaseSpec (IsScalarTower.toAlgHom κ Ω W) g.familySpec)
  have ev : eval (point2 (ι 0) t) (map (algebraMap Ω W) (q 0)) = 0 :=
    (eval_map _ _ _).trans ((eval_pointToModel_eq_bind t _).symm.trans (by rw [p0.on, map_zero]))
  have hAlgIndep : AlgebraicIndependent κ (point2 (ι 0) t) := algebraicIndependent_iff.2 fun G e => g.gen G (dvd_of_bind_eq_zero p0
    (it.eq_zero_of_aeval_eq_zero _ ((eval_pointToModel_eq_bind t _).trans ((aeval_map_algebraMap Ω _ G).trans e))))
  have hPullEq : ∀ (L : Type) [Field L] [Algebra Ω L] (s : Fin 2 → L), point2 (fun i => (ratio_scalar_descends M₀ h0).pull (ι 0 i)) s =
    point2 (ι 0) ((ratio_scalar_descends M₀ h0).map_mem2 s) := fun L _ _ s => _root_.funext fun i => (ratio_scalar_descends M₀ h0).aeval_pull s _
  have co := fun l Ψ a ψ c => exists_relation_set_of_conjugate (f := f) (l := l) (Ψ := Ψ) (ψ := ψ) (c := c)
    (fun i => (ratio_scalar_descends M₀ h0).pull_is_homogeneous (p0.hom.1 i)) (Nat.mul_pos one_pos p0.scaled_adjoint_product_nonneg) hw a
  rw [hPullEq, ← ht] at co
  generalize point2 (ι 0) t = x at K ev hAlgIndep co
  generalize map (algebraMap Ω W) (q 0) = Q at K mem ev
  obtain ⟨Φ, hΦ⟩ := BoundContext.D.isAut_unipotent_real (k := κ) (y := x) (y' := f.map_mem2 x) (((RingHom.injective_iff_ker_eq_bot _).1 hAlgIndep).trans
    ((RingHom.injective_iff_ker_eq_bot _).1 (algebraicIndependent_map f hAlgIndep)).symm)
  have am : ∀ (σ : W →ₐ[κ] W) (G : HomogeneousSelfMap κ 2), σ ∘ G.map_mem2 x = G.map_mem2 (σ ∘ x) := fun σ G =>
    _root_.funext fun _ => comp_aeval_apply _ _ _
  have hPowComp : ∀ l, ((Φ : W →ₐ[κ] W) ^ l : W →ₐ[κ] W) ∘ x = (f.pow l).map_mem2 x := fun l => by
    induction l with
    | zero => exact (f.pow_eval_eq_iterate 0 x).symm
    | succ l ih => rw [HomogeneousSelfMap.pow_succ2, HomogeneousSelfMap.comp_eval2, ← ih, ← am, ← hΦ, pow_succ]; rfl
  obtain ⟨hWidthBound, hGeodesicDist⟩ := hWidthGeodesic κ W f d2 b x hAlgIndep
  obtain ⟨l, hlSpec, hl⟩ := hGeodesicDist Φ (congrFun hΦ) Φ.bijective
  have hx := hPowComp l
  have hq : Q ∣ up W (f.pow l) (coeffMap5 _ Q) := (hl Q mem ev).1
  generalize ((Φ : W →ₐ[κ] W) ^ l : W →ₐ[κ] W) = Ψ at hx hq
  have x0 := hAlgIndep.ne_zero 0
  obtain ⟨U, fin, K0⟩ := K 0
  replace K0 := fun (σ : W →ₐ[κ] W) (h : ∀ a ∈ embed2 x ∪ conjugationEndomorphism Q, σ a = a) => K0 σ (σ (x 0) / x 0)
    (div_ne_zero ((_root_.map_ne_zero σ).2 x0) x0) (_root_.funext fun i => by
      rw [f.pow_eval_eq_iterate, Function.iterate_zero_apply, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc,
        ← h _ (.inl ⟨i, 0, rfl⟩), ← map_mul, mul_div_cancel₀ _ x0]; rfl)
    ((mapAut_eq_C_mul_of_fixes_coeffs σ mem.1.ne_zero fun c e => h c (.inr e)).elim fun c e => by rw [pullback_pow_zero, e.2]; exact dvd_mul_left _ _)
  have hRatioMem : w 0 / w 1 ∈ algClosureSet κ (embed2 x) := closure_subset_closure_of_subset2 (Set.union_subset (subset_closure3 _) fun c e => mem_closure_iff_is_algebraic_adjoin.2 ((hWidthBound Q mem ev).1 c e))
    (mem_closure_iff_is_algebraic_adjoin.2 (isAlgebraic_of_finite_orbit (fin.subset (by
      rintro _ ⟨σ, rfl⟩
      exact (K0 (σ.restrictScalars κ).toAlgHom fun c e => σ.commutes ⟨c, subset_adjoin _ _ e⟩).1))))
  obtain ⟨-, hK0Spec, -, c₀, z₀, k₀⟩ := K0 (.id κ W) fun _ _ => rfl
  obtain ⟨_, -, K1⟩ := K l
  obtain ⟨-, hK1Spec, d₁, c₁, z₁, k₁⟩ := K1 Ψ 1 one_ne_zero (hx.trans (one_smul _ _).symm) hq
  obtain ⟨_, -, K2⟩ := K (l + l)
  obtain ⟨-, hK2Spec, -, c₂, z₂, k₂⟩ := K2 (Ψ.comp Ψ) 1 one_ne_zero (by
    rw [one_smul, HomogeneousSelfMap.pow_add2, HomogeneousSelfMap.comp_eval2, ← hx, ← am, ← hx]; rfl) (by
    have := map_dvd (coeffMap5 Ψ) hq
    rw [mapAut_up_comm, MvPolynomial.map_map] at this
    rw [HomogeneousSelfMap.pow_add2, up_comp]
    exact hq.trans (map_dvd _ this))
  have dl : 2 ≤ (f.pow l).d := f.pow_degree l ▸ d2.trans (Nat.le_self_pow hlSpec.ne' _)
  have hRatioTransc : Transcendental κ (w 0 / w 1) := (transcendental_ratio hw).of_tower_top κ
  obtain ⟨L, _, _, _, j, x, ψ, rfl, li, hj, sj⟩ := exists_algClosed_lift (f.pow l) hAlgIndep hx
  obtain ⟨u, hu⟩ := sj (closure_subset_closure_of_subset2 (ratioSet_subset_closure _) hRatioMem)
  have huMem : u ∈ algClosureSet κ (embed2 x) := (map_mem_valClosure_iff j).1 (by rwa [image_ratioSet, hu])
  have huTransc : Transcendental κ u := fun h => hRatioTransc (hu ▸ h.algHom j)
  by_cases h : ψ u ∈ algClosureSet κ {u}
  · obtain ⟨θ, c, e1, e2⟩ := evalRight (κ := κ) hw ((ratio_scalar_descends M₀ h0).comp2 (baseChangeSelfMap baseField3.subtype hK1Spec)) (by
      have := (map_mem_valClosure_iff j).2 h
      rwa [Set.image_singleton, hj, hu, algHom_ratio_eq_of_smul z₁ k₁, ht, ← HomogeneousSelfMap.comp_eval2] at this)
    obtain ⟨R, r1, r2, hRSpec⟩ := co l Ψ hx θ (c / c₁) (by
      rw [e2, k₁, HomogeneousSelfMap.comp_eval2, ← ht, smul_smul, div_mul_cancel₀ _ z₁]) hlSpec (dl.trans_eq (e1.trans ((one_mul _).trans d₁)).symm)
      fun y => by
        rw [← hu, base_comp_iff, base_comp_iff]
        exact base κ L (f.pow l) dl x ψ u ⟨li, mem_closure_iff_is_algebraic_adjoin.1 huMem, huTransc, mem_closure_iff_is_algebraic_adjoin.1 h⟩ y
    have z := g.fx l θ R M₀⁻¹ r1 (isUnit_nonsing_inv_det _ h0.isUnit).ne_zero fun s => by
      have := r2 (M₀⁻¹ *ᵥ s)
      rwa [hPullEq, linearMap_apply_self, mulVec_mulVec, mul_nonsing_inv _ h0.isUnit, one_mulVec] at this
    exact (not_all_base_of_transcendental hRatioTransc (closure_subset_closure_of_subset2 (ratioSet_subset_closure _) hRatioMem) fun y => hRSpec y fun s P hP => by rw [z P hP, map_zero]).elim
  have x0 := li.ind.ne_zero 0
  refine root κ _ kt f.d _ l f.F (f.pow l).F exists_eq_of_isIntegralElem ⟨d2, f.hom, f.hSolutions⟩ hlSpec (_root_.funext (f.pow_eval_eq_iterate l))
    (hRoot κ _ (Fin 2) L kt _ _ x ψ ![ψ u, u] exists_eq_of_isIntegralElem ⟨dl, (f.pow l).hom, (f.pow l).hSolutions⟩ li (fun r hr => ?_)
      (specializable_of_comp j (periodPoints2 it baseField3.subtype g.periodPoints2 ?_)))
  · rw [range_cons, range_cons_empty, Set.singleton_union]
    refine mem_closure_iff_is_algebraic_adjoin.1 (eq_zero_of_zsmul_eq_zero (mt mem_closure_empty_iff.1 huTransc) h (Set.Subset.trans ?_ (closure_subset_closure_of_subset2 (coords_subset_closure_ratios x0))))
    rintro _ (rfl | rfl | rfl)
    exacts [subset_closure3 _ hr, closure_subset_closure_of_subset2 (ratioSet_image_subset_closure (f.pow l) x0) (by
      have := (map_mem_valClosure_iff ψ).2 huMem
      rwa [image_ratioSet, show ψ ∘ x = (f.pow l).map_mem2 x from _root_.funext li.app] at this), huMem]
  · have e1 : j (ψ u) = _ := (hj u).trans ((congrArg Ψ hu).trans (algHom_ratio_eq_of_smul z₁ k₁))
    exact Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨⟨hK1Spec, e1⟩, hK0Spec, hu.trans (algHom_ratio_eq_of_smul z₀ k₀)⟩, Fin.forall_fin_two.2
      ⟨⟨hK2Spec, (hj _).trans ((congrArg Ψ ((hj u).trans (congrArg Ψ hu))).trans (algHom_ratio_eq_of_smul z₂ k₂))⟩, hK1Spec, e1⟩⟩

end
end SupplementaryConditions.LocalDivisibility2
