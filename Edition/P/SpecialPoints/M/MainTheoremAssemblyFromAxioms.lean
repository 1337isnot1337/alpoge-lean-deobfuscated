/- Reading edition
Combines canonical heights, holomorphic function axioms, the automorphic closed set
criterion and Gaussian filtration complexity bounds to derive the main statement of the
project.
-/

import P.SpecialPoints.T.ThetaCoordinateTransferCriteria
import P.SpecialPoints.C.CoordinateBoundsFromProjectiveRelations

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.F
open PureShimura2 PureShimura2.HasLocalProductExpansion Matrix MvPolynomial
open Siegel2.F (coordForm)
open GrowthBounds (IsCutOutByHomogeneousEquations CoordDual)
open GrowthBounds.negStep.K (IsTrivialOn)

open GrowthBounds.HeightBounds13 GrowthBounds.FixedField GrowthBounds.negStep.K in
theorem entriesBounded_frame_mul (f : IsTrivialOn) (lv : PureShimura2.F.CanonicalHeights2) (map_arithmeticAction2 : PureShimura2.F.LieDomainTransportByIsomorphism) (algRoot : CharacterizationStatement) (finiteIndex : ComponentBoundsTransfer) (ho : HolomorphicFunctionAxioms) (hOrderAux : AutomorphicClosedSetCriterion) (fr : AnalyticFrameCoordinates) (hbMem : GaussianFiltrationComplexityBound) : Closure3.optimalBoundsFromThetaInputs := by
  intro D M κ _ θ 𝒯 M0 hParam B ζ b C hBasisCond hHomogSpan hThirdCond hX hb hm Γ l g V hV
  classical
  have hModel := B.model
  have hno := (f.hFieldInput _ _ _ _ _ hModel).1
  have c := cast_val_of_dvd lv finiteIndex ho hOrderAux M0 hno (algRoot D M κ θ 𝒯 M0 hParam B) l g
  have e : Closed2 D.L D.y₀ Γ = Siegel2.F.Closed2 D.X (adjugateTracePairing D Γ) := funext fun W => propext (fr D Γ g W)
  have hSubvarEq : Subvariety2 D.L D.y₀ Γ = Siegel2.F.Subvariety2 D.X (adjugateTracePairing D Γ) := by unfold Subvariety2; rw [e]; rfl
  have hImageEq : Optimal2 D.L D.y₀ Γ = Siegel2.F.Optimal2 D.X (adjugateTracePairing D Γ) (IsSpecialSet D.L D.y₀ Γ) := by
    unfold Optimal2 sectionMassDefect dim chains2; rw [hSubvarEq]; rfl
  rw [e] at hV
  rw [hImageEq]
  refine ⟨?_, fun δ d e K he hK hζ hCond => ?_⟩
  · obtain ⟨δ, d, K, k, 𝒢, a, h⟩ := GrowthBounds.exists_field_of_definition hno ((c.cl V).1 hV).1
    exact ⟨δ, 𝒢, fun P u => ⟨(a P u).1, fun _ => trivial⟩, h⟩
  have hK' : GrowthBounds.negStep.HasBoundedFieldPresentation d K.toSubfield := by
    obtain ⟨r, t, K₀, a1, a2, a3, rfl⟩ := hK
    exact ⟨r, t, a1, fun i => K₀.algebraMap_mem ⟨_, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, K₀, a2, a3, subset_rfl⟩
  obtain ⟨u, -, hLeMul, hMonodromyZero, u4, hComparison, hSix⟩ := exists_common_bound_sq_le_slot_degree (M := 1) hb (by omega) hm
  have hBPos : 0 < b := by omega
  have hnum := fun e (he : 0 < e) => exists_bounded_power_thresholds (C := b * C (δ + 1) (2 * (8 * e * b)) * b) (c := C (δ + 1) (16 * b * e) + 1) hBPos he hK'.scaled_adjoint_product_nonneg
    one_pos (Nat.succ_pos _) (by
      rw [show 2 * (8 * e * b) = 16 * b * e by ring, mul_right_comm, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul hLeMul hLeMul) (Nat.le_succ _)) (by omega) u4 hComparison
  have hO := fun e (he : 0 < e) => hbMem D M κ θ 𝒯 M0 hParam B b C (δ + 1) (8 * e * b) hThirdCond (by positivity)
  obtain ⟨d₀, n₀, a1, -, a3, hIterAckFour, hAckFiveSucc⟩ := hnum e he
  obtain ⟨d₁, -, -, hTagCapacity, hIndexCardLe, -⟩ := hnum 1 one_pos
  have hApplied := optimal_family_card_le f hModel hHomogSpan one_pos hζ hK' hCond hBPos hX (hO e he) a3 a1 hIterAckFour
  have hfin : {W | Siegel2.F.Optimal2 D.X (coordForm θ) (isSpecialSet D M) V W}.Finite := by
    by_contra h
    obtain ⟨s, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h (n₀ * (Fintype.card κ + 1) ^ (Fintype.card κ + 3) + 1)
    have := hApplied s fun W hW => h1 hW
    omega
  have hq := fun W' => exists_optimal_lift_of_saturated (W' := W') c.cl f.hNSucc hno c.act c.finite_top (SpecialSet2 := isSpecialSet D M) (isSpecial := IsSpecialSet D.L D.y₀ Γ) (by
      rintro _ ⟨U, a, b, rfl⟩ γ -
      obtain ⟨U', a', e⟩ := exists_sub_image_domain lv (g γ.2) a
      exact ⟨U', a', e ▸ b.image _, (action_image_saturation_of_normal (norm2 lv) (g γ.2) _).trans (congrArg _ e)⟩)
    (fun S => by simpa only [saturation_eq_orbitSet] using special_iff_saturation_of_subgroup l S) (f.hDyadicTheta _ _ _ _ _ _ _ _ _ hModel hHomogSpan).1 hV
  have hsub : {W | Siegel2.F.Optimal2 D.X (adjugateTracePairing D Γ) (IsSpecialSet D.L D.y₀ Γ) V W} ⊆ _ '' {W | Siegel2.F.Optimal2 D.X (coordForm θ) (isSpecialSet D M) V W} :=
    fun W' hW' => let ⟨W, h1, h2, _⟩ := (hq W' hW').1; ⟨W, h1, h2⟩
  refine ⟨(hfin.image _).subset hsub, _, real_le_of_pow_le he (hAckFiveSucc.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (pow_sixteen_mul_pow_five_le hSix (Nat.succ_pos _)) _))), ?_, fun W' hW' => ⟨?_, ?_⟩⟩
  · refine ((Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)).trans ?_
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact (hApplied _ fun W hW => hfin.mem_toFinset.1 hW).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · obtain ⟨s, hs⟩ : ∃ s : Finset (Set (Vec2 D.n ℝ)), ∀ W, W ∈ s ↔ Siegel2.F.Optimal2 D.X (coordForm θ) (isSpecialSet D M) V W ∧
        Siegel2.F.dim D.X (coordForm θ) W = Siegel2.F.dim D.X (adjugateTracePairing D Γ) W' :=
      ⟨hfin.toFinset.filter _, fun W => Finset.mem_filter.trans (and_congr_left' hfin.mem_toFinset)⟩
    choose Q cartanForm_map_one complement_mul_add theta_structure_properties using fun j : Fin (Siegel2.F.dim D.X (adjugateTracePairing D Γ) W' + 2) → κ => show ∃ Q, Q ≠ 0 ∧ CoordDual K.toSubfield
        (n₀ * (Fintype.card κ + 1) ^ (Fintype.card κ + 3) * ((Fintype.card κ + 1) * (1 * d₀) + 1)) Q ∧ ∀ τ ∈ W', eval (θ τ ∘ j) Q = 0 by
      choose! P p1 p2 hStep16 using fun W hW => (optimal_relations_and_special_bound f hModel hHomogSpan one_pos hζ hK' hCond hBPos hX (hO e he) a3 ((hs W).1 hW).1 ((hs W).1 hW).2).1 j
      choose! k k1_2 k2 using fun W hW => (p2 W hW).1
      refine ⟨∏ W ∈ s, P W, Finset.prod_ne_zero_iff.2 p1, ⟨⟨_, (Finset.sum_le_card_nsmul _ _ _ k1_2).trans (Nat.mul_le_mul_right _
        (hApplied s fun W hW => ((hs W).1 hW).1)), IsHomogeneous.prod s P k k2⟩,
        GrowthBounds.PrimeFiltrationFamily.coeff_prod_mem (K := K.toSubfield) s P fun W hW => (p2 W hW).2⟩, fun τ hτ => ?_⟩
      obtain ⟨W, h1, h2, h3⟩ := (hq W' hW').2 τ hτ
      rw [map_prod]
      exact Finset.prod_eq_zero ((hs W).2 ⟨h1, h3⟩) (hStep16 W ((hs W).2 ⟨h1, h3⟩) τ h2)
    refine ⟨_, ?_, subset_of_closed3 hW'.1.1, fun j => ⟨Q j, cartanForm_map_one j, complement_mul_add j, theta_structure_properties j⟩, fun Z hTraceBounds hMaximal => ?_⟩
    · obtain ⟨τ, hτ⟩ := hW'.1.2.1
      obtain ⟨W, h1, -, h3⟩ := (hq W' hW').2 τ hτ
      refine h3.ge.trans (dim_le_of_homogeneous_relations f hModel h1.1 fun j => ?_)
      obtain ⟨i, i', n, e⟩ := Fintype.exists_ne_map_eq_of_card_lt j (by rw [Fintype.card_fin]; omega)
      exact ⟨MvPolynomial.X i - MvPolynomial.X i', 1, sub_ne_zero.2 fun z => n (X_injective z),
        (isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ i'), fun τ _ => by simp [e]⟩
    rw [Comp2, hSubvarEq]
    refine ⟨⟨hW'.1, hTraceBounds⟩, fun Y' ⟨hYBase, y2⟩ le => by_contra fun z => ?_⟩
    have := dim_lt_of_ssubset c.cl f.hNSucc hno c.act c.finite_top hW'.1 hYBase ⟨le, z⟩
    obtain ⟨Y, y, rfl⟩ := exists_preimage_optimal c.cl f.hNSucc hno c.act c.finite_top hYBase
    have d1 := chains_eq_of_saturated c.cl f.hNSucc hno c.act c.finite_top ((c.cl W').1 hW'.1.1).2.le
    have hYSubset : Y ⊆ Siegel2.F.hom_isSaturated (fun γ : Γ => act2 γ.1) ⊤ Y := fun τ h => ⟨1, trivial, τ, h, (PrimeFiltrationFamily.arithmeticAction_one_apply τ).symm⟩
    have d2 := dim_saturation c.cl f.hNSucc hno c.act c.finite_top y
    rw [Siegel2.F.dim, chains_eq_of_saturated c.cl f.hNSucc hno c.act c.finite_top ((c.cl _).1 hYBase.1).2.le] at d2
    obtain ⟨ω', hOmegaSpec⟩ := hMaximal Y (hYSubset.trans y2) y
    exact ((congrArg sSup d1).trans_lt (this.trans_eq d2)).not_ge (dim_le_of_homogeneous_relations (w := Siegel2.F.dim D.X (adjugateTracePairing D Γ) W') f hModel y fun j =>
      let ⟨P, p0, ⟨⟨k, _, h⟩, _⟩, p⟩ := hOmegaSpec j; ⟨P, k, p0, h, p⟩)
  · obtain ⟨W, h1, -, h3⟩ := (hq W' hW').1
    obtain ⟨p, -, h4, N, h5, hLast⟩ := (optimal_relations_and_special_bound f hModel hHomogSpan one_pos hζ hK' hCond hBPos hX (hO 1 one_pos) hIndexCardLe h1 rfl).2
    obtain ⟨-, PP, c, -, re, hChartProp⟩ := hThirdCond
    refine ⟨_, saturation_eq_orbitSet Γ _ ▸ h3 _ h4, orbit_bound_of_canonical_heights lv map_arithmeticAction2 l re (fun P h => (hChartProp P h).1) hLast ?_⟩
    exact_mod_cast (bound_mul_sq_le_pow hBPos hK'.scaled_adjoint_product_nonneg (Nat.succ_pos _) hLeMul (by omega) hTagCapacity h5).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (pow_sixteen_mul_pow_five_le hSix (Nat.succ_pos _))) _)

end PureShimuraBounds2.F
