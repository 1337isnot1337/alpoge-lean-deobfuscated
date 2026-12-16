/- Reading edition
Characterizes membership of a rational vector in the subalgebra attached to the partner of
a point of the domain, under hypotheses on the underlying data whose definitions are
external.
-/

import P.PureShimura.G.GaloisCorrespondenceAxiomsAndReductions
import P.PureShimura.R.RationalSubspaceRealSpans
import P.PureShimura.A.ArithmeticActionsOnLieDomains

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LinearGroup.CoordinateAgreement
open Matrix Module PureShimura2.L PureShimura2.Datum2
open Siegel2 (NonzeroScalarProportional)

variable {D : Datum2} {y : Vec2 D.n ℝ}

theorem mem_partner_subalgebra_iff (h : y ∈ D.X) {a : Vec2 D.n ℚ} : a ∈ D.lieCenter (D.partner y) ↔ IsKilledByAd D y a := by
  refine ⟨fun e => mem_realSpan_centralizer_iff.1 (cast_mem_realSpan e) y (admissible_minimal_subspace h).2.2, fun e => mem_centralizer_iff2.2 fun x hx => ?_⟩
  have s : D.Sub (LinearMap.ker (ad D.L ℚ a).mulVecLin) := fun z (b : ad D.L ℚ a *ᵥ z = 0) w (c : ad D.L ℚ a *ᵥ w = 0) =>
    show ad D.L ℚ a *ᵥ ad D.L ℚ z *ᵥ w = 0 by rw [base_scale_input, b, c, ad_zero, zero_mulVec, mulVec_zero, add_zero]
  have m : y ∈ project2 (LinearMap.ker (ad D.L ℚ a).mulVecLin) := mem_real_span_iff_rho_add_central.2 fun φ => show ad D.L ℚ a *ᵥ (φ ∘ y) = 0 by
    rw [ad_mul_vec_antisymm, ← functional_comp_ad_mulVec, show ad D.L ℝ y *ᵥ countable_algebraicClosure_rat a = 0 from e, neg_eq_zero]
    exact funext fun _ => φ.map_zero
  have l : D.partner y ≤ LinearMap.ker (ad D.L ℚ a).mulVecLin := sInf_le ⟨s, m⟩
  rw [ad_mul_vec_antisymm, show ad D.L ℚ a *ᵥ x = 0 from l hx, neg_zero]

theorem all_statements_of_orthogonal_to_both (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (minLie : F.MinimalLieDomainProperties) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) : StepDescentProperty := by
  refine fun D => ⟨fun U t y x hxSpec le ne hx p => lt_of_le_of_ne (sInf_le ⟨(admissible_minimal_subspace hxSpec.1.1).2.1, ?_⟩) fun e => ne ?_,
    fun y hy => ⟨?_, fun N ⟨U, a, b, d⟩ => ⟨fun γ hγ => ?_, U, a, ?_, d⟩⟩⟩
  · exact sub_add_cancel x y ▸ add_mem (realSpan_le_realSpan_iff.2 le hx.2) (admissible_minimal_subspace hxSpec.1.1).2.2
  · have c := mem_centralizer_iff2.1 ((mem_partner_subalgebra_iff hx.1).2 (p.2 _ p.1 (ad_mulVec_self _)))
    have k : ∀ w ∈ project2 U, ad D.L ℝ x *ᵥ w ∈ (⊥ : Submodule ℝ (Vec2 D.n ℝ)) :=
      ad_mulVec_mem_of_generators fun a ha => p.2 a ha (c a (e.ge (le ha)))
    refine le_bot_iff.1 ((((minLie D U y).2 hxSpec).1 x hx).2 ⊥ (PrimeFiltrationFamily.bot_compatible hx.1).2.1 fun w hw => ?_)
    have := ad_sq_on_pp_eq_neg hx.1 hw.2
    rw [(Submodule.mem_bot ℝ).1 (k w hw.1), mulVec_zero, eq_comm, neg_eq_zero] at this
    exact this ▸ zero_mem _
  · obtain ⟨N, d⟩ := (overflow_le_bucket_capacity D _ y (compatible_of_admissible (admissible_minimal_subspace hy))).1
    exact ⟨N, _, admissible_minimal_subspace hy, (admissible_minimal_subspace hy).2.1, d⟩
  · have hGammaProp := (((lv D 3).1 γ).1 hγ).1
    have is := (lv D 3).2 γ hGammaProp
    obtain ⟨c1, -, -, c2, -⟩ := map_arithmeticAction2 D D _ U y is (compatible_of_admissible a)
    rw [PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast] at c1 c2
    refine ⟨_, ⟨c1.1, c1.2.1, PrimeFiltrationFamily.arithmetic_action_mem_mapped_span a.2.2⟩, ?_, PrimeFiltrationFamily.projection_level_map_aut hGammaProp d⟩
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    refine c2.ge ⟨_, b z hz w hw, ?_⟩
    simp only [mulVecLin_apply]
    rw [mulVec_mulVec, is.2.2.1, mulVec_mulVec]
  · have l : D.partner y ≤ U := sInf_le a.2
    have e : project2 U ⊓ D.pp y = project2 (D.partner y) ⊓ D.pp y := by
      refine le_antisymm (fun w hw => ⟨?_, hw.2⟩) (inf_le_inf_right _ (realSpan_le_realSpan_iff.2 l))
      have := bracket_mem_of_generators (L := D.L) (W := project2 (D.partner y)) (fun z hz w hw => cast_mem_realSpan (b z hz w hw)) y a.2.2 _
        (ad_mulVec_mem_of_generators (compatible_of_admissible a).2.2 w hw.1)
      rw [ad_sq_on_pp_eq_neg hy hw.2] at this
      exact neg_mem_iff.1 this
    rw [sd, hFinMod, hFinMod, e]

theorem ratio_eq_of_proportional2 {κ : Type} {a b : κ → ℂ} (h : NonzeroScalarProportional a b) (i j : κ) : b i / b j = a i / a j := by
  obtain ⟨s, s0, rfl⟩ := h
  exact mul_div_mul_left _ _ s0

theorem zilber_pink_of_orthogonal_to_both (f1 : ThetaMatrixArithmetic.pairedRowProduct) : ValuationMatrixBounds := by
  classical
  intro D C k y ⟨hy, hBase, hζ, hr⟩
  have B := (C.base 3 three_pos dvd_rfl).1
  have one : ∀ x ∈ D.X, ∀ γ ∈ D.level2 3, C.GaloisCompatibleData (RingEquiv.refl ℂ) x (act2 γ x) fun _ => γ.1 := fun x hx γ hγ =>
    (C.one x hx _ _).2 ⟨γ, hγ, rfl, fun N _ i j => by rw [sub_self]; exact dvd_zero _⟩
  have hGaloisInv : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∀ x x' v, C.GaloisCompatibleData σ x x' v → NonzeroScalarProportional (fun i => σ (C.θ 3 x i)) (C.θ 3 x') :=
    fun σ h x x' v m => ((C.ex 3 σ three_pos dvd_rfl (h _ hζ)).2 x x' v m (C.wf _ _ _ _ m).2.2.1).2.2
  refine ⟨fun γ hγ => ?_, fun σ h => ?_, fun x S H => ?_⟩
  · have m := (C.wf _ _ _ _ (one y hy γ hγ)).2.1
    exact ⟨m, hBase, hζ, fun i j => ratio_eq_of_proportional2 ((B.sep y hy _ m).2 ⟨γ, hγ, rfl⟩) i j ▸ hr i j⟩
  · obtain ⟨y', u, m, -⟩ := (C.ex 3 σ three_pos dvd_rfl (h _ hζ)).1 y hy
    have m' := (C.wf _ _ _ _ m).2.1
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (B.model.ne y' m')
    have e : ∀ i, C.θ 3 y' i / C.θ 3 y' j = C.θ 3 y i / C.θ 3 y j := fun i =>
      (ratio_eq_of_proportional2 (hGaloisInv σ h _ _ _ m) i j).trans ((map_div₀ σ _ _).symm.trans (h _ (hr i j)))
    replace hj : C.θ 3 y' j ≠ 0 := hj
    have hThetaNeZero : C.θ 3 y j ≠ 0 := fun z => by
      have := e j
      rw [div_self hj, z, div_zero] at this
      exact one_ne_zero this
    obtain ⟨γ, hγ, e'⟩ := (B.sep y' m' y hy).1 ⟨C.θ 3 y j / C.θ 3 y' j, div_ne_zero hThetaNeZero hj, funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, e, div_mul_cancel₀ _ hThetaNeZero]⟩
    have := C.mul _ _ _ _ _ _ _ m (one y' m' γ hγ)
    rw [← e'] at this
    exact ⟨_, this⟩
  · obtain ⟨_, -, _, m⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
    obtain ⟨k₁, a1, a2, a3, hRatio⟩ := f1 k (Fin (C.r 3) × Fin (C.r 3)) (fun p => C.θ 3 x p.1 / C.θ 3 x p.2)
      (S.image fun z p => C.θ 3 z p.1 / C.θ 3 z p.2) fun σ hσ => by
        obtain ⟨x', hS, v, m⟩ := H σ hσ
        exact Finset.mem_image.2 ⟨x', hS, funext fun p => (ratio_eq_of_proportional2 (hGaloisInv σ hσ _ _ _ m) _ _).trans (map_div₀ σ _ _).symm⟩
    exact ⟨k₁, ⟨(C.wf _ _ _ _ m).1, a1, a2 hζ, fun i j => hRatio (i, j)⟩, a3.trans (Nat.mul_le_mul_left _ Finset.card_image_le)⟩

end PureShimura2.LinearGroup.CoordinateAgreement
