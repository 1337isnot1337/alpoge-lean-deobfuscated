/- Reading edition
Combines projective models, homogeneous cuts, and bounded logarithmic form reconstruction
to transfer a polynomial image height estimate to abelian varieties.
-/

import P.AdditionalResults.D.DiscriminantAdjustedDivisorHeightBounds
import P.AdditionalResults.C.CodimensionTwoHeightTransfer

namespace AbelianSetting2

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial ArithmeticResults.LogCotangent2
  ArithmeticCore.V.Vojta

open AbelianHeightBoundTransfer HomogeneousGenericPoints CodimensionTwoHeightTransfer DivisorHeightBoundTransfer BoundedLogFormModels in
theorem polynomial_image_bound_of_log_bound : PolynomialImageHeightTransfer := by
  intro hProjModel cut presentation hClosedLocus hIdentityEq hCenterEquiv2 G G' hBound resize hSharpIneq g K _ θ A r c hc n' σ e hn' hσ hLeS
    W hW hRangeSub7 hExtendIrred
  obtain ⟨n, ρ, ω, G₁, f, _, _, _, _, _, hρ, span, closed, hΛ, hDeg, _, _, hf⟩ :=
    exists_bounded_log_form_model hProjModel presentation hClosedLocus resize hc
  have hirr := irreducible_zero_locus_empty hClosedLocus hρ hΛ hf
  obtain ⟨slashFactor, _, _, o, ξ, hXiBase, hXiSpan, hadj, hξ⟩ := exists_limit_of_approx (E := Algebraic2) hρ hirr
  have hHomogEval : ∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → Algebraic2, IsNonzeroCommonZero ρ y → aeval y q = 0) :=
    fun q m hq => generic_aeval_zero_iff_vanishes hρ hirr hXiBase hξ hq
  have hgen := isGenericPoint_of_homogeneous_vanishing (ω := ω) hρ hΛ hXiBase hXiSpan hadj hHomogEval
  have hResult := exists_coordinates_iff_common_zero hρ hΛ hf
  have hSigmaHalf : Homogeneous2 σ := fun i => ⟨e, hσ i⟩
  have hSigma : ∃ i, aeval ξ (σ i) ≠ 0 := by
    by_contra hno
    push_neg at hno
    have hUnivSub : Set.univ ⊆ W := (hClosedLocus K A r c).2 _ W isClosed_univ hW fun P _ => by
      obtain ⟨y, hy⟩ := exists_chart_coordinates3 hf P
      exact hRangeSub7 P y hy fun i => (hHomogEval (σ i) e (hσ i)).1 (hno i) y ((hResult y).1 ⟨P, hy⟩)
    obtain ⟨Y', -, -, hY', -⟩ := hExtendIrred Set.univ hUnivSub isClosed_univ (is_irreducible_univ A)
    exact hY'.2 (Set.subset_univ _)
  have hIdentity := hIdentityEq K r (Fin n) ρ hρ ω G₁ span closed slashFactor o ξ hgen hΛ (Fin n') σ hSigmaHalf hSigma
  have hBaseLocus : ω.BaseLocusCodimensionAtLeastTwo slashFactor σ := fun L _ _ b x hx hSigmaX =>
    trdeg_adjoin_add_two_le_trdeg (E := Algebraic2) hρ hirr hXiSpan hξ hHomogEval σ hSigmaHalf
      (fun S hS hInvLe hSigmaAux => exists_larger_admissible_scale cut hClosedLocus hρ hΛ hf σ hW hRangeSub7 hExtendIrred S hS hInvLe hSigmaAux) L b x hx.2.1 hx.2.2 hSigmaX
  have hCenter := hCenterEquiv2 K r (Fin n) ρ hρ ω G₁ span closed slashFactor o ξ hgen hΛ
  have hcard : Fintype.card (Fin n') ≤ G g := by
    rw [Fintype.card_fin]
    exact hn'.trans (hBound.1.lowerTail g).le
  obtain ⟨q, m, hq3, hq, hqSpec, h⟩ := hSharpIneq (G g) K θ r (Fin n) ρ hρ ω G₁ span closed hDeg slashFactor o ξ hgen hCenter (Fin n')
    σ e hσ hcard (fun i => sized_mono (hBound.1.lowerTail g).le (hLeS i)) hBaseLocus hIdentity
  refine ⟨q, m, sized_mono (comp_self_le_of_iteratedLift hBound g) hq3, hq, ?_, fun F _ hInst P z hz => ?_⟩
  · by_contra hno
    push_neg at hno
    exact hqSpec ((hHomogEval q m hq).2 fun y hy => by obtain ⟨P, hP⟩ := (hResult y).2 hy; exact hno P y hP)
  letI : Algebra K F := (IntermediateField.inclusion hInst).toRingHom.toAlgebra
  haveI : IsScalarTower K F Algebraic2 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F Algebraic2 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F Algebraic2 z (f (.ofMul P)) ((hf P _).2 hz) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨comapAdditiveEquiv f H, ?_, fun b hb' y hy => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [mem_pulled_back_subgroup_iff, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · have hPb := hb _ ((mem_pulled_back_subgroup_iff f H b).1 hb')
      rw [← map_add, ← ofMul_mul] at hPb
      exact (aeval_rep_eq_zero_iff_of_isHomogeneous5 ((hf _ _).2 hy) hq).1 (hPb ())
  · rw [boundaryCount_eq_zero_of_empty_boundary hΛ, mul_zero, add_zero] at hz'
    exact .inr (shifted_height_bound_of_iteratedLift hBound (logHeight_nonneg z) (one_le_one_add_log_abs_discr F) hz')

end AbelianSetting2
