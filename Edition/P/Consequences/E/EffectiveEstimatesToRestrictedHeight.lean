/- Reading edition
Combines growth control, box estimates, regularity under specialization and tangent minor
height bounds to derive the restricted height bound.
-/

module
public import P.Consequences.U.UniformProjectiveHeightHypotheses
public import P.Consequences.C.CotangentGeneratorsOnRationalCharts
public import P.Consequences.I.InvolutiveDerivativeKernelClosure
public import P.Consequences.N.NonexceptionalRegularSubsystem
public import P.Consequences.N.NonvanishingUnderSpecialisation
public import P.Consequences.H.HeightOfRegularIsolatedSolutions
public import P.Consequences.E.ExplicitBoxEstimateGrowthBounds
public import P.Consequences.F.FormalLiftsOfRegularPolynomialSystems
public import P.Consequences.T.TangentSystemsFromRegularPowerSeries
public import P.Consequences.B.BoundedInitialRegularChart
public import P.Consequences.S.SimpleRootPowerSeriesRigidity
public import P.Consequences.E.EvaluationAfterParameterSpecialization
public import P.Consequences.H.HeightLeftTailScalingInvariance
public import P.Consequences.N.NonzeroMinorOfSpanningRows
public import P.Consequences.I.IteratedGrowthBoundsForElimination
public import P.Consequences.D.DiscriminantHeightBoundFromTangentMinors
public import P.Consequences.H.HeightLeftTailFromInvolutiveKernel
import P.AdditionalResults.H.HomogeneousPolynomialEvaluationScaling
import P.Vojta.P.PolynomialCoefficientNormEstimates
import P.Consequences.B.BoundedCotangentDataProperties
import P.Vojta.A.ArithmeticAndEvaluationBoundProjections

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

section Helpers

private theorem le_iterate_elimination_step2 (w : ℕ → ℕ) (j m : ℕ) : m ≤ (Vojta.eliminationStep w)^[j] m :=
  Function.id_le_iterate_of_id_le (fun m => le_max_left m _) j m

end Helpers

theorem restricted_height_bound_of_estimates : EffectiveEstimatesToHeightBound := by
  classical
  intro G G' hTorusMulJ hEstimates hELe hFApplied g k _ _ θ r index _ ρ deg hhom ω hω hD F _ _ _ z hz hRhoBound hns
  have hEffective : ArithmeticCore.V.Vojta.Good G := hTorusMulJ.1
  have hL : ArithmeticCore.V.Vojta.Size2.BoxEstimates G := hEstimates G fun _ => le_rfl
  have hNorm := hL.norm
  have hBound := hL.simple_root_condition
  have hdisc : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by linarith [log_abs_discr_nonneg15 F]
  obtain ⟨o, ho⟩ : ∃ o, z o ≠ 0 := by simpa [Function.ne_iff] using hz
  set c : F := (z o)⁻¹ with hc
  have hc0 : c ≠ 0 := inv_ne_zero ho
  set z' : Fin (r + 1) → F := c • z with hz'
  have hzOne : z' o = 1 := by simp [hz', hc, ho]
  have hHeightEq : logHeight z = logHeight z' := (logHeight_smul_eq_logHeight z hc0).symm
  have hRootRel : ∀ i, aeval z' (ρ i) = 0 := by
    intro i
    have h := (hhom i).aeval_const_mul c z
    rw [hRhoBound i, mul_zero] at h
    rw [← h]
    congr 1
  have hNotDegenerate : ¬ ω.HasFullRankDifferentialModel fun l => algebraMap F (AlgebraicClosure F) (z' l) := by
    intro hs
    apply hns
    have hc' : algebraMap F (AlgebraicClosure F) c ≠ 0 := (map_ne_zero _).mpr hc0
    rw [← has_full_rank_differential_model_smul_iff ω _ hc']
    convert hs using 1
    funext l
    simp [hz']
  obtain ⟨ρ₀, P, hRho0, hB₀, hPAux, hPBound, hP⟩ := exists_bounded_initial_regular_system hD F z' o hzOne
  set x : Option (Fin (r + 1)) → F := fun i => i.elim (algebraMap k F θ) z'
  set T₀ : Finset (Option (Fin (r + 1))) :=
    (Finset.univ.erase o).map ⟨some, Option.some_injective _⟩ with hT₀
  have hNoneNotMem : none ∉ T₀ := by simp [hT₀]
  have hSomeNotMem : some o ∉ T₀ := by simp [hT₀]
  have hCardLe : T₀.card ≤ r := by simp [hT₀, Finset.card_erase_of_mem]
  obtain ⟨j, T, residueMap, hj, hSubset, hxs, hbs, hExtra, hex⟩ :=
    Vojta.exists_nonexceptional_regular_system hRho0 (fun i _ => hB₀ i) (Vojta.combinedBoxGrowthBound G)
  set m := (Vojta.eliminationStep (Vojta.combinedBoxGrowthBound G))^[j] (Vojta.squareOfSizeAddTwo g)
  have hRLeG : r + 1 ≤ g := hD.r_succ_le_size
  have hBoxLe : Vojta.squareOfSizeAddTwo g ≤ m := le_iterate_elimination_step2 _ _ _
  have hg2 : g + 2 ≤ m := le_trans (by unfold Vojta.squareOfSizeAddTwo; nlinarith) hBoxLe
  have hgm : g ≤ m := by omega
  have hcard : Fintype.card (Option (Fin (r + 1))) ≤ m := by simp; omega
  obtain ⟨hN1, hN2⟩ := iterated_elimination_le_lifted_growth hTorusMulJ g (finrank ℚ F) j (by omega)
  have hNotMemT : ∀ i, i ∉ T₀ → i ∉ T := fun i hi h => hi (hSubset h)
  have hNotDep : ¬ ArithmeticCore.V.Vojta.Exceptional2 (G (Vojta.boxParameterBound G m)) fun t : T => x t :=
    fun h => hex (h.mono (by unfold Vojta.combinedBoxGrowthBound; omega))
  have hNotDepMax :
      ¬ ArithmeticCore.V.Vojta.Exceptional2 (G (max (Vojta.shiftedPowerTower m) (G (Vojta.shiftedPowerTower m)))) fun t : T => x t :=
    fun h => hex (h.mono (by unfold Vojta.combinedBoxGrowthBound; omega))
  rw [hHeightEq]
  rcases T.eq_empty_or_nonempty with hT | hT
  ·
    subst hT
    have hiso := Vojta.logHeight_le_of_regular_system_empty hBound hxs
      (fun i => hbs i (Finset.notMem_empty i)) hcard
    have hsub : logHeight z' ≤ logHeight x := logHeight_comp_le some x
    have hCardBound : Fintype.card (Option (Fin (r + 1))) * G m * finrank ℚ F ≤
        ArithmeticCore.V.Vojta.growthValue G' g (finrank ℚ F) := by
      refine le_trans ?_ hN2
      simp only [Fintype.card_option, Fintype.card_fin]
      gcongr
      omega
    calc logHeight z' ≤ logHeight x := hsub
      _ ≤ (Fintype.card (Option (Fin (r + 1))) * G m : ℕ) * (finrank ℚ F : ℝ) := hiso
      _ ≤ (ArithmeticCore.V.Vojta.growthValue G' g (finrank ℚ F) : ℝ) := by exact_mod_cast hCardBound
      _ ≤ _ := le_mul_of_one_le_right (Nat.cast_nonneg _) hdisc
  obtain ⟨w, hw0, hwSpec, hw⟩ := exists_formal_lift_of_regular_system T residueMap x hxs
  have hwNone : w none = algebraMap F (MvPowerSeries T F) (x none) := by
    have h := eq_constant_of_simple_root (P.map (algebraMap ℤ F)) (w none) ?_ ?_
    · rwa [hw0] at h
    · have h0 := hw none (hNotMemT none hNoneNotMem)
      rw [hExtra none hNoneNotMem, hPBound, ← Polynomial.aeval_algHom_apply, aeval_X] at h0
      rw [Polynomial.aeval_map_algebraMap]
      exact h0
    · have key : (P.map (algebraMap ℤ F)).derivative.eval (algebraMap k F θ) =
          algebraMap k F ((P.map (Int.castRingHom k)).derivative.eval θ) := by
        rw [Polynomial.derivative_map, Polynomial.derivative_map, Polynomial.eval_map,
          Polynomial.eval_map, Polynomial.hom_eval₂]
        congr 1
        exact RingHom.ext_int _ _
      rw [hw0]
      exact key ▸ (map_ne_zero _).mpr hP
  have hwo : w (some o) = 1 := by
    have h0 := hw (some o) (hNotMemT _ hSomeNotMem)
    rw [hExtra _ hSomeNotMem, hPAux, map_sub, aeval_X, map_one, sub_eq_zero] at h0
    exact h0
  obtain ⟨hspec, hTranscend, hind⟩ := formal_lift_specialises_and_independent T residueMap x w hw0 hwSpec hw
  have hMapNone : algebraMap _ (FractionRing (MvPowerSeries T F)) (w none) =
      algebraMap k (FractionRing (MvPowerSeries T F)) θ := by
    rw [hwNone]
    change algebraMap _ _ (algebraMap F _ (algebraMap k F θ)) = _
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have : CharZero (FractionRing (MvPowerSeries T F)) :=
    charZero_of_injective_algebraMap (algebraMap F (FractionRing (MvPowerSeries T F))).injective
  have hnew : ∀ h : MvPolynomial (Option (Fin (r + 1))) ℤ,
      ArithmeticCore.V.Vojta.Bounded2 (Vojta.shiftedPowerTower m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
      aeval x h ≠ 0 := by
    intro h hh hInter
    refine Vojta.aeval_ne_zero_of_specialises hNorm hBound hELe hxs
      (fun i hi => (hbs i hi).mono (Vojta.le_shifted_power_tower m)) (hcard.trans (Vojta.le_shifted_power_tower m)) _
      hspec ?_ ?_ hNotDepMax h hh ?_
    · convert hTranscend <;> exact Subsingleton.elim _ _
    · convert hind; exact Subsingleton.elim _ _
    · convert hInter <;> exact Subsingleton.elim _ _
  have hgen : ∀ i, algebraMap _ (FractionRing (MvPowerSeries T F)) (w i) ∈
      IntermediateField.adjoin k
        (Set.range fun l => algebraMap _ (FractionRing (MvPowerSeries T F)) (w (some l))) := by
    rintro (_ | l)
    · rw [hMapNone]
      exact IntermediateField.algebraMap_mem _ _
    · exact IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
  obtain ⟨Z, e, ν, hZSpec, hEquiv, hNuSpec⟩ :=
    exists_tangent_system_of_series (k := k) T residueMap x hxs w hw0 hwSpec hw some o hwo hgen
  have hZRoot : ∀ i, aeval Z.ξ (ρ i) = 0 := by
    intro i
    obtain ⟨q, hq, hqMem⟩ := hD.exists_bounded_specialisation_eq_rho i
    have hx0 : aeval x q = 0 := by
      rw [aeval_eq_aeval_specialise θ q x rfl, hqMem]
      exact hRootRel i
    have hqVanish : aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) q = 0 := by
      by_contra hInter
      exact hnew q (hq.mono (hgm.trans (Vojta.le_shifted_power_tower m))) hInter hx0
    apply (map_eq_zero_iff e (RingHom.injective e.toRingHom)).mp
    calc e (aeval Z.ξ (ρ i))
        = aeval (fun l => algebraMap _ (FractionRing (MvPowerSeries T F)) (w (some l)))
            (specialise2 θ q) := by
          rw [comp_aeval_apply, hqMem]
          exact congrArg (fun y => aeval y (ρ i)) (funext hEquiv)
      _ = 0 := by
          refine (aeval_eq_aeval_specialise θ q
            (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) hMapNone).symm.trans ?_
          convert hqVanish <;> exact Subsingleton.elim _ _
  obtain ⟨-, hZProp, -⟩ := cotangent_generator_properties k r index ρ deg hhom ω Z hZRoot
  obtain ⟨I₀, hI₀⟩ := exists_det_ne_zero_of_span_eq_top _ hZProp
  by_cases halg : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I =>
      Z.selectedRowDet (fun a i => Z.tripleForm ω a (Z.D i)) I / Z.selectedRowDet (fun a i => Z.tripleForm ω a (Z.D i)) I₀))
      (Z.ξ l)
  · have h1 := height_le_boundary_of_tangent_minors hEffective hL hFApplied hhom ω hD z' o hzOne T residueMap x hxs m
      hbs hcard hgm some none (fun _ => rfl) rfl Option.eq_none_or_eq_some w hw0 hwSpec hw hwNone Z e ν
      hZSpec hEquiv hNuSpec hZRoot I₀ hI₀ hnew halg hNotDep
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    exact_mod_cast hN1
  · exact absurd (heightLeftTail_of_involutive_kernel involutive_kernel_closure hhom ω hω hD z' o hzOne T residueMap x
      hxs m hbs hcard hgm some none (fun _ => rfl) rfl Option.eq_none_or_eq_some w hw0 hwSpec hw hwNone
      Z e ν hZSpec hEquiv hNuSpec hZRoot I₀ hI₀ hnew halg) hNotDegenerate

end ArithmeticResults.GeneratedCotangent2
