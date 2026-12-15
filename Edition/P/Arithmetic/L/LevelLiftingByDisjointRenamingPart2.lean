/- Reading edition
Combines independence and displacement estimates with a centered norm identity to select a
renaming whose box sum satisfies the next level bounds.
-/

import P.Arithmetic.B.BoundedFiberReductionStatements
import P.Auxiliary.P.PrimeClassSizesAndHeightBounds
import P.Auxiliary.F.FiltrationTruncationGeometry
import P.Auxiliary.F.FiltrationRelativeIntegralBounds
import P.Auxiliary.F.FiltrationBoxSumAndComposition

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.HasBoundedFibers.isWindowWeight.LevelStepLifting
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.HasBoundedFibers

theorem centered_box_centered3 {L : Type*} [CompleteValuedLattice L] (u v : Filtration2 L) : u.center2 ⊞₂ v.center2 = (u ⊞₂ v).center2 := by
  rw [Filtration2.center2, Filtration2.center2, Filtration2.center2, Filtration2.box_translate_left, MetricCone.box_comm, Filtration2.box_translate_left, MetricCone.box_comm,
    Filtration2.translate_translate, Filtration2.degree_box, neg_add_rev]

theorem dependsOn_finset_mono {Γ : Type} {E : SampleDomain → Γ} {J J' : Finset CoordSlot} (h : DependsOn E (J : Set CoordSlot))
    (hIndexJ : J ⊆ J') :
    DependsOn E (J' : Set CoordSlot) :=
  fun _ _ hx => h fun i hi => hx i (Finset.mem_coe.2 (hIndexJ (Finset.mem_coe.1 hi)))

theorem embedInterval {ι : Type} (W : Finset ι) (q : ι → Finset CoordSlot → Prop)
    (mono : ∀ i J J', J ⊆ J' → q i J → q i J') (h : ∀ i ∈ W, ∃ J, q i J) :
    ∃ N : Finset CoordSlot, ∀ i ∈ W, q i N := by
  classical
  induction W using Finset.induction_on with
  | empty => exact ⟨∅, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | @insert a s ha ih =>
    obtain ⟨N, hN⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨J, hIndexJ⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨N ∪ J, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact mono _ _ _ Finset.subset_union_right hIndexJ
    · exact mono _ _ _ Finset.subset_union_left (hN i hi)

theorem le_sqrt_two_mul_add_of_sq_eq2 {X r D δ : ℝ} (hXZero : 0 ≤ X) (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hD0 : 0 ≤ D)
    (hX2 : X ^ 2 = 4 * r ^ 2 - D ^ 2) (hD : Real.sqrt 2 * r - δ ≤ D) : X ≤ Real.sqrt 2 * r + δ := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsr : (Real.sqrt 2 * r) ^ 2 = 2 * r ^ 2 := by rw [mul_pow, hs]
  have hB : 0 ≤ Real.sqrt 2 * r + δ := by positivity
  have hsq : X ^ 2 ≤ (Real.sqrt 2 * r + δ) ^ 2 := by
    rcases le_total δ (Real.sqrt 2 * r) with hc | hc
    · have h2 : (Real.sqrt 2 * r - δ) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) hD 2
      nlinarith [sq_nonneg δ, mul_nonneg (mul_nonneg hs0 hr) hδ]
    · have hTwoPos : 2 * r ≤ Real.sqrt 2 * r + δ := by nlinarith [mul_nonneg (sub_nonneg.2 hs1) hr]
      have h4 : (2 * r) ^ 2 ≤ (Real.sqrt 2 * r + δ)     ^ 2 := pow_le_pow_left₀ (by positivity) hTwoPos 2
      nlinarith [sq_nonneg D]
  exact (pow_le_pow_iff_left₀ hXZero hB two_ne_zero).1 hsq

theorem norm_centered_box_smul_sq {A : ArithmeticModel} (g : finiteRenamingGroup) (y : A.M.F) :
    norm2 (y ⊞₂ g • y).center2 ^ 2 = 4 * norm2 y.center2 ^ 2 - dist y (g • y) ^ 2 := by
  have hm : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := A.mass
  have hnm : norm2 (g • y).center2 = norm2 y.center2 := MidpointSplitting.norm_truncation_modular_action g y
  have hSmulInvariant : (g • y).mean2 = y.mean2 := EquivariantModel.degree_actOn A.toEquivariantModel g y
  have e1 := MetricCone.normOf_box_sq y.center2 (g • y).center2
  have e2 := MetricCone.dist_sq_eq_norm_sq_sub_inner y.center2 (g • y).center2
  have hDistSqCentered : dist y (g • y) ^ 2 = dist y.center2 (g • y).center2 ^ 2 := by
    rw [Filtration2.dist_sq_eq_truncation_add_degree hm y (g • y), hSmulInvariant]; ring
  rw [← centered_box_centered3]
  rw [hnm] at e1 e2
  linarith

theorem level_step_of_indep_and_displacement (hR : DegreeTransferLaws) (hX : IndepRename) (hD : IndepDisplacement) (hF : DisjointMove) : LevelStepLifting2 := by
  classical
  have hT : HeightTransfer2 := hR.2.2.2.1
  have hLocAux : DegreeRenamingInvariance := hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro A d n S I y e m hSetAux hTranslate2 he hApply
  obtain ⟨truncatedSupportFiber, hIntAux, hD2⟩ := id hSetAux
  have hSmul : ∀ g : finiteRenamingGroup, S.ActiveKeysBounded (g • y) := fun g => by
    obtain ⟨a, b, c⟩ := hLocAux d y S.depth5 g truncatedSupportFiber hIntAux
    exact (show A.isFiniteBasic (g • y) ∧ LocalModels.IsIntegerStep (g • y) S.depth5 ∧ d.D (g • y) ≤
        S.Db from ⟨a, b, c.le.trans hD2⟩)
  have hStepError : 0 ≤ S.translateWitt := Real.sqrt_nonneg _
  have hMapEq : ∀ (P : Nat.Primes) (k : finiteRenamingGroup), A.restrictValue P (k • y) = k • A.restrictValue P y :=
      fun P k => A.reduce_action P k y
  obtain ⟨hBOne, hB1, h1⟩ := hTranslate2
  obtain ⟨N₀, hN₀⟩ := embedInterval S.W (fun P J => P ∉ hBOne → ∃ (Γ : Type) (E : SampleDomain → Γ) (w : (A.res P).M.F),
      DependsOn E (J : Set CoordSlot) ∧ Indep E (PrimeCoordinates.restrictTo I) ∧ (∀ h : finiteRenamingGroup, rename2 h E = E → h • w = w) ∧
      dist (A.restrictValue P y) w ≤ e)
    (fun P J J' hIndexJ hq hP => by
      obtain ⟨Γ, E, w, hE, hCommute13⟩ := hq hP
      exact ⟨Γ, E, w, dependsOn_finset_mono hE hIndexJ, hCommute13⟩)
    (fun P hP => by
      by_cases hBControl : P ∈ hBOne
      · exact ⟨∅, fun h => absurd hBControl h⟩
      · obtain ⟨Γ, E, w, hIndependence, hfix, hdist⟩ := h1 P hP hBControl
        obtain ⟨J, hIndexJ⟩ := hIndependence.1
        exact ⟨J, fun _ => ⟨Γ, E, w, hIndexJ, hIndependence, hfix, hdist⟩⟩)
  have hN : ∀ P ∈ S.W, P ∉ hBOne → ∃ (Γ : Type) (E : SampleDomain → Γ) (w : (A.res P).M.F),
      DependsOn E ((I ∪ N₀ : Finset CoordSlot) : Set CoordSlot) ∧ Indep E (PrimeCoordinates.restrictTo I) ∧
      (∀ h : finiteRenamingGroup, rename2 h E = E → h • w = w) ∧ dist (A.restrictValue P y) w ≤ e := fun P hP hBControl => by
    obtain ⟨Γ, E, w, hE, hCommute13⟩ := hN₀ P hP hBControl
    exact ⟨Γ, E, w, dependsOn_finset_mono hE Finset.subset_union_right, hCommute13⟩
  obtain ⟨g, K', hK', hRenaming⟩ := PrimeCoordinates.exists_involutive_swap_disjoint ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
  have hIDisjointUnion : Disjoint I ((I ∪ N₀) \ I ∪ K') := Finset.disjoint_left.2 fun x hxI hx => by
    rcases Finset.mem_union.1 hx with h | h
    · exact (Finset.mem_sdiff.1 h).2 hxI
    · exact Finset.disjoint_left.1 hK' h (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
  have hKDisjointDiff : Disjoint K' ((I ∪ N₀) \ I) :=
    Finset.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 hK' hx (Finset.mem_union_left _ hx')
  have hSubset5 : I ∪ N₀ ⊆ I ∪ ((I ∪ N₀) \ I) := fun x hx => by
    simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
  have incidentLineFiber : IsRenamingAwayFrom I g := by
    unfold IsRenamingAwayFrom; exact ⟨(I ∪ N₀) \ I ∪ K', hIDisjointUnion, (PrimeCoordinates.isInvolutiveSwap.renaming hRenaming).1⟩
  obtain ⟨g', N', hNN', hIdentity, hDist8⟩ := hF y truncatedSupportFiber (I ∪ N₀)
  obtain ⟨hInitialBound3, hProbBound, h3⟩ := hT S y (g' • y) hSetAux (hSmul g')
  obtain ⟨P, hPBound2, hBControl⟩ : ∃ P ∈ S.W, P ∉ hBOne ∪ hInitialBound3 := by
    by_contra hno
    push_neg at hno
    have hc1 := Finset.card_le_card (show S.W ⊆ hBOne ∪ hInitialBound3 from fun P hP => hno P hP)
    have hcBound3 := Finset.card_union_le hBOne hInitialBound3
    have hc : (S.W.card : ℝ) ≤ hBOne.card + hInitialBound3.card := by exact_mod_cast hc1.trans hcBound3
    have h0 : (0 : ℝ) ≤ hInitialBound3.card := Nat.cast_nonneg _
    linarith
  rw [Finset.mem_union, not_or] at hBControl
  obtain ⟨Γ, E, w, hEBound2, hIndependence, hfix, hdist⟩ := hN P hPBound2 hBControl.1
  obtain ⟨-, -, hThree2, -⟩ := h3 P hPBound2 hBControl.2
  rw [hMapEq P g'] at hThree2
  have hNondegenerate5 := hX E I ((I ∪ N₀) \ I) K' g hIDisjointUnion hKDisjointDiff (dependsOn_finset_mono hEBound2 hSubset5) hRenaming hIndependence
  have hIndep21 : Indep (rename2 g' E) E := PrimeCoordinates.indep_of_disjoint_supports (hDist8 E hEBound2) hEBound2 hNN'.symm
  have heq := hD E w g g' hfix hNondegenerate5.1 hIndep21
  have hlip : dist (A.restrictValue P y) (A.restrictValue P (g • y)) ≤ dist y (g • y) := by
    simpa using (A.lipschitz_reduce P).dist_le_mul y (g • y)
  rw [hMapEq P g] at hlip
  have a1 := dist_triangle4 w (A.restrictValue P y) (g • A.restrictValue P y) (g • w)
  have a2 := dist_triangle4 (A.restrictValue P y) w (g' • w) (g' • A.restrictValue P y)
  have b1 := _root_.dist_smul g (A.restrictValue P y) w
  have b2 := _root_.dist_smul g' w (A.restrictValue P y)
  have first_index_card_le_two_pow_T := dist_comm w (A.restrictValue P y)
  have hd' : Real.sqrt 2 * norm2 y.center2 ≤ dist y (g' • y) := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hB : 0 ≤ Real.sqrt 2 * norm2 y.center2 := mul_nonneg (Real.sqrt_nonneg _) (MetricCone.normOf_nonneg _)
    refine (pow_le_pow_iff_left₀ hB dist_nonneg two_ne_zero).1 ?_
    rw [hIdentity, mul_pow, hs]
  have hchain : Real.sqrt 2 * norm2 y.center2 - (4 * e + S.translateWitt) ≤ dist y (g • y) := by linarith
  have hnorm : norm2 (y ⊞₂ g • y).center2 ≤ Real.sqrt 2 * norm2 y.center2 + (4 * e + S.translateWitt) :=
    le_sqrt_two_mul_add_of_sq_eq2 (MetricCone.normOf_nonneg _) (MetricCone.normOf_nonneg _) (by linarith) dist_nonneg
        (norm_centered_box_smul_sq g y) hchain
  obtain ⟨hMonoParams, hTwoLe, h2⟩ := hT S y (g • y) hSetAux (hSmul g)
  refine ⟨g, incidentLineFiber, hnorm, ?_⟩
  unfold HasIndependentInvariantApprox FrobeniusData.ForMostGoodPrimes
  refine ⟨hBOne ∪ hMonoParams, ?_, fun Q hQ hQRelation => ?_⟩
  · have hc := Finset.card_union_le hBOne hMonoParams
    have hc' : ((hBOne ∪ hMonoParams).card : ℝ) ≤ hBOne.card + hMonoParams.card := by exact_mod_cast hc
    linarith
  · rw [Finset.mem_union, not_or] at hQRelation
    obtain ⟨Γ, E, w, hEBound2, hIndependence, hfix, hdist⟩ := hN Q hQ hQRelation.1
    obtain ⟨-, h2b, -, -⟩ := h2 Q hQ hQRelation.2
    rw [hMapEq Q g] at h2b
    have hNondegenerate5 := hX E I ((I ∪ N₀) \ I) K' g hIDisjointUnion hKDisjointDiff (dependsOn_finset_mono hEBound2 hSubset5) hRenaming hIndependence
    refine ⟨Γ × Γ, PrimeCoordinates.pair2 (rename2 g E) E, w ⊞₂ g • w, hNondegenerate5.2, fun h hh => ?_, ?_⟩
    · have hA : rename2 h (rename2 g E) = rename2 g E := congrArg (fun F : SampleDomain → Γ × Γ => fun ω => (F ω).1) hh
      have hB : rename2 h E = E := congrArg (fun F : SampleDomain → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h hB
      have hFixSmul : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) (by
          show rename2 g⁻¹ (rename2 h (rename2 g E)) = E
          rw [hA]; exact funext fun ω => congrArg E (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • (w ⊞₂ g • w) = h • w ⊞₂ h • (g • w) := EquivariantModel.actOn_add (A.res Q) h w (g • w)
        _ = w ⊞₂ g • w := by rw [hw, hFixSmul]
    · have hAddDistBound := MetricCone.dist_box_eq_of_compatible (A.restrictValue Q y) (g • A.restrictValue Q y) w (g • w)
      have b1 := _root_.dist_smul g (A.restrictValue Q y) w
      have hDistTriangle := dist_triangle (A.restrictValue Q (y ⊞₂ g • y)) (A.restrictValue Q y ⊞₂ g • A.restrictValue Q y) (w ⊞₂ g • w)
      linarith

theorem level_step_lifting_reduction : LevelStepLiftingReduction := fun _ _ hR hX hD hF => level_step_of_indep_and_displacement hR hX hD hF

end ArithmeticCore.E.HasBoundedFibers.isWindowWeight.LevelStepLifting
