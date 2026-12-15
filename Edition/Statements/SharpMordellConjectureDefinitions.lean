/- Reading edition
Compare the public definitions with their counterparts in the proof library for Sharp
Mordell Conjecture.
-/

import Statements.SharpMordellConjecture
import P.Curves.C.ConductorHeightBoundStatement
import P.Curves.U.UniformCurveBoundsFromHeightInputs
import P.Curves.A.AckermannExplicitBoundBattery

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace SharpMordellBridge

theorem definitions_eq :
    @_root_.SharpMordellConjecture.Arithmetic.VojtaInequality.EffectiveForm.jump = @_root_.ArithmeticCore.V.Vojta.jump2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.diffHeight = @_root_.ArithmeticCore.MilnorWood2.diffHeight2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsDisc = @_root_.ArithmeticCore.MilnorWood2.IsSmoothFormDisk ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.HeightLe = @_root_.ArithmeticCore.MilnorWood2.ArithmeticHeightBound ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsPluriform = @_root_.ArithmeticCore.MilnorWood2.IsPluriform2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsIntegralForm = @_root_.ArithmeticCore.MilnorWood2.IsIntegralForm2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.HasUnitMass = @_root_.ArithmeticCore.MilnorWood2.HasUnitMass2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.FormsLe = @_root_.ArithmeticCore.MilnorWood2.FormsLe2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.extend = @_root_.ArithmeticCore.MilnorWood2.extend2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.regularOff = @_root_.ArithmeticCore.MilnorWood2.regularOff2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsDivisorDisc = @_root_.ArithmeticCore.MilnorWood2.IsTwistedSmoothFormDisk ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.DivisorHeightLe = @_root_.ArithmeticCore.MilnorWood2.DivisorHeightLe2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsPolarForm = @_root_.ArithmeticCore.MilnorWood2.IsPolarForm2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PolarFormsLe = @_root_.ArithmeticCore.MilnorWood2.PolarFormsLe2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.SamePoints = @_root_.ArithmeticCore.MilnorWood2.SamePoints2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.formsOn = @_root_.ArithmeticCore.SmoothCurveData.formsOn2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.constants = @_root_.ArithmeticCore.SmoothCurveData.constants2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.localRing = @_root_.ArithmeticCore.SmoothCurveData.localRing2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.VanishesAt = @_root_.ArithmeticCore.SmoothCurveData.VanishesAt2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.bound = @_root_.ArithmeticCore.SmoothCurveData.bound ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.power = @_root_.ArithmeticCore.SmoothCurveData.power2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.pluriformsOn = @_root_.ArithmeticCore.SmoothCurveData.pluriformsOn2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsLogarithmic = @_root_.ArithmeticCore.SmoothCurveData.IsLogarithmic2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.HasValue = @_root_.ArithmeticCore.SmoothCurveData.HasComplexValue ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.jacobianWith = @_root_.ArithmeticCore.SmoothCurveData.jacobianDet2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsDualising = @_root_.ArithmeticCore.SmoothCurveData.IsDualising2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsNodal = @_root_.ArithmeticCore.SmoothCurveData.IsNodal2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsUnitAt = @_root_.ArithmeticCore.SmoothCurveData.IsUnitAt2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Value = @_root_.ArithmeticCore.SmoothCurveData.HasValueAt ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsFrame = @_root_.ArithmeticCore.SmoothCurveData.IsFrame2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsImage = @_root_.ArithmeticCore.SmoothCurveData.IsImage2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsPresentation = @_root_.ArithmeticCore.SmoothCurveData.IsPresentation2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Base = @_root_.ArithmeticCore.SmoothCurveData.Base ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsNodalChart = @_root_.ArithmeticCore.SmoothCurveData.IsNodalChart2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsAmple = @_root_.ArithmeticCore.SmoothCurveData.IsAmple2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.primeSum = @_root_.ArithmeticCore.MilnorWood2.primeSum2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsPointedCurve = @_root_.ArithmeticCore.MilnorWood2.IsPointedCurve2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.GoodReduction = @_root_.ArithmeticCore.MilnorWood2.HasSmoothIntegralModel ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsMarkedDisc = @_root_.ArithmeticCore.MilnorWood2.IsPointedSmoothFormDisk ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.MarkedReduction = @_root_.ArithmeticCore.MilnorWood2.MarkedReduction2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.MarkedHeightLe = @_root_.ArithmeticCore.MilnorWood2.MarkedHeightLe2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.DivisorReduction = @_root_.ArithmeticCore.MilnorWood2.DivisorReduction2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem eq_nested_bound : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.nestedBound = @_root_.ArithmeticCore.MilnorWood2.nestedBound2 := by
  delta _root_.SharpMordellConjecture.Arithmetic.MilnorWood.nestedBound _root_.ArithmeticCore.MilnorWood2.nestedBound2
  rw [definitions_eq.1]

theorem eq_point_height_at : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PointHeightAt = @_root_.ArithmeticCore.MilnorWood2.PointHeightAt2 := rfl

theorem eq_point_height_diagonal : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PointHeightDiagonal = @_root_.ArithmeticCore.MilnorWood2.PointHeightDiagonal2 := by
  delta _root_.SharpMordellConjecture.Arithmetic.MilnorWood.PointHeightDiagonal _root_.ArithmeticCore.MilnorWood2.PointHeightDiagonal2
  rw [eq_nested_bound, eq_point_height_at]

theorem eq_marked_height_at : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.MarkedHeightAt = @_root_.ArithmeticCore.MilnorWood2.MarkedHeightAt2 := rfl

theorem eq_divisor_height_at : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.DivisorHeightAt = @_root_.ArithmeticCore.MilnorWood2.DivisorHeightAt2 := rfl

theorem eq_pair_height_with : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PairHeightWith = @_root_.ArithmeticCore.MilnorWood2.PairHeightWith2 := by
  delta _root_.SharpMordellConjecture.Arithmetic.MilnorWood.PairHeightWith _root_.ArithmeticCore.MilnorWood2.PairHeightWith2
  rw [eq_marked_height_at, eq_divisor_height_at]

theorem eq_pair_height_diagonal : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PairHeightDiagonal = @_root_.ArithmeticCore.MilnorWood2.PairHeightDiagonal2 := by
  delta _root_.SharpMordellConjecture.Arithmetic.MilnorWood.PairHeightDiagonal _root_.ArithmeticCore.MilnorWood2.PairHeightDiagonal2
  rw [eq_nested_bound, eq_pair_height_with]

abbrev toProofSmoothCurve {F : Type} [Field F] (C : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve F) : _root_.ArithmeticCore.SmoothCurveData F :=
  @_root_.ArithmeticCore.SmoothCurveData.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev toStatementSmoothCurve {F : Type} [Field F] (C : _root_.ArithmeticCore.SmoothCurveData F) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve F :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev toProofCurvePair {F : Type} [Field F] (P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F) : _root_.ArithmeticCore.SmoothCurveData.Pair F :=
  @_root_.ArithmeticCore.SmoothCurveData.Pair.mk F _ (toProofSmoothCurve P.C) P.x P.Δ P.closed P.off

abbrev toStatementCurvePair {F : Type} [Field F] (P : _root_.ArithmeticCore.SmoothCurveData.Pair F) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair.mk F _ (toStatementSmoothCurve P.C) P.x P.Δ P.closed P.off

abbrev toProofPairSplitting {F : Type} [Field F] {P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F} {E : Type} [Field E] [Algebra F E] {n : ℕ}
    (σ : P.Split E n) : (toProofCurvePair P).Split2 E n :=
  @_root_.ArithmeticCore.SmoothCurveData.Pair.Split2.mk F _ (toProofCurvePair P) E _ _ n (toProofSmoothCurve σ.C) σ.p σ.x σ.y σ.change σ.point
    σ.injective σ.divisor

abbrev toStatementPairSplitting {F : Type} [Field F] {P : _root_.ArithmeticCore.SmoothCurveData.Pair F} {E : Type} [Field E] [Algebra F E] {n : ℕ}
    (σ : P.Split2 E n) : (toStatementCurvePair P).Split E n :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair.Split.mk F _ (toStatementCurvePair P) E _ _ n (toStatementSmoothCurve σ.C) σ.p σ.x σ.y σ.change σ.point
    σ.injective σ.divisor

abbrev toProofNodalFamily (Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.NodalFamily) : _root_.ArithmeticCore.SmoothCurveData.NodalFamily2 :=
  @_root_.ArithmeticCore.SmoothCurveData.NodalFamily2.mk Φ.X Φ.T Φ.π Φ.b Φ.integral Φ.proper Φ.properBase Φ.connected Φ.θ Φ.ne Φ.c
    Φ.chart

abbrev toStatementNodalFamily (Φ : _root_.ArithmeticCore.SmoothCurveData.NodalFamily2) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.NodalFamily :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.NodalFamily.mk Φ.X Φ.T Φ.π Φ.b Φ.integral Φ.proper Φ.properBase2 Φ.connected Φ.θ Φ.ne Φ.c
    Φ.chart2

abbrev toProofPointedFamily (Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedFamily) : _root_.ArithmeticCore.SmoothCurveData.PointedFamily2 :=
  @_root_.ArithmeticCore.SmoothCurveData.PointedFamily2.mk (toProofNodalFamily Φ.toNodalFamily) Φ.Z Φ.z Φ.closed Φ.etale Φ.f Φ.equation

abbrev toStatementPointedFamily (Φ : _root_.ArithmeticCore.SmoothCurveData.PointedFamily2) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedFamily :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedFamily.mk (toStatementNodalFamily Φ.toNodalFamily2) Φ.Z Φ.z Φ.closed Φ.etale Φ.f Φ.equation2

abbrev toProofWeilFamily (Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilFamily) : _root_.ArithmeticCore.SmoothCurveData.WeilFamily2 :=
  @_root_.ArithmeticCore.SmoothCurveData.WeilFamily2.mk (toProofPointedFamily Φ.toPointedFamily) Φ.ν Φ.ν' Φ.s Φ.r Φ.k Φ.ample Φ.pos Φ.presentation

abbrev toStatementWeilFamily (Φ : _root_.ArithmeticCore.SmoothCurveData.WeilFamily2) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilFamily :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilFamily.mk (toStatementPointedFamily Φ.toPointedFamily2) Φ.ν Φ.ν' Φ.s Φ.r Φ.k Φ.isAmple Φ.pos Φ.presentation

abbrev toProofPairFunction (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairFunction) : _root_.ArithmeticCore.SmoothCurveData.PairFunction2 :=
  fun F one_le_I_two alpha_add_three_le_two_pow_I_two P => @h F one_le_I_two alpha_add_three_le_two_pow_I_two (toStatementCurvePair P)

abbrev toStatementPairFunction (h : _root_.ArithmeticCore.SmoothCurveData.PairFunction2) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairFunction :=
  fun F one_le_I_two alpha_add_three_le_two_pow_I_two P => @h F one_le_I_two alpha_add_three_le_two_pow_I_two (toProofCurvePair P)

theorem pointed_sections_up (Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedFamily) {ν ν' : ℕ} (s : Fin ν → Φ.X.functionField)
    (r : Fin ν' → Φ.X.functionField) (k n : ℕ) {F : Type} [Field F] (P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F) (w : ℝ)
    (H : Φ.HasHeight s r k n P w) : (toProofPointedFamily Φ).HasHeight2 s r k n (toProofCurvePair P) w := by
  obtain ⟨E, hJBound8, hSum8, hProfileEq, σ, combined_hypotheses⟩ := H
  exact ⟨E, hJBound8, hSum8, hProfileEq, toProofPairSplitting σ, combined_hypotheses⟩

theorem pointed_sections_down (Φ : _root_.ArithmeticCore.SmoothCurveData.PointedFamily2) {ν ν' : ℕ} (s : Fin ν → Φ.X.functionField)
    (r : Fin ν' → Φ.X.functionField) (k n : ℕ) {F : Type} [Field F] (P : _root_.ArithmeticCore.SmoothCurveData.Pair F) (w : ℝ)
    (H : Φ.HasHeight2 s r k n P w) : (toStatementPointedFamily Φ).HasHeight s r k n (toStatementCurvePair P) w := by
  obtain ⟨E, hJBound8, hSum8, hProfileEq, σ, combined_hypotheses⟩ := H
  exact ⟨E, hJBound8, hSum8, hProfileEq, toStatementPairSplitting σ, combined_hypotheses⟩

theorem is_height_of_psi_up (γ n : ℕ) (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairFunction) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsHeightOfPsi γ n h) :
    _root_.ArithmeticCore.SmoothCurveData.IsFamilyHeight γ n (toProofPairFunction h) := by
  intro Φ
  obtain ⟨c, hc⟩ := H (toStatementWeilFamily Φ)
  exact ⟨c, fun F one_le_I_two alpha_add_three_le_two_pow_I_two P w hg hw =>
    @hc F one_le_I_two alpha_add_three_le_two_pow_I_two (toStatementCurvePair P) w hg (pointed_sections_down Φ.toPointedFamily2 Φ.s Φ.r Φ.k (n - 1) P w hw)⟩

theorem is_height_of_psi_down (γ n : ℕ) (h : _root_.ArithmeticCore.SmoothCurveData.PairFunction2) (H : _root_.ArithmeticCore.SmoothCurveData.IsFamilyHeight γ n h) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsHeightOfPsi γ n (toStatementPairFunction h) := by
  intro Φ
  obtain ⟨c, hc⟩ := H (toProofWeilFamily Φ)
  exact ⟨c, fun F one_le_I_two alpha_add_three_le_two_pow_I_two P w hg hw =>
    @hc F one_le_I_two alpha_add_three_le_two_pow_I_two (toProofCurvePair P) w hg (pointed_sections_up Φ.toPointedFamily Φ.s Φ.r Φ.k (n - 1) P w hw)⟩

theorem is_psi_height_up (γ n : ℕ) (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairFunction) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsPsiHeight γ n h) :
    _root_.ArithmeticCore.SmoothCurveData.IsModuliHeight γ n (toProofPairFunction h) := by
  obtain ⟨Φ, ν, ν', s, r, k, c, ha, hf, hk, hp, hw⟩ := H
  refine ⟨toProofPointedFamily Φ, ν, ν', s, r, k, c, ha, fun K i C x y => @hf K i (toStatementSmoothCurve C) x y, hk, hp, ?_⟩
  intro F one_le_I_two alpha_add_three_le_two_pow_I_two P hg hd
  obtain ⟨w, ⟨E, hJBound8, hSum8, hProfileEq, σ, combined_hypotheses⟩, hc⟩ := @hw F one_le_I_two alpha_add_three_le_two_pow_I_two (toStatementCurvePair P) hg hd
  exact ⟨w, ⟨E, hJBound8, hSum8, hProfileEq, toProofPairSplitting σ, combined_hypotheses⟩, hc⟩

theorem torusWordProduct (γ n : ℕ) (h : _root_.ArithmeticCore.SmoothCurveData.PairFunction2) (H : _root_.ArithmeticCore.SmoothCurveData.IsModuliHeight γ n h) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsPsiHeight γ n (toStatementPairFunction h) := by
  obtain ⟨Φ, ν, ν', s, r, k, c, ha, hf, hk, hp, hw⟩ := H
  refine ⟨toStatementPointedFamily Φ, ν, ν', s, r, k, c, ha, fun K i C x y => @hf K i (toProofSmoothCurve C) x y, hk, hp, ?_⟩
  intro F one_le_I_two alpha_add_three_le_two_pow_I_two P hg hd
  obtain ⟨w, ⟨E, hJBound8, hSum8, hProfileEq, σ, combined_hypotheses⟩, hc⟩ := @hw F one_le_I_two alpha_add_three_le_two_pow_I_two (toProofCurvePair P) hg hd
  exact ⟨w, ⟨E, hJBound8, hSum8, hProfileEq, toStatementPairSplitting σ, combined_hypotheses⟩, hc⟩

theorem psi_exists_up (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiExists) : _root_.ArithmeticCore.SmoothCurveData.PsiExists2 := by
  intro γ n h1 h2
  obtain ⟨h, hh, hu⟩ := H γ n h1 h2
  refine ⟨toProofPairFunction h, is_height_of_psi_up γ n h hh, fun h' => ⟨fun H' => ?_, fun H' => ?_⟩⟩
  · obtain ⟨c, hc⟩ := (hu (toStatementPairFunction h')).1 (is_height_of_psi_down γ n h' H')
    exact ⟨c, fun F one_le_I_two alpha_add_three_le_two_pow_I_two P hg hd => @hc F one_le_I_two alpha_add_three_le_two_pow_I_two (toStatementCurvePair P) hg hd⟩
  · obtain ⟨c, hc⟩ := H'
    exact is_height_of_psi_up γ n (toStatementPairFunction h') ((hu (toStatementPairFunction h')).2 ⟨c, fun F one_le_I_two alpha_add_three_le_two_pow_I_two P hg hd => @hc F one_le_I_two alpha_add_three_le_two_pow_I_two (toProofCurvePair P) hg hd⟩)

theorem exists_descent_step (H : _root_.ArithmeticCore.SmoothCurveData.PsiExists2) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiExists := by
  intro γ n h1 h2
  obtain ⟨h, hh, hu⟩ := H γ n h1 h2
  refine ⟨toStatementPairFunction h, is_height_of_psi_down γ n h hh, fun h' => ⟨fun H' => ?_, fun H' => ?_⟩⟩
  · obtain ⟨c, hc⟩ := (hu (toProofPairFunction h')).1 (is_height_of_psi_up γ n h' H')
    exact ⟨c, fun F one_le_I_two alpha_add_three_le_two_pow_I_two P hg hd => @hc F one_le_I_two alpha_add_three_le_two_pow_I_two (toProofCurvePair P) hg hd⟩
  · obtain ⟨c, hc⟩ := H'
    exact is_height_of_psi_down γ n (toProofPairFunction h') ((hu (toProofPairFunction h')).2 ⟨c, fun F one_le_I_two alpha_add_three_le_two_pow_I_two P hg hd => @hc F one_le_I_two alpha_add_three_le_two_pow_I_two (toStatementCurvePair P) hg hd⟩)

theorem sharp_mordell_all_up (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAll) : _root_.ArithmeticCore.SmoothCurveData.FamilyHeightConductorBound := by
  intro γ n r h1 h2 h3 ε hε h hh
  obtain ⟨C, hC⟩ := H γ n r h1 h2 h3 ε hε (toStatementPairFunction h) (is_height_of_psi_down γ n h hh)
  exact ⟨C, fun F one_le_I_two alpha_add_three_le_two_pow_I_two hr P hg hd => @hC F one_le_I_two alpha_add_three_le_two_pow_I_two hr (toStatementCurvePair P) hg hd⟩

theorem sharp_mordell_all_down (H : _root_.ArithmeticCore.SmoothCurveData.FamilyHeightConductorBound) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAll := by
  intro γ n r h1 h2 h3 ε hε h hh
  obtain ⟨C, hC⟩ := H γ n r h1 h2 h3 ε hε (toProofPairFunction h) (is_height_of_psi_up γ n h hh)
  exact ⟨C, fun F one_le_I_two alpha_add_three_le_two_pow_I_two hr P hg hd => @hC F one_le_I_two alpha_add_three_le_two_pow_I_two hr (toProofCurvePair P) hg hd⟩

theorem finite_bad_up (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.FiniteBad) : _root_.ArithmeticCore.SmoothCurveData.BadLocusFinite :=
  fun F one_le_I_two alpha_add_three_le_two_pow_I_two P => @H F one_le_I_two alpha_add_three_le_two_pow_I_two (toStatementCurvePair P)

theorem finite_bad_down (H : _root_.ArithmeticCore.SmoothCurveData.BadLocusFinite) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.FiniteBad :=
  fun F one_le_I_two alpha_add_three_le_two_pow_I_two P => @H F one_le_I_two alpha_add_three_le_two_pow_I_two (toProofCurvePair P)

theorem complete_up (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Complete) : _root_.ArithmeticCore.SmoothCurveData.Complete2 := by
  intro g m h
  obtain ⟨N, Φ, hΦ⟩ := H g m h
  refine ⟨N, fun i => toProofWeilFamily (Φ i), fun F one_le_I_two alpha_add_three_le_two_pow_I_two P hg hd => ?_⟩
  obtain ⟨i, w, hw⟩ := @hΦ F one_le_I_two alpha_add_three_le_two_pow_I_two (toStatementCurvePair P) hg hd
  exact ⟨i, w, pointed_sections_up (Φ i).toPointedFamily (Φ i).s (Φ i).r (Φ i).k m (toStatementCurvePair P) w hw⟩

theorem complete_down (H : _root_.ArithmeticCore.SmoothCurveData.Complete2) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Complete := by
  intro g m h
  obtain ⟨N, Φ, hΦ⟩ := H g m h
  refine ⟨N, fun i => toStatementWeilFamily (Φ i), fun F one_le_I_two alpha_add_three_le_two_pow_I_two P hg hd => ?_⟩
  obtain ⟨i, w, hw⟩ := @hΦ F one_le_I_two alpha_add_three_le_two_pow_I_two (toProofCurvePair P) hg hd
  exact ⟨i, w, pointed_sections_down (Φ i).toPointedFamily2 (Φ i).s (Φ i).r (Φ i).k m (toProofCurvePair P) w hw⟩

theorem comparable_up (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Comparable) : _root_.ArithmeticCore.SmoothCurveData.Comparable2 := by
  intro Φ Ψ g m h
  obtain ⟨c, hc⟩ := H (toStatementWeilFamily Φ) (toStatementWeilFamily Ψ) g m h
  exact ⟨c, fun F one_le_I_two alpha_add_three_le_two_pow_I_two P w w' hg hw hw' => @hc F one_le_I_two alpha_add_three_le_two_pow_I_two (toStatementCurvePair P) w w' hg
    (pointed_sections_down Φ.toPointedFamily2 Φ.s Φ.r Φ.k m P w hw) (pointed_sections_down Ψ.toPointedFamily2 Ψ.s Ψ.r Ψ.k m P w' hw')⟩

theorem comparable_down (H : _root_.ArithmeticCore.SmoothCurveData.Comparable2) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Comparable := by
  intro Φ Ψ g m h
  obtain ⟨c, hc⟩ := H (toProofWeilFamily Φ) (toProofWeilFamily Ψ) g m h
  exact ⟨c, fun F one_le_I_two alpha_add_three_le_two_pow_I_two P w w' hg hw hw' => @hc F one_le_I_two alpha_add_three_le_two_pow_I_two (toProofCurvePair P) w w' hg
    (pointed_sections_up Φ.toPointedFamily Φ.s Φ.r Φ.k m P w hw) (pointed_sections_up Ψ.toPointedFamily Ψ.s Ψ.r Ψ.k m P w' hw')⟩

theorem psi_of_one_up (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiOfOne) : _root_.ArithmeticCore.SmoothCurveData.PsiOfOne2 := by
  intro γ n h1 h2 h hh
  exact is_height_of_psi_up γ n (toStatementPairFunction h) (H γ n h1 h2 (toStatementPairFunction h) (torusWordProduct γ n h hh))

theorem oneOf (H : _root_.ArithmeticCore.SmoothCurveData.PsiOfOne2) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiOfOne := by
  intro γ n h1 h2 h hh
  exact is_height_of_psi_down γ n (toProofPairFunction h) (H γ n h1 h2 (toProofPairFunction h) (is_psi_height_up γ n h hh))

theorem sharp_mordell_all_with_up (G : ℕ → ℕ) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAllWith G) : _root_.ArithmeticCore.SmoothCurveData.EffectiveHeightConductorBound G := by
  intro γ n h1 h2 h hh
  obtain ⟨c, hc⟩ := H γ n h1 h2 (toStatementPairFunction h) (is_height_of_psi_down γ n h hh)
  exact ⟨c, fun s F one_le_I_two alpha_add_three_le_two_pow_I_two hr hs P hg hd => @hc s F one_le_I_two alpha_add_three_le_two_pow_I_two hr hs (toStatementCurvePair P) hg hd⟩

theorem height_bound_of_plane_model_reduction (G : ℕ → ℕ) (H : _root_.ArithmeticCore.SmoothCurveData.EffectiveHeightConductorBound G) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAllWith G := by
  intro γ n h1 h2 h hh
  obtain ⟨c, hc⟩ := H γ n h1 h2 (toProofPairFunction h) (is_height_of_psi_up γ n h hh)
  exact ⟨c, fun s F one_le_I_two alpha_add_three_le_two_pow_I_two hr hs P hg hd => @hc s F one_le_I_two alpha_add_three_le_two_pow_I_two hr hs (toProofCurvePair P) hg hd⟩

theorem pair_disc_eq {F : Type} [Field F] [NumberField F] (P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F) :
    _root_.ArithmeticCore.SmoothCurveData.Pair.DiscLe2 (toProofCurvePair P) = _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair.DiscLe P := rfl

theorem valuation_le_of_upper_tail {F : Type} [Field F] [NumberField F] (P : _root_.ArithmeticCore.SmoothCurveData.Pair F) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair.DiscLe (toStatementCurvePair P) = _root_.ArithmeticCore.SmoothCurveData.Pair.DiscLe2 P := rfl

theorem pair_height_eq {F : Type} [Field F] [NumberField F] (P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F) :
    _root_.ArithmeticCore.SmoothCurveData.discHeight2 F (toProofCurvePair P) = _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.discHeight F P :=
  congrArg (fun Q : ℝ → Prop => sInf {h | Q h}) (pair_disc_eq P)

theorem valueOf {F : Type} [Field F] [NumberField F] (P : _root_.ArithmeticCore.SmoothCurveData.Pair F) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.discHeight F (toStatementCurvePair P) = _root_.ArithmeticCore.SmoothCurveData.discHeight2 F P :=
  congrArg (fun Q : ℝ → Prop => sInf {h | Q h}) (valuation_le_of_upper_tail P)

theorem disc_is_psi_up (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscIsPsi) : _root_.ArithmeticCore.SmoothCurveData.DiscIsPsi2 := by
  intro γ n h1 h2 Φ
  obtain ⟨c, hc⟩ := is_height_of_psi_up γ n _ (H γ n h1 h2) Φ
  refine ⟨c, fun F one_le_I_two alpha_add_three_le_two_pow_I_two P w hg hw => ?_⟩
  rw [← valueOf P]
  exact @hc F one_le_I_two alpha_add_three_le_two_pow_I_two P w hg hw

theorem disc_is_psi_down (H : _root_.ArithmeticCore.SmoothCurveData.DiscIsPsi2) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscIsPsi := by
  intro γ n h1 h2 Φ
  obtain ⟨c, hc⟩ := is_height_of_psi_down γ n _ (H γ n h1 h2) Φ
  refine ⟨c, fun F one_le_I_two alpha_add_three_le_two_pow_I_two P w hg hw => ?_⟩
  rw [← pair_height_eq P]
  exact @hc F one_le_I_two alpha_add_three_le_two_pow_I_two P w hg hw

theorem sharp_mordell_disc_up (G : ℕ → ℕ) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellDisc G) : _root_.ArithmeticCore.SmoothCurveData.SharpMordellDisc2 G := by
  intro s F one_le_I_two alpha_add_three_le_two_pow_I_two P hr hy hs
  rw [← valueOf P]
  exact @H s F one_le_I_two alpha_add_three_le_two_pow_I_two (toStatementCurvePair P) hr hy hs

theorem sharp_mordell_disc_down (G : ℕ → ℕ) (H : _root_.ArithmeticCore.SmoothCurveData.SharpMordellDisc2 G) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellDisc G := by
  intro s F one_le_I_two alpha_add_three_le_two_pow_I_two P hr hy hs
  rw [← pair_height_eq P]
  exact @H s F one_le_I_two alpha_add_three_le_two_pow_I_two (toProofCurvePair P) hr hy hs

theorem discs_of_weil_up (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscsOfWeil) : _root_.ArithmeticCore.SmoothCurveData.DiscsOfWeil2 := by
  intro g n h Φ ν ν' s r k ha hk hp
  obtain ⟨c, hc⟩ := H g n h (toStatementPointedFamily Φ) ν ν' s r k ha hk hp
  exact ⟨c, fun F one_le_I_two alpha_add_three_le_two_pow_I_two P w hg hw =>
    (congrFun (valuation_le_of_upper_tail P) (w + c)).mp (@hc F one_le_I_two alpha_add_three_le_two_pow_I_two (toStatementCurvePair P) w hg (pointed_sections_down Φ s r k n P w hw))⟩

theorem discs_of_weil_down (H : _root_.ArithmeticCore.SmoothCurveData.DiscsOfWeil2) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscsOfWeil := by
  intro g n h Φ ν ν' s r k ha hk hp
  obtain ⟨c, hc⟩ := H g n h (toProofPointedFamily Φ) ν ν' s r k ha hk hp
  exact ⟨c, fun F one_le_I_two alpha_add_three_le_two_pow_I_two P w hg hw =>
    (congrFun (pair_disc_eq P) (w + c)).mp (@hc F one_le_I_two alpha_add_three_le_two_pow_I_two (toProofCurvePair P) w hg (pointed_sections_up Φ s r k n P w hw))⟩

theorem sharp_mordell_explicit_up (G : ℕ → ℕ) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellExplicit G) : _root_.ArithmeticCore.SmoothCurveData.SharpMordellExplicit2 G := by
  intro γ n h1 h2
  obtain ⟨hp, hi⟩ := H γ n h1 h2
  refine ⟨?_, ?_⟩
  · intro Φ
    obtain ⟨c, hc⟩ := is_height_of_psi_up γ n _ hp Φ
    refine ⟨c, fun F one_le_I_two alpha_add_three_le_two_pow_I_two P w hg hw => ?_⟩
    rw [← valueOf P]
    exact @hc F one_le_I_two alpha_add_three_le_two_pow_I_two P w hg hw
  · intro r s ε hr hs he F one_le_I_two alpha_add_three_le_two_pow_I_two hd P hg hn
    rw [← valueOf P]
    exact @hi r s ε hr hs he F one_le_I_two alpha_add_three_le_two_pow_I_two hd (toStatementCurvePair P) hg hn

theorem sharp_mordell_explicit_down (G : ℕ → ℕ) (H : _root_.ArithmeticCore.SmoothCurveData.SharpMordellExplicit2 G) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellExplicit G := by
  intro γ n h1 h2
  obtain ⟨hp, hi⟩ := H γ n h1 h2
  refine ⟨?_, ?_⟩
  · intro Φ
    obtain ⟨c, hc⟩ := is_height_of_psi_down γ n _ hp Φ
    refine ⟨c, fun F one_le_I_two alpha_add_three_le_two_pow_I_two P w hg hw => ?_⟩
    rw [← pair_height_eq P]
    exact @hc F one_le_I_two alpha_add_three_le_two_pow_I_two P w hg hw
  · intro r s ε hr hs he F one_le_I_two alpha_add_three_le_two_pow_I_two hd P hg hn
    rw [← pair_height_eq P]
    exact @hi r s ε hr hs he F one_le_I_two alpha_add_three_le_two_pow_I_two hd (toProofCurvePair P) hg hn

theorem sharp_mordell_with_up (G : ℕ → ℕ) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellWith G) : _root_.ArithmeticCore.SmoothCurveData.ModuliHeightConductorBound G := by
  intro γ n h1 h3 h hh
  obtain ⟨c, hc⟩ := H γ n h1 h3 (toStatementPairFunction h) (torusWordProduct γ n h hh)
  exact ⟨c, fun s F one_le_I_two alpha_add_three_le_two_pow_I_two hr hs P hg hd => @hc s F one_le_I_two alpha_add_three_le_two_pow_I_two hr hs (toStatementCurvePair P) hg hd⟩

theorem sharp_mordell_with_down (G : ℕ → ℕ) (H : _root_.ArithmeticCore.SmoothCurveData.ModuliHeightConductorBound G) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellWith G := by
  intro γ n h1 h3 h hh
  obtain ⟨c, hc⟩ := H γ n h1 h3 (toProofPairFunction h) (is_psi_height_up γ n h hh)
  exact ⟨c, fun s F one_le_I_two alpha_add_three_le_two_pow_I_two hr hs P hg hd => @hc s F one_le_I_two alpha_add_three_le_two_pow_I_two hr hs (toProofCurvePair P) hg hd⟩

theorem weil_of_discs_up (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilOfDiscs) : _root_.ArithmeticCore.SmoothCurveData.WeilOfDiscs2 := by
  intro g n hgn Φ ν ν' s r k ha hk hp
  obtain ⟨c, hc⟩ := H g n hgn (toStatementPointedFamily Φ) ν ν' s r k ha hk hp
  refine ⟨c, ?_⟩
  intro F one_le_I_two alpha_add_three_le_two_pow_I_two P w hg hw
  obtain ⟨E, hJBound8, hSum8, hProfileEq, σ, combined_hypotheses⟩ := hw
  exact @hc F one_le_I_two alpha_add_three_le_two_pow_I_two (toStatementCurvePair P) w hg ⟨E, hJBound8, hSum8, hProfileEq, toStatementPairSplitting σ, combined_hypotheses⟩

theorem lower_gauss_bound_proof (H : _root_.ArithmeticCore.SmoothCurveData.WeilOfDiscs2) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilOfDiscs := by
  intro g n hgn Φ ν ν' s r k ha hk hp
  obtain ⟨c, hc⟩ := H g n hgn (toProofPointedFamily Φ) ν ν' s r k ha hk hp
  refine ⟨c, ?_⟩
  intro F one_le_I_two alpha_add_three_le_two_pow_I_two P w hg hw
  obtain ⟨E, hJBound8, hSum8, hProfileEq, σ, combined_hypotheses⟩ := hw
  exact @hc F one_le_I_two alpha_add_three_le_two_pow_I_two (toProofCurvePair P) w hg ⟨E, hJBound8, hSum8, hProfileEq, toProofPairSplitting σ, combined_hypotheses⟩

theorem sharp_mordell_up (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordell) : _root_.ArithmeticCore.SmoothCurveData.HeightConductorInequality := by
  intro γ n r h1 h2 h3 ε hε h hh
  obtain ⟨C, hC⟩ := H γ n r h1 h2 h3 ε hε (toStatementPairFunction h) (torusWordProduct γ n h hh)
  exact ⟨C, fun F one_le_I_two alpha_add_three_le_two_pow_I_two hr P hg hd => @hC F one_le_I_two alpha_add_three_le_two_pow_I_two hr (toStatementCurvePair P) hg hd⟩

theorem unramified_lift_step (H : _root_.ArithmeticCore.SmoothCurveData.HeightConductorInequality) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordell := by
  intro γ n r h1 h2 h3 ε hε h hh
  obtain ⟨C, hC⟩ := H γ n r h1 h2 h3 ε hε (toProofPairFunction h) (is_psi_height_up γ n h hh)
  exact ⟨C, fun F one_le_I_two alpha_add_three_le_two_pow_I_two hr P hg hd => @hC F one_le_I_two alpha_add_three_le_two_pow_I_two hr (toProofCurvePair P) hg hd⟩

theorem pointed_height_up (g n : ℕ) (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedHeight g n) : _root_.ArithmeticCore.SmoothCurveData.PointedHeight2 g n := by
  intro Φ ν ν' s r k ha hf hk hp d ε hε
  obtain ⟨B, hB⟩ := h (toStatementPointedFamily Φ) ν ν' s r k ha (fun K i C x y => @hf K i (toProofSmoothCurve C) x y) hk hp d ε hε
  refine ⟨B, ?_⟩
  intro F E one_le_I_two alpha_add_three_le_two_pow_I_two one_le_second_constant scaled_second_constant_le_aux second_cubic_bound_le_block_size P σ S
  exact @hB F E one_le_I_two alpha_add_three_le_two_pow_I_two one_le_second_constant scaled_second_constant_le_aux second_cubic_bound_le_block_size (toStatementCurvePair P) (toStatementPairSplitting σ) S

theorem pointed_height_down (g n : ℕ) (h : _root_.ArithmeticCore.SmoothCurveData.PointedHeight2 g n) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedHeight g n := by
  intro Φ ν ν' s r k ha hf hk hp d ε hε
  obtain ⟨B, hB⟩ := h (toProofPointedFamily Φ) ν ν' s r k ha (fun K i C x y => @hf K i (toStatementSmoothCurve C) x y) hk hp d ε hε
  refine ⟨B, ?_⟩
  intro F E one_le_I_two alpha_add_three_le_two_pow_I_two one_le_second_constant scaled_second_constant_le_aux second_cubic_bound_le_block_size P σ S
  exact @hB F E one_le_I_two alpha_add_three_le_two_pow_I_two one_le_second_constant scaled_second_constant_le_aux second_cubic_bound_le_block_size (toProofCurvePair P) (toProofPairSplitting σ) S

theorem splitting_properties_up (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SplittingProperties) : _root_.ArithmeticCore.SmoothCurveData.SplittingProperties2 := by
  intro F one_le_I_two alpha_add_three_le_two_pow_I_two P E one_le_second_constant scaled_second_constant_le_aux second_cubic_bound_le_block_size
  obtain ⟨h1, E', hJBound8, hSum8, hProfileEq, hEmbed11, hEmbedSpec, ⟨σ⟩⟩ := @h F one_le_I_two alpha_add_three_le_two_pow_I_two (toStatementCurvePair P) E one_le_second_constant scaled_second_constant_le_aux second_cubic_bound_le_block_size
  exact ⟨fun n τ => h1 n (toStatementPairSplitting τ), E', hJBound8, hSum8, hProfileEq, hEmbed11, hEmbedSpec, ⟨toProofPairSplitting σ⟩⟩

theorem splitting_properties_to_statement (h : _root_.ArithmeticCore.SmoothCurveData.SplittingProperties2) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SplittingProperties := by
  intro F one_le_I_two alpha_add_three_le_two_pow_I_two P E one_le_second_constant scaled_second_constant_le_aux second_cubic_bound_le_block_size
  obtain ⟨h1, E', hJBound8, hSum8, hProfileEq, hEmbed11, hEmbedSpec, ⟨σ⟩⟩ := @h F one_le_I_two alpha_add_three_le_two_pow_I_two (toProofCurvePair P) E one_le_second_constant scaled_second_constant_le_aux second_cubic_bound_le_block_size
  exact ⟨fun n τ => h1 n (toProofPairSplitting τ), E', hJBound8, hSum8, hProfileEq, hEmbed11, hEmbedSpec, ⟨toStatementPairSplitting σ⟩⟩

theorem inverse {F : Type} [Field F] [NumberField F] :
    (∀ P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F, toStatementCurvePair (toProofCurvePair P) = P ∧ (toProofCurvePair P).C.genus2 = P.C.genus ∧
      (toProofCurvePair P).degree3 = P.degree ∧ (toProofCurvePair P).normalizedLogConductor2 = P.conductor) ∧
    (∀ P : _root_.ArithmeticCore.SmoothCurveData.Pair F, toProofCurvePair (toStatementCurvePair P) = P) ∧
    (∀ Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilFamily, toStatementWeilFamily (toProofWeilFamily Φ) = Φ) ∧ ∀ Φ : _root_.ArithmeticCore.SmoothCurveData.WeilFamily2, toProofWeilFamily (toStatementWeilFamily Φ) = Φ :=
  ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem sharp_mordell_all_level_24_iff : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAllWith (_root_.SharpMordellConjecture.Arithmetic.MilnorWood.nestedBound 24) ↔
    _root_.ArithmeticCore.SmoothCurveData.EffectiveHeightConductorBound (_root_.ArithmeticCore.MilnorWood2.nestedBound2 24) := by
  rw [eq_nested_bound]
  exact ⟨sharp_mordell_all_with_up _, height_bound_of_plane_model_reduction _⟩

theorem sharp_mordell_disc_iff : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellDisc (_root_.SharpMordellConjecture.Arithmetic.MilnorWood.nestedBound 24) ↔
    _root_.ArithmeticCore.SmoothCurveData.SharpMordellDisc2 (_root_.ArithmeticCore.MilnorWood2.nestedBound2 24) := by
  rw [eq_nested_bound]
  exact ⟨sharp_mordell_disc_up _, sharp_mordell_disc_down _⟩

theorem least : _root_.SharpMordellConjecture.Least ↔ ∀ (F : Type) [Field F] [NumberField F] (P : _root_.ArithmeticCore.SmoothCurveData.Pair F),
    2 < 2 * P.C.genus2 + P.degree3 → IsGLB {h | P.DiscLe2 h} (_root_.ArithmeticCore.SmoothCurveData.discHeight2 F P) :=
  ⟨fun H F one_le_I_two alpha_add_three_le_two_pow_I_two P hy => @H F one_le_I_two alpha_add_three_le_two_pow_I_two (toStatementCurvePair P) hy, fun H F one_le_I_two alpha_add_three_le_two_pow_I_two P hy => @H F one_le_I_two alpha_add_three_le_two_pow_I_two (toProofCurvePair P) hy⟩

theorem disc_mordell_bound_iff (G : ℕ → ℕ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscMordell G ↔ _root_.ArithmeticCore.SmoothCurveData.DiscMordell2 G := by
  constructor
  · intro h s F one_le_I_two alpha_add_three_le_two_pow_I_two P
    exact @h s F one_le_I_two alpha_add_three_le_two_pow_I_two (toStatementCurvePair P)
  · intro h s F one_le_I_two alpha_add_three_le_two_pow_I_two P
    exact @h s F one_le_I_two alpha_add_three_le_two_pow_I_two (toProofCurvePair P)

theorem line (n r : ℕ) (a b B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.LineHeightWith n r a b B ↔ _root_.ArithmeticCore.SmoothCurveData.LineHeightWith2 n r a b B := by
  constructor
  · intro h F E one_le_I_two alpha_add_three_le_two_pow_I_two one_le_second_constant scaled_second_constant_le_aux second_cubic_bound_le_block_size P
    exact @h F E one_le_I_two alpha_add_three_le_two_pow_I_two one_le_second_constant scaled_second_constant_le_aux second_cubic_bound_le_block_size (toStatementCurvePair P)
  · intro h F E one_le_I_two alpha_add_three_le_two_pow_I_two one_le_second_constant scaled_second_constant_le_aux second_cubic_bound_le_block_size P
    exact @h F E one_le_I_two alpha_add_three_le_two_pow_I_two one_le_second_constant scaled_second_constant_le_aux second_cubic_bound_le_block_size (toProofCurvePair P)

theorem point (g r : ℕ) (ε B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscHeightAt g r ε B ↔ _root_.ArithmeticCore.SmoothCurveData.DiscHeightAt2 g r ε B := by
  constructor
  · intro h F one_le_I_two alpha_add_three_le_two_pow_I_two C
    exact @h F one_le_I_two alpha_add_three_le_two_pow_I_two (toStatementSmoothCurve C)
  · intro h F one_le_I_two alpha_add_three_le_two_pow_I_two C
    exact @h F one_le_I_two alpha_add_three_le_two_pow_I_two (toProofSmoothCurve C)

theorem curve_height_with_iff (g r : ℕ) (a b B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.HeightWith g r a b B ↔ _root_.ArithmeticCore.SmoothCurveData.HeightWith2 g r a b B := by
  constructor
  · intro h F E one_le_I_two alpha_add_three_le_two_pow_I_two one_le_second_constant scaled_second_constant_le_aux second_cubic_bound_le_block_size C
    exact @h F E one_le_I_two alpha_add_three_le_two_pow_I_two one_le_second_constant scaled_second_constant_le_aux second_cubic_bound_le_block_size (toStatementSmoothCurve C)
  · intro h F E one_le_I_two alpha_add_three_le_two_pow_I_two one_le_second_constant scaled_second_constant_le_aux second_cubic_bound_le_block_size C
    exact @h F E one_le_I_two alpha_add_three_le_two_pow_I_two one_le_second_constant scaled_second_constant_le_aux second_cubic_bound_le_block_size (toProofSmoothCurve C)

theorem pair (g n r : ℕ) (ε B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairHeightAt g n r ε B ↔ _root_.ArithmeticCore.SmoothCurveData.PairHeightAt2 g n r ε B := by
  constructor
  · intro h F one_le_I_two alpha_add_three_le_two_pow_I_two P
    exact @h F one_le_I_two alpha_add_three_le_two_pow_I_two (toStatementCurvePair P)
  · intro h F one_le_I_two alpha_add_three_le_two_pow_I_two P
    exact @h F one_le_I_two alpha_add_three_le_two_pow_I_two (toProofCurvePair P)

theorem pole (g n r : ℕ) (ε B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PoleHeightAt g n r ε B ↔ _root_.ArithmeticCore.SmoothCurveData.PoleHeightAt2 g n r ε B := by
  constructor
  · intro h F E one_le_I_two alpha_add_three_le_two_pow_I_two one_le_second_constant scaled_second_constant_le_aux second_cubic_bound_le_block_size P
    exact @h F E one_le_I_two alpha_add_three_le_two_pow_I_two one_le_second_constant scaled_second_constant_le_aux second_cubic_bound_le_block_size (toStatementCurvePair P)
  · intro h F E one_le_I_two alpha_add_three_le_two_pow_I_two one_le_second_constant scaled_second_constant_le_aux second_cubic_bound_le_block_size P
    exact @h F E one_le_I_two alpha_add_three_le_two_pow_I_two one_le_second_constant scaled_second_constant_le_aux second_cubic_bound_le_block_size (toProofCurvePair P)

theorem canonical (g n r : ℕ) (a b B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.CanonicalHeightWith g n r a b B ↔ _root_.ArithmeticCore.SmoothCurveData.CanonicalHeightWith2 g n r a b B := by
  constructor
  · intro h F E one_le_I_two alpha_add_three_le_two_pow_I_two one_le_second_constant scaled_second_constant_le_aux second_cubic_bound_le_block_size P C
    exact @h F E one_le_I_two alpha_add_three_le_two_pow_I_two one_le_second_constant scaled_second_constant_le_aux second_cubic_bound_le_block_size (toStatementCurvePair P) (toStatementSmoothCurve C)
  · intro h F E one_le_I_two alpha_add_three_le_two_pow_I_two one_le_second_constant scaled_second_constant_le_aux second_cubic_bound_le_block_size P C
    exact @h F E one_le_I_two alpha_add_three_le_two_pow_I_two one_le_second_constant scaled_second_constant_le_aux second_cubic_bound_le_block_size (toProofCurvePair P) (toProofSmoothCurve C)

theorem forms (g n d : ℕ) (ε B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorFormsAt g n d ε B ↔ _root_.ArithmeticCore.SmoothCurveData.DivisorFormsAt2 g n d ε B := by
  constructor
  · intro h F E one_le_I_two alpha_add_three_le_two_pow_I_two one_le_second_constant scaled_second_constant_le_aux second_cubic_bound_le_block_size P σ S
    exact @h F E one_le_I_two alpha_add_three_le_two_pow_I_two one_le_second_constant scaled_second_constant_le_aux second_cubic_bound_le_block_size (toStatementCurvePair P) (toStatementPairSplitting σ) S
  · intro h F E one_le_I_two alpha_add_three_le_two_pow_I_two one_le_second_constant scaled_second_constant_le_aux second_cubic_bound_le_block_size P σ S
    exact @h F E one_le_I_two alpha_add_three_le_two_pow_I_two one_le_second_constant scaled_second_constant_le_aux second_cubic_bound_le_block_size (toProofCurvePair P) (toProofPairSplitting σ) S

theorem final_consequence : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiFibre ↔ _root_.ArithmeticCore.SmoothCurveData.GenusZeroFourPointHeightExists :=
  ⟨fun ⟨h, H⟩ => ⟨_, is_psi_height_up 0 4 h H⟩, fun ⟨h, H⟩ => ⟨_, torusWordProduct 0 4 h H⟩⟩

theorem importedHeightAckermannBounds : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.HeightAckermannBounds ↔ _root_.ArithmeticCore.SmoothCurveData.HeightAckermannBounds2 := by
  unfold _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.HeightAckermannBounds _root_.ArithmeticCore.SmoothCurveData.HeightAckermannBounds2
  exact forall_congr' fun s => and_congr (forall_congr' fun n => imp_congr_right fun _ => line _ _ _ _ _)
    (forall_congr' fun g => imp_congr_right fun _ => and_congr
      (imp_congr_right fun _ => and_congr (point _ _ _ _) (curve_height_with_iff _ _ _ _ _))
      (forall_congr' fun n => imp_congr_right fun _ => and_congr (pair _ _ _ _ _) (pole _ _ _ _ _)))

theorem importedCanonicalAckermannBounds : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.CanonicalAckermannBounds ↔ _root_.ArithmeticCore.SmoothCurveData.ackermannPairBound := by
  unfold _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.CanonicalAckermannBounds _root_.ArithmeticCore.SmoothCurveData.ackermannPairBound
  exact forall_congr' fun s => forall_congr' fun g => forall_congr' fun n =>
    imp_congr_right fun _ => imp_congr_right fun _ => canonical _ _ _ _ _ _

theorem importedDivisorAckermannBounds : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorAckermannBounds ↔ _root_.ArithmeticCore.SmoothCurveData.ackermannCountBound := by
  unfold _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorAckermannBounds _root_.ArithmeticCore.SmoothCurveData.ackermannCountBound
  exact forall_congr' fun s => forall_congr' fun n => and_congr
    (imp_congr_right fun _ => imp_congr_right fun _ => forms _ _ _ _ _)
    (forall_congr' fun g => imp_congr_right fun _ => imp_congr_right fun _ => forms _ _ _ _ _)

theorem named (G : ℕ → ℕ) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellExplicit G ↔ _root_.ArithmeticCore.SmoothCurveData.SharpMordellExplicit2 G :=
  ⟨sharp_mordell_explicit_up G, sharp_mordell_explicit_down G⟩

theorem sharp_mordell_all_with_iff (G : ℕ → ℕ) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAllWith G ↔ _root_.ArithmeticCore.SmoothCurveData.EffectiveHeightConductorBound G :=
  ⟨sharp_mordell_all_with_up G, height_bound_of_plane_model_reduction G⟩

theorem sharp_mordell_with_iff (G : ℕ → ℕ) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellWith G ↔ _root_.ArithmeticCore.SmoothCurveData.ModuliHeightConductorBound G :=
  ⟨sharp_mordell_with_up G, sharp_mordell_with_down G⟩

theorem importedDivisorForms : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorForms ↔ _root_.ArithmeticCore.SmoothCurveData.DivisorForms2 := by
  unfold _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorForms _root_.ArithmeticCore.SmoothCurveData.DivisorForms2
  rw [eq_nested_bound]
  exact forall_congr' fun s => forall_congr' fun n => and_congr
    (imp_congr_right fun _ => imp_congr_right fun _ => forms _ _ _ _ _)
    (forall_congr' fun g => imp_congr_right fun _ => imp_congr_right fun _ => forms _ _ _ _ _)

theorem explicitInequalities_iff_imported : _root_.SharpMordellConjecture.ExplicitInequalities ↔
    ((_root_.ArithmeticCore.SmoothCurveData.SharpMordellExplicit2 fun s => ack 19 (s + 5)) ∧
      _root_.ArithmeticCore.SmoothCurveData.EffectiveHeightConductorBound fun s => ack 19 (s + 5)) := by
  unfold _root_.SharpMordellConjecture.ExplicitInequalities
  rw [named, sharp_mordell_all_with_iff]

theorem sharpInequality_iff_imported : _root_.SharpMordellConjecture.SharpInequality ↔
    (_root_.ArithmeticCore.SmoothCurveData.PsiExists2 ∧ _root_.ArithmeticCore.SmoothCurveData.FamilyHeightConductorBound ∧ _root_.ArithmeticCore.SmoothCurveData.BadLocusFinite) :=
  and_congr ⟨psi_exists_up, exists_descent_step⟩ (and_congr ⟨sharp_mordell_all_up, sharp_mordell_all_down⟩ ⟨finite_bad_up, finite_bad_down⟩)

theorem comparisons_iff_imported : _root_.SharpMordellConjecture.Comparisons ↔
    (_root_.ArithmeticCore.SmoothCurveData.Complete2 ∧ _root_.ArithmeticCore.SmoothCurveData.Comparable2 ∧ _root_.ArithmeticCore.SmoothCurveData.PsiOfOne2 ∧
      _root_.ArithmeticCore.SmoothCurveData.EffectiveHeightConductorBound (_root_.ArithmeticCore.MilnorWood2.nestedBound2 24)) :=
  and_congr ⟨complete_up, complete_down⟩ (and_congr ⟨comparable_up, comparable_down⟩ (and_congr ⟨psi_of_one_up, oneOf⟩ sharp_mordell_all_level_24_iff))

theorem explicitConstantsForm_iff_imported : _root_.SharpMordellConjecture.ExplicitConstantsForm ↔
    (_root_.ArithmeticCore.SmoothCurveData.DiscIsPsi2 ∧ _root_.ArithmeticCore.SmoothCurveData.SharpMordellDisc2 (_root_.ArithmeticCore.MilnorWood2.nestedBound2 24) ∧
      _root_.ArithmeticCore.SmoothCurveData.DiscsOfWeil2 ∧ ∀ (F : Type) [Field F] [NumberField F] (P : _root_.ArithmeticCore.SmoothCurveData.Pair F),
        2 < 2 * P.C.genus2 + P.degree3 → IsGLB {h | P.DiscLe2 h} (_root_.ArithmeticCore.SmoothCurveData.discHeight2 F P)) :=
  and_congr ⟨disc_is_psi_up, disc_is_psi_down⟩ (and_congr sharp_mordell_disc_iff (and_congr ⟨discs_of_weil_up, discs_of_weil_down⟩ least))

theorem ackermannBoundsIff : _root_.SharpMordellConjecture.AckermannBounds ↔
    ((_root_.ArithmeticCore.SmoothCurveData.ModuliHeightConductorBound fun s => ack 19 (s + 5)) ∧
      (_root_.ArithmeticCore.SmoothCurveData.DiscMordell2 fun s => ack 19 (s + 5)) ∧
      _root_.ArithmeticCore.SmoothCurveData.HeightAckermannBounds2 ∧ _root_.ArithmeticCore.SmoothCurveData.ackermannPairBound ∧ _root_.ArithmeticCore.SmoothCurveData.ackermannCountBound) := by
  unfold _root_.SharpMordellConjecture.AckermannBounds
  rw [sharp_mordell_with_iff, disc_mordell_bound_iff, importedHeightAckermannBounds, importedCanonicalAckermannBounds, importedDivisorAckermannBounds]

theorem auxiliaryInequalities_iff_imported : _root_.SharpMordellConjecture.AuxiliaryInequalities ↔
    (_root_.ArithmeticCore.SmoothCurveData.WeilOfDiscs2 ∧ _root_.ArithmeticCore.SmoothCurveData.GenusZeroFourPointHeightExists ∧ _root_.ArithmeticCore.SmoothCurveData.HeightConductorInequality) :=
  and_congr ⟨weil_of_discs_up, lower_gauss_bound_proof⟩ (and_congr final_consequence ⟨sharp_mordell_up, unramified_lift_step⟩)

theorem families_iff_imported : _root_.SharpMordellConjecture.Families ↔
    ((∀ g n : ℕ, 2 < 2 * g + n → _root_.ArithmeticCore.SmoothCurveData.PointedHeight2 g n) ∧
      _root_.ArithmeticCore.SmoothCurveData.DivisorForms2 ∧ _root_.ArithmeticCore.SmoothCurveData.SplittingProperties2) :=
  and_congr (forall_congr' fun g => forall_congr' fun n => imp_congr_right fun _ => ⟨pointed_height_up g n, pointed_height_down g n⟩)
    (and_congr importedDivisorForms ⟨splitting_properties_up, splitting_properties_to_statement⟩)

theorem rings_iff_imported : _root_.SharpMordellConjecture.Rings ↔
    (_root_.ArithmeticCore.MilnorWood2.PointHeightDiagonal2 ∧ _root_.ArithmeticCore.MilnorWood2.PairHeightDiagonal2) :=
  Iff.of_eq (congrArg₂ And eq_point_height_diagonal eq_pair_height_diagonal)

end SharpMordellBridge

end
