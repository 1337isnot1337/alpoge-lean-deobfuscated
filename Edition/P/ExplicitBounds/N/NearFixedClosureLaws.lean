/- Reading edition
Proves near-fixed closure under nonnegative scaling, metric perturbations, and
Filtration2.comp with 1-Lipschitz MonotoneWithLinearGrowth maps via map_comp_comm. Proves
pullback assuming CouplingLaws and box-sum closure assuming generalApproximationStatements.
-/

import P.ExplicitBounds.S.SymmetrizationLawStatements
import P.Auxiliary.M.MetricConeInnerProductsAndAddition
import P.Auxiliary.F.FiltrationBoxSumAndComposition
import P.Auxiliary.F.FiltrationSumAndProfileCalculus
import P.Auxiliary.C.ConeGenerationAndReduction
import P.Auxiliary.E.EquivariantFiltrationModelErgodicity
import P.ExplicitBounds.E.ExplicitBoundStatementBundles

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.Symmetrization
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone

private theorem map_comp_comm {L L' : Type*} [CompleteValuedLattice L] [CompleteValuedLattice L'] (f : L →o L') (hValEq) (ht : f ⊤ = ⊤)
    {φ : ℝ → ℝ} (h : Filtration2.MonotoneWithLinearGrowth φ) (hc : Continuous φ) (x : Filtration2 L) :
    Filtration2.map2 f hValEq ht (Filtration2.comp φ h x) = Filtration2.comp φ h (Filtration2.map2 f hValEq ht x) := by
  ext a
  rw [Filtration2.step_map]
  by_cases h1 : ∀ b, a ≤ φ b
  · rw [Filtration2.FiltrationCalculus.step_comp_eq_top h _ h1, Filtration2.FiltrationCalculus.step_comp_eq_top h _ h1, ht]
  by_cases h2 : ∀ b, φ b < a
  · rw [Filtration2.FiltrationCalculus.step_comp_eq_bot h _ h2,
      Filtration2.FiltrationCalculus.step_comp_eq_bot h _ h2, Filtration2.map_bot_of_val_eq f hValEq]
  push Not at h1 h2
  obtain ⟨b₀, hb₀⟩ := h1
  have hbdd : BddBelow {b | a ≤ φ b} := ⟨b₀, fun b hb =>
    le_of_not_gt fun hlt => (hb.trans (h.mono hlt.le)).not_gt hb₀⟩
  have hmem : a ≤ φ (sInf {b | a ≤ φ b}) :=
    (isClosed_le continuous_const hc).csInf_mem h2 hbdd
  have hiff : ∀ b, a ≤ φ b ↔ sInf {b | a ≤ φ b} ≤ b := fun b =>
    ⟨fun hb => csInf_le hbdd hb, fun hb => hmem.trans (h.mono hb)⟩
  rw [Filtration2.FiltrationCalculus.step_comp_of_iff h _ hiff, Filtration2.FiltrationCalculus.step_comp_of_iff h _ hiff]
  rfl

theorem near_fixed_pullback (hV : CouplingLaws) : NearFixedPullback := by
  intro A d n S σ _ _ τ _ _ F Z w y e p m m' Φ hT hw hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hV
  obtain ⟨B, hB, hT⟩ := hT
  obtain ⟨B', hB', hM⟩ := hM
  refine ⟨B ∪ B', ?_, fun P hP hNotMem17 E hE => ?_⟩
  · calc ((B ∪ B').card : ℝ) ≤ B.card + B'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ m + m' := add_le_add hB hB'
  rw [Finset.mem_union, not_or] at hNotMem17
  obtain ⟨hs, hc⟩ := hM P hP hNotMem17.2
  have hPhiSpec := hH _ F E p Z (Φ P) hE hs hc
  refine ⟨w P fun β ω => Φ P (fun α => E α ω) β, fun g hg => ?_, hT P hP hNotMem17.1 _ hPhiSpec⟩
  rw [hw P hP _ g hPhiSpec.1]
  congr 1
  funext β ω
  exact congrArg (fun v => Φ P v β) (funext fun α => congrFun (hg α) ω)

theorem near_fixed_add (hR : TowerApproximation2.generalApproximationStatements) : NearFixedAdd := by
  intro A d n S σ _ _ F y y' e e' p m m' h h' hy hy'
  obtain ⟨-, -, -, hT, -⟩ := hR
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  refine ⟨B ∪ B' ∪ C, ?_, fun P hP hNotMem17 E hE => ?_⟩
  · calc ((B ∪ B' ∪ C).card : ℝ) ≤ B.card + B'.card + C.card := by
          exact_mod_cast (Finset.card_union_le _ _).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ ≤ m + m' + S.degreeErrorBudget := by gcongr
  simp only [Finset.mem_union, not_or] at hNotMem17
  obtain ⟨⟨hP₁, hP₂⟩, hP₃⟩ := hNotMem17
  obtain ⟨u, hu, d₁⟩ := hw P hP hP₁ E hE
  obtain ⟨u', hu', d₂⟩ := hw' P hP hP₂ E hE
  refine ⟨u ⊞₂ u', fun g hg => ?_, ?_⟩
  · change (A.res P).actOn g (u ⊞₂ u') = u ⊞₂ u'
    rw [EquivariantModel.actOn_add]
    exact congrArg₂ (· ⊞₂ ·) (hu g hg) (hu' g hg)
  · have t := (hc P hP hP₃).2.1
    have hConeMetricBound := AuxiliaryTheory.MetricCone.dist_box_le_add_dist (A.reduceFiltration P y) (A.reduceFiltration P y') u u'
    have hDistTriangle := dist_triangle (A.reduceFiltration P (y ⊞₂ y')) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P y') (u ⊞₂ u')
    linarith

theorem near_fixed_smul : NearFixedSmul := by
  intro A d n S σ _ _ F y e p m ξ ⟨B, hB, hw⟩
  refine ⟨B, hB, fun P hP hNotMem17 E hE => ?_⟩
  obtain ⟨u, hu, hd⟩ := hw P hP hNotMem17 E hE
  refine ⟨ξ • u, fun g hg => ?_, ?_⟩
  · change (A.res P).actOn g (ξ • u) = ξ • u
    rw [EquivariantModel.actOn_smul]
    exact congrArg (ξ • ·) (hu g hg)
  · rw [ArithmeticModel.reduce_smul, AuxiliaryTheory.MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left hd ξ.coe_nonneg

theorem near_fixed_of_dist : NearFixedOfDist := by
  intro A d n S σ _ _ F y y' e e' p m ⟨B, hB, hw⟩ hd
  refine ⟨B, hB, fun P hP hNotMem17 E hE => ?_⟩
  obtain ⟨u, hu, hu'⟩ := hw P hP hNotMem17 E hE
  refine ⟨u, hu, ?_⟩
  have hReduceDistLe : dist (A.reduceFiltration P y') (A.reduceFiltration P y) ≤ dist y' y := by
    simpa using (AuxiliaryTheory.ArithmeticModel.lipschitz_reduce (A := A) P).dist_le_mul y' y
  linarith [dist_triangle (A.reduceFiltration P y') (A.reduceFiltration P y) u]

theorem near_fixed_comp : NearFixedComp := by
  intro A d n S σ _ _ F y e p m φ hφ hL ⟨B, hB, hw⟩
  refine ⟨B, hB, fun P hP hNotMem17 E hE => ?_⟩
  obtain ⟨u, hu, hd⟩ := hw P hP hNotMem17 E hE
  refine ⟨Filtration2.comp φ hφ u, fun g hg => ?_, ?_⟩
  · exact (map_comp_comm ⟨((A.res P).act.hom g).app Unit, OrderHomClass.mono _⟩
      ((A.res P).hActDim g Unit) (((A.res P).act.hom g).app Unit).map_top' hφ hL.continuous
      u).trans (congrArg (Filtration2.comp φ hφ) (hu g hg))
  · have hReduceComp : A.reduceFiltration P (Filtration2.comp φ hφ y) = Filtration2.comp φ hφ (A.reduceFiltration P y) :=
      map_comp_comm (A.red P (ι := Unit)) (A.dim_red P) (A.reduction_top P) hφ hL.continuous y
    rw [hReduceComp]
    simpa using ((Filtration2.lipschitz_comp hφ hL).dist_le_mul _ _).trans (by simpa using hd)

end ArithBounds.Symmetrization
