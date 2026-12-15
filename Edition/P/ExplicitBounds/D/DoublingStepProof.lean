/- Reading edition
Proves the doubling step by finding a common finite coordinate set, an orthogonal renaming
and the parallelogram identity, bounding the new norm by √2 times the old plus errors.
-/

import P.ExplicitBounds.S.SwapIndependenceLemmas
import P.ExplicitBounds.O.OrthogonalRenamingExistence
import P.ExplicitBounds.C.CenteringFiltrationBoxSums
import P.Auxiliary.P.PrimeClassSizesAndHeightBounds
import P.Auxiliary.F.FiltrationTruncationGeometry
import P.Auxiliary.F.FiltrationRelativeIntegralBounds
import P.Auxiliary.F.FiltrationBoxSumAndComposition
import P.Auxiliary.F.FiniteCoordinatePermutationExtensions
import P.ExplicitBounds.E.ExplicitBoundStatementBundles

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.Symmetrization
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone

private theorem exists_common_finset {ι : Type} (W : Finset ι) (q : ι → Finset CoordSlot → Prop)
    (mono : ∀ i J J', J ⊆ J' → q i J → q i J') (h : ∀ i ∈ W, ∃ J, q i J) :
    ∃ N : Finset CoordSlot, ∀ i ∈ W, q i N := by
  classical
  choose! J hIndexJ using h
  exact ⟨W.sup J, fun i hi => mono i _ _ (Finset.le_sup hi) (hIndexJ i hi)⟩

private theorem le_sqrt_two_mul_add_of_sq_eq {X r D δ : ℝ} (hX : 0 ≤ X) (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (hX2 : X ^ 2 = 4 * r ^ 2 - D ^ 2) (hD : Real.sqrt 2 * r - δ ≤ D) :
    X ≤ Real.sqrt 2 * r + δ := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs1 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  refine (pow_le_pow_iff_left₀ hX (by positivity) two_ne_zero).1 ?_
  rcases le_total δ (Real.sqrt 2 * r) with hc | hc
  · nlinarith [pow_le_pow_left₀ (sub_nonneg.2 hc) hD 2, mul_nonneg (mul_nonneg hs0 hr) hδ]
  · nlinarith [mul_nonneg (sub_nonneg.2 hs1) hr, sq_nonneg D]

private theorem norm_add_rename_sq_eq {A : ArithmeticModel} (g : finiteRenamingGroup) (y : A.M.F) :
    norm2 (y ⊞₂ g • y).center2 ^ 2 = 4 * norm2 y.center2 ^ 2 - dist y (g • y) ^ 2 := by
  have hMassOne : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := A.mass
  have hCenteredNormInvariant : norm2 (g • y).center2 = norm2 y.center2 := MidpointSplitting.norm_truncation_modular_action g y
  have hSmulInvariant : (g • y).mean2 = y.mean2 := EquivariantModel.degree_actOn A.toEquivariantModel g y
  have hMeasurable2 := MetricCone.normOf_box_sq y.center2 (g • y).center2
  have hdist := MetricCone.dist_sq_eq_norm_sq_sub_inner y.center2 (g • y).center2
  have hDistSqCentered : dist y (g • y) ^ 2 = dist y.center2 (g • y).center2 ^ 2 := by
    rw [Filtration2.dist_sq_eq_truncation_add_degree hMassOne y (g • y), hSmulInvariant]
    ring
  rw [← ArithBounds.FiltrationCentering.centered_box_centered]
  rw [hCenteredNormInvariant] at hMeasurable2 hdist
  linarith

theorem doubling_step (hR : TowerApproximation2.generalApproximationStatements) : DoublingStep := by
  classical
  obtain ⟨-, -, -, hT, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, hIntegralEstimate2, -⟩ := hR
  intro A d n S I y e m hSetAux ⟨B₁, hB₁, hBSpec⟩ he hAux
  have hSmulFiniteInf : ∀ g : finiteRenamingGroup, S.IsBoundedFiniteIntegerStep (g • y) := fun g => by
    obtain ⟨hSet, hInt, hD⟩ := hSetAux
    obtain ⟨h₁, h₂, h₃⟩ := hIntegralEstimate2 d y S.quarterRootScale g hSet hInt
    exact ⟨h₁, h₂, h₃.le.trans hD⟩
  have hStepErrorNonneg : 0 ≤ S.stepApproximationError := Real.sqrt_nonneg _
  have hReduceSmul (P : Nat.Primes) (k : finiteRenamingGroup) : A.restrictValue P (k • y) = k • A.restrictValue P y := A.reduce_action P k y
  have hcard (B B' : Finset Nat.Primes) (h : (B.card : ℝ) ≤ m) (h' : (B'.card : ℝ) ≤ S.degreeErrorBudget) :
      ((B ∪ B').card : ℝ) ≤ m + S.degreeErrorBudget := by
    have : ((B ∪ B').card : ℝ) ≤ B.card + B'.card := by exact_mod_cast Finset.card_union_le B B'
    linarith
  obtain ⟨N₀, hN₀⟩ := exists_common_finset S.primeDivisors (fun P J => P ∉ B₁ → ∃ (Γ : Type) (E : SampleDomain → Γ)
      (w : (A.res P).M.F), DependsOn E ((I ∪ J : Finset CoordSlot) : Set CoordSlot) ∧
        Indep E (PrimeCoordinates.restrictTo I) ∧ (∀ h : finiteRenamingGroup, rename2 h E = E → h • w = w) ∧ dist (A.restrictValue P y) w ≤ e)
    (fun P J J' hIndexJ hq hP => by
      obtain ⟨Γ, E, w, hE, hw⟩ := hq hP
      exact ⟨Γ, E, w, hE.mono (Finset.coe_subset.2 (Finset.union_subset_union_right hIndexJ)), hw⟩)
    (fun P hP => by
      by_cases hNotMem17 : P ∈ B₁
      · exact ⟨∅, fun h => (h hNotMem17).elim⟩
      obtain ⟨Γ, E, w, hIndep36, hfix, hdist⟩ := hBSpec P hP hNotMem17
      obtain ⟨J, hIndexJ⟩ := hIndep36.1
      exact ⟨J, fun _ => ⟨Γ, E, w, hIndexJ.mono (Finset.coe_subset.2 Finset.subset_union_right), hIndep36,
        hfix, hdist⟩⟩)
  set K := N₀ \ I
  have hIK : I ∪ K = I ∪ N₀ := Finset.union_sdiff_self_eq_union
  obtain ⟨g, K', hK', hGSpec⟩ := PrimeCoordinates.exists_involutive_swap_disjoint K I
  have hKK' : Disjoint K' K := (Finset.disjoint_union_right.1 hK').1
  have hDisjointUnion : Disjoint I (K ∪ K') := Finset.disjoint_union_right.2
    ⟨Finset.disjoint_sdiff, (Finset.disjoint_union_right.1 hK').2.symm⟩
  have hDependsOn {Γ : Type} {E : SampleDomain → Γ} (hE : DependsOn E ((I ∪ N₀ : Finset CoordSlot) : Set CoordSlot))
      (hIndep36 : Indep E (PrimeCoordinates.restrictTo I)) :=
    swap_indep_law E I K K' g hDisjointUnion hKK' (by rwa [hIK]) hGSpec hIndep36
  obtain ⟨g', N', hNN', hMoveSpec, hRenamedSpec⟩ := exists_orthogonal_renaming y hSetAux.1 (I ∪ N₀)
  obtain ⟨B₃, hThirdSetBound, h₃⟩ := hT S y (g' • y) hSetAux (hSmulFiniteInf g')
  obtain ⟨P, hPMem, hNotMem17⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B₁ ∪ B₃) (t := S.primeDivisors) <|
      by
    have : ((B₁ ∪ B₃).card : ℝ) < S.primeDivisors.card := by
      linarith [hcard B₁ B₃ hB₁ hThirdSetBound, (Nat.cast_nonneg _ : (0 : ℝ) ≤ B₃.card).trans hThirdSetBound]
    exact_mod_cast this
  rw [Finset.mem_union, not_or] at hNotMem17
  obtain ⟨Γ, E, w, hWitness21, hIndep36, hfix, hdist⟩ := hN₀ P hPMem hNotMem17.1
  obtain ⟨-, -, hReductionBound2, -⟩ := h₃ P hPMem hNotMem17.2
  rw [hReduceSmul P g'] at hReductionBound2
  have heq := indep_dist_equal E w g g' hfix (hDependsOn hWitness21 hIndep36).1
    (PrimeCoordinates.indep_of_disjoint_supports (hRenamedSpec E hWitness21) hWitness21 hNN'.symm)
  have hlip : dist (A.restrictValue P y) (g • A.restrictValue P y) ≤ dist y (g • y) := by
    simpa [hReduceSmul] using (A.lipschitz_reduce P).dist_le_mul y (g • y)
  have a₁ := dist_triangle4 w (A.restrictValue P y) (g • A.restrictValue P y) (g • w)
  have a₂ := dist_triangle4 (A.restrictValue P y) w (g' • w) (g' • A.restrictValue P y)
  have b₁ := dist_smul g (A.restrictValue P y) w
  have b₂ := dist_smul g' w (A.restrictValue P y)
  have b₃ := dist_comm w (A.restrictValue P y)
  have hSqrtTwoNormLeDist : Real.sqrt 2 * norm2 y.center2 ≤ dist y (g' • y) := by
    have h₀ : 0 ≤ Real.sqrt 2 * norm2 y.center2 := mul_nonneg (Real.sqrt_nonneg _) (MetricCone.normOf_nonneg _)
    refine (pow_le_pow_iff_left₀ h₀ dist_nonneg two_ne_zero).1 ?_
    rw [hMoveSpec, mul_pow, Real.sq_sqrt (by norm_num)]
  have hnorm : norm2 (y ⊞₂ g • y).center2 ≤ Real.sqrt 2 * norm2 y.center2 + (4 * e + S.stepApproximationError) :=
    le_sqrt_two_mul_add_of_sq_eq (MetricCone.normOf_nonneg _) (MetricCone.normOf_nonneg _) (by linarith)
      (norm_add_rename_sq_eq g y) (by linarith)
  obtain ⟨B₂, hB₂, h₂⟩ := hT S y (g • y) hSetAux (hSmulFiniteInf g)
  refine ⟨g, ⟨K ∪ K', hDisjointUnion, (PrimeCoordinates.isInvolutiveSwap.renaming hGSpec).1⟩, hnorm, B₁ ∪ B₂, hcard B₁ B₂ hB₁ hB₂,
    fun Q hQ hQNotMemUnion => ?_⟩
  rw [Finset.mem_union, not_or] at hQNotMemUnion
  obtain ⟨Γ, E, w, hWitness21, hIndep36, hfix, hdist⟩ := hN₀ Q hQ hQNotMemUnion.1
  obtain ⟨-, hMeasurable2, -, -⟩ := h₂ Q hQ hQNotMemUnion.2
  rw [hReduceSmul Q g] at hMeasurable2
  refine ⟨Γ × Γ, PrimeCoordinates.pair2 (rename2 g E) E, w ⊞₂ g • w, (hDependsOn hWitness21 hIndep36).2, fun h hh => ?_, ?_⟩
  · have hRenameFixed : rename2 h (rename2 g E) = rename2 g E := congrArg (fun F ω => (F ω).1) hh
    have hw : h • w = w := hfix h (congrArg (fun F ω => (F ω).2) hh)
    have hSmulFixed : h • g • w = g • w := by
      have hc := hfix (g⁻¹ * h * g) <| by
        change rename2 g⁻¹ (rename2 h (rename2 g E)) = E
        rw [hRenameFixed]; exact funext fun ω => congrArg E (g.1.symm_apply_apply ω)
      rwa [mul_smul, mul_smul, inv_smul_eq_iff] at hc
    exact (EquivariantModel.actOn_add (A.res Q) h w (g • w)).trans (congrArg₂ (· ⊞₂ ·) hw hSmulFixed)
  · have := MetricCone.dist_box_eq_of_compatible (A.restrictValue Q y) (g • A.restrictValue Q y) w (g • w)
    have := dist_smul g (A.restrictValue Q y) w
    linarith [dist_triangle (A.restrictValue Q (y ⊞₂ g • y)) (A.restrictValue Q y ⊞₂ g • A.restrictValue Q y) (w ⊞₂ g • w)]

end ArithBounds.Symmetrization
