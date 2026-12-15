/- Reading edition
Proves closure facts for profiles, lists and box folds, then regroups the three-part layer
plus an extra layer into band-wise box sums using restrictions to the high, resonance and
remainder bands.
-/

module

public import P.Zeta.T.ThreePartDecompositionBounds
public import P.Zeta.B.BandTableMeasurability
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.D.DisjointSupportOrthogonality
public import P.Zeta.B.BandRestrictedTables
public import P.Zeta.B.BoxSumInterchange
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.S.ScaleBudgetsAndStabilizerApproximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.LayerDecomposition.MonomialConstruction2

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.GridApproximation ZetaTheory.LayerDecomposition

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ}
  {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}

private theorem decreasingProfile_add {a b : ℕ → ℝ → ℝ≥0} (ha : ZeroEstimates.IsDecreasingProfile n a) (hb : ZeroEstimates.IsDecreasingProfile n b) :
    ZeroEstimates.IsDecreasingProfile n (a + b) := by
  obtain ⟨ham, ⟨boundA, hABound⟩, hMa, hza⟩ := ha
  obtain ⟨hBm, ⟨boundB, hBBound⟩, hmb, hzb⟩ := hb
  refine ⟨fun m => (ham m).add (hBm m), ⟨boundA + boundB, fun m μ => add_le_add (hABound m μ) (hBBound m μ)⟩,
    fun m μ => add_le_add (hMa m μ) (hmb m μ), fun m hm => ?_⟩
  rw [Pi.add_apply, hza m hm, hzb m hm, add_zero]

private theorem zero_table_bounded : IsDecreasingTable n (0 : ProfileFamily r) := fun _ =>
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem list_sum_bounded {κ : Type} (l : List κ) (m : κ → ProfileFamily r) (hm : ∀ k, IsDecreasingTable n (m k)) :
    IsDecreasingTable n (l.map m).sum := by
  induction l with
  | nil => exact zero_table_bounded
  | cons k l ih => exact fun i => decreasingProfile_add (hm k i) (ih i)

private theorem layer_zero_eq_zero {Z' : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hZ' : Uniform2 Z') (v : IntegralProjectivePoint) :
    nodeShellPoint S n (0 : ProfileFamily r) Z' v = 0 := by
  have h0 : (0 : ProfileFamily r) = (0 : ℝ≥0) • (0 : ProfileFamily r) := (_root_.zero_smul ℝ≥0 (0 : ProfileFamily r)).symm
  rw [h0, windowTerm_smul S zero_table_bounded 0 hZ' v, MetricCone.zero_smul2]

private theorem layer_sum_eq_foldr_box {Z' : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hZ' : Uniform2 Z') {κ : Type}
    (l : List κ) (m : κ → ProfileFamily r) (hm : ∀ k, IsDecreasingTable n (m k)) (hc : ∀ k i, m k i = m k 0) (v : IntegralProjectivePoint)
    (u : κ → IntegralProjectivePoint) :
    nodeShellPoint S n (l.map m).sum Z' v = (l.map fun k => nodeShellPoint S n (m k) Z' (u k)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simpa using layer_zero_eq_zero S hZ' v
  | cons k l ih =>
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    rw [nodeShellPoint_add S (hm k) (list_sum_bounded l m hm) hZ' v, ih, nodeShellPoint_of_constant_rows S (hm k) (hc k) hZ' v,
      nodeShellPoint_of_constant_rows S (hm k) (hc k) hZ' (u k)]

private theorem boxClosure_band_mono {Z' : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} {I J : Set ℝ} (hIJ : I ⊆ J)
    {x : W.M.F} (hx : BoxClosure (supportedValues S n Z' I) x) : BoxClosure (supportedValues S n Z' J) x := by
  induction hx with
  | pt h =>
    obtain ⟨t, v, ht, hI, rfl⟩ := h
    exact BoxClosure.pt ⟨t, v, ht, fun i j μ hμ => hI i j μ fun h => hμ (hIJ h), rfl⟩
  | box _ _ ihx ihy => exact BoxClosure.box ihx ihy

private theorem foldr_box_mem_boxClosure {Z' : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hZ' : Uniform2 Z') {I : Set ℝ}
    (l : List W.M.F) (hl : ∀ x ∈ l, BoxClosure (supportedValues S n Z' I) x) :
    BoxClosure (supportedValues S n Z' I) (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact BoxClosure.pt ⟨0, none, zero_table_bounded, fun _ _ _ _ => rfl, (layer_zero_eq_zero S hZ' none).symm⟩
  | cons x l ih =>
    exact BoxClosure.box (hl x List.mem_cons_self) (ih fun y hy => hl y (List.mem_cons_of_mem x hy))

private theorem foldr_box_fixed {Γ : Type} {Z' : SampleDomain → Γ} (l : List W.M.F) (hl : ∀ x ∈ l, Invariant2 Z' x) :
    Invariant2 Z' (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact ImportedChain.fixedByStabilizer_zero Z'
  | cons x l ih =>
    exact EquivariantPartitions.fixed_box (hl x List.mem_cons_self) (ih fun y hy => hl y (List.mem_cons_of_mem x hy))

private theorem resonanceBand_disjoint (a : ℝ) (B : Set ℝ) {e e' : ℕ} (hNonzero : e ≠ e') :
    Disjoint (nearMultipleSet a B e) (nearMultipleSet a B e') := by
  rw [Set.disjoint_left]
  intro μ h h'
  have h1 : |a - e * μ| < μ / 3 := h.2
  have h2 : |a - e' * μ| < μ / 3 := h'.2
  obtain ⟨h1l, h1r⟩ := abs_lt.mp h1
  obtain ⟨hAbsLower, hAbsUpper⟩ := abs_lt.mp h2
  have hμ : 0 < μ := by linarith
  rcases Nat.lt_or_gt_of_ne hNonzero with hl | hl
  · have hc : (e : ℝ) + 1 ≤ e' := by exact_mod_cast hl
    have := mul_le_mul_of_nonneg_right hc hμ.le
    linarith
  · have hc : (e' : ℝ) + 1 ≤ e := by exact_mod_cast hl
    have := mul_le_mul_of_nonneg_right hc hμ.le
    linarith

theorem threePart_box_regroup (hW : ZeroEstimates.StandardWindowConventions) (hn : 1 ≤ n) (L : LayerData p n) {B : Set ℝ} (hB : isIndicatorOn L B)
    {SquareMatrix : ProfileFamily r} (hTableValid : IsDecreasingTable n SquareMatrix) (hEqFirstOutsideSupport : ∀ i j μ, μ ∉ highRange L.a → SquareMatrix i j μ = SquareMatrix 0 j μ)
    {Z₁ : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hZAux5 : Uniform2 fun ω => (Z ω, Z₁ ω)) (s : IntegralProjectivePoint) (u : ℕ → IntegralProjectivePoint) :
    threePartDecomposition S L B Z s u ⊞₂ nodeShellPoint S n SquareMatrix Z₁ s =
      ((nodeShellPoint S n (highWeightTable r L.a L.b L.c) Z s ⊞₂ nodeShellPoint S n (restrictTable (highRange L.a) SquareMatrix) Z₁ s) ⊞₂
          coneSum (oddMultiples L.a L.lo) (fun e => nodeShellPoint S n (oddResonanceTable r L.a L.c L.weightDepth B e) Z (u e) ⊞₂
            nodeShellPoint S n (restrictTable (nearMultipleSet L.a B e) SquareMatrix) Z₁ (u e))) ⊞₂
        (nodeShellPoint S n (remainderTable r L.a L.lo L.b L.c B) Z s ⊞₂ nodeShellPoint S n (restrictTable (remainderRange L.a L.lo B) SquareMatrix) Z₁ s) := by
  classical
  have hMeasB : MeasurableSet B := hB.1
  have hNondegZOne : Uniform2 Z₁ := hZAux5.snd
  have hNondegZ : Uniform2 Z := hZAux5.toPaired
  have hI : Indep Z₁ Z := (Uniform2.linear_independent_of_cover hZAux5).symm
  set E := oddMultiples L.a L.lo with hE
  have hMeasUnion : MeasurableSet (⋃ e ∈ E, nearMultipleSet L.a B e) :=
    Finset.measurableSet_biUnion _ fun e _ => measurableSet_resonanceBand hMeasB e
  have hMeasBase : MeasurableSet (highRange L.a) := measurableSet_highRange _
  have hMeasLower : MeasurableSet (remainderRange L.a L.lo B) := measurableSet_remainderRange hMeasB
  have hDisjointBaseUnion : Disjoint (highRange L.a) (⋃ e ∈ E, nearMultipleSet L.a B e) := by
    rw [Set.disjoint_left]
    intro μ h1 h2
    simp only [Set.mem_iUnion] at h2
    obtain ⟨e, _, he⟩ := h2
    exact he.1.2 h1
  have hBaseRestriction : IsDecreasingTable n (restrictTable (highRange L.a) SquareMatrix) := restrictTable_bounded hMeasBase hTableValid
  have hMU : IsDecreasingTable n (restrictTable (⋃ e ∈ E, nearMultipleSet L.a B e) SquareMatrix) := restrictTable_bounded hMeasUnion hTableValid
  have hPieceRestriction : ∀ e, IsDecreasingTable n (restrictTable (nearMultipleSet L.a B e) SquareMatrix) := fun e => restrictTable_bounded (measurableSet_resonanceBand hMeasB e) hTableValid
  have hMr : IsDecreasingTable n (restrictTable (remainderRange L.a L.lo B) SquareMatrix) := restrictTable_bounded hMeasLower hTableValid
  have hSumMem2 : IsDecreasingTable n (restrictTable (highRange L.a) SquareMatrix + restrictTable (⋃ e ∈ E, nearMultipleSet L.a B e) SquareMatrix) :=
    fun i => decreasingProfile_add (hBaseRestriction i) (hMU i)
  have hConstIdx : ∀ e (i : Fin (r + 1)), restrictTable (nearMultipleSet L.a B e) SquareMatrix i = restrictTable (nearMultipleSet L.a B e) SquareMatrix 0 := by
    intro e i
    funext j μ
    simp only [restrictTable]
    by_cases h : μ ∈ nearMultipleSet L.a B e
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      exact hEqFirstOutsideSupport i j μ h.1.2
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
  have hRestrictionSplit : SquareMatrix = restrictTable (highRange L.a) SquareMatrix + restrictTable (⋃ e ∈ E, nearMultipleSet L.a B e) SquareMatrix + restrictTable (remainderRange L.a L.lo B) SquareMatrix := by
    funext i j μ
    simp only [Pi.add_apply, restrictTable]
    show SquareMatrix i j μ = (highRange L.a).indicator (SquareMatrix i j) μ + (⋃ e ∈ E, nearMultipleSet L.a B e).indicator (SquareMatrix i j) μ +
      (highRange L.a ∪ ⋃ e ∈ E, nearMultipleSet L.a B e)ᶜ.indicator (SquareMatrix i j) μ
    by_cases h1 : μ ∈ highRange L.a
    · have h2 : μ ∉ ⋃ e ∈ E, nearMultipleSet L.a B e := fun h => Set.disjoint_left.mp hDisjointBaseUnion h1 h
      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
        Set.indicator_of_notMem (show μ ∉ (highRange L.a ∪ ⋃ e ∈ E, nearMultipleSet L.a B e)ᶜ from fun h => h (Or.inl h1)),
        add_zero, add_zero]
    · by_cases h2 : μ ∈ ⋃ e ∈ E, nearMultipleSet L.a B e
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
          Set.indicator_of_notMem (show μ ∉ (highRange L.a ∪ ⋃ e ∈ E, nearMultipleSet L.a B e)ᶜ from fun h => h (Or.inr h2)),
          zero_add, add_zero]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
          Set.indicator_of_mem (show μ ∈ (highRange L.a ∪ ⋃ e ∈ E, nearMultipleSet L.a B e)ᶜ from fun h => h.elim h1 h2),
          zero_add, zero_add]
  have hUnionRestrictionSum : restrictTable (⋃ e ∈ E, nearMultipleSet L.a B e) SquareMatrix = (E.toList.map fun e => restrictTable (nearMultipleSet L.a B e) SquareMatrix).sum := by
    funext i j μ
    rw [Finset.sum_map_toList]
    simp only [Finset.sum_apply, restrictTable]
    exact Finset.indicator_biUnion_apply E (fun e => nearMultipleSet L.a B e)
      (fun e _ e' _ hNonzero => resonanceBand_disjoint L.a B hNonzero) μ
  have hM : nodeShellPoint S n SquareMatrix Z₁ s = (nodeShellPoint S n (restrictTable (highRange L.a) SquareMatrix) Z₁ s ⊞₂
      nodeShellPoint S n (restrictTable (⋃ e ∈ E, nearMultipleSet L.a B e) SquareMatrix) Z₁ s) ⊞₂ nodeShellPoint S n (restrictTable (remainderRange L.a L.lo B) SquareMatrix) Z₁ s := by
    calc nodeShellPoint S n SquareMatrix Z₁ s
        = nodeShellPoint S n (restrictTable (highRange L.a) SquareMatrix + restrictTable (⋃ e ∈ E, nearMultipleSet L.a B e) SquareMatrix + restrictTable (remainderRange L.a L.lo B) SquareMatrix) Z₁ s :=
          congrArg (fun t : ProfileFamily r => nodeShellPoint S n t Z₁ s) hRestrictionSplit
      _ = _ := by rw [nodeShellPoint_add S hSumMem2 hMr hNondegZOne s, nodeShellPoint_add S hBaseRestriction hMU hNondegZOne s]
  have hAddEq2 : nodeShellPoint S n (restrictTable (highRange L.a) SquareMatrix) Z₁ s ⊞₂ nodeShellPoint S n (restrictTable (⋃ e ∈ E, nearMultipleSet L.a B e) SquareMatrix) Z₁ s =
      nodeShellPoint S n (restrictTable (highRange L.a) SquareMatrix + restrictTable (⋃ e ∈ E, nearMultipleSet L.a B e) SquareMatrix) Z₁ s :=
    (nodeShellPoint_add S hBaseRestriction hMU hNondegZOne s).symm
  have hUnionEvalEq : nodeShellPoint S n (restrictTable (⋃ e ∈ E, nearMultipleSet L.a B e) SquareMatrix) Z₁ s =
      coneSum E (fun e => nodeShellPoint S n (restrictTable (nearMultipleSet L.a B e) SquareMatrix) Z₁ (u e)) := by
    rw [hUnionRestrictionSum, layer_sum_eq_foldr_box S hNondegZOne _ _ hPieceRestriction hConstIdx s u]
    rfl
  have hEvalFixedZ : Invariant2 Z (nodeShellPoint S n (highWeightTable r L.a L.b L.c) Z s) := nodeShellPoint_fixedByStabilizer S (HighLayerGram.highTable_bounded_reexport L) hNondegZ s
  have hFc : Invariant2 Z (nodeShellPoint S n (remainderTable r L.a L.lo L.b L.c B) Z s) := nodeShellPoint_fixedByStabilizer S (HighLayerGram.remainderTable_bounded L hMeasB) hNondegZ s
  have hFE : Invariant2 Z (coneSum E fun e => nodeShellPoint S n (oddResonanceTable r L.a L.c L.weightDepth B e) Z (u e)) := by
    refine foldr_box_fixed _ fun x hx => ?_
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    exact nodeShellPoint_fixedByStabilizer S (HighLayerGram.oddResonanceTable_bounded L hMeasB e) hNondegZ (u e)
  have hBasePolar := nodeShellPoint_inFixedPolar S hBaseRestriction hNondegZOne s
  have hUnionPolar := nodeShellPoint_inFixedPolar S hMU hNondegZOne s
  have hRemainderPolar := nodeShellPoint_inFixedPolar S hMr hNondegZOne s
  have hPolarSum2 : InFixedPolar (nodeShellPoint S n (restrictTable (highRange L.a) SquareMatrix) Z₁ s ⊞₂ nodeShellPoint S n (restrictTable (⋃ e ∈ E, nearMultipleSet L.a B e) SquareMatrix) Z₁ s) := by
    rw [hAddEq2]; exact nodeShellPoint_inFixedPolar S hSumMem2 hNondegZOne s
  have hPolarTriple : InFixedPolar ((nodeShellPoint S n (restrictTable (highRange L.a) SquareMatrix) Z₁ s ⊞₂ nodeShellPoint S n (restrictTable (⋃ e ∈ E, nearMultipleSet L.a B e) SquareMatrix) Z₁ s) ⊞₂
      nodeShellPoint S n (restrictTable (remainderRange L.a L.lo B) SquareMatrix) Z₁ s) := by
    rw [← hM]; exact nodeShellPoint_inFixedPolar S hTableValid hNondegZOne s
  have hBaseFixed := nodeShellPoint_fixedByStabilizer S hBaseRestriction hNondegZOne s
  have hUnionFixed := nodeShellPoint_fixedByStabilizer S hMU hNondegZOne s
  have hRemainderFixed := nodeShellPoint_fixedByStabilizer S hMr hNondegZOne s
  have hTripleProductFormula := (indep_product_formulas hI hPolarSum2 hRemainderPolar hPolarTriple (EquivariantPartitions.fixed_box hBaseFixed hUnionFixed) hRemainderFixed (EquivariantPartitions.fixed_box hEvalFixedZ hFE) hFc).2.2
  have hPairProductFormula := (indep_product_formulas hI hBasePolar hUnionPolar hPolarSum2 hBaseFixed hUnionFixed hEvalFixedZ hFE).2.2
  have hUnionFormula := boxSum_box_boxSum_eq S hW hn hZAux5 E (fun e => nearMultipleSet L.a B e) (fun e => measurableSet_resonanceBand hMeasB e)
    (fun e _ e' _ hNonzero => resonanceBand_disjoint L.a B hNonzero) (fun e => oddResonanceTable r L.a L.c L.weightDepth B e)
    (fun e => restrictTable (nearMultipleSet L.a B e) SquareMatrix) (fun e => HighLayerGram.oddResonanceTable_bounded L hMeasB e) hPieceRestriction
    (fun e i j μ h => Set.indicator_of_notMem h _) (fun e i j μ h => Set.indicator_of_notMem h _) u
  simp only [threePartDecomposition]
  rw [hM, box_comm _ (_ ⊞₂ nodeShellPoint S n (restrictTable (remainderRange L.a L.lo B) SquareMatrix) Z₁ s), ← hTripleProductFormula, ← hPairProductFormula,
    box_comm (nodeShellPoint S n (restrictTable (highRange L.a) SquareMatrix) Z₁ s), box_comm (nodeShellPoint S n (restrictTable (remainderRange L.a L.lo B) SquareMatrix) Z₁ s),
    box_comm (nodeShellPoint S n (restrictTable (⋃ e ∈ E, nearMultipleSet L.a B e) SquareMatrix) Z₁ s), hUnionEvalEq, hUnionFormula]

end ZetaTheory.LayerDecomposition.MonomialConstruction2
