/- Reading edition
Defines the high, resonance and remainder decomposition of a layer, proves Gram
superadditivity over box sums and disjointness of resonance bands, and bounds the squared
decomposition error by the budget.
-/

module
public import P.Zeta.W.WeightTableLayerDefinitions
public import P.Zeta.D.DisjointSupportOrthogonality
public import P.Zeta.R.ResonanceNormGramBound
public import P.Zeta.B.BandTableMeasurability
public import P.Zeta.L.LinearTableSplitGram
public import P.Zeta.I.InterpolatedLayerNormBound
public import P.Zeta.R.RemainderLayerGramBound
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.PrimeCoordinates.T.TransportedProjectiveLinePairs
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.LayerDecomposition

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.GridApproximation

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ}
  {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}

def threePartDecomposition (L : LayerData p n) (B : Set ℝ) (Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)) (s : IntegralProjectivePoint) (u : ℕ → IntegralProjectivePoint) :
    W.M.F :=
  nodeShellPoint S n (highWeightTable r L.a L.b L.c) Z s ⊞₂
    (coneSum (oddMultiples L.a L.lo) fun e => nodeShellPoint S n (oddResonanceTable r L.a L.c L.weightDepth B e) Z (u e)) ⊞₂
    nodeShellPoint S n (remainderTable r L.a L.lo L.b L.c B) Z s

namespace DecompositionBounds2

theorem sum_gram_le_gram_foldr (z : W.M.F) (l : List W.M.F) :
    (l.map (pairing2 z)).sum ≤ pairing2 z (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    have h := inner_box_left_of_compatible z x (l.foldr (· ⊞₂ ·) 0)
    linarith

theorem sum_gram_le_gram_finset_box_sum4 {σ : Type} (z : W.M.F) (s : Finset σ) (u : σ → W.M.F) :
    ∑ i ∈ s, pairing2 z (u i) ≤ pairing2 z (coneSum s u) := by
  have h := sum_gram_le_gram_foldr z (s.toList.map u)
  rw [List.map_map, Finset.sum_map_toList] at h
  exact h

theorem foldr_eq_zero_or_boxClosure {G : Set W.M.F} (l : List W.M.F) (hl : ∀ x ∈ l, x ∈ G) :
    l.foldr (· ⊞₂ ·) 0 = 0 ∨ BoxClosure G (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact Or.inl rfl
  | cons x l ih =>
    have hx : x ∈ G := hl x (by simp)
    right
    rcases ih (fun y hy => hl y (by simp [hy])) with h | h
    · simp only [List.foldr_cons]
      rw [h, box_zero]
      exact BoxClosure.pt hx
    · exact BoxClosure.box (BoxClosure.pt hx) h

theorem boxSum_eq_zero_or_boxClosure {σ : Type} {G : Set W.M.F} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, u i ∈ G) : coneSum s u = 0 ∨ BoxClosure G (coneSum s u) := by
  refine foldr_eq_zero_or_boxClosure (s.toList.map u) ?_
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact hu i (Finset.mem_toList.1 hi)

theorem supportedIn_mono3 {I J : Set ℝ} (hIJ : I ⊆ J) {t : ProfileFamily r} (ht : supportedIn I t) : supportedIn J t :=
  fun i j μ hμ => ht i j μ fun h => hμ (hIJ h)

theorem pairwiseDisjoint_resonanceBands (a : ℝ) (B : Set ℝ) (s : Finset ℕ) :
    Set.PairwiseDisjoint (s : Set ℕ) fun e => nearMultipleSet a B e := by
  intro e _ e' _ hExponentsNe
  show Disjoint (nearMultipleSet a B e) (nearMultipleSet a B e')
  refine Set.disjoint_left.2 fun μ h1 h2 => ?_
  have hAbsSubEMu : |a - e * μ| < μ / 3 := h1.2
  have h2' : |a - e' * μ| < μ / 3 := h2.2
  have hμ : 0 < μ := by
    have := abs_nonneg (a - e * μ)
    linarith
  rcases abs_lt.1 hAbsSubEMu with ⟨hSubEMuLower, h1b⟩
  rcases abs_lt.1 h2' with ⟨hSubEPrimeMuLower, h2b⟩
  rcases Nat.lt_or_gt_of_ne hExponentsNe with h | h
  · have hc : (e : ℝ) + 1 ≤ e' := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right hc hμ.le
    nlinarith
  · have hc : (e' : ℝ) + 1 ≤ e := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right hc hμ.le
    nlinarith

end DecompositionBounds2

theorem exists_decomposition_dist_sq_le (hW : ZeroEstimates.StandardWindowConventions) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : LayerData p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → IntegralProjectivePoint)
    (hℓ : ∀ v, (ℓ v).weightLevelSet p = v) {B : Set ℝ} (hB : isIndicatorOn L B)
    (s : IntegralProjectivePoint) :
    ∃ u : ℕ → IntegralProjectivePoint, ∀ Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n), Uniform2 Z →
      dist (interpolatedLayer S L r N ℓ (fun _ => 0) Z s)
        (threePartDecomposition S L B Z s u ⊞₂ fibreInterp p N (fun _ => (0 : W.M.F)) (s.weightLevelSet p)) ^ 2 ≤ logPrimeErrorBound p r n := by
  classical
  have hLevelSpec := HighLayerGram.highTable_bounded_reexport (r := r) L
  have hLevelSpecAt := fun e => HighLayerGram.oddResonanceTable_bounded (r := r) L hB.1 e
  have hLevelBound := HighLayerGram.remainderTable_bounded (r := r) L hB.1
  have hOddNodeExists : ∀ e : ℕ, ∃ v : IntegralProjectivePoint, Odd e → ∀ Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n), Uniform2 Z →
      norm2 (nodeShellPoint S n (oddResonanceTable r L.a L.c L.weightDepth B e) Z v) ^ 2 ≤
        pairing2 (interpolatedLayer S L r N ℓ (fun _ => 0) Z s) (nodeShellPoint S n (oddResonanceTable r L.a L.c L.weightDepth B e) Z v) := by
    intro e
    by_cases he : Odd e
    · have hfix : ∀ v ∈ N, Invariant2 (fun _ : SampleDomain => ()) ((fun _ => (0 : W.M.F)) v) := fun _ _ g _ => action_zero g
      obtain ⟨v, hNodeSpec⟩ := exists_resonance_norm_sq_le_gram S hW hn hp hrp L hN ℓ hℓ hB he s
      exact ⟨v, fun _ Z hDataZ => hNodeSpec Z hfix hDataZ (FiniteProbability.indep_const_unit hDataZ.1)⟩
    · exact ⟨s, fun h => absurd h he⟩
  choose u hu' using hOddNodeExists
  refine ⟨u, fun Z hDataZ => ?_⟩
  have hu : ∀ e : ℕ, Odd e → norm2 (nodeShellPoint S n (oddResonanceTable r L.a L.c L.weightDepth B e) Z (u e)) ^ 2 ≤
      pairing2 (interpolatedLayer S L r N ℓ (fun _ => 0) Z s) (nodeShellPoint S n (oddResonanceTable r L.a L.c L.weightDepth B e) Z (u e)) :=
    fun e he => hu' e he Z hDataZ
  rw [threePartDecomposition, ImportedGap.forty_sigma_le_two_hundred_sq N (s.weightLevelSet p), box_zero]
  have hBaseMeasurable : MeasurableSet (highRange (L.a : ℝ)) := by
    unfold highRange
    exact measurableSet_le measurable_const measurable_id
  have hIndicesMeasurable : ∀ e : ℕ, MeasurableSet (nearMultipleSet (L.a : ℝ) B e) := fun e =>
    (hB.1.diff hBaseMeasurable).inter (measurableSet_lt
      ((by fun_prop : Continuous fun μ : ℝ => |(L.a : ℝ) - e * μ|).measurable)
      ((by fun_prop : Continuous fun μ : ℝ => μ / 3).measurable))
  have hRemainderMeasurable : MeasurableSet (remainderRange (L.a : ℝ) L.lo B) :=
    (hBaseMeasurable.union (Finset.measurableSet_biUnion _ fun e _ => hIndicesMeasurable e)).compl
  have hOrthFirst : supportedIn (highRange (L.a : ℝ)) (highWeightTable r L.a L.b L.c) := by
    intro i j μ hμ
    simp [highWeightTable, Set.indicator, hμ]
  have hOrthEach : ∀ e, supportedIn (nearMultipleSet (L.a : ℝ) B e) (oddResonanceTable r L.a L.c L.weightDepth B e) := by
    intro e i j μ hμ
    simp [oddResonanceTable, Set.indicator, hμ]
  have hOrthRest : supportedIn (remainderRange (L.a : ℝ) L.lo B) (remainderTable r L.a L.lo L.b L.c B) := by
    intro i j μ hμ
    simp [remainderTable, Set.indicator, hμ]
  have hSubsetComplFirst : ∀ e, nearMultipleSet (L.a : ℝ) B e ⊆ (highRange (L.a : ℝ))ᶜ := fun e μ hμ => hμ.1.2
  have hSubsetComplRest : highRange (L.a : ℝ) ⊆ (remainderRange (L.a : ℝ) L.lo B)ᶜ := fun μ hμ hr => hr (Or.inl hμ)
  have hSubsetComplEach : ∀ e ∈ oddMultiples (L.a : ℝ) L.lo, nearMultipleSet (L.a : ℝ) B e ⊆ (remainderRange (L.a : ℝ) L.lo B)ᶜ :=
    fun e he μ hμ hr => hr (Or.inr (Set.mem_biUnion he hμ))
  have hsq : ∀ {t : ProfileFamily r}, IsDecreasingTable n t → ∀ v : IntegralProjectivePoint, norm2 (nodeShellPoint S n t Z v) ^ 2 = tableGram p n t t := by
    intro t ht v
    rw [← inner_self]
    exact gram_nodeShellPoint_same S ht ht hDataZ v
  have hnorm := HighLayerGram.interp_norm_sq_le_layers_fibre S hW hn hp hrp L hN ℓ hℓ (Z' := fun _ : SampleDomain => ()) (y := fun _ => (0 : W.M.F)) (fun _ _ g _ => action_zero g) hDataZ (FiniteProbability.indep_const_unit hDataZ.1) hB s
  have h0 : norm2 (fibreInterp p N (fun _ => (0 : W.M.F)) (s.weightLevelSet p)) ^ 2 = 0 := by
    rw [ImportedGap.forty_sigma_le_two_hundred_sq N (s.weightLevelSet p), normOf_zero]; norm_num
  rw [h0, add_zero] at hnorm
  rw [← hsq hLevelSpec s, ← hsq hLevelBound s,
    Finset.sum_congr rfl fun e _ => (hsq (hLevelSpecAt e) (u e)).symm] at hnorm
  have hZeroActionBound := HighLayerGram.high_norm_sq_le_gram_interp S hW hn hp hrp L hN ℓ hℓ (Z' := fun _ : SampleDomain => ()) (y := fun _ => (0 : W.M.F)) (fun _ _ g _ => action_zero g) hDataZ (FiniteProbability.indep_const_unit hDataZ.1) s
  have hZeroActionEstimate := HighLayerGram.remainder_norm_sq_le_gram_interp S hW hn hp hrp L hN ℓ hℓ (Z' := fun _ : SampleDomain => ()) (y := fun _ => (0 : W.M.F)) (fun _ _ g _ => action_zero g) hDataZ (FiniteProbability.indep_const_unit hDataZ.1) hB s
  set h := interpolatedLayer S L r N ℓ (fun _ => 0) Z s with hh
  set A := nodeShellPoint S n (highWeightTable r L.a L.b L.c) Z s with hA
  set X := coneSum (oddMultiples L.a L.lo) fun e => nodeShellPoint S n (oddResonanceTable r L.a L.c L.weightDepth B e) Z (u e) with hX
  set C := nodeShellPoint S n (remainderTable r L.a L.lo L.b L.c B) Z s with hC
  have hZeroOrComplement : X = 0 ∨ BoxClosure (supportedValues S n Z (highRange (L.a : ℝ))ᶜ) X :=
    DecompositionBounds2.boxSum_eq_zero_or_boxClosure _ _ fun e _ =>
      ⟨_, u e, hLevelSpecAt e, DecompositionBounds2.supportedIn_mono3 (hSubsetComplFirst e) (hOrthEach e), rfl⟩
  have hGramAXNonpos : pairing2 A X ≤ 0 := by
    rcases hZeroOrComplement with h0 | hw
    · rw [h0, inner_zero_right2]
    · exact gram_layer_nonpos_on_compl_closure S hW hn hDataZ hBaseMeasurable hLevelSpec hOrthFirst s hw
  have hSumMem3 : BoxClosure (supportedValues S n Z (remainderRange (L.a : ℝ) L.lo B)ᶜ) (A ⊞₂ X) := by
    have hAMem3 : A ∈ supportedValues S n Z (remainderRange (L.a : ℝ) L.lo B)ᶜ :=
      ⟨_, s, hLevelSpec, DecompositionBounds2.supportedIn_mono3 hSubsetComplRest hOrthFirst, rfl⟩
    rcases DecompositionBounds2.boxSum_eq_zero_or_boxClosure (G := supportedValues S n Z (remainderRange (L.a : ℝ) L.lo B)ᶜ)
        (oddMultiples L.a L.lo) (fun e => nodeShellPoint S n (oddResonanceTable r L.a L.c L.weightDepth B e) Z (u e))
        (fun e he => ⟨_, u e, hLevelSpecAt e, DecompositionBounds2.supportedIn_mono3 (hSubsetComplEach e he) (hOrthEach e), rfl⟩) with h0 | hw
    · rw [← hX] at h0
      rw [h0, box_zero]
      exact BoxClosure.pt hAMem3
    · exact BoxClosure.box (BoxClosure.pt hAMem3) hw
  have hInnerNonpos : pairing2 (A ⊞₂ X) C ≤ 0 := by
    rw [inner_comm]
    exact gram_layer_nonpos_on_compl_closure S hW hn hDataZ hRemainderMeasurable hLevelBound hOrthRest s hSumMem3
  have hNormXSqSum : norm2 X ^ 2 = ∑ e ∈ oddMultiples L.a L.lo, norm2 (nodeShellPoint S n (oddResonanceTable r L.a L.c L.weightDepth B e) Z (u e)) ^ 2 :=
    norm_sq_boxSum_disjoint_eq S hW hn hDataZ (oddMultiples L.a L.lo) (fun e => nearMultipleSet (L.a : ℝ) B e) hIndicesMeasurable
      (DecompositionBounds2.pairwiseDisjoint_resonanceBands _ _ _) (fun e => oddResonanceTable r L.a L.c L.weightDepth B e) hLevelSpecAt hOrthEach u
  have hNormSumSqLe : norm2 (A ⊞₂ X ⊞₂ C) ^ 2 ≤ norm2 A ^ 2 +
      ∑ e ∈ oddMultiples L.a L.lo, norm2 (nodeShellPoint S n (oddResonanceTable r L.a L.c L.weightDepth B e) Z (u e)) ^ 2 + norm2 C ^ 2 := by
    rw [normOf_box_sq (A ⊞₂ X) C, normOf_box_sq A X, hNormXSqSum]
    linarith
  have hSumSqLe2 : ∑ e ∈ oddMultiples L.a L.lo, norm2 (nodeShellPoint S n (oddResonanceTable r L.a L.c L.weightDepth B e) Z (u e)) ^ 2 ≤ pairing2 h X := by
    refine le_trans (Finset.sum_le_sum fun e he => hu e (Finset.mem_filter.1 he).2) ?_
    exact DecompositionBounds2.sum_gram_le_gram_finset_box_sum4 h _ _
  have hGramSumLe : pairing2 h A + pairing2 h X + pairing2 h C ≤ pairing2 h (A ⊞₂ X ⊞₂ C) := by
    have h1 := inner_box_left_of_compatible h (A ⊞₂ X) C
    have h2 := inner_box_left_of_compatible h A X
    linarith
  have hd : ∀ x x' : W.M.F, dist x x' ^ 2 = norm2 x ^ 2 + norm2 x' ^ 2 - 2 * pairing2 x x' := by
    intro x x'
    unfold pairing2
    ring
  rw [hd]
  linarith

end ZetaTheory.LayerDecomposition
