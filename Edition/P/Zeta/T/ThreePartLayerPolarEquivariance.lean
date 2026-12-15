/- Reading edition
Shows the three-part layer combination built from high, odd-resonance and remainder tables
lies in the fixed polar, is stabiliser-fixed, and depends equivariantly on the
nondegenerate input.
-/

module
public import P.Zeta.B.BoxClosureFixedPolarFacts
public import P.Zeta.T.ThreePartDecompositionBounds
public import P.Zeta.B.BandTableMeasurability
public import P.Zeta.T.TriangularChangeOfDigitCoordinates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.LayerDecomposition.BoxClosurePolarity

open ZeroEstimates ZeroEstimates.Cone AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ}
  {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}

theorem inFixedPolar_foldr_oddResonance (hW : StandardWindowConventions) (hDataZ : Uniform2 Z) (L : LayerData p n) {B : Set ℝ} (hB : MeasurableSet B)
    (u : ℕ → IntegralProjectivePoint) (l : List ℕ) (hl : l.Nodup) :
    InFixedPolar ((l.map fun e => nodeShellPoint S n (oddResonanceTable r L.a L.c L.weightDepth B e) Z (u e)).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil =>
    intro q _
    simp
  | cons k l ih =>
    have hnd := List.nodup_cons.1 hl
    simp only [List.map_cons, List.foldr_cons]
    refine inFixedPolar_box_of_split_support S hW hDataZ (measurableSet_resonanceBand _ hB k)
      ⟨_, u k, HighLayerGram.oddResonanceTable_bounded L hB k, oddResonanceTable_supportedIn _ _ _ _ k, rfl⟩ ?_ (ih hnd.2)
    refine foldr_box_zero_or_boxClosure S _ (fun e => HighLayerGram.oddResonanceTable_bounded L hB e) u _ l fun j hj => ?_
    have hjk : j ≠ k := fun h => hnd.1 (h ▸ hj)
    exact supportedIn_mono3 (resonanceBand_disjoint2 _ B hjk).subset_compl_right (oddResonanceTable_supportedIn _ _ _ _ j)

theorem threePart_polar_and_fixed (hW : StandardWindowConventions) (hDataZ : Uniform2 Z) (L : LayerData p n) {B : Set ℝ} (hB : MeasurableSet B)
    (s : IntegralProjectivePoint) (u : ℕ → IntegralProjectivePoint) : InFixedPolar (threePartDecomposition S L B Z s u) ∧ Invariant2 Z (threePartDecomposition S L B Z s u) := by
  have hPolarBoxSum2 : InFixedPolar (coneSum (oddMultiples L.a L.lo) fun e => nodeShellPoint S n (oddResonanceTable r L.a L.c L.weightDepth B e) Z (u e)) :=
    inFixedPolar_foldr_oddResonance S hW hDataZ L hB u (oddMultiples (L.a : ℝ) L.lo).toList (Finset.nodup_toList _)
  have hBoundOfSubsets : ∀ J : Set ℝ, (∀ e ∈ oddMultiples (L.a : ℝ) L.lo, nearMultipleSet L.a B e ⊆ J) →
      (coneSum (oddMultiples L.a L.lo) fun e => nodeShellPoint S n (oddResonanceTable r L.a L.c L.weightDepth B e) Z (u e)) = 0 ∨
        BoxClosure (supportedValues S n Z J) (coneSum (oddMultiples L.a L.lo) fun e => nodeShellPoint S n (oddResonanceTable r L.a L.c L.weightDepth B e) Z (u e)) :=
    fun J hIndicesSubsetJ => foldr_box_zero_or_boxClosure S _ (fun e => HighLayerGram.oddResonanceTable_bounded L hB e) u J (oddMultiples (L.a : ℝ) L.lo).toList fun e he =>
      supportedIn_mono3 (hIndicesSubsetJ e (Finset.mem_toList.1 he)) (oddResonanceTable_supportedIn _ _ _ _ e)
  have hIndicesSubsetCompl : ∀ e ∈ oddMultiples (L.a : ℝ) L.lo, nearMultipleSet L.a B e ⊆ (remainderRange L.a L.lo B)ᶜ := fun e he μ hμ => by
    simp only [remainderRange, compl_compl]
    exact Set.mem_union_right _ (Set.mem_iUnion₂.2 ⟨e, he, hμ⟩)
  have hBaseSubsetCompl : highRange (L.a : ℝ) ⊆ (remainderRange L.a L.lo B)ᶜ := fun μ hμ => by
    simp only [remainderRange, compl_compl]
    exact Set.mem_union_left _ hμ
  have hhi : nodeShellPoint S n (highWeightTable r L.a L.b L.c) Z s ∈ supportedValues S n Z (highRange L.a) :=
    ⟨_, s, HighLayerGram.highTable_bounded_reexport L, highWeightTable_supportedIn _ _ _, rfl⟩
  have hcst : nodeShellPoint S n (remainderTable r L.a L.lo L.b L.c B) Z s ∈ supportedValues S n Z (remainderRange L.a L.lo B) :=
    ⟨_, s, HighLayerGram.remainderTable_bounded L hB, remainderTable_supportedIn _ _ _ _ _, rfl⟩
  have h1 := inFixedPolar_box_of_split_support S hW hDataZ (measurableSet_highRange _) hhi
    (hBoundOfSubsets _ fun e _ μ hμ => hμ.1.2) hPolarBoxSum2
  have hy : BoxClosure (supportedValues S n Z (remainderRange L.a L.lo B)ᶜ) (nodeShellPoint S n (highWeightTable r L.a L.b L.c) Z s ⊞₂
      coneSum (oddMultiples L.a L.lo) fun e => nodeShellPoint S n (oddResonanceTable r L.a L.c L.weightDepth B e) Z (u e)) := by
    have hHiBound3 := supportedValues_mono S hBaseSubsetCompl hhi
    rcases hBoundOfSubsets _ hIndicesSubsetCompl with h | h
    · rw [h, box_zero]
      exact BoxClosure.pt hHiBound3
    · exact BoxClosure.box (BoxClosure.pt hHiBound3) h
  have h2 := inFixedPolar_box_of_split_support S hW hDataZ (measurableSet_remainderRange _ _ hB) hcst (Or.inr hy) h1
  refine ⟨?_, ?_⟩
  · unfold threePartDecomposition
    rw [box_comm _ (nodeShellPoint S n (remainderTable r L.a L.lo L.b L.c B) Z s)]
    exact h2
  · exact fixedByStabilizer_add (boxClosure_supported_fixed S hDataZ hy) (nodeShellPoint_fixedByStabilizer S (HighLayerGram.remainderTable_bounded L hB) hDataZ s)

theorem smul_node_eval_eq_eval_rename {a : ProfileFamily r} (ha : IsDecreasingTable n a) (g : RenamingGroup) {E : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}
    (hE : Uniform2 E) (v : IntegralProjectivePoint) : g • nodeShellPoint S n a E v = nodeShellPoint S n a (rename2 g E) v := by
  cases v with
  | none => exact (ZeroEstimates.Cone.cone_sum_equivariant_polar S (fun i => ha _)).eqv g E hE
  | some w => exact (ZeroEstimates.Cone.cone_sum_equivariant_polar S ha).eqv g _ (Rational2.nondegenerate_binomialMatrix_map hE _)

theorem threePart_equivariant (L : LayerData p n) {B : Set ℝ} (hB : MeasurableSet B) (s : IntegralProjectivePoint) (u : ℕ → IntegralProjectivePoint) :
    Eqv fun Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n) => threePartDecomposition S L B Z s u := by
  intro g E hE
  show g • threePartDecomposition S L B E s u = threePartDecomposition S L B (rename2 g E) s u
  have hk : ∀ e v, g • nodeShellPoint S n (oddResonanceTable r L.a L.c L.weightDepth B e) E v = nodeShellPoint S n (oddResonanceTable r L.a L.c L.weightDepth B e) (rename2 g E) v :=
    fun e v => smul_node_eval_eq_eval_rename S (HighLayerGram.oddResonanceTable_bounded L hB e) g hE v
  simp only [threePartDecomposition, smul_box2, smul_finset_box_sum, hk, smul_node_eval_eq_eval_rename S (HighLayerGram.highTable_bounded_reexport L) g hE,
    smul_node_eval_eq_eval_rename S (HighLayerGram.remainderTable_bounded L hB) g hE]

end ZetaTheory.LayerDecomposition.BoxClosurePolarity

namespace ZetaTheory.LayerDecomposition

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.GridApproximation

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ}

theorem threePart_polar_fixed_equivariant (hW : ZeroEstimates.StandardWindowConventions) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : LayerData p n)
    {B : Set ℝ} (hB : isIndicatorOn L B) (s : IntegralProjectivePoint) (u : ℕ → IntegralProjectivePoint) :
    (∀ Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n), Uniform2 Z → InFixedPolar (threePartDecomposition S L B Z s u) ∧ Invariant2 Z (threePartDecomposition S L B Z s u)) ∧
      Eqv fun Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n) => threePartDecomposition S L B Z s u :=
  ⟨fun _ hDataZ => BoxClosurePolarity.threePart_polar_and_fixed S hW hDataZ L hB.1 s u, BoxClosurePolarity.threePart_equivariant S L hB.1 s u⟩

end ZetaTheory.LayerDecomposition
