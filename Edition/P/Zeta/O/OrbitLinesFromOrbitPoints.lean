/- Reading edition
Combines digit expansions, zero-distance equality, shift cancellation, limit closure, swap
and torus lemmas to derive orbit line data from orbit point data, with helper facts on
scaled Witt vectors.
-/

module

public import P.Zeta.T.TeichmullerDigitsGiveWordApprox
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties
public import P.CoordinateModels.C.ControlledApproximationOfFiltrations

@[expose] public section

noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ZetaTheory.WittFrameConstruction
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem smul_apply_eq_zero {v : WittCoordinateVector p} {l : ℕ} (c : WittRing2 p) (h : v l = 0) : (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, _root_.smul_zero]

private theorem compatible_order_smul3 {v v' : WittCoordinateVector p} {n : ℕ} (c : WittRing2 p) (h : v.CompatibleOrder n v') : (c • v).CompatibleOrder n (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact Dvd.dvd.mul_left (h l) c

private theorem apply_succ_sup_support_eq_zero (v : WittCoordinateVector p) : v (v.support.sup id + 1) = 0 := by
  by_contra h
  exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h))

theorem orbit_line_extension_of_line_laws (digits : teichmullerExpansionModPow) (zero : ControlledApproxZeroEq) (cancel : OriginLineCancellation) (carry2 : OverClosedUnderLimits)
    (cmFieldPropertiesProof : WordApproximationOfTeichmullerDigits) (limitStep2 : OrbitPointCongruenceOfWordApproximation) (base : LineLawOnPrimitiveLifts) (move : LineLawGeneratorEquivariance) (limit_spec : LineLawTorusLimit)
    (hSwapFixesLine : SwapFixesDisjointIntegralLine) (hSwapComm : SwapCommutesWithCoordinateStabilizer) (integratedMass : SwapFixedTorusLimit) (hPrimitiveClosure : PrimitiveVectorInductionAwayFromFinset) : OrbitLineExtension := by
  intro lim hEvalSingle toPoint p _ m Ω κ X _ ⟨O⟩
  have uniq : ∀ v j y y', SatisfiesOrbitLineLaw O v j y → SatisfiesOrbitLineLaw O v j y' → y = y' := fun v j y y' hy hy' =>
    zero _ y y' (cancel p m Ω κ X y y' (m + 1 - j) 0 (Nat.sub_le _ _) hy.1 hy'.1
      (by rw [hy.2, hy'.2]; exact ControlledApprox.refl2 _ le_rfl))
  let line : WittCoordinateVector p → ℕ → Ω.F := fun v j => @Classical.epsilon Ω.F ⟨0⟩ (SatisfiesOrbitLineLaw O v j)
  have hLineEq : ∀ {v j y}, SatisfiesOrbitLineLaw O v j y → line v j = y := fun {v j y} hy =>
    uniq v j _ y (@Classical.epsilon_spec Ω.F (SatisfiesOrbitLineLaw O v j) ⟨y, hy⟩) hy
  have hLineCompat : ∀ v v' j, v 0 = 0 → v' 0 = 0 → v.CompatibleOrder (m + 1) v' →
      O.pt ((p : WittRing2 p) ^ (m + 1 - j) • v) = O.pt ((p : WittRing2 p) ^ (m + 1 - j) • v') := fun v v' j h0 hZero10 hc =>
    limitStep2 lim (cmFieldPropertiesProof digits) p m Ω κ X O _ _ (smul_apply_eq_zero _ h0) (smul_apply_eq_zero _ hZero10) (compatible_order_smul3 _ hc)
  let C : ℕ → Set (WittCoordinateVector p) := fun i => {v | v 0 = 0 → v i = 0 → ∀ j ≤ m + 1, ∃ y, SatisfiesOrbitLineLaw O v j y ∧
    ∀ s : LinearGroup p m, IsBasisSwap s i → X.a s • y = y}
  have hMemCOfZeros : ∀ i (v : WittCoordinateVector p), v.IsPrimitive3 → v 0 = 0 → v i = 0 → v ∈ C i := by
    intro i v hu h0 hi
    have hZeroMemPair : (0 : ℕ) ∈ ({0, i} : Finset ℕ) := by simp
    have hIMemPair : i ∈ ({0, i} : Finset ℕ) := by simp
    refine hPrimitiveClosure hEvalSingle toPoint p m {0, i} (C i) ?_ ?_ ?_ ?_ v hu ?_
    · intro a ha hF _ _ j hj
      exact ⟨X.ζ (linearCombo a j), base lim p m Ω κ X O a j (hF 0 hZeroMemPair) ha hj,
        fun s hs => hSwapFixesLine p m Ω κ X s i a j (hF 0 hZeroMemPair) (hF i hIMemPair) hs⟩
    · intro v v' hWitness hInSet2 hVPrime hc _ _ j hj
      obtain ⟨y, hy, hs⟩ := hWitness (hInSet2 0 hZeroMemPair) (hInSet2 i hIMemPair) j hj
      exact ⟨y, ⟨hy.1, by rw [hy.2, hLineCompat v v' j (hInSet2 0 hZeroMemPair) (hVPrime 0 hZeroMemPair) hc]⟩, hs⟩
    · intro g v hWitness hInSet2 hg _ _ j hj
      obtain ⟨y, hy, hs⟩ := hWitness (hInSet2 0 hZeroMemPair) (hInSet2 i hIMemPair) j hj
      refine ⟨X.a g • y, move p m Ω κ X O g v j y (hInSet2 0 hZeroMemPair) (hg 0 hZeroMemPair).1 (hg 0 hZeroMemPair).2 hy, fun s hs' => ?_⟩
      rw [← mul_smul, ← map_mul, hSwapComm p m g s i hs' (hg 0 hZeroMemPair).1 (hg i hIMemPair).1 (hg 0 hZeroMemPair).2 (hg i hIMemPair).2, map_mul,
        mul_smul, hs s hs']
    · intro a t v hWitness hInSet2 ha _ _ j hj
      obtain ⟨y, hy, hs⟩ := hWitness (hInSet2 0 hZeroMemPair) (hInSet2 i hIMemPair) j hj
      have ha0 : a ≠ 0 := fun e => ha (e ▸ hZeroMemPair)
      have hai : a ≠ i := fun e => ha (e ▸ hIMemPair)
      obtain ⟨y', hy', ht⟩ := limit_spec lim cancel carry2 p m Ω κ X O a t v j y ha0 (hInSet2 0 hZeroMemPair) hj hy
      exact ⟨y', hy', fun s hs' => integratedMass lim p m Ω κ X s i a t y y' hs' ha0 hai (hs s hs') ht⟩
    · intro f hf
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact h0
      · rw [Finset.mem_singleton.1 hf]; exact hi
  have good : ∀ v j, v 0 = 0 → v.IsPrimitive3 → j ≤ m + 1 → SatisfiesOrbitLineLaw O v j (line v j) := by
    intro v j h0 hu hj
    obtain ⟨y, hy, -⟩ := hMemCOfZeros _ v hu h0 (apply_succ_sup_support_eq_zero v) h0 (apply_succ_sup_support_eq_zero v) j hj
    rw [hLineEq hy]
    exact hy
  refine ⟨{
    toOrbitPoints := O
    line := line
    congr := ?_
    int := ?_
    fixedLine := ?_
    unitScale2 := ?_
    swap := ?_
    overLine := ?_
    val_sup_add_val_inf2 := ?_ }⟩
  · intro v v' j h0 hZero10 hu hj hc
    have hg := good v j h0 hu hj
    exact (hLineEq (y := line v j) ⟨hg.1, by rw [hg.2, hLineCompat v v' j h0 hZero10 hc]⟩).symm
  · intro a j h0 ha hj
    exact hLineEq (base lim p m Ω κ X O a j h0 ha hj)
  · intro g v j h0 hu hj hg0 hgh
    exact (hLineEq (move p m Ω κ X O g v j _ h0 hg0 hgh (good v j h0 hu hj))).symm
  · intro a t v j ha h0 hu hj
    obtain ⟨y', hy', ht⟩ := limit_spec lim cancel carry2 p m Ω κ X O a t v j _ ha h0 hj (good v j h0 hu hj)
    rw [hLineEq hy']
    exact ht
  · intro g i v j h0 hi hu hj hg
    obtain ⟨y, hy, hs⟩ := hMemCOfZeros i v hu h0 hi h0 hi j hj
    rw [hLineEq hy]
    exact hs g hg
  · intro v j h0 hu hj
    exact (good v j h0 hu hj).1
  · intro v j h0 hu hj
    exact (good v j h0 hu hj).2

end ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
