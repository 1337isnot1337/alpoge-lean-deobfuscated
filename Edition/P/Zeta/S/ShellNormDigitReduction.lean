/- Reading edition
Collects small facts on cut-outs, admissible weights and controlled approximation, then
bounds the norm of an interpolated shell point by that of the corresponding sum of
digit-layer supports.
-/

module
public import P.Zeta.D.DigitLayerSupportSums
public import P.Zeta.F.FlatSubconesForDigitSupports
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.P.PascalShiftMatrixAlgebra
public import P.ZeroEstimates.D.DigitSumApproximationAndEvenMoments
public import P.ZeroEstimates.P.ProjectiveDigitSupportApproximation
public import P.PrimeCoordinates.P.PrefixPartitionSumEstimates
public import P.PrimeCoordinates.D.DigitFlatSubconeForUniformFamilies
public import P.PrimeCoordinates.F.FibreInterpolationNormRigidity
public import P.PrimeCoordinates.W.WindowIndicatorDigitSumGram
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
public import P.PrimeCoordinates.A.AsymptoticDistanceUnderShifts
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
public import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections
public import P.Auxiliary.F.FiniteBoxSumsAndGramPairings
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2
public import P.PrimeCoordinates.F.FibreInterpolationOverPrimeProjectiveLine

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.EnergyBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} {r n : ℕ}

variable (S : Scheme2 D)

omit [W.IsDense] in
private theorem cancelsOnSteps_boxSum {Ξ targetElement : W.M.F} (h : Filtration2.IsOpposite Ξ targetElement) {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, Filtration2.CancelsOnSteps Ξ targetElement (u i)) : Filtration2.CancelsOnSteps Ξ targetElement (coneSum s u) := by
  unfold coneSum
  have hl : ∀ i ∈ s.toList, Filtration2.CancelsOnSteps Ξ targetElement (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact h.compatible_const 0
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.compatible_box (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

omit [W.IsDense] in
private theorem controlledApprox_self (Ξ x : W.M.F) : PrimeCoordinates.ControlledApprox Ξ x x :=
  le_antisymm ((asymptotic_dist_le_dist Ξ x x).trans (by simp)) (asymptotic_dist_nonneg Ξ x x)

private theorem nondegenerate_row_sum_of_diag_eq_one {R σ : Type} [CommRing R] [Fintype R] [Fintype σ] [DecidableEq σ]
    {X : SampleDomain → σ → R} (hX : Uniform2 X) (g : Matrix σ σ R) (k : σ) (hk : g k k = 1) :
    Uniform2 fun ω => ∑ l, g k l * X ω l := by
  let f : (σ → R) →+ R :=
    { toFun := fun x => ∑ l, g k l * x l
      map_zero' := by simp
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := by
    intro t
    refine ⟨Pi.single k t, ?_⟩
    simp [f, Pi.single_apply, hk]
  exact hX.comp (uniform_fibers_surjective_add_hom f hf)

private theorem slotCompression_zero_eq_cast {m : ℕ} (x : ZMod (p ^ (m + 1))) :
    slotCompression p 0 x = ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero m)) (ZMod p) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  unfold slotCompression
  rw [pow_zero, Nat.div_one]

omit [Fact p.Prime] in
private theorem isAdmissibleWeight_of_decreasingProfile {m : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ZeroEstimates.IsDecreasingProfile m a) (i : ℕ) : isAdmissibleWeight p (a i) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  exact ⟨hm i, ⟨B, by rintro _ ⟨μ, -, rfl⟩; exact hB i μ⟩⟩

omit [Fact p.Prime] in
private theorem isAdmissibleWeight_zero2 : isAdmissibleWeight p (0 : ℝ → ℝ≥0) :=
  ⟨measurable_const, ⟨0, by rintro _ ⟨μ, -, rfl⟩; simp⟩⟩

omit [Fact p.Prime] in
private theorem cutOut_zero : ZeroEstimates.cut2 p (0 : ℝ → ℝ≥0) = 0 := by
  funext μ; unfold ZeroEstimates.cut2; simp

theorem norm_interp_shell_le_digitSum {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) {Δ : Type} {Z' : SampleDomain → Δ}
    (hZZPrime : Indep Z Z') (N : Finset (OnePoint (ZMod p))) (T : OnePoint (ZMod p) → ProfileFamily r)
    (hT : ∀ v, IsDecreasingTable n (T v)) (ℓ : OnePoint (ZMod p) → IntegralProjectivePoint) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, Invariant2 Z' (y v)) (s : OnePoint (ZMod p)) :
    norm2 (fibreInterp p N (fun v => nodeShellPoint S n (T v) Z (ℓ v) ⊞₂ y v) s) ≤
      norm2 (fibreInterp p N (fun v => coneSum (Finset.range n) (fun j => layerSupportSum D (fun i => T v i j) (digitLayer Z j) (ℓ v)) ⊞₂
        y v) s) := by
  classical
  rcases n with _ | m
  · have h0 : ∀ v, nodeShellPoint S 0 (T v) Z (ℓ v) ⊞₂ y v =
        coneSum (Finset.range 0) (fun j => layerSupportSum D (fun i => T v i j) (digitLayer Z j) (ℓ v)) ⊞₂ y v := by
      intro v
      have hc : ∀ (a : ℕ → ℝ → ℝ≥0) (X : SampleDomain → ZMod (p ^ 0)), ZeroEstimates.layeredDigitSum S 0 a X = 0 := by
        intro a X
        simp [ZeroEstimates.layeredDigitSum, coneSum]
      have hz : ∀ (a : Fin (r + 1) → ℕ → ℝ → ℝ≥0) (X : SampleDomain → Fin (r + 1) → ZMod (p ^ 0)),
          ZeroEstimates.Cone.coneSum2 S 0 a X = 0 := by
        intro a X
        exact DigitPartitions.finsetBoxSum_eq_zero fun α _ => hc _ _
      have ht : nodeShellPoint S 0 (T v) Z (ℓ v) = 0 := by
        rcases ℓ v with _ | u
        · exact hz _ _
        · exact hz _ _
      have hb : (coneSum (Finset.range 0) fun j => layerSupportSum D (fun i => T v i j) (digitLayer Z j) (ℓ v)) = 0 :=
        DigitPartitions.finsetBoxSum_eq_zero (by simp)
      rw [ht, hb]
    exact le_of_eq (congrArg norm2 (projective_op_congr (fun v _ => h0 v) s))
  · have hp : 3 ≤ p := le_trans (by norm_num) S.hScaledBound8
    set E : Fin (r + 1) → SampleDomain → ZMod (p ^ (m + 1)) := fun α ω => Z ω α with hE
    have hENondegenerate : Uniform2 fun ω α => E α ω := hDataZ
    obtain ⟨B, hB, hBProperty⟩ := Uniform2.exists_representative_of_blocks hENondegenerate hZZPrime
    obtain ⟨targetElement, hStepLevelCondition, -, -, hoff, hResidueSum⟩ := exists_opposite_family_residue_sum (W := W) hENondegenerate hB
    have hud : ∀ j < m + 1, Uniform2 (digitLayer Z j) := by
      intro j hj
      have h := DigitCombination.nondegenerate_digit_family hENondegenerate
      let f : (Fin (r + 1) × Fin (m + 1) → ZMod p) →+ (Fin (r + 1) → ZMod p) :=
        { toFun := fun x α => x (α, ⟨j, hj⟩), map_zero' := rfl, map_add' := fun _ _ => rfl }
      have hf : Function.Surjective f := fun z => ⟨fun q => z q.1, rfl⟩
      exact h.comp (uniform_fibers_surjective_add_hom f hf)
    have hTEntryCondition : ∀ v i j, isAdmissibleWeight p (T v i j) := fun v i j => isAdmissibleWeight_of_decreasingProfile (hT v i) j
    have hNodeTermCondition : ∀ v (w : IntegralProjectivePoint), ∀ j < m + 1, InFixedPolar (layerSupportSum D (fun i => T v i j) (digitLayer Z j) w) ∧
        Invariant2 (digitLayer Z j) (layerSupportSum D (fun i => T v i j) (digitLayer Z j) w) :=
      fun v w j hj => digitSupport_polar_and_fixed (hud j hj) (fun i => hTEntryCondition v i j) w
    have hNodeFamilyCondition : ∀ v (w : IntegralProjectivePoint), Filtration2.CancelsOnSteps (familyPrefixPartitionSum W (m + 1) E) targetElement
        (coneSum (Finset.range (m + 1)) fun j => layerSupportSum D (fun i => T v i j) (digitLayer Z j) w) := fun v w =>
      cancelsOnSteps_boxSum hStepLevelCondition _ _ fun j hj => hResidueSum j (Finset.mem_range.mp hj) _ (hNodeTermCondition v w j (Finset.mem_range.mp hj)).2
    have hNodeSumCondition : ∀ v (w : IntegralProjectivePoint), InFixedPolar (coneSum (Finset.range (m + 1)) fun j => layerSupportSum D (fun i => T v i j) (digitLayer Z j) w) ∧
        Invariant2 Z (coneSum (Finset.range (m + 1)) fun j => layerSupportSum D (fun i => T v i j) (digitLayer Z j) w) := by
      intro v w
      obtain ⟨𝒦, hCone5, hmem, hFamilyProperty⟩ := exists_flatSubcone_digitSupport (D := D) hDataZ w
      exact hFamilyProperty _ (hCone5.finsetBoxSum_mem fun j hj => hmem _ (fun i => hTEntryCondition v i j) j (Finset.mem_range.mp hj))
    have hNodeTransformCondition : ∀ v (w : IntegralProjectivePoint), PrimeCoordinates.ControlledApprox (familyPrefixPartitionSum W (m + 1) E) (nodeShellPoint S (m + 1) (T v) Z w)
        (coneSum (Finset.range (m + 1)) fun j => layerSupportSum D (fun i => T v i j) (digitLayer Z j) w) := by
      intro v w
      cases w with
      | none =>
        obtain ⟨𝒦, hCone5, hmem, -⟩ := exists_flatSubcone_digitSupport (D := D) hDataZ none
        let g : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ (m + 1))) := 1
        have hRatioEq8 : ∀ α, ratio_scalar_descends (g α) E = fun ω => Z ω α := by
          intro α
          funext ω
          simp [g, ratio_scalar_descends, Matrix.one_apply, hE]
        have hunif : ∀ α, Uniform2 (ratio_scalar_descends (g α) E) := by
          intro α
          rw [hRatioEq8 α]
          exact hDataZ.comp (uniform_fibers_surjective_add_hom (Pi.evalAddMonoidHom (fun _ => ZMod (p ^ (m + 1))) α)
            (fun t => ⟨fun _ => t, rfl⟩))
        have hut : ∀ i < m + 1, ∀ k, Uniform2 fun ω => digitLayer Z i ω k := fun i hi k =>
          (hud i hi).comp (uniform_fibers_surjective_add_hom (Pi.evalAddMonoidHom (fun _ => ZMod p) k) (fun t => ⟨fun _ => t, rfl⟩))
        let γ : Fin (r + 1) → ℕ → ℝ → ℝ≥0 := fun α i => ZeroEstimates.cut2 p (T v (Fin.rev α) i)
        let x : Fin (r + 1) → W.M.F := fun α => ZeroEstimates.layeredDigitSum S (m + 1) (T v (Fin.rev α)) (ratio_scalar_descends (g α) E)
        have key := chart2 hENondegenerate g isUnit_one γ
          (fun α i => ZeroEstimates.Cone.ConeSlice.admissible_cut_out (hT v (Fin.rev α)) i) x
          (fun α => ZeroEstimates.Cone.ConeSlice.fixedByStabilizer_layeredDigitSum S (hT v (Fin.rev α)) (hunif α))
          (fun α => ZeroEstimates.Cone.cone_construction_compatible S (hT v (Fin.rev α)) (hunif α)) hp
        have hx : coneSum Finset.univ x = nodeShellPoint S (m + 1) (T v) Z none := by
          simp only [x, hRatioEq8]
          rfl
        have hdl : ∀ α i, digitLinearCombination i (g α) E = fun ω => digitLayer Z i ω α := by
          intro α i
          funext ω
          simp [digitLinearCombination, ratio_scalar_descends, slotCompression_zero_eq_cast, g, Matrix.one_apply, apply_ite, digitLayer, hE]
        have hb : ∀ α, ∀ i < m + 1, D.digitPartition (γ α i) (digitLinearCombination i (g α) E) ∈ 𝒦 := by
          intro α i hi
          have h1 := hmem (Pi.single (Fin.rev α) (T v (Fin.rev α) i)) (fun k => by
            by_cases hk : k = Fin.rev α
            · subst hk
              simpa using hTEntryCondition v (Fin.rev α) i
            · simpa [Pi.single_eq_of_ne hk] using (isAdmissibleWeight_zero2 (p := p))) i hi
          have hs : layerSupportSum D (Pi.single (Fin.rev α) (T v (Fin.rev α) i)) (digitLayer Z i) none =
              D.digitPartition (γ α i) (digitLinearCombination i (g α) E) := by
            rw [hdl]
            simp only [layerSupportSum]
            rw [DigitPartitions.finsetBoxSum_eq_single (Finset.mem_univ α) (fun k _ hk => by
              rw [Pi.single_eq_of_ne (fun h => hk (Fin.rev_injective h)), cutOut_zero]
              exact D.topPath (hut i hi k))]
            simp [γ]
          rw [← hs]
          exact h1
        rw [← hx]
        have hc := hCone5.cone_sum_comm (s := Finset.univ) (t := Finset.range (m + 1))
          (u := fun α i => D.digitPartition (γ α i) (digitLinearCombination i (g α) E)) (fun α _ i hi => hb α i (Finset.mem_range.mp hi))
        rw [hc] at key
        convert key using 1
        simp only [layerSupportSum, γ, hdl]
      | some u =>
        obtain ⟨𝒦, hCone5, hmem, -⟩ := exists_flatSubcone_digitSupport (D := D) hDataZ (some u)
        let g : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ (m + 1))) := pascalShiftMatrix r (u : ZMod (p ^ (m + 1)))
        have hgU : IsUnit g := by
          rw [Matrix.isUnit_iff_isUnit_det]
          simp only [g, det_binomial_matrix]
          exact isUnit_one
        have hRatioEq8 : ∀ α, ratio_scalar_descends (g α) E = fun ω => binomialMatrix (u : ZMod (p ^ (m + 1))) (Z ω) α := by
          intro α
          funext ω
          simp [g, ratio_scalar_descends, binomialMatrix, Matrix.mulVec, dotProduct, hE]
        have hunif : ∀ α, Uniform2 (ratio_scalar_descends (g α) E) := fun α =>
          nondegenerate_row_sum_of_diag_eq_one hDataZ g α ((pascalShiftMatrix_upper_unitriangular (r := r) _).2 α)
        have hut : ∀ i < m + 1, ∀ k, Uniform2 fun ω => binomialMatrix (u : ZMod p) (digitLayer Z i ω) k := by
          intro i hi k
          simpa [binomialMatrix, Matrix.mulVec, dotProduct] using
            nondegenerate_row_sum_of_diag_eq_one (hud i hi) (pascalShiftMatrix r (u : ZMod p)) k ((pascalShiftMatrix_upper_unitriangular (r := r) _).2 k)
        let γ : Fin (r + 1) → ℕ → ℝ → ℝ≥0 := fun α i => ZeroEstimates.cut2 p (T v α i)
        let x : Fin (r + 1) → W.M.F := fun α => ZeroEstimates.layeredDigitSum S (m + 1) (T v α) (ratio_scalar_descends (g α) E)
        have key := chart2 hENondegenerate g hgU γ (fun α i => ZeroEstimates.Cone.ConeSlice.admissible_cut_out (hT v α) i) x
          (fun α => ZeroEstimates.Cone.ConeSlice.fixedByStabilizer_layeredDigitSum S (hT v α) (hunif α))
          (fun α => ZeroEstimates.Cone.cone_construction_compatible S (hT v α) (hunif α)) hp
        have hx : coneSum Finset.univ x = nodeShellPoint S (m + 1) (T v) Z (some u) := by
          simp only [x, hRatioEq8]
          rfl
        have hdl : ∀ α i, digitLinearCombination i (g α) E = fun ω => binomialMatrix (u : ZMod p) (digitLayer Z i ω) α := by
          intro α i
          funext ω
          simp [digitLinearCombination, ratio_scalar_descends, slotCompression_zero_eq_cast, g, pascalShiftMatrix, binomialMatrix, Matrix.mulVec, dotProduct, digitLayer, hE]
        have hb : ∀ α, ∀ i < m + 1, D.digitPartition (γ α i) (digitLinearCombination i (g α) E) ∈ 𝒦 := by
          intro α i hi
          have h1 := hmem (Pi.single α (T v α i)) (fun k => by
            by_cases hk : k = α
            · subst hk
              simpa using hTEntryCondition v k i
            · simpa [Pi.single_eq_of_ne hk] using (isAdmissibleWeight_zero2 (p := p))) i hi
          have hs : layerSupportSum D (Pi.single α (T v α i)) (digitLayer Z i) (some u) =
              D.digitPartition (γ α i) (digitLinearCombination i (g α) E) := by
            rw [hdl]
            simp only [layerSupportSum]
            rw [DigitPartitions.finsetBoxSum_eq_single (Finset.mem_univ α) (fun k _ hk => by
              rw [Pi.single_eq_of_ne hk, cutOut_zero]
              exact D.topPath (hut i hi k))]
            simp [γ]
          rw [← hs]
          exact h1
        rw [← hx]
        have hc := hCone5.cone_sum_comm (s := Finset.univ) (t := Finset.range (m + 1))
          (u := fun α i => D.digitPartition (γ α i) (digitLinearCombination i (g α) E)) (fun α _ i hi => hb α i (Finset.mem_range.mp hi))
        rw [hc] at key
        convert key using 1
        simp only [layerSupportSum, γ, hdl]
    have hShiftedSum : ∀ v ∈ N, PrimeCoordinates.ControlledApprox (familyPrefixPartitionSum W (m + 1) E) (nodeShellPoint S (m + 1) (T v) Z (ℓ v) ⊞₂ y v)
        ((coneSum (Finset.range (m + 1)) fun j => layerSupportSum D (fun i => T v i j) (digitLayer Z j) (ℓ v)) ⊞₂ y v) := by
      intro v hWitness
      refine (gram_le_and_approx_box_of_approx hStepLevelCondition (hNodeFamilyCondition v (ℓ v)) (hoff _ ((hy v hWitness).agreeOff hBProperty)) (hNodeTransformCondition v (ℓ v))
        (controlledApprox_self _ _)).2 ?_
      rw [gram_eq_zero_of_indep hZZPrime (hNodeSumCondition v (ℓ v)).1 (hNodeSumCondition v (ℓ v)).2 (hy v hWitness),
        gram_eq_zero_of_indep hZZPrime (nodeShellPoint_inFixedPolar S (hT v) hDataZ (ℓ v)) (nodeShellPoint_fixedByStabilizer S (hT v) hDataZ (ℓ v)) (hy v hWitness)]
    have hConstantFamily : ∀ v ∈ N, Filtration2.CancelsOnSteps (familyPrefixPartitionSum W (m + 1) E) targetElement
        ((coneSum (Finset.range (m + 1)) fun j => layerSupportSum D (fun i => T v i j) (digitLayer Z j) (ℓ v)) ⊞₂ y v) :=
      fun v hWitness => hStepLevelCondition.compatible_box (hNodeFamilyCondition v (ℓ v)) (hoff _ ((hy v hWitness).agreeOff hBProperty))
    exact (fibre_interp_norm_le_and_control hStepLevelCondition N hConstantFamily hShiftedSum s).1

end ZetaTheory.ProjectiveLineShells.EnergyBounds
