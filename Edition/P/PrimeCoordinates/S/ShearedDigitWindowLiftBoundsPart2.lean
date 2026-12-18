/- Reading edition
Splits an admissible weight by a window indicator into low and top digit parts and builds
a sheared lift over projective points. It bounds the squared fibre interpolation norm by
2(|C|ϱ)²·j·scale plus an integral.
-/

module

public import P.PrimeCoordinates.S.ShearMatricesAndProjectivePencilsPart2
public import P.PrimeCoordinates.F.FibreInterpolationNormRigidity
import P.PrimeCoordinates.D.DigitFlatSubconeForUniformFamiliesPart2
import P.PrimeCoordinates.D.DigitPartitionGeometryLemmas
import P.PrimeCoordinates.W.WeightedSupportSystemOrthogonalityPart2
import P.Filtrations.O.OppositePairBoxCompatibility
import P.PrimeCoordinates.I.IndependentFlatConeBoxSums

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} {η l : ℝ}

theorem windowIndicator_eq_zero_or_one (η l μ : ℝ) : windowIndicator η l μ = 0 ∨ windowIndicator η l μ = 1 := by
  unfold windowIndicator
  by_cases h : μ ∈ joinShiftedUnit η l <;> simp [h]

theorem complement_window_admissible (η l : ℝ) : isAdmissibleWeight p (1 - windowIndicator η l) :=
  isAdmissibleWeight.sub2 (p := p) (isAdmissibleWeight.const (p := p) 1) (window_indicator_admissible (p := p) η l).1

omit [Fact p.Prime] in
theorem isAdmissibleWeight.piecewise2 {γ : ℝ → ℝ≥0} [Fact p.Prime] (h : isAdmissibleWeight p γ) (c : Prop) [Decidable c] :
    isAdmissibleWeight p (if c then γ else 0) := by
  split_ifs
  · exact h
  · exact isAdmissibleWeight.const 0

variable [W.IsDense]

theorem weightedDigitSum_single {n k : ℕ} (hk : k < n) {L : SampleDomain → ZMod (p ^ n)} (hL : Uniform2 L) (γ : ℝ → ℝ≥0) :
    weighted_digit_sum_mem D n (fun i => if i = k then γ else 0) L = D.digitPartition γ (slotCompression p k ∘ L) := by
  unfold weighted_digit_sum_mem
  have hz : ∀ i ∈ Finset.range n, D.digitPartition (if i = k then γ else 0) (slotCompression p i ∘ L) =
      if i = k then D.digitPartition γ (slotCompression p k ∘ L) else 0 := by
    intro i hi
    split_ifs with h
    · rw [h]
    · exact D.topPath (hL.comp (balanced_digit (Finset.mem_range.1 hi)))
  rw [finsetBoxSum_congr hz]
  exact MixedLift.finsetBoxSum_eq_single (Finset.mem_range.2 hk) _

namespace DigitWindowLift
open AuxiliaryTheory.MetricCone
private noncomputable def shearedTransitionLift (D : WeightedSupportSystem W) (η l : ℝ) (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0)
    (E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1)))
    (v : OnePoint (ZMod p)) : W.M.F :=
  weighted_digit_sum_mem D (j + 1) (transitionWeights η l j ϱ γ) (shearCombination E₁ E₂ v) ⊞₂ weighted_digit_sum_mem D (j + 1) (transitionWeights η l j ϱ 0)
      (projectiveCompanion E₁ E₂ v)

private noncomputable def splitDigitWindowSum (D : WeightedSupportSystem W) (η l : ℝ) (j : ℕ) (γ : ℝ → ℝ≥0)
    (E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1)))
    (v : OnePoint (ZMod p)) : W.M.F :=
  D.digitPartition (γ * (1 - windowIndicator η l)) (projectiveForm (slotCompression p 0 ∘ E₁) (slotCompression p 0 ∘ E₂) v) ⊞₂
    D.digitPartition (γ * windowIndicator η l) (projectiveForm (slotCompression p j ∘ E₁) (slotCompression p j ∘ E₂) v)

variable {j : ℕ} {ϱ : ℝ≥0} {γ : ℝ → ℝ≥0} {E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1))}

private theorem complement_window_weight_admissible2 (hγ : isAdmissibleWeight p γ) : isAdmissibleWeight p (γ * (1 - windowIndicator η l)) :=
  hγ.mul (complement_window_admissible η l)

private theorem window_weight_admissible (hγ : isAdmissibleWeight p γ) : isAdmissibleWeight p (γ * windowIndicator η l) :=
  hγ.mul (window_indicator_admissible η l)

private theorem splitDigitWindowSum_eq_weighted_digit_sum (hU : Uniform2 (pair2 E₁ E₂)) (hγ : isAdmissibleWeight p γ)
    (v : OnePoint (ZMod p)) :
    splitDigitWindowSum D η l j γ E₁ E₂ v = weighted_digit_sum_mem D (j + 1)
      ((fun i => if i = 0 then γ * (1 - windowIndicator η l) else 0) + fun i => if i = j then γ *
          windowIndicator η l else 0)
      (shearCombination E₁ E₂ v) := by
  have hShearNondeg2 : Uniform2 (shearCombination E₁ E₂ v) := (nondegenerate_pair_iff.1 (nondegenerate_shear_pair v hU)).1
  rw [(weighted_digit_sum_linear_and_gram (fun i => (complement_window_weight_admissible2 hγ).piecewise2 (i = 0))
      (fun i => (window_weight_admissible hγ).piecewise2 (i = j)) 1 hShearNondeg2).1, weightedDigitSum_single (Nat.succ_pos j) hShearNondeg2,
      weightedDigitSum_single (Nat.lt_succ_self j) hShearNondeg2,
    digit_shearCombination E₁ E₂ v (Nat.succ_pos j), digit_shearCombination E₁ E₂ v (Nat.lt_succ_self j)]
  rfl

private theorem shearedTransitionLift_eq_smul_add (hU : Uniform2 (pair2 E₁ E₂)) (hγ : isAdmissibleWeight p γ) (v : OnePoint (ZMod p)) :
    shearedTransitionLift D η l j ϱ γ E₁ E₂ v = ϱ • pairedWindowLift D η l j E₁ E₂ ⊞₂ splitDigitWindowSum D η l j γ E₁ E₂ v := by
  classical
  have hShearPairNondeg := nondegenerate_shear_pair v hU
  obtain ⟨hShearNondeg, hCompanionNondeg, -⟩ := nondegenerate_pair_iff.1 hShearPairNondeg
  obtain ⟨hEOneNondeg, hETwoNondeg, -⟩ := nondegenerate_pair_iff.1 hU
  obtain ⟨𝒦, hCone5⟩ := exists_digit_flat_subcone (E := ![shearCombination E₁ E₂ v, projectiveCompanion E₁ E₂ v]) D (nondegenerate_fin_two_iff_pair.2 hShearPairNondeg)
  have hA1 : isAdmissibleWeight p (windowIndicator η l) := window_indicator_admissible η l
  set A : ℕ → ℝ → ℝ≥0 := fun i => if i < j then windowIndicator η l else 0 with hAEq5
  set B : ℕ → ℝ → ℝ≥0 := fun i => if i = 0 then γ * (1 - windowIndicator η l) else 0 with hSumEq17
  set B' : ℕ → ℝ → ℝ≥0 := fun i => if i = j then γ * windowIndicator η l else 0 with hBPrimeDef
  have hAAdmissible : ∀ i, isAdmissibleWeight p (A i) := fun i => hA1.piecewise2 _
  have hBAdmissible : ∀ i, isAdmissibleWeight p (B i) := fun i => (complement_window_weight_admissible2 hγ).piecewise2 _
  have hBPrimeAdmissible : ∀ i, isAdmissibleWeight p (B' i) := fun i => (window_weight_admissible hγ).piecewise2 _
  have hBB' : ∀ i, isAdmissibleWeight p ((B + B') i) := fun i => isAdmissibleWeight.add (hBAdmissible i) (hBPrimeAdmissible i)
  have hP : transitionWeights η l j ϱ γ = ϱ • A + (B + B') := by
    funext i μ
    simp only [transitionWeights, hAEq5, hSumEq17, hBPrimeDef, Pi.add_apply, Pi.smul_apply]
    split_ifs <;> simp [add_assoc]
  have hP0 : transitionWeights η l j ϱ 0 = ϱ • A := by
    funext i μ
    simp only [transitionWeights, hAEq5, Pi.add_apply, Pi.smul_apply]
    split_ifs <;> simp
  have hSmulAAdmissible : ∀ i, isAdmissibleWeight p ((ϱ • A) i) := fun i => isAdmissibleWeight.smul (hAAdmissible i) ϱ
  have hsum := weighted_digit_sum_linear_and_gram (D := D) hSmulAAdmissible hBB' 0 hShearNondeg
  have hDigitSumSmul : ∀ {E : SampleDomain → ZMod (p ^ (j + 1))}, Uniform2 E → weighted_digit_sum_mem D (j + 1) (ϱ • A) E = ϱ • weighted_digit_sum_mem D
      (j + 1) A E :=
    fun hE => (weighted_digit_sum_linear_and_gram (D := D) hAAdmissible hAAdmissible ϱ hE).2.1
  have hDigitSumA : ∀ {E : SampleDomain → ZMod (p ^ (j + 1))}, Uniform2 E → weighted_digit_sum_mem D (j + 1) A E =
      (windowDigitSum D η l j).up (j + 1) E :=
    fun hE => (weighted_digit_sum_up (D := D) (Nat.le_succ j) (γ := fun _ => windowIndicator η l) (fun _ => hA1) hE).symm
  have hAdmissible39 : weighted_digit_sum_mem D (j + 1) (B + B') (shearCombination E₁ E₂ v) = splitDigitWindowSum D η l j γ E₁ E₂ v :=
    (splitDigitWindowSum_eq_weighted_digit_sum hU hγ v).symm
  have hSumShearMem : weighted_digit_sum_mem D (j + 1) (B + B') (shearCombination E₁ E₂ v) ∈ 𝒦 :=
      by simpa using DigitFlatSubcone.weighted_digit_sum_mem hCone5 hBB' 0
  have hFlat := hCone5.flat
  have hSmulShearMem := hFlat.smul ϱ (weighted_digit_sum_mem D (j + 1) A (shearCombination E₁ E₂ v))
      (by simpa using DigitFlatSubcone.weighted_digit_sum_mem hCone5 hAAdmissible 0)
  have hSmulCompanionMem := hFlat.smul ϱ (weighted_digit_sum_mem D (j + 1) A (projectiveCompanion E₁ E₂ v))
      (by simpa using DigitFlatSubcone.weighted_digit_sum_mem hCone5 hAAdmissible 1)
  unfold shearedTransitionLift pairedWindowLift
  rw [hP, hP0, hsum.1, hDigitSumSmul hShearNondeg, hDigitSumSmul hCompanionNondeg, hFlat.box_assoc2 hSmulShearMem hSumShearMem hSmulCompanionMem, box_comm _ (ϱ • _),
    ← hFlat.box_assoc2 hSmulShearMem hSmulCompanionMem hSumShearMem, ← smul_box, digitSum_shear_box v hU hAAdmissible (D := D), hDigitSumA hEOneNondeg, hDigitSumA hETwoNondeg,
    hAdmissible39]


private theorem exists_opposite_controlling_paired_lift (hU : Uniform2 (pair2 E₁ E₂)) (hγ : isAdmissibleWeight p γ) :
    ∃ n', Filtration2.IsOpposite (pairedWindowLift D η l j E₁ E₂) n' ∧ InFixedPolar (pairedWindowLift D η l j E₁ E₂) ∧
      (∀ x, GloballyFixed x → Filtration2.CancelsOnSteps (pairedWindowLift D η l j E₁ E₂) n' x ∧ pairing2 (pairedWindowLift D η l j E₁ E₂) x = 0) ∧
      ∀ v, Filtration2.CancelsOnSteps (pairedWindowLift D η l j E₁ E₂) n' (splitDigitWindowSum D η l j γ E₁ E₂ v) ∧
        pairing2 (splitDigitWindowSum D η l j γ E₁ E₂ v) (pairedWindowLift D η l j E₁ E₂) = 0 := by
  classical
  obtain ⟨h₁, h₂, h₁₂⟩ := nondegenerate_pair_iff.1 hU
  have hA : isAdmissibleWeight p (windowIndicator η l) := window_indicator_admissible η l
  have hIndicatorZeroOrOne : ∀ μ, windowIndicator η l μ = 0 ∨ windowIndicator η l μ = 1 := windowIndicator_eq_zero_or_one η l
  set a : ℕ → ℝ → ℝ≥0 := fun i => if i < j then windowIndicator η l else 0 with hAEq6
  set c : ℕ → ℝ → ℝ≥0 := fun i => if i < j then 1 - windowIndicator η l else 1 with hcEq8
  have ha : ∀ i, isAdmissibleWeight p (a i) := fun i => hA.piecewise2 _
  have hc : ∀ i, isAdmissibleWeight p (c i) := fun i => by
    simp only [c]; split_ifs; exacts [complement_window_admissible η l, isAdmissibleWeight.const 1]
  have hac : a + c = fun _ => 1 := by
    funext i μ
    by_cases h : i < j
    · rcases hIndicatorZeroOrOne μ with e | e <;> simp [a, c, h, e]
    · simp [a, c, h]
  have hV : pairedWindowLift D η l j E₁ E₂ = weighted_digit_sum_mem D (j + 1) a E₁ ⊞₂ weighted_digit_sum_mem D (j + 1) a E₂ :=
    congrArg₂ (· ⊞₂ ·) (weighted_digit_sum_up (Nat.le_succ j) (fun _ => hA) h₁)
        (weighted_digit_sum_up (Nat.le_succ j) (fun _ => hA) h₂)
  set pairedDigitSum := weighted_digit_sum_mem D (j + 1) c E₁ ⊞₂ weighted_digit_sum_mem D (j + 1) c E₂ with hDigitEq2
  obtain ⟨B, hB⟩ := DigitPartitionGeometry.exists_signed_digit_expansion2 hU
  obtain ⟨𝒦, hCone5⟩ := exists_digit_flat_subcone (n := j + 1) D (nondegenerate_fin_two_iff_pair.2 hU)
  have hmem : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, isAdmissibleWeight p (δ i)) →
      weighted_digit_sum_mem D (j + 1) δ E₁ ⊞₂ weighted_digit_sum_mem D (j + 1) δ E₂ ∈ 𝒦 := fun hδ =>
    hCone5.flat.box _ (hCone5.weighted_digit_sum_mem hδ 0) _ (hCone5.weighted_digit_sum_mem hδ 1)
  have hPairOnB : B.refinesBlock (fun ω α => ![E₁, E₂] α ω) := fun {ω ω'} h => by
    rw [← hB] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (show (E₁ ω, E₂ ω) = (E₁ ω', E₂ ω') from h)
    funext α; fin_cases α <;> simp [h1, h2]
  have hon : ∀ x ∈ 𝒦, InFixedPolar x ∧ B.On2 x := fun x hx =>
    ⟨hCone5.outputNode x hx, Invariant2.on (hCone5.fix x hx) hPairOnB⟩
  have m₁ : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, isAdmissibleWeight p (δ i)) → weighted_digit_sum_mem D (j + 1) δ E₁ ∈ 𝒦 :=
    fun hδ => hCone5.weighted_digit_sum_mem hδ 0
  have m₂ : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, isAdmissibleWeight p (δ i)) → weighted_digit_sum_mem D (j + 1) δ E₂ ∈ 𝒦 :=
    fun hδ => hCone5.weighted_digit_sum_mem hδ 1
  have hsum : pairedWindowLift D η l j E₁ E₂ ⊞₂ pairedDigitSum = SignedDigitExpansion.top W B := by
    rw [hV, hDigitEq2, hCone5.flat.box_box_comm2 (m₁ ha) (m₂ ha) (m₁ hc) (m₂ hc),
      ← (weighted_digit_sum_linear_and_gram ha hc 1 h₁).1, ← (weighted_digit_sum_linear_and_gram ha hc 1 h₂).1, hac,
      weighted_digit_sum_one h₁, weighted_digit_sum_one h₂, ← (partitionElement_pair_of_indep h₁₂).1,
      SignedDigitExpansion.Is.top hB]
  have hWindowLiftMem2 : pairedWindowLift D η l j E₁ E₂ ∈ 𝒦 := hV ▸ hmem ha
  obtain ⟨hTopNegCompatible, hOppositeAux, hSumAux, hComposeAux⟩ := composeLeft (hon _ hWindowLiftMem2) (hon _ (hmem hc)) hsum
  refine ⟨_, hTopNegCompatible, (hon _ hWindowLiftMem2).1, fun x hx => ?_, fun v => ?_⟩
  · obtain ⟨k, e, -⟩ := cancellation_and_gram_of_invariant hTopNegCompatible ⟨(hon _ hWindowLiftMem2).1, SignedDigitExpansion.On2.finitely_supported (hon _ hWindowLiftMem2).2⟩
      ⟨hOppositeAux, SignedDigitExpansion.On2.finitely_supported hSumAux⟩ hx
    exact ⟨k, e⟩
  have hFG := nondegenerate_shear_pair v hU
  obtain ⟨hF, hG, hPairCondition⟩ := nondegenerate_pair_iff.1 hFG
  obtain ⟨subcone, hSubcone⟩ := exists_digit_flat_subcone (n := j + 1) D (nondegenerate_fin_two_iff_pair.2 hFG)
  have hWindowLiftEq : pairedWindowLift D η l j E₁ E₂ = weighted_digit_sum_mem D (j + 1) a (shearCombination E₁ E₂ v) ⊞₂ weighted_digit_sum_mem D (j + 1) a
      (projectiveCompanion E₁ E₂ v) :=
    hV.trans (digitSum_shear_box v hU ha).symm
  have hWindowLiftMem : pairedWindowLift D η l j E₁ E₂ ∈ subcone := hWindowLiftEq ▸ hSubcone.flat.box _ (hSubcone.weighted_digit_sum_mem ha 0) _ (hSubcone.weighted_digit_sum_mem ha 1)
  have hPairedDigitSumMem : pairedDigitSum ∈ subcone := by
    rw [hDigitEq2, ← digitSum_shear_box v hU hc]; exact hSubcone.flat.box _ (hSubcone.weighted_digit_sum_mem hc 0) _ (hSubcone.weighted_digit_sum_mem hc 1)
  set b : ℕ → ℝ → ℝ≥0 :=
    (fun i => if i = 0 then γ * (1 - windowIndicator η l) else 0) + fun i => if i = j then γ * windowIndicator η l
        else 0 with hBEq4
  have hb : ∀ i, isAdmissibleWeight p (b i) := fun i => ((complement_window_weight_admissible2 hγ).piecewise2 _).add
      ((window_weight_admissible hγ).piecewise2 _)
  have hu : splitDigitWindowSum D η l j γ E₁ E₂ v = weighted_digit_sum_mem D (j + 1) b (shearCombination E₁ E₂ v) :=
    splitDigitWindowSum_eq_weighted_digit_sum hU hγ v
  have hum : splitDigitWindowSum D η l j γ E₁ E₂ v ∈ subcone := hu ▸ hSubcone.weighted_digit_sum_mem hb 0
  have hShearPairOnB : B.refinesBlock (fun ω α => ![shearCombination E₁ E₂ v, projectiveCompanion E₁ E₂ v] α ω) := fun {ω ω'} h =>
    (SameResiduePartitions.nsmul_eq_zero_of_mem_kernel (shear_preserves_digits E₁ E₂ v) ω ω').1 (hPairOnB h)
  refine ⟨(hComposeAux _ (Invariant2.on (hSubcone.fix _ hum) hShearPairOnB)).2 (le_of_eq ?_), ?_⟩
  · rw [← hsum]
    exact hSubcone.flat.add _ hWindowLiftMem _ hPairedDigitSumMem _ hum
  have hShearSumMem : weighted_digit_sum_mem D (j + 1) a (shearCombination E₁ E₂ v) ∈ subcone := hSubcone.weighted_digit_sum_mem ha 0
  have hCompanionSumMem : weighted_digit_sum_mem D (j + 1) a (projectiveCompanion E₁ E₂ v) ∈ subcone := hSubcone.weighted_digit_sum_mem ha 1
  rw [hWindowLiftEq, hSubcone.flat.add _ hShearSumMem _ hCompanionSumMem _ hum, hu]
  have hnb := weighted_digit_sum_symmetric (D := D) (j := j + 1) hb
  rw [gram_eq_zero_of_indep hPairCondition (hnb.outputNode _ hF) (Eqv.perm_apply_eq_of_fixes_torsion hnb.eqv hF)
      (Eqv.perm_apply_eq_of_fixes_torsion (weighted_digit_sum_symmetric (D := D) (j := j + 1) ha).eqv hG),
    (weighted_digit_sum_linear_and_gram hb ha 1 hF).2.2, add_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hz : ∀ μ, b i μ * a i μ = 0 := fun μ => by
    by_cases h : i < j
    · have hij : i ≠ j := Nat.ne_of_lt h
      by_cases h0 : i = 0
      · subst h0
        rcases hIndicatorZeroOrOne μ with e | e <;> simp [a, b, h, hij, e]
      · simp [a, b, h, hij, h0]
    · simp [a, h]
  simp [← NNReal.coe_mul, hz]

private theorem normFromZero_pairedWindowLift_sq (growthLabelVertex : WindowParameterBounds p η l) (hU : Uniform2 (pair2 E₁ E₂)) :
    norm2 (pairedWindowLift D η l j E₁ E₂) ^ 2 = 2 * (j * dyadicScale η) := by
  obtain ⟨h₁, h₂, h₁₂⟩ := nondegenerate_pair_iff.1 hU
  have hp3 : 3 ≤ p := le_trans (by norm_num) growthLabelVertex.hScaledBound8
  have hA : isAdmissibleWeight p (windowIndicator η l) := window_indicator_admissible η l
  have hr₁ : Uniform2 (reduce2 p j ∘ E₁) := Uniform2.comp h₁ (balanced_reduce (Nat.le_succ j))
  have hr₂ : Uniform2 (reduce2 p j ∘ E₂) := Uniform2.comp h₂ (balanced_reduce (Nat.le_succ j))
  have hAdmissible39 : ∀ i : ℕ, isAdmissibleWeight p ((fun _ : ℕ => windowIndicator η l) i) := fun _ => hA
  have hWindowAux := weighted_digit_sum_symmetric (D := D) (j := j) hAdmissible39
  have hsq : ∀ {E : SampleDomain → ZMod (p ^ j)}, Uniform2 E → norm2 (weighted_digit_sum_mem D j (fun _ => windowIndicator η l) E) ^ 2 =
      j * dyadicScale η := by
    intro E hE
    rw [← inner_self, (weighted_digit_sum_linear_and_gram hAdmissible39 hAdmissible39 1 hE).2.2, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, WeightedSupportSystem.measure_eq_canonical D hp3, ← (WindowParameterBounds.window_indicator_moments growthLabelVertex).1]
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
    rcases windowIndicator_eq_zero_or_one η l μ with h | h <;> simp [h]
  have hip : pairing2 (weighted_digit_sum_mem D j (fun _ => windowIndicator η l) (reduce2 p j ∘ E₁))
      (weighted_digit_sum_mem D j (fun _ => windowIndicator η l) (reduce2 p j ∘ E₂)) = 0 :=
    gram_eq_zero_of_indep (Indep.mono h₁₂ (Locality.determined_comp E₁ (reduce2 p j))
        (Locality.determined_comp E₂ (reduce2 p j)))
      (hWindowAux.outputNode _ hr₁) (Eqv.perm_apply_eq_of_fixes_torsion hWindowAux.eqv hr₁) (Eqv.perm_apply_eq_of_fixes_torsion hWindowAux.eqv hr₂)
  show norm2 (weighted_digit_sum_mem D j (fun _ => windowIndicator η l) (reduce2 p j ∘ E₁) ⊞₂ weighted_digit_sum_mem D j (fun _ => windowIndicator η l)
      (reduce2 p j ∘ E₂)) ^ 2 = _
  rw [normOf_box_sq, hsq hr₁, hsq hr₂, hip]
  ring

private theorem nondegenerate_digit_projective_form (hU : Uniform2 (pair2 E₁ E₂)) {i : ℕ} (hi : i < j + 1)
    (v : OnePoint (ZMod p)) :
    Uniform2 (projectiveForm (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂) v) :=
  (nondegenerate_pair_iff.1 (nondegenerate_shear (nondegenerate_digit_comp hU hi) v).1).1

private theorem projectiveForm_factors_through_pair {e e' : SampleDomain → ZMod p} (v : OnePoint (ZMod p)) :
    determinedBy (projectiveForm e e' v) (pair2 e e') := by
  cases v with
  | infty => exact Locality.snd_factors_through_pair e e'
  | coe s => exact Locality.determined_comp (pair2 e e') fun x => x.1 + (s.val : ZMod p) * x.2

private theorem low_top_digit_pairs_indep (hU : Uniform2 (pair2 E₁ E₂)) (hj : 0 < j) :
    Indep (pair2 (slotCompression p 0 ∘ E₁) (slotCompression p 0 ∘ E₂)) (pair2 (slotCompression p j ∘ E₁) (slotCompression p j ∘ E₂)) := by
  have h := nondegenerate_digit_family (nondegenerate_fin_two_iff_pair.2 hU)
  exact indep_of_complementary_coordinates h (fun a => (a.2 : ℕ) = 0)
      (fun _ _ hω => Prod.ext (hω (0, 0) rfl) (hω (1, 0) rfl))
    fun _ _ hω => Prod.ext (hω (0, ⟨j, by omega⟩) (by simp; omega))
      (hω (1, ⟨j, by omega⟩) (by simp; omega))

private theorem window_split_weights_mul_eq_zero (μ : ℝ) : (γ * (1 - windowIndicator η l)) μ * (γ * windowIndicator η l) μ = 0 := by
  rcases windowIndicator_eq_zero_or_one η l μ with h | h <;> simp [h]

private theorem window_split_weights_add_eq : γ * (1 - windowIndicator η l) + γ * windowIndicator η l = γ := by
  funext μ
  rcases windowIndicator_eq_zero_or_one η l μ with h | h <;> simp [h]

omit [EquivariantModel.IsDense W] in
private theorem cancelsOnSteps_finsetBoxSum {n n' : W.M.F} (h : Filtration2.IsOpposite n n') {σ : Type} (t : Finset σ)
    (u : σ → W.M.F)
    (hu : ∀ i ∈ t, Filtration2.CancelsOnSteps n n' (u i)) : Filtration2.CancelsOnSteps n n' (coneSum t u) := by
  simp only [← Finset.mem_toList] at hu; unfold coneSum; generalize t.toList = L at hu
  induction L with
  | nil => exact (h.compatible_iff_inner_add_eq_zero 0).2 (by simp)
  | cons a L ih => exact h.compatible_box (hu a (by simp)) (ih fun i hi => hu i (by simp [hi]))

private theorem indep_const {Γ : Type} {Z : SampleDomain → Γ} (hDataZ : Loc Z) : Indep Z fun _ : SampleDomain => () :=
  ⟨hDataZ, Loc.comp hDataZ fun _ => (), fun c z => by
    rw [Locality.prob_eq_one (fun _ => Subsingleton.elim _ _ : ∀ _ : SampleDomain, () = z), mul_one]
    simp⟩

private theorem exists_opposite_family_sum_controls_lift (hU : Uniform2 (pair2 E₁ E₂)) (hγ : isAdmissibleWeight p γ) :
    ∃ targetElement, Filtration2.IsOpposite (familyPrefixPartitionSum W (j + 1) ![E₁, E₂]) targetElement ∧
      (∀ x, GloballyFixed x → Filtration2.CancelsOnSteps (familyPrefixPartitionSum W (j + 1) ![E₁, E₂]) targetElement x ∧ pairing2
          (familyPrefixPartitionSum W (j + 1) ![E₁, E₂]) x = 0) ∧
      ∀ v, Filtration2.CancelsOnSteps (familyPrefixPartitionSum W (j + 1) ![E₁, E₂]) targetElement (shearedTransitionLift D η l j ϱ γ E₁ E₂ v) := by
  have hPairNondeg : Uniform2 fun ω α => ![E₁, E₂] α ω := nondegenerate_fin_two_iff_pair.2 hU
  obtain ⟨B, hB, -⟩ := Uniform2.exists_representative_of_blocks hPairNondeg (indep_const hPairNondeg.1)
  obtain ⟨targetElement, hTopNegCompatible, ⟨hX, hXB⟩, ⟨hResidue, hResidueSum⟩, -, hEAux⟩ := exists_opposite_family_residue_sum (W := W) hPairNondeg hB
  refine ⟨targetElement, hTopNegCompatible, fun x hx => ?_, fun v => ?_⟩
  · obtain ⟨h1, h2, -⟩ := cancellation_and_gram_of_invariant hTopNegCompatible ⟨hX, SignedDigitExpansion.On2.finitely_supported hXB⟩ ⟨hResidue, SignedDigitExpansion.On2.finitely_supported hResidueSum⟩ hx
    exact ⟨h1, h2⟩
  have hCompressedPairs : ∀ i, determinedBy (pair2 (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂))
      (fun ω α => slotCompression p i (![E₁, E₂] α ω)) :=
    fun i _ _ e => Prod.ext (congrFun e 0) (congrFun e 1)
  have hCompressedPairPoints : ∀ i < j + 1, ∀ x : W.M.F, Invariant2 (pair2 (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂)) x →
      Filtration2.CancelsOnSteps (familyPrefixPartitionSum W (j + 1) ![E₁, E₂]) targetElement x := fun i hi x hx =>
    hEAux i hi x (Invariant2.mono hx (hCompressedPairs i))
  unfold shearedTransitionLift weighted_digit_sum_mem
  refine hTopNegCompatible.compatible_box (cancelsOnSteps_finsetBoxSum hTopNegCompatible _ _ fun i hi => ?_) (cancelsOnSteps_finsetBoxSum hTopNegCompatible _ _ fun i hi => ?_)
  · have hi' := Finset.mem_range.1 hi
    rw [digit_shearCombination E₁ E₂ v hi']
    exact hCompressedPairPoints i hi' _ (weightedSupport_fixed D (nondegenerate_digit_comp hU hi') (transition_weights_admissible hγ i) v)
  · have hi' := Finset.mem_range.1 hi
    obtain ⟨h1, h2, -⟩ := nondegenerate_pair_iff.1 (nondegenerate_digit_comp hU hi')
    have hP := transition_weights_admissible (p := p) (η := η) (l := l) (j := j) (ϱ := ϱ) (isAdmissibleWeight.const 0) i
    rw [digit_projectiveCompanion E₁ E₂ v i]
    rcases v with _ | v
    exacts [hCompressedPairPoints i hi' _ (Invariant2.mono (Eqv.perm_apply_eq_of_fixes_torsion (D.eqv _ hP) h1) fun _ _ e => congrArg Prod.fst e),
      hCompressedPairPoints i hi' _ (Invariant2.mono (Eqv.perm_apply_eq_of_fixes_torsion (D.eqv _ hP) h2) fun _ _ e => congrArg Prod.snd e)]

end DigitWindowLift

variable {j : ℕ} {E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1))} (hE : Uniform2 (pair2 E₁ E₂))

include hE

open DigitWindowLift in
theorem fibreInterp_shifted_bound (h : WindowParameterBounds p η l) {ϱ : ℝ≥0} {γ} (hγ : isAdmissibleWeight p γ) {q y : LevelFunction W (j + 1)} (hq : Eqv q)
    (hy : Eqv y) (hPolar : ∀ L, Uniform2 L → ControlledApprox (prefixPartitionSum W (j + 1) L) (q L) (degree4 D η l j ϱ γ L))
    (ny : ∀ L, Uniform2 L → ControlledApprox (prefixPartitionSum W (j + 1) L) (y L) (degree4 D η l j ϱ 0 L))
        (C : Finset (OnePoint (ZMod p))) (s) :
    norm2 (fibreInterp p C (component2 q y E₁ E₂) s) ^ 2 ≤
      2 * (C.card * ϱ) ^ 2 * (j * dyadicScale η) + ∫ μ, (exists_projective_norm_integrand C).choose μ (γ μ) ∂logMeasure p ∧
    (2 * (C.card * ϱ) ^ 2 * (j * dyadicScale η) + ∫ μ, (exists_projective_norm_integrand C).choose μ (γ μ) ∂logMeasure p ≤
        norm2 (fibreInterp p C (component2 q y E₁ E₂) s) ^ 2 → 3 ≤ C.card → s ∉ C →
      ControlledApprox (familyPrefixPartitionSum W (j + 1) ![E₁, E₂]) (fibreInterp p C (component2 q y E₁ E₂) s)
        (((C.card : ℝ≥0) * ϱ) • pairedWindowLift D η l j E₁ E₂ ⊞₂ projectiveEndpointSupport D η l j γ C E₁ E₂ s) ∧
      ∀ t : ℝ≥0, InFixedPolar (fibreInterp p C (component2 q y E₁ E₂) s ⊞₂ t • familyPrefixPartitionSum W (j + 1) ![E₁, E₂])) := by
  have h1 := complement_window_weight_admissible2 (η := η) (l := l) hγ
  have h2 := window_weight_admissible (η := η) (l := l) hγ
  obtain ⟨targetElement, hTopNegCompatible, hinv, hOppositeFamilyAux⟩ := exists_opposite_family_sum_controls_lift (D := D) (η := η) (l := l) (ϱ := ϱ) hE hγ
  have hc := fibre_interp_norm_le_and_control hTopNegCompatible C (fun v _ => hOppositeFamilyAux v) (fun v _ =>
    let ⟨hOneLeL4, hL2, _⟩ := nondegenerate_pair_iff.1 (nondegenerate_shear hE v).1
    controlled_box_shear v hE (le_trans (by norm_num) h.hScaledBound8) (transition_weights_admissible hγ)
        (transition_weights_admissible (isAdmissibleWeight.const 0))
      (Eqv.perm_apply_eq_of_fixes_torsion hq hOneLeL4) (Eqv.perm_apply_eq_of_fixes_torsion hy hL2) (hPolar _ hOneLeL4) (ny _ hL2)) s
  obtain ⟨n', hLevelSpec, -, hLevelAux, hV⟩ := exists_opposite_controlling_paired_lift (D := D) (η := η) (l := l) (γ := γ) hE hγ
  have hAdmissible39 : fibreInterp p C (splitDigitWindowSum D η l j γ E₁ E₂) s = projectiveEndpointSupport D η l j γ C E₁ E₂ s := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have e : splitDigitWindowSum D η l 0 γ E₁ E₂ = fun v =>
          D.digitPartition (γ * (1 - windowIndicator η l) + γ * windowIndicator η l) (projectiveForm (slotCompression p 0 ∘ E₁) (slotCompression p 0 ∘ E₂) v) := by
        funext v
        rw [WeightedSupportSystem.add D h1 h2 (nondegenerate_digit_projective_form hE (by omega) v)]
        rfl
      rw [e, projectiveEndpointSupport]
      exact fibreInterp_add_disjoint D (nondegenerate_digit_comp hE (by omega)) h1 C s h2 (window_split_weights_mul_eq_zero)
    · exact WeightedSupportSystem.projective_box_split_orthogonal D (nondegenerate_digit_comp hE (by omega))
        (low_top_digit_pairs_indep hE hj) h1 C _ (fun v _ => Invariant2.mono
          (Eqv.perm_apply_eq_of_fixes_torsion (D.eqv _ h2) (nondegenerate_digit_projective_form hE (by omega) v)) (projectiveForm_factors_through_pair v)) s
  have hFibreInterpEq : fibreInterp p C (shearedTransitionLift D η l j ϱ γ E₁ E₂) s =
      projectiveEndpointSupport D η l j γ C E₁ E₂ s ⊞₂ ((C.card : ℝ≥0) * ϱ) • pairedWindowLift D η l j E₁ E₂ := by
    rw [projective_op_congr (fun v _ => (shearedTransitionLift_eq_smul_add hE hγ v).trans (box_comm _ _)),
      fibre_interp_add_const_smul hLevelSpec (fun v _ => (hV v).1) ϱ s, hAdmissible39]
  have hEndpointFiltration : Filtration2.CancelsOnSteps (pairedWindowLift D η l j E₁ E₂) n' (projectiveEndpointSupport D η l j γ C E₁ E₂ s) :=
    hAdmissible39 ▸ fibre_interp_cancels_on_steps hLevelSpec (fun v _ => (hV v).1) s
  have hEndpointGramZero : pairing2 (pairedWindowLift D η l j E₁ E₂) (projectiveEndpointSupport D η l j γ C E₁ E₂ s) = 0 := by
    rw [← hAdmissible39, gram_fibre_interp_eq_sum hLevelSpec (fun v _ => (hV v).1) s]
    exact Finset.sum_eq_zero fun v _ => by rw [inner_comm]; exact (hV v).2
  have hEndpointNormSq : norm2 (projectiveEndpointSupport D η l j γ C E₁ E₂ s) ^ 2 =
      ∫ μ, (exists_projective_norm_integrand C).choose μ (γ μ) ∂logMeasure p := by
    have hm := WeightedSupportSystem.measure_eq_canonical D (by have := h.hScaledBound8; omega)
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [projectiveEndpointSupport, ← fibreInterp_add_disjoint D (nondegenerate_digit_comp hE (by omega)) h1 C s h2 (window_split_weights_mul_eq_zero),
        window_split_weights_add_eq, norm_sq_fibreInterp D (nondegenerate_digit_comp hE (by omega)) hγ C s, hm]
    · rw [projectiveEndpointSupport, normOf_box_sq, gram_eq_zero_of_indep (low_top_digit_pairs_indep hE hj)
        (fibreInterp_fixed_polar D (nondegenerate_digit_comp hE (by omega)) h1 C s)
            (fibreInterp_fixed D (nondegenerate_digit_comp hE (by omega)) h1 C s)
        (fibreInterp_fixed D (nondegenerate_digit_comp hE (by omega)) h2 C s), norm_sq_fibreInterp D
            (nondegenerate_digit_comp hE (by omega)) h1 C s,
        norm_sq_fibreInterp D (nondegenerate_digit_comp hE (by omega)) h2 C s, hm]
      obtain ⟨hMeasureEq, hQi, -⟩ := (exists_projective_norm_integrand C).choose_spec
      have hfin : MeasureTheory.IsFiniteMeasure (logMeasure p) := hm ▸ WeightedSupportSystem.finite_weight_measure D
      have hsupp : logMeasure p (Set.Ico 1 (p : ℝ))ᶜ = 0 := hm ▸ WeightedSupportSystem.measure_compl_support_eq_zero D
      rw [mul_zero, add_zero, ← MeasureTheory.integral_add (hQi _ h1 _ hfin hsupp)
          (hQi _ h2 _ hfin hsupp)]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
      rcases windowIndicator_eq_zero_or_one η l μ with h | h <;> simp [h, hMeasureEq]
  have hnorm : norm2 (fibreInterp p C (shearedTransitionLift D η l j ϱ γ E₁ E₂) s) ^ 2 =
      2 * ((C.card : ℝ) * ϱ) ^ 2 * (j * dyadicScale η) +
        ∫ μ, (exists_projective_norm_integrand C).choose μ (γ μ) ∂logMeasure p := by
    rw [hFibreInterpEq, normOf_box_sq, normOf_smul, hEndpointNormSq,
      inner_smul_right2, inner_comm, hEndpointGramZero, mul_pow, normFromZero_pairedWindowLift_sq h hE]
    push_cast; ring
  have hEndpointSupport : InFixedPolar (projectiveEndpointSupport D η l j γ C E₁ E₂ s) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [projectiveEndpointSupport, ← fibreInterp_add_disjoint D (nondegenerate_digit_comp hE (by omega)) h1 C s h2 (window_split_weights_mul_eq_zero),
        window_split_weights_add_eq]
      exact fibreInterp_fixed_polar D (nondegenerate_digit_comp hE (by omega)) hγ C s
    · exact (invariantPart_and_polar_box_of_indep (low_top_digit_pairs_indep hE hj) (fibreInterp_fixed_polar D (nondegenerate_digit_comp hE (by omega)) h1 C s)
        (fibreInterp_fixed D (nondegenerate_digit_comp hE (by omega)) h1 C s)
            (fibreInterp_fixed D (nondegenerate_digit_comp hE (by omega)) h2 C s)).2
        (fibreInterp_fixed_polar D (nondegenerate_digit_comp hE (by omega)) h2 C s)
  have hInterpSupport : InFixedPolar (fibreInterp p C (shearedTransitionLift D η l j ϱ γ E₁ E₂) s) := by
    intro x hx
    rw [hFibreInterpEq, inner_comm, AuxiliaryTheory.Filtration2.IsOpposite.inner_box_smul_of_cancels hLevelSpec hEndpointFiltration (hLevelAux x hx).1, inner_comm x
        (pairedWindowLift D η l j E₁ E₂),
      (hLevelAux x hx).2, mul_zero, add_zero, inner_comm]
    exact hEndpointSupport x hx
  refine ⟨?_, fun heq h3 hs => ?_⟩
  · exact hnorm ▸ pow_le_pow_left₀ (normOf_nonneg _) hc.1 2
  · rw [← hnorm] at heq
    have hn := hc.2 (le_of_pow_le_pow_left₀ two_ne_zero (normOf_nonneg _) heq) h3 hs
    exact ⟨by rw [hFibreInterpEq, box_comm] at hn; exact hn, ControlledApprox.outputNode hTopNegCompatible
        (fibre_interp_cancels_on_steps hTopNegCompatible (fun v _ => hOppositeFamilyAux v) s) hn hInterpSupport hinv⟩

end AuxiliaryTheory.PrimeCoordinates
