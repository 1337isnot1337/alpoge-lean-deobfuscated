/- Reading edition
Expands Gram pairings of weighted support sums and uses independence to compute the
squared distance induced by mixing corresponding digits.
-/

module
public import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
public import P.ZeroEstimates.T.TransportedFamilyFromNondegeneratePair
public import P.PrimeCoordinates.W.WeightedSupportSystemProperties
public import P.PrimeCoordinates.T.TransportedProjectiveLinePairs
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3
public import P.PrimeCoordinates.A.AsymptoticDistanceUnderShifts
public import P.PrimeCoordinates.M.MassNormalizedLevelSpanInvariance
public import P.PrimeCoordinates.L.LiftCompatibilityForPairCombinations
public import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombination
public import P.PrimeCoordinates.W.WeightedSupportSystemOrthogonality

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.DigitSeparation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace Admissibility

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] (D : WeightedSupportSystem W) {n : ℕ}


theorem weighted_support_shear_invariance {e f : SampleDomain → ZMod p} (he : Uniform2 (pair2 e f)) {κ : ZMod p} (hκ : κ ≠ 0) {β : ℝ → ℝ≥0}
    (hβ : isAdmissibleWeight p β) :
    D.digitPartition β e ⊞₂ D.digitPartition β f = D.digitPartition β (fun ω => e ω + κ * f ω) ⊞₂ D.digitPartition β f ∧
      D.digitPartition β e ⊞₂ D.digitPartition β (fun ω => e ω + κ * f ω) = D.digitPartition β e ⊞₂ D.digitPartition β f := by
  obtain ⟨B, -, hF⟩ := ZeroEstimates.Cone.ConeBounds2.exists_bundle_of_pair D he
  have hProjectiveVectorProperty : ∀ s : OnePoint (ZMod p), supportBelow p 2 (projectiveVector s) := by
    intro s l hl
    rw [Finset.mem_range]
    by_contra hScaleAux24
    have h0 : (0 : ℕ) ≠ l := by omega
    have h1 : (1 : ℕ) ≠ l := by omega
    apply Finsupp.mem_support_iff.1 hl
    induction s using OnePoint.rec with
    | infty => simp [projectiveVector, AuxiliaryTheory.PrimeCoordinates.e, h1]
    | coe s => simp [projectiveVector, AuxiliaryTheory.PrimeCoordinates.e, h0, h1]
  have hRatioEqWeightedSupport : ∀ s, ImportedGap.ratio_scalar_descends B β s =
      D.digitPartition β (fun ω => ∑ α : Fin 2, (projectiveVector s) α * (![e, f] : Fin 2 → SampleDomain → ZMod p) α ω) :=
    fun s => hF β (projectiveVector s) hβ (projective_vector_ne_zero s) (hProjectiveVectorProperty s)
  have hRatioZeroEqSupportE : ImportedGap.ratio_scalar_descends B β ((0 : ZMod p) : OnePoint (ZMod p)) = D.digitPartition β e := by
    rw [hRatioEqWeightedSupport]; congr 1; funext ω; simp [projectiveVector, AuxiliaryTheory.PrimeCoordinates.e, Fin.sum_univ_two]
  have hRatioKappaEqSupportSum : ImportedGap.ratio_scalar_descends B β (κ : OnePoint (ZMod p)) = D.digitPartition β (fun ω => e ω + κ * f ω) := by
    rw [hRatioEqWeightedSupport]; congr 1; funext ω; simp [projectiveVector, AuxiliaryTheory.PrimeCoordinates.e, Fin.sum_univ_two]
  have hRatioInftyEqSupportF : ImportedGap.ratio_scalar_descends B β OnePoint.infty = D.digitPartition β f := by
    rw [hRatioEqWeightedSupport]; congr 1; funext ω; simp [projectiveVector, AuxiliaryTheory.PrimeCoordinates.e, Fin.sum_univ_two]
  have n0 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have hKappaNeInfty : (κ : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have hZeroNeKappa : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ (κ : OnePoint (ZMod p)) := by
    rw [Ne, OnePoint.coe_eq_coe]; exact fun h => hκ h.symm
  have v1 := (ImportedGap.plane_pair_eq_projective_sums B hβ n0).1
  have v2 := (ImportedGap.plane_pair_eq_projective_sums B hβ hKappaNeInfty).1
  have v3 := (ImportedGap.plane_pair_eq_projective_sums B hβ hZeroNeKappa).1
  rw [hRatioZeroEqSupportE, hRatioInftyEqSupportF] at v1
  rw [hRatioKappaEqSupportSum, hRatioInftyEqSupportF] at v2
  rw [hRatioZeroEqSupportE, hRatioKappaEqSupportSum] at v3
  exact ⟨v1.symm.trans v2, v3.symm.trans v1⟩

section Sums

variable {K : Set W.M.F} {u v : ℕ → SampleDomain → ZMod p}

omit [W.IsDense] in
theorem sum_mem_of_mem (hK : FlatSubcone K) (hm : ∀ i < n, ∀ γ, isAdmissibleWeight p γ → D.digitPartition γ (u i) ∈ K) {β : ℕ → ℝ → ℝ≥0}
    (hβ : ∀ i, isAdmissibleWeight p (β i)) : (coneSum (Finset.range n) fun i => D.digitPartition (β i) (u i)) ∈ K :=
  (DigitPartitionGeometry.toClosedCone hK).coneSum fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ i)

theorem sum_weight_add_eq_join (hK : FlatSubcone K) (hm : ∀ i < n, ∀ γ, isAdmissibleWeight p γ → D.digitPartition γ (u i) ∈ K)
    (hu : ∀ i < n, Uniform2 (u i)) {β β' : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, isAdmissibleWeight p (β i)) (hβ' : ∀ i, isAdmissibleWeight p (β' i)) :
    (coneSum (Finset.range n) fun i => D.digitPartition (β i + β' i) (u i)) =
      (coneSum (Finset.range n) fun i => D.digitPartition (β i) (u i)) ⊞₂ coneSum (Finset.range n) fun i => D.digitPartition (β' i) (u i) := by
  rw [← DigitPartitionGeometry.finsetBoxSum_box hK (fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ i))
    (fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ' i))]
  exact DigitPartitionGeometry.finsetBoxSum_congr fun i hi => D.add (hβ i) (hβ' i) (hu i (Finset.mem_range.1 hi))

omit [W.IsDense] in
theorem sum_join_eq_join_sum (hK : FlatSubcone K) (hm : ∀ i < n, ∀ γ, isAdmissibleWeight p γ → D.digitPartition γ (u i) ∈ K)
    (hm' : ∀ i < n, ∀ γ, isAdmissibleWeight p γ → D.digitPartition γ (v i) ∈ K) {β β' : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, isAdmissibleWeight p (β i))
    (hβ' : ∀ i, isAdmissibleWeight p (β' i)) :
    (coneSum (Finset.range n) fun i => D.digitPartition (β i) (u i) ⊞₂ D.digitPartition (β' i) (v i)) =
      (coneSum (Finset.range n) fun i => D.digitPartition (β i) (u i)) ⊞₂ coneSum (Finset.range n) fun i => D.digitPartition (β' i) (v i) :=
  DigitPartitionGeometry.finsetBoxSum_box hK (fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ i))
    (fun i hi => hm' i (Finset.mem_range.1 hi) _ (hβ' i))

omit [W.IsDense] in
theorem gram_box_sum_expand (hK : FlatSubcone K) (hm : ∀ i < n, ∀ γ, isAdmissibleWeight p γ → D.digitPartition γ (u i) ∈ K)
    (hm' : ∀ i < n, ∀ γ, isAdmissibleWeight p γ → D.digitPartition γ (v i) ∈ K) {β β' : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, isAdmissibleWeight p (β i))
    (hβ' : ∀ i, isAdmissibleWeight p (β' i)) :
    pairing2 (coneSum (Finset.range n) fun i => D.digitPartition (β i) (u i)) (coneSum (Finset.range n) fun j => D.digitPartition (β' j) (v j)) =
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, pairing2 (D.digitPartition (β' j) (v j)) (D.digitPartition (β i) (u i)) := by
  rw [DigitPartitionGeometry.gram_finset_box_sum hK (sum_mem_of_mem D hK hm hβ) (fun j hj => hm' j (Finset.mem_range.1 hj) _ (hβ' j))]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [inner_comm, DigitPartitionGeometry.gram_finset_box_sum hK (hm' j (Finset.mem_range.1 hj) _ (hβ' j))
    (fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ i))]

theorem gram_box_sum_independent_diag (hK : FlatSubcone K) (hm : ∀ i < n, ∀ γ, isAdmissibleWeight p γ → D.digitPartition γ (u i) ∈ K)
    (hu : ∀ i < n, Uniform2 (u i)) (hind : ∀ i < n, ∀ j < n, i ≠ j → Indep (u i) (u j)) {β β' : ℕ → ℝ → ℝ≥0}
    (hβ : ∀ i, isAdmissibleWeight p (β i)) (hβ' : ∀ i, isAdmissibleWeight p (β' i)) :
    pairing2 (coneSum (Finset.range n) fun i => D.digitPartition (β i) (u i)) (coneSum (Finset.range n) fun j => D.digitPartition (β' j) (u j)) =
      ∑ i ∈ Finset.range n, ∫ μ, (β i μ * β' i μ : ℝ) ∂D.m := by
  rw [gram_box_sum_expand D hK hm hm hβ hβ']
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [Finset.sum_eq_single j]
  · rw [D.inner_eq_integral_mul (hβ' j) (hβ j) (hu j hj')]
    congr 1; funext μ; ring
  · intro i hi hij
    exact gram_eq_zero_of_indep (hind j hj' i (Finset.mem_range.1 hi) (Ne.symm hij)) ((D.symmetric2 (hβ' j)).outputNode _ (hu j hj'))
      ((D.symmetric2 (hβ' j)).eqv.perm_apply_eq_of_fixes_torsion (hu j hj')) ((D.symmetric2 (hβ i)).eqv.perm_apply_eq_of_fixes_torsion (hu i (Finset.mem_range.1 hi)))
  · intro h; exact absurd hj h

theorem gram_box_sum_independent_zero (hK : FlatSubcone K) (hm : ∀ i < n, ∀ γ, isAdmissibleWeight p γ → D.digitPartition γ (u i) ∈ K)
    (hm' : ∀ i < n, ∀ γ, isAdmissibleWeight p γ → D.digitPartition γ (v i) ∈ K) (hu : ∀ i < n, Uniform2 (u i)) (hWitness : ∀ i < n, Uniform2 (v i))
    (hind : ∀ i < n, ∀ j < n, Indep (v j) (u i)) {β β' : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, isAdmissibleWeight p (β i))
    (hβ' : ∀ i, isAdmissibleWeight p (β' i)) :
    pairing2 (coneSum (Finset.range n) fun i => D.digitPartition (β i) (u i)) (coneSum (Finset.range n) fun j => D.digitPartition (β' j) (v j)) =
      0 := by
  rw [gram_box_sum_expand D hK hm hm' hβ hβ']
  refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun i hi => ?_
  have hj' := Finset.mem_range.1 hj
  have hi' := Finset.mem_range.1 hi
  exact gram_eq_zero_of_indep (hind i hi' j hj') ((D.symmetric2 (hβ' j)).outputNode _ (hWitness j hj')) ((D.symmetric2 (hβ' j)).eqv.perm_apply_eq_of_fixes_torsion (hWitness j hj'))
    ((D.symmetric2 (hβ i)).eqv.perm_apply_eq_of_fixes_torsion (hu i hi'))

end Sums

theorem dist_sq_digit_slot_change {E₁ V : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ V)) {b k : ZMod p} (hb : b ≠ 0)
    (hk : k ≠ 0) {α γ : ℕ → ℝ → ℝ≥0} (hα : ∀ i, isAdmissibleWeight p (α i)) (hγ : ∀ i, isAdmissibleWeight p (γ i)) :
    dist (coneSum (Finset.range n) (fun i => D.digitPartition (α i) (slotCompression p i ∘ E₁)) ⊞₂
          coneSum (Finset.range n) fun i => D.digitPartition (γ i) (slotCompression p i ∘ V))
        (coneSum (Finset.range n) (fun i => D.digitPartition (α i) fun ω => b * slotCompression p i (E₁ ω) + k * slotCompression p i (V ω)) ⊞₂
          coneSum (Finset.range n) fun i => D.digitPartition (γ i) (slotCompression p i ∘ V)) ^ 2 =
      ∑ i ∈ Finset.range n, 2 * ∫ μ, ((α i μ - γ i μ : ℝ≥0) : ℝ) ^ 2 ∂D.m := by
  classical
  set κ : ZMod p := b⁻¹ * k with hKappaAux3
  have hκ : κ ≠ 0 := mul_ne_zero (inv_ne_zero hb) hk
  set Φ : Fin 2 × Fin n → SampleDomain → ZMod p := fun a => slotCompression p a.2 ∘ ![E₁, V] a.1 with hDeriv
  have hΦ : Uniform2 fun ω a => Φ a ω := Uniform2.digits_pair hE
  set Ψ₁ : Fin 2 × Fin n → SampleDomain → ZMod p := fun a ω =>
    if a.1 = 0 then slotCompression p a.2 (E₁ ω) + κ * slotCompression p a.2 (V ω) else slotCompression p a.2 (V ω) with hPsiOneDef
  set Ψ₂ : Fin 2 × Fin n → SampleDomain → ZMod p := fun a ω =>
    if a.1 = 0 then slotCompression p a.2 (E₁ ω) else slotCompression p a.2 (E₁ ω) + κ * slotCompression p a.2 (V ω) with hPsiTwoDef
  have hPhiFibers : ∀ ω ω', (fun a => Φ a ω) = (fun a => Φ a ω') ↔
      ∀ i : Fin n, slotCompression p i (E₁ ω) = slotCompression p i (E₁ ω') ∧ slotCompression p i (V ω) = slotCompression p i (V ω') := by
    intro ω ω'
    constructor
    · intro h i
      exact ⟨by simpa [Φ] using congrFun h (0, i), by simpa [Φ] using congrFun h (1, i)⟩
    · intro h
      funext a
      obtain ⟨c, i⟩ := a
      fin_cases c
      · simpa [Φ] using (h i).1
      · simpa [Φ] using (h i).2
  have hPsiOneFibers : ∀ ω ω', (fun a => Ψ₁ a ω) = (fun a => Ψ₁ a ω') ↔
      ∀ i : Fin n, slotCompression p i (E₁ ω) = slotCompression p i (E₁ ω') ∧ slotCompression p i (V ω) = slotCompression p i (V ω') := by
    intro ω ω'
    constructor
    · intro h i
      have h0 : slotCompression p i (E₁ ω) + κ * slotCompression p i (V ω) = slotCompression p i (E₁ ω') + κ * slotCompression p i (V ω') := by
        simpa [Ψ₁] using congrFun h (0, i)
      have h1 : slotCompression p i (V ω) = slotCompression p i (V ω') := by simpa [Ψ₁] using congrFun h (1, i)
      refine ⟨?_, h1⟩
      rw [h1] at h0
      exact add_right_cancel h0
    · intro h
      funext a
      obtain ⟨c, i⟩ := a
      fin_cases c
      · simp [Ψ₁, (h i).1, (h i).2]
      · simpa [Ψ₁] using (h i).2
  have hPsiTwoFibers : ∀ ω ω', (fun a => Ψ₂ a ω) = (fun a => Ψ₂ a ω') ↔
      ∀ i : Fin n, slotCompression p i (E₁ ω) = slotCompression p i (E₁ ω') ∧ slotCompression p i (V ω) = slotCompression p i (V ω') := by
    intro ω ω'
    constructor
    · intro h i
      have h0 : slotCompression p i (E₁ ω) = slotCompression p i (E₁ ω') := by simpa [Ψ₂] using congrFun h (0, i)
      have h1 : slotCompression p i (E₁ ω) + κ * slotCompression p i (V ω) = slotCompression p i (E₁ ω') + κ * slotCompression p i (V ω') := by
        simpa [Ψ₂] using congrFun h (1, i)
      refine ⟨h0, ?_⟩
      rw [h0] at h1
      exact mul_left_cancel₀ hκ (add_left_cancel h1)
    · intro h
      funext a
      obtain ⟨c, i⟩ := a
      fin_cases c
      · simpa [Ψ₂] using (h i).1
      · simp [Ψ₂, (h i).1, (h i).2]
  have hPsiOneNondeg : Uniform2 fun ω a => Ψ₁ a ω := Uniform2.of_same_fibers hΦ fun ω ω' => by rw [hPhiFibers, hPsiOneFibers]
  have hPsiTwoNondeg : Uniform2 fun ω a => Ψ₂ a ω := Uniform2.of_same_fibers hΦ fun ω ω' => by rw [hPhiFibers, hPsiTwoFibers]
  set e : ℕ → SampleDomain → ZMod p := fun i => slotCompression p i ∘ E₁ with hed
  set f : ℕ → SampleDomain → ZMod p := fun i => slotCompression p i ∘ V with hfd
  set g : ℕ → SampleDomain → ZMod p := fun i ω => e i ω + κ * f i ω with hgd
  have hPhiZeroEqE : ∀ i (hi : i < n), Φ (0, ⟨i, hi⟩) = e i := fun i hi => by funext ω; simp [Φ, e]
  have hPhiOneEqF : ∀ i (hi : i < n), Φ (1, ⟨i, hi⟩) = f i := fun i hi => by funext ω; simp [Φ, f]
  have hPsiOneZeroEqG : ∀ i (hi : i < n), Ψ₁ (0, ⟨i, hi⟩) = g i := fun i hi => by funext ω; simp [Ψ₁, g, e, f]
  have hPsiOneOneEqF : ∀ i (hi : i < n), Ψ₁ (1, ⟨i, hi⟩) = f i := fun i hi => by funext ω; simp [Ψ₁, f]
  have hPsiTwoZeroEqE : ∀ i (hi : i < n), Ψ₂ (0, ⟨i, hi⟩) = e i := fun i hi => by funext ω; simp [Ψ₂, e]
  have hPsiTwoOneEqG : ∀ i (hi : i < n), Ψ₂ (1, ⟨i, hi⟩) = g i := fun i hi => by funext ω; simp [Ψ₂, g, e, f]
  have hENondeg : ∀ i < n, Uniform2 (e i) := fun i hi => by simpa [hPhiZeroEqE i hi] using Uniform2.one2 hΦ (0, ⟨i, hi⟩)
  have hFNondeg : ∀ i < n, Uniform2 (f i) := fun i hi => by simpa [hPhiOneEqF i hi] using Uniform2.one2 hΦ (1, ⟨i, hi⟩)
  have hGNondeg : ∀ i < n, Uniform2 (g i) := fun i hi => by simpa [hPsiOneZeroEqG i hi] using Uniform2.one2 hPsiOneNondeg (0, ⟨i, hi⟩)
  have hEFPairNondeg : ∀ i < n, Uniform2 (pair2 (e i) (f i)) := fun i hi => by
    simpa [hPhiZeroEqE i hi, hPhiOneEqF i hi] using ShearSymmetry.nondegenerate_fin_two_iff_pair hΦ (a := (0, ⟨i, hi⟩)) (b := (1, ⟨i, hi⟩)) (by simp)
  have hPairwiseIndepE : ∀ i < n, ∀ j < n, i ≠ j → Indep (e i) (e j) := fun i hi j hj hij => by
    simpa [hPhiZeroEqE i hi, hPhiZeroEqE j hj] using
      (ShearSymmetry.nondegenerate_fin_two_iff_pair hΦ (a := (0, ⟨i, hi⟩)) (b := (0, ⟨j, hj⟩)) (by simp [hij])).linear_independent_of_cover
  have hPairwiseIndepF : ∀ i < n, ∀ j < n, i ≠ j → Indep (f i) (f j) := fun i hi j hj hij => by
    simpa [hPhiOneEqF i hi, hPhiOneEqF j hj] using
      (ShearSymmetry.nondegenerate_fin_two_iff_pair hΦ (a := (1, ⟨i, hi⟩)) (b := (1, ⟨j, hj⟩)) (by simp [hij])).linear_independent_of_cover
  have hPairwiseIndepG : ∀ i < n, ∀ j < n, i ≠ j → Indep (g i) (g j) := fun i hi j hj hij => by
    simpa [hPsiOneZeroEqG i hi, hPsiOneZeroEqG j hj] using
      (ShearSymmetry.nondegenerate_fin_two_iff_pair hPsiOneNondeg (a := (0, ⟨i, hi⟩)) (b := (0, ⟨j, hj⟩)) (by simp [hij])).linear_independent_of_cover
  have hIndepFE : ∀ i < n, ∀ j < n, Indep (f j) (e i) := fun i hi j hj => by
    simpa [hPhiZeroEqE i hi, hPhiOneEqF j hj] using
      (ShearSymmetry.nondegenerate_fin_two_iff_pair hΦ (a := (1, ⟨j, hj⟩)) (b := (0, ⟨i, hi⟩)) (by simp)).linear_independent_of_cover
  have hIndepEF : ∀ i < n, ∀ j < n, Indep (e j) (f i) := fun i hi j hj => by
    simpa [hPhiZeroEqE j hj, hPhiOneEqF i hi] using
      (ShearSymmetry.nondegenerate_fin_two_iff_pair hΦ (a := (0, ⟨j, hj⟩)) (b := (1, ⟨i, hi⟩)) (by simp)).linear_independent_of_cover
  have hIndepFG : ∀ i < n, ∀ j < n, Indep (f j) (g i) := fun i hi j hj => by
    simpa [hPsiOneZeroEqG i hi, hPsiOneOneEqF j hj] using
      (ShearSymmetry.nondegenerate_fin_two_iff_pair hPsiOneNondeg (a := (1, ⟨j, hj⟩)) (b := (0, ⟨i, hi⟩)) (by simp)).linear_independent_of_cover
  have hIndepGF : ∀ i < n, ∀ j < n, Indep (g j) (f i) := fun i hi j hj => by
    simpa [hPsiOneZeroEqG j hj, hPsiOneOneEqF i hi] using
      (ShearSymmetry.nondegenerate_fin_two_iff_pair hPsiOneNondeg (a := (0, ⟨j, hj⟩)) (b := (1, ⟨i, hi⟩)) (by simp)).linear_independent_of_cover
  have hIndepGE : ∀ i < n, ∀ j < n, Indep (g j) (e i) := fun i hi j hj => by
    simpa [hPsiTwoZeroEqE i hi, hPsiTwoOneEqG j hj] using
      (ShearSymmetry.nondegenerate_fin_two_iff_pair hPsiTwoNondeg (a := (1, ⟨j, hj⟩)) (b := (0, ⟨i, hi⟩)) (by simp)).linear_independent_of_cover
  obtain ⟨K₁, hK₁, hm₁, -, -⟩ := D.flat hΦ
  obtain ⟨K₂, hK₂, hm₂, -, -⟩ := D.flat hPsiOneNondeg
  obtain ⟨K₃, hK₃, hKThreeSupport, -, -⟩ := D.flat hPsiTwoNondeg
  have hSupportEMemKOne : ∀ i < n, ∀ β, isAdmissibleWeight p β → D.digitPartition β (e i) ∈ K₁ := fun i hi β hβ => by
    simpa [hPhiZeroEqE i hi] using hm₁ β (0, ⟨i, hi⟩) hβ
  have hSupportFMemKOne : ∀ i < n, ∀ β, isAdmissibleWeight p β → D.digitPartition β (f i) ∈ K₁ := fun i hi β hβ => by
    simpa [hPhiOneEqF i hi] using hm₁ β (1, ⟨i, hi⟩) hβ
  have hSupportGMemKTwo : ∀ i < n, ∀ β, isAdmissibleWeight p β → D.digitPartition β (g i) ∈ K₂ := fun i hi β hβ => by
    simpa [hPsiOneZeroEqG i hi] using hm₂ β (0, ⟨i, hi⟩) hβ
  have hSupportFMemKTwo : ∀ i < n, ∀ β, isAdmissibleWeight p β → D.digitPartition β (f i) ∈ K₂ := fun i hi β hβ => by
    simpa [hPsiOneOneEqF i hi] using hm₂ β (1, ⟨i, hi⟩) hβ
  have hSupportEMemKThree : ∀ i < n, ∀ β, isAdmissibleWeight p β → D.digitPartition β (e i) ∈ K₃ := fun i hi β hβ => by
    simpa [hPsiTwoZeroEqE i hi] using hKThreeSupport β (0, ⟨i, hi⟩) hβ
  have hSupportGMemKThree : ∀ i < n, ∀ β, isAdmissibleWeight p β → D.digitPartition β (g i) ∈ K₃ := fun i hi β hβ => by
    simpa [hPsiTwoOneEqG i hi] using hKThreeSupport β (1, ⟨i, hi⟩) hβ
  have hμ : ∀ i, isAdmissibleWeight p (α i ⊓ γ i) := fun i => (hα i).min (hγ i).1
  have hδ : ∀ i, isAdmissibleWeight p (α i - γ i) := fun i => (hα i).sub2 (hγ i).1
  have hGammaSubAlphaAdmissible : ∀ i, isAdmissibleWeight p (γ i - α i) := fun i => (hγ i).sub2 (hα i).1
  have eα : ∀ i, α i = α i ⊓ γ i + (α i - γ i) := fun i => by
    funext μ; simp only [Pi.add_apply, Pi.inf_apply, Pi.sub_apply]; rw [add_comm]; exact tsub_add_min.symm
  have eγ : ∀ i, γ i = α i ⊓ γ i + (γ i - α i) := fun i => by
    funext μ; simp only [Pi.add_apply, Pi.inf_apply, Pi.sub_apply]; rw [add_comm, inf_comm]
    exact tsub_add_min.symm
  have hg' : (coneSum (Finset.range n) fun i => D.digitPartition (α i) fun ω => b * slotCompression p i (E₁ ω) + k * slotCompression p i (V ω)) =
      coneSum (Finset.range n) fun i => D.digitPartition (α i) (g i) := by
    refine DigitPartitionGeometry.finsetBoxSum_congr fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have h : (fun ω => b * slotCompression p i (E₁ ω) + k * slotCompression p i (V ω)) = fun ω => b * g i ω := by
      funext ω
      show b * slotCompression p i (E₁ ω) + k * slotCompression p i (V ω) = b * (slotCompression p i (E₁ ω) + κ * slotCompression p i (V ω))
      rw [hKappaAux3, mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
    rw [h, D.scaleParameter (hα i) (hGNondeg i hi') hb]
  rw [hg']
  change dist ((coneSum (Finset.range n) fun i => D.digitPartition (α i) (e i)) ⊞₂
      coneSum (Finset.range n) fun i => D.digitPartition (γ i) (f i))
      ((coneSum (Finset.range n) fun i => D.digitPartition (α i) (g i)) ⊞₂
      coneSum (Finset.range n) fun i => D.digitPartition (γ i) (f i)) ^ 2 = _
  have hBoxSumSupportAlphaEEq : (coneSum (Finset.range n) fun i => D.digitPartition (α i) (e i)) =
      (coneSum (Finset.range n) fun i => D.digitPartition (α i ⊓ γ i) (e i)) ⊞₂
        coneSum (Finset.range n) fun i => D.digitPartition (α i - γ i) (e i) := by
    rw [← sum_weight_add_eq_join D hK₁ hSupportEMemKOne hENondeg hμ hδ]
    exact DigitPartitionGeometry.finsetBoxSum_congr fun i _ => by rw [← eα i]
  have hBoxSumSupportGammaFEq : (coneSum (Finset.range n) fun i => D.digitPartition (γ i) (f i)) =
      (coneSum (Finset.range n) fun i => D.digitPartition (α i ⊓ γ i) (f i)) ⊞₂
        coneSum (Finset.range n) fun i => D.digitPartition (γ i - α i) (f i) := by
    rw [← sum_weight_add_eq_join D hK₁ hSupportFMemKOne hFNondeg hμ hGammaSubAlphaAdmissible]
    exact DigitPartitionGeometry.finsetBoxSum_congr fun i _ => by rw [← eγ i]
  have sA' : (coneSum (Finset.range n) fun i => D.digitPartition (α i) (g i)) =
      (coneSum (Finset.range n) fun i => D.digitPartition (α i ⊓ γ i) (g i)) ⊞₂
        coneSum (Finset.range n) fun i => D.digitPartition (α i - γ i) (g i) := by
    rw [← sum_weight_add_eq_join D hK₂ hSupportGMemKTwo hGNondeg hμ hδ]
    exact DigitPartitionGeometry.finsetBoxSum_congr fun i _ => by rw [← eα i]
  rw [hBoxSumSupportAlphaEEq, hBoxSumSupportGammaFEq, sA']
  set A₁ := coneSum (Finset.range n) fun i => D.digitPartition (α i ⊓ γ i) (e i) with hA₁
  set A₂ := coneSum (Finset.range n) fun i => D.digitPartition (α i - γ i) (e i) with hA₂
  set B₁ := coneSum (Finset.range n) fun i => D.digitPartition (α i ⊓ γ i) (f i) with hB₁
  set B₂ := coneSum (Finset.range n) fun i => D.digitPartition (γ i - α i) (f i) with hB₂
  set B₃ := coneSum (Finset.range n) fun i => D.digitPartition (α i - γ i) (f i) with hBoundG
  set C₁ := coneSum (Finset.range n) fun i => D.digitPartition (α i ⊓ γ i) (g i) with hC₁
  set C₂ := coneSum (Finset.range n) fun i => D.digitPartition (α i - γ i) (g i) with hC₂
  have a₁ : A₁ ∈ K₁ := sum_mem_of_mem D hK₁ hSupportEMemKOne hμ
  have a₂ : A₂ ∈ K₁ := sum_mem_of_mem D hK₁ hSupportEMemKOne hδ
  have b₁ : B₁ ∈ K₁ := sum_mem_of_mem D hK₁ hSupportFMemKOne hμ
  have b₂ : B₂ ∈ K₁ := sum_mem_of_mem D hK₁ hSupportFMemKOne hGammaSubAlphaAdmissible
  have b₃ : B₃ ∈ K₁ := sum_mem_of_mem D hK₁ hSupportFMemKOne hδ
  have c₁ : C₁ ∈ K₂ := sum_mem_of_mem D hK₂ hSupportGMemKTwo hμ
  have c₂ : C₂ ∈ K₂ := sum_mem_of_mem D hK₂ hSupportGMemKTwo hδ
  have b₁' : B₁ ∈ K₂ := sum_mem_of_mem D hK₂ hSupportFMemKTwo hμ
  have b₂' : B₂ ∈ K₂ := sum_mem_of_mem D hK₂ hSupportFMemKTwo hGammaSubAlphaAdmissible
  have hY : (A₁ ⊞₂ A₂) ⊞₂ (B₁ ⊞₂ B₂) = A₂ ⊞₂ ((A₁ ⊞₂ B₁) ⊞₂ B₂) := by
    rw [box_comm A₁ A₂, hK₁.box_assoc2 a₂ a₁ (hK₁.box _ b₁ _ b₂), hK₁.box_assoc2 a₁ b₁ b₂]
  have hY' : (C₁ ⊞₂ C₂) ⊞₂ (B₁ ⊞₂ B₂) = C₂ ⊞₂ ((C₁ ⊞₂ B₁) ⊞₂ B₂) := by
    rw [box_comm C₁ C₂, hK₂.box_assoc2 c₂ c₁ (hK₂.box _ b₁' _ b₂'), hK₂.box_assoc2 c₁ b₁' b₂']
  have hCB : C₁ ⊞₂ B₁ = A₁ ⊞₂ B₁ := by
    rw [hC₁, hB₁, hA₁, ← sum_join_eq_join_sum D hK₂ hSupportGMemKTwo hSupportFMemKTwo hμ hμ, ← sum_join_eq_join_sum D hK₁ hSupportEMemKOne hSupportFMemKOne hμ hμ]
    exact DigitPartitionGeometry.finsetBoxSum_congr fun i hi =>
      ((weighted_support_shear_invariance D (hEFPairNondeg i (Finset.mem_range.1 hi)) hκ (hμ i)).1).symm
  have hΘ : A₂ ⊞₂ C₂ = A₂ ⊞₂ B₃ := by
    rw [hC₂, hBoundG, hA₂, ← sum_join_eq_join_sum D hK₃ hSupportEMemKThree hSupportGMemKThree hδ hδ, ← sum_join_eq_join_sum D hK₁ hSupportEMemKOne hSupportFMemKOne hδ hδ]
    exact DigitPartitionGeometry.finsetBoxSum_congr fun i hi => (weighted_support_shear_invariance D (hEFPairNondeg i (Finset.mem_range.1 hi)) hκ (hδ i)).2
  set G := (A₁ ⊞₂ B₁) ⊞₂ B₂ with hG
  have g₁ : G ∈ K₁ := hK₁.box _ (hK₁.box _ a₁ _ b₁) _ b₂
  have g₂ : G ∈ K₂ := by rw [hG, ← hCB]; exact hK₂.box _ (hK₂.box _ c₁ _ b₁') _ b₂'
  have hδδ' : ∑ i ∈ Finset.range n, ∫ μ, ((α i - γ i) μ * (γ i - α i) μ : ℝ) ∂D.m = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : (fun μ => ((α i - γ i) μ * (γ i - α i) μ : ℝ)) = fun _ => 0 := by
      funext μ
      simp only [Pi.sub_apply]
      rcases le_total (α i μ) (γ i μ) with h | h
      · simp [tsub_eq_zero_of_le h]
      · simp [tsub_eq_zero_of_le h]
    rw [h0, integral_zero]
  have hip : pairing2 G (A₂ ⊞₂ C₂) = pairing2 G A₂ + pairing2 G C₂ := by
    rw [hΘ, hK₁.add _ a₂ _ b₃ _ g₁]
    congr 1
    have l₁ : pairing2 G B₃ = ∑ i ∈ Finset.range n, ∫ μ, ((α i - γ i) μ * (α i ⊓ γ i) μ : ℝ) ∂D.m := by
      rw [inner_comm, hG, hK₁.add _ (hK₁.box _ a₁ _ b₁) _ b₂ _ b₃, hK₁.add _ a₁ _ b₁ _ b₃,
        gram_box_sum_independent_zero D hK₁ hSupportFMemKOne hSupportEMemKOne hFNondeg hENondeg hIndepEF hδ hμ, gram_box_sum_independent_diag D hK₁ hSupportFMemKOne hFNondeg hPairwiseIndepF hδ hμ,
        gram_box_sum_independent_diag D hK₁ hSupportFMemKOne hFNondeg hPairwiseIndepF hδ hGammaSubAlphaAdmissible, hδδ', zero_add, add_zero]
    have l₂ : pairing2 G C₂ = ∑ i ∈ Finset.range n, ∫ μ, ((α i - γ i) μ * (α i ⊓ γ i) μ : ℝ) ∂D.m := by
      rw [inner_comm, hG, ← hCB, hK₂.add _ (hK₂.box _ c₁ _ b₁') _ b₂' _ c₂, hK₂.add _ c₁ _ b₁' _ c₂,
        gram_box_sum_independent_diag D hK₂ hSupportGMemKTwo hGNondeg hPairwiseIndepG hδ hμ, gram_box_sum_independent_zero D hK₂ hSupportGMemKTwo hSupportFMemKTwo hGNondeg hFNondeg hIndepFG hδ hμ,
        gram_box_sum_independent_zero D hK₂ hSupportGMemKTwo hSupportFMemKTwo hGNondeg hFNondeg hIndepFG hδ hGammaSubAlphaAdmissible, add_zero, add_zero]
    rw [l₁, l₂]
  have hr := preserves_pairing_of_additivity G A₂ C₂ hip 1
  rw [one_smul] at hr
  rw [hY, hY', hCB, ← hG, hr]
  have a₂' : A₂ ∈ K₃ := sum_mem_of_mem D hK₃ hSupportEMemKThree hδ
  have c₂' : C₂ ∈ K₃ := sum_mem_of_mem D hK₃ hSupportGMemKThree hδ
  have hd : dist A₂ C₂ ^ 2 = norm2 A₂ ^ 2 + norm2 C₂ ^ 2 - 2 * pairing2 A₂ C₂ := by simp only [pairing2]; ring
  rw [hd, ← inner_self, ← inner_self, gram_box_sum_independent_diag D hK₃ hSupportEMemKThree hENondeg hPairwiseIndepE hδ hδ,
    gram_box_sum_independent_diag D hK₃ hSupportGMemKThree hGNondeg hPairwiseIndepG hδ hδ, gram_box_sum_independent_zero D hK₃ hSupportEMemKThree hSupportGMemKThree hENondeg hGNondeg hIndepGE hδ hδ, mul_zero, sub_zero,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← two_mul]
  congr 2
  funext μ
  simp [Pi.sub_apply, sq]

end ZeroEstimates.DigitSeparation
