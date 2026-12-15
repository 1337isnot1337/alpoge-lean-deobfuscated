/- Reading edition
Defines grouped grid lifts, bounds the number of grid points, shows local partition
elements are centred fixed points, and bounds the residue-lifting transfer under size
hypotheses.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.M.MainApproximationStatement
public import P.Zeta.T.TruncatedTableComparison
import P.Zeta.A.ActionComparisonCalculus
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.ZeroEstimates.I.IndependentBoxSumIdentities
import P.ZeroEstimates.S.SupportedDegreeZeroSplitting
import P.ZeroEstimates.B.BalancedMapsAndIndependence
import P.ZeroEstimates.F.FlatSubconeBoxSumCalculus
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.GroupedResidueLift

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.Filter ZetaTheory.BlockIndex3 ZetaTheory.ProjectiveLineShells

open Classical

variable {w : ZeroEstimates.Setup2}

def groupedGridLift {G : Type} {κ r : ℕ} (𝓔 : Finset (CoordIndex2 κ r → ℤ)) (N : ℕ) (γ : G → weightedSimplex 𝓔 N) : GroupedIndex G κ r → ℤ :=
  fun α => gridLiftInt 𝓔 N (γ α.1.1) (α.1.2, α.2)

theorem card_le_of_injective_bounded {κ r : ℕ} (𝓔 : Finset (CoordIndex2 κ r → ℤ)) (N : ℕ) [NeZero N] (b : ℕ)
    (hinj : Function.Injective (gridLiftInt 𝓔 N)) (hb : ∀ x α, |gridLiftInt 𝓔 N x α| ≤ (b : ℤ)) :
    Fintype.card (weightedSimplex 𝓔 N) ≤ (2 * b + 1) ^ Fintype.card (CoordIndex2 κ r) := by
  have hsub : Finset.univ.image (gridLiftInt 𝓔 N) ⊆
      Fintype.piFinset fun _ : CoordIndex2 κ r => Finset.Icc (-(b : ℤ)) b := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
    exact Fintype.mem_piFinset.2 fun α => Finset.mem_Icc.2 (abs_le.1 (hb x α))
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Fintype.card_piFinset, Finset.card_univ] at h1
  refine h1.trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Int.card_Icc]
  congr 1
  omega

theorem loc_comp2 {Γ Δ : Type} {X : SampleDomain → Γ} (hX : Loc X) (f : Γ → Δ) : Loc (f ∘ X) := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun x y h => by simp only [Function.comp_apply, hI h]⟩

theorem partition_fixed_of_loc {Γ Δ : Type} {X : SampleDomain → Γ} (hX : Loc X) (f : Γ → Δ) :
    Invariant2 X (partitionValue w.A.toEquivariantModel (f ∘ X)) := by
  intro g hg
  refine partitionElement_fixedByStabilizer (loc_comp2 hX f) g ?_
  change f ∘ X ∘ g.1.symm = f ∘ X
  exact congrArg (f ∘ ·) hg

theorem partition_mem_centeredFixed {Γ Δ : Type} [Fintype Γ] {X : SampleDomain → Γ} (hX : Loc X) (f : Γ → Δ) :
    partitionValue w.A.toEquivariantModel (f ∘ X) ∈ stabilizerSlice w.A X := by
  refine ⟨partition_fixed_of_loc hX f, ?_⟩
  have e : partitionValue w.A.toEquivariantModel (f ∘ X) = partitionValue w.A.toEquivariantModel (Set.rangeFactorization f ∘ X) :=
    partitionElement_eq_of_refines (fun _ _ h => congrArg Subtype.val h) (fun _ _ h => Subtype.ext h)
  rw [e]
  exact partitionElement_firstMoment_zero _ (loc_comp2 hX _)

theorem foldr_box_mem3 {Γ ι : Type} (Z : SampleDomain → Γ) (l : List ι) (u : ι → w.A.M.F)
    (hu : ∀ i, u i ∈ stabilizerSlice w.A Z) : (l.map u).foldr (· ⊞₂ ·) 0 ∈ stabilizerSlice w.A Z := by
  induction l with
  | nil => exact (tangent_realization_stabilizer_slice w.A Z).zero
  | cons i l ih => exact (tangent_realization_stabilizer_slice w.A Z).box _ (hu i) _ ih

theorem finset_box_sum_foldr_box_comm {κ ι : Type} [Fintype κ] {Γ : κ → Type} {Z : ∀ k, SampleDomain → Γ k} (hDataZ : mutuallyIndep Z)
    (l : List ι) (u : κ → ι → w.A.M.F) (hu : ∀ k i, u k i ∈ stabilizerSlice w.A (Z k)) :
    coneSum Finset.univ (fun k => (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      (l.map fun i => coneSum Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    show (Finset.univ.toList.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
    induction (Finset.univ : Finset κ).toList with
    | nil => rfl
    | cons k l ih =>
      show (0 : w.A.M.F) ⊞₂ (l.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
      rw [ih, MetricCone.box_zero]
  | cons i l ih =>
    show coneSum Finset.univ (fun k => u k i ⊞₂ (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      coneSum Finset.univ (fun k => u k i) ⊞₂ (l.map fun i => coneSum Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0
    rw [← ih]
    exact ((dist_sq_and_box_sum_of_mutually_indep w.A hDataZ (fun k => hu k i)
      fun k => foldr_box_mem3 (Z k) l (u k) fun j => hu k j).2).symm

theorem tableFamily_controlled_zero {G : Type} [Fintype G] [DecidableEq G] {κ r : ℕ} (𝓔 : Finset (CoordIndex2 κ r → ℤ)) (N : ℕ)
    [NeZero N] (hinj : Function.Injective (gridLiftInt 𝓔 N)) (v : IntegralProjectivePoint) (ρ : ℝ≥0) :
    ControlledApprox (GradedFlag.tableFamily (w := w) r v ρ (groupedGridLift (G := G) 𝓔 N))
      (StructuralData.stack fun _ : G => TransferCertificate.reweight ρ id (filterFamily (w := w) r v (gridLiftInt 𝓔 N))) 0 := by
  intro X hX
  refine (dist_eq_zero.2 ?_).le
  obtain ⟨hXPointwiseNondeg, hI⟩ := (nondegenerate_family_iff (E := fun g o => X o g)).1 hX
  have hL : ∀ g, Loc (fun o => X o g) := fun g => (hXPointwiseNondeg g).1
  have hCoordPartitionEq : ∀ i, partitionValue w.A.toEquivariantModel (fun o => prefixRows v i (groupedGridLift (G := G) 𝓔 N (X o))) =
      coneSum Finset.univ fun g => partitionValue w.A.toEquivariantModel fun o => prefixRows v i (gridLiftInt 𝓔 N (X o g)) := by
    intro i
    refine Eq.trans ?_
      (finset_box_sum_partition_eq_joint w.A (mutuallyIndep_comp hI fun _ x => prefixRows v i (gridLiftInt 𝓔 N x)) fun g => loc_comp2 (hL g) _).symm
    refine partitionElement_eq_of_refines ?_ ?_
    · intro o o' e
      funext p
      exact congrFun (congrFun e p.1.1) (p.1.2, p.2)
    · intro o o' e
      funext g p
      exact congrFun e ((g, p.1), p.2)
  have hPartitionEq : partitionValue w.A.toEquivariantModel (fun o => groupedGridLift (G := G) 𝓔 N (X o)) =
      coneSum Finset.univ fun g => partitionValue w.A.toEquivariantModel fun o => id (X o g) := by
    have e : partitionValue w.A.toEquivariantModel (fun o => groupedGridLift (G := G) 𝓔 N (X o)) = partitionValue w.A.toEquivariantModel X := by
      refine partitionElement_eq_of_refines ?_ ?_
      · intro o o' e
        exact congrArg (groupedGridLift (G := G) 𝓔 N) e
      · intro o o' e
        funext g
        apply hinj
        funext p
        exact congrFun e ((g, p.1), p.2)
    rw [e]
    exact (finset_box_sum_partition_eq_joint w.A hI hL).symm
  have hmem : ∀ g i, (partitionValue w.A.toEquivariantModel fun o => prefixRows v i (gridLiftInt 𝓔 N (X o g))) ∈
      stabilizerSlice w.A (fun o => X o g) := fun g i => partition_mem_centeredFixed (hL g) (fun x => prefixRows v i (gridLiftInt 𝓔 N x))
  have hA : ∀ g, (coneSum (Finset.range r) fun i => partitionValue w.A.toEquivariantModel fun o => prefixRows v i (gridLiftInt 𝓔 N (X o g))) ∈
      stabilizerSlice w.A (fun o => X o g) := fun g => foldr_box_mem3 _ _ _ fun i => hmem g i
  have hB : ∀ g, (ρ • partitionValue w.A.toEquivariantModel fun o => id (X o g)) ∈ stabilizerSlice w.A (fun o => X o g) :=
    fun g => (tangent_realization_stabilizer_slice w.A _).smul ρ _ (partition_mem_centeredFixed (hL g) id)
  have e1 : (coneSum (Finset.range r) fun i => partitionValue w.A.toEquivariantModel fun o => prefixRows v i (groupedGridLift (G := G) 𝓔 N (X o))) =
      coneSum Finset.univ fun g => coneSum (Finset.range r) fun i =>
        partitionValue w.A.toEquivariantModel fun o => prefixRows v i (gridLiftInt 𝓔 N (X o g)) := by
    rw [show (fun i => partitionValue w.A.toEquivariantModel fun o => prefixRows v i (groupedGridLift (G := G) 𝓔 N (X o))) =
      fun i => coneSum Finset.univ fun g => partitionValue w.A.toEquivariantModel fun o => prefixRows v i (gridLiftInt 𝓔 N (X o g)) from funext hCoordPartitionEq]
    exact (finset_box_sum_foldr_box_comm hI (Finset.range r).toList
      (fun g i => partitionValue w.A.toEquivariantModel fun o => prefixRows v i (gridLiftInt 𝓔 N (X o g))) hmem).symm
  have e2 : ρ • partitionValue w.A.toEquivariantModel (fun o => groupedGridLift (G := G) 𝓔 N (X o)) =
      coneSum Finset.univ fun g => ρ • partitionValue w.A.toEquivariantModel fun o => id (X o g) := by
    rw [hPartitionEq, ZeroEstimates.smul_box_sum]
  show (coneSum (Finset.range r) fun i => partitionValue w.A.toEquivariantModel fun o => prefixRows v i (groupedGridLift (G := G) 𝓔 N (X o))) ⊞₂
      ρ • partitionValue w.A.toEquivariantModel (fun o => groupedGridLift (G := G) 𝓔 N (X o)) =
    coneSum Finset.univ fun g => (coneSum (Finset.range r) fun i =>
      partitionValue w.A.toEquivariantModel fun o => prefixRows v i (gridLiftInt 𝓔 N (X o g))) ⊞₂ ρ • partitionValue w.A.toEquivariantModel fun o => id (X o g)
  rw [e1, e2]
  exact (dist_sq_and_box_sum_of_mutually_indep w.A hI hA hB).2

theorem liftResidues_le {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) (v : IntegralProjectivePoint) {G : Type} [Fintype G] [DecidableEq G]
    {κ r : ℕ} (𝓔 : Finset (CoordIndex2 κ r → ℤ)) (N : ℕ) [NeZero N] (B Θ : ℝ) (hinj : Function.Injective (gridLiftInt 𝓔 N))
    (hB : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ B) {q q' : ℕ} [NeZero q] [NeZero q'] (hq' : B * sc.T ^ 4 ≤ q')
    (hqPrimeLe : (q' : ℝ) ≤ q) (hLogQLe12 : Real.log q ≤ Θ) (hΘ : 100 ≤ Θ) (ρ₀ : ℕ) (hρ : (ρ₀ : ℝ) ≤ Θ) (hr : (r : ℝ) + ρ₀ ≤ sc.T)
    (hM : (Fintype.card (GroupedIndex G κ r) : ℝ) * (2 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (Y : StructuralData w (Box fun _ : GroupedIndex G κ r => q)) :
    Le (liftResidues (G := G) 𝓔 N) (GradedFlag.pushNodeFamily (fun _ : GroupedIndex G κ r => q') v (ρ₀ : ℝ≥0) Y)
      (StructuralData.stack fun _ : G => TransferCertificate.reweight (ρ₀ : ℝ≥0) id (filterFamily (w := w) r v (gridLiftInt 𝓔 N))) (PrimePowerApproximation.lowDigitSum sc 5) := by
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hScaled8.1
  have hTNonneg : (0 : ℝ) ≤ sc.T := by linarith
  have hOneLeQ : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hOneLeQPrime : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q')
  have hCardMulThetaBound : (Fintype.card (GroupedIndex G κ r) : ℝ) * (2 * Θ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    hM.trans (Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num))
  have hAbsCoeffMulTPowLeQPrime : ∀ (γ : G → weightedSimplex 𝓔 N) (α : GroupedIndex G κ r), (|groupedGridLift 𝓔 N γ α| : ℝ) * sc.T ^ 4 ≤ q' := by
    intro γ α
    have h1 : |((groupedGridLift 𝓔 N γ α : ℤ) : ℝ)| ≤ B := hB _ _
    calc (|groupedGridLift 𝓔 N γ α| : ℝ) * sc.T ^ 4 ≤ B * sc.T ^ 4 :=
          mul_le_mul_of_nonneg_right (by simpa only [Int.cast_abs] using h1) (by positivity)
      _ ≤ q' := hq'
  have hLogQPrimeLeTheta : Real.log q' ≤ Θ := (Real.log_le_log (by linarith) hqPrimeLe).trans hLogQLe12
  have hLogProdSumBound : Real.log (∏ _α : GroupedIndex G κ r, (q : ℝ)) + Real.log (∏ _α : GroupedIndex G κ r, (q' : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    simp only [Finset.prod_const, Finset.card_univ, Real.log_pow]
    have h1 := mul_le_mul_of_nonneg_left hLogQLe12 (Nat.cast_nonneg (Fintype.card (GroupedIndex G κ r)) : (0 : ℝ) ≤ _)
    have h2 := mul_le_mul_of_nonneg_left hLogQPrimeLeTheta (Nat.cast_nonneg (Fintype.card (GroupedIndex G κ r)) : (0 : ℝ) ≤ _)
    nlinarith
  obtain ⟨b, hb, hbq⟩ : ∃ b : ℕ, (∀ x α, |gridLiftInt 𝓔 N x α| ≤ (b : ℤ)) ∧ (b : ℝ) ≤ q := by
    refine ⟨⌊B⌋.toNat, fun x α => ?_, ?_⟩
    · have h1 : |((gridLiftInt 𝓔 N x α : ℤ) : ℝ)| ≤ B := hB x α
      have h2 : |gridLiftInt 𝓔 N x α| ≤ ⌊B⌋ := Int.le_floor.2 (by rw [Int.cast_abs]; exact h1)
      exact h2.trans (Int.self_le_toNat _)
    · have h3 : (((⌊B⌋.toNat : ℕ) : ℤ) : ℝ) ≤ max B 0 := by
        rw [Int.toNat_eq_max]
        push_cast
        exact max_le_max (Int.floor_le B) le_rfl
      rw [Int.cast_natCast] at h3
      refine h3.trans (max_le ?_ (by linarith))
      by_cases hB0 : B ≤ 0
      · linarith
      · have h4 : B ≤ B * sc.T ^ 4 := le_mul_of_one_le_right (le_of_lt (not_le.1 hB0)) (one_le_pow₀ hOneLeT)
        linarith
  have hcard := card_le_of_injective_bounded 𝓔 N b hinj hb
  have hCardProd4 : (Fintype.card (GroupedIndex G κ r) : ℝ) = (Fintype.card (CoordIndex2 κ r) * Fintype.card G : ℕ) := by
    simp only [GroupedIndex, CoordIndex2, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have hLogThreeQLeTwoTheta : Real.log (3 * q) ≤ 2 * Θ := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hΓ : Real.log (Fintype.card (G → weightedSimplex 𝓔 N)) ≤ sc.T ^ (1 / 100 : ℝ) := by
    rw [Fintype.card_fun]
    have hSimplexCardPowBound : ((Fintype.card (weightedSimplex 𝓔 N) ^ Fintype.card G : ℕ) : ℝ) ≤
        (3 * q : ℝ) ^ (Fintype.card (CoordIndex2 κ r) * Fintype.card G) := by
      rw [pow_mul]
      push_cast
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      calc (Fintype.card (weightedSimplex 𝓔 N) : ℝ) ≤ ((2 * b + 1 : ℕ) : ℝ) ^ Fintype.card (CoordIndex2 κ r) := by exact_mod_cast hcard
        _ ≤ (3 * q) ^ Fintype.card (CoordIndex2 κ r) := pow_le_pow_left₀ (by positivity) (by push_cast;     linarith) _
    rcases Nat.eq_zero_or_pos (Fintype.card (weightedSimplex 𝓔 N) ^ Fintype.card G) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.rpow_nonneg hTNonneg _
    · calc Real.log ((Fintype.card (weightedSimplex 𝓔 N) ^ Fintype.card G : ℕ) : ℝ)
            ≤ Real.log ((3 * q : ℝ) ^ (Fintype.card (CoordIndex2 κ r) * Fintype.card G)) :=
            Real.log_le_log (by exact_mod_cast hpos) hSimplexCardPowBound
        _ = ((Fintype.card (CoordIndex2 κ r) * Fintype.card G : ℕ) : ℝ) * Real.log (3 * q) := Real.log_pow _ _
        _ ≤ (Fintype.card (GroupedIndex G κ r) : ℝ) * (2 * Θ) := by
            rw [hCardProd4]
            exact mul_le_mul_of_nonneg_left hLogThreeQLeTwoTheta (Nat.cast_nonneg _)
        _ ≤ _ := hCardMulThetaBound
  have hnm : (Fintype.card (GroupedIndex G κ r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)) hM
  have hQQPrimeAux := GradedFlag.shift_le_tableFamily (Φ := G × Fin κ) (r := r) (q := fun _ => q) (q' := fun _ => q')
    (Γ := G → weightedSimplex 𝓔 N) hScaled8 v (ρ₀ : ℝ≥0) (by exact_mod_cast hr) Y (groupedGridLift 𝓔 N) hAbsCoeffMulTPowLeQPrime hLogProdSumBound hΓ hnm
  have h2 := le_of_close_right hQQPrimeAux (tableFamily_controlled_zero (w := w) (G := G) 𝓔 N hinj v (ρ₀ : ℝ≥0))
  rw [mul_zero, add_zero] at h2
  exact h2

end ZetaTheory.BlockIndex3.GroupedResidueLift
