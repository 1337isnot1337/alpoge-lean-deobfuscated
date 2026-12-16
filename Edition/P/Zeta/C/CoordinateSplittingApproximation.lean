/- Reading edition
Shows stabilizer projection commutes with scaling. Splits a dyadic residue into low and
high parts, shows pushed families depend only on evaluations along augmented keys, and
converts a squared top-part distance bound into controlled approximation with error
scaled by the square root.
-/

module

public import P.Zeta.D.DyadicLowHighSplittingEquivalence
import P.Zeta.C.ControlledApproximationStability
import P.Zeta.C.CutOutCompatibilityLemmas
import P.Zeta.S.StackedWeightSeparationEstimate
import P.ZeroEstimates.I.IndependentBoxSumIdentities
import P.PrimeCoordinates.C.CutOutWeightProjections
import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.PrimeCoordinates.D.DigitPartitionGeometryLemmas
import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3
import P.PrimeCoordinates.G.GeneralPositionDigitPartitions
import P.PrimeCoordinates.F.FixedPointProjectionStabilizer
import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.Auxiliary.F.FiltrationPairingAndOpposites

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.CoordinateSplitting3

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace SplitApprox

variable {w : ZeroEstimates.Setup2}

theorem stabilizer_proj_smul {Γ : Type} (X : SampleDomain → Γ) (K : ℝ≥0) (z : w.A.M.F) :
    stabilizerProj X (K • z) = K • stabilizerProj X z := by
  have hc := stabilizer_fixed_closed_subcone (X := w.A.M.F) X
  have hp := subcone_projection_estimates hc.1 hc.2 z
  refine EquivariantIndependence.proj_eq_of_gram_bounds hc.1 hc.2 (hc.1.smul K _ hp.1) (fun y hy => ?_) ?_
  · rw [inner_smul_left2, inner_smul_left2]
    exact mul_le_mul_of_nonneg_left (hp.2.2.1 y hy) K.2
  · rw [normOf_smul, inner_smul_smul, show stabilizerProj X z = CompleteCATZeroSpace.proj {y | Invariant2 X y} z from rfl, hp.2.1]
    apply le_of_eq
    ring

theorem push_eq_of_forall_augmented {Γ Φ : Type} [Fintype Γ] [Fintype Φ] {y y' : StructuralData w (Γ × Φ)} (X : SampleDomain → Γ)
    (h : ∀ U : SampleDomain → Φ, Uniform2 (pair2 X U) → y.Y (pair2 X U) = y'.Y (pair2 X U)) :
    (TransferCertificate.push y).Y X = (TransferCertificate.push y').Y X := by
  show TransferCertificate.pushY y X = TransferCertificate.pushY y' X
  unfold TransferCertificate.pushY
  split_ifs with h1
  · rw [h _ h1.choose_spec]
  · rfl

theorem exists_nondegenerate_augmented {Γ Φ : Type} [Fintype Γ] [Fintype Φ] [Nonempty Φ] {X : SampleDomain → Γ}
    (hX : Uniform2 X) : ∃ U : SampleDomain → Φ, Uniform2 (pair2 X U) := by
  obtain ⟨U, hU, hi⟩ := exists_nondegenerate_indep Φ hX.1
  exact ⟨U, nondegenerate_pair_iff.2 ⟨hX, hU, hi.symm⟩⟩

theorem join_cast_low {n j : ℕ} (hnj : n ≤ j) (p : ZMod (2 ^ n) × ZMod (2 ^ (j - n))) :
    (((join2 n j p).val : ℕ) : ZMod (2 ^ n)) = p.1 := by
  rw [join_val hnj, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

theorem join_div_eq_high {n j : ℕ} (hnj : n ≤ j) (p : ZMod (2 ^ n) × ZMod (2 ^ (j - n))) :
    (join2 n j p).val / 2 ^ n = p.2.val := by
  have hP : 0 < 2 ^ n := by positivity
  rw [join_val hnj, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt (ZMod.val_lt p.1), zero_add]

def coord2 {n j : ℕ} (hnj : n ≤ j) (θ ρ : ℝ≥0) (F : StructuralData w (ZMod (2 ^ j))) :
    StructuralData w (ZMod (2 ^ n) × ZMod (2 ^ (j - n))) :=
  TransferCertificate.reweight ρ Prod.snd
    (TransferCertificate.comap2 _ (TransferCertificate.uniform_fibers_equiv (Equiv.ofBijective _ (join_bijective hnj))) (StructuralData.smul θ F))

theorem coord_controlledApprox {sc : InfiniteDepthScaling} {j : ℕ} (hj : sc.n ≤ j) (F : StructuralData w (ZMod (2 ^ j))) (θ : ℝ≥0) {E : ℝ}
    (htop : ∀ B : SampleDomain → ZMod (2 ^ j), Uniform2 B →
      dist (stabilizerProj (fun o => ((B o).val : ZMod (2 ^ sc.n)))
          (F.Y B ⊞₂ (sc.T ^ 2).toNNReal • partitionValue w.A.toEquivariantModel fun o => (B o).val / 2 ^ sc.n))
        (partitionValue w.A.toEquivariantModel fun o => ((B o).val : ZMod (2 ^ sc.n))) ^ 2 ≤ E) :
    TransferCertificate.ControlledApprox (TransferCertificate.push (coord2 hj θ (θ * (sc.T ^ 2).toNNReal) F)) (StructuralData.scaledPartitionFamily θ) (θ * Real.sqrt E) := by
  intro A hA
  have hex := exists_nondegenerate_augmented (Φ := ZMod (2 ^ (j - sc.n))) hA
  have hU : Uniform2 (pair2 A hex.choose) := hex.choose_spec
  have hPushYEq : (TransferCertificate.push (coord2 hj θ (θ * (sc.T ^ 2).toNNReal) F)).Y A =
      stabilizerProj A ((coord2 hj θ (θ * (sc.T ^ 2).toNNReal) F).Y (pair2 A hex.choose)) := by
    show TransferCertificate.pushY _ A = _
    rw [TransferCertificate.pushY, dif_pos hex]
  have hB : Uniform2 fun o => join2 sc.n j (A o, hex.choose o) :=
    TransferCertificate.nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv (Equiv.ofBijective _ (join_bijective hj))) _ hU
  have hCastValEqA : (fun o => ((join2 sc.n j (A o, hex.choose o)).val : ZMod (2 ^ sc.n))) = A :=
    funext fun o => join_cast_low hj (A o, hex.choose o)
  have hPartitionElementEq : partitionValue w.A.toEquivariantModel (fun o => (join2 sc.n j (A o, hex.choose o)).val / 2 ^ sc.n) =
      partitionValue w.A.toEquivariantModel hex.choose := by
    have e : (fun o => (join2 sc.n j (A o, hex.choose o)).val / 2 ^ sc.n) = fun o => (hex.choose o).val :=
      funext fun o => join_div_eq_high hj (A o, hex.choose o)
    rw [e]
    exact partitionElement_eq_of_refines (fun _ _ h => congrArg ZMod.val h) (fun _ _ h => ZMod.val_injective _ h)
  have h1 := htop _ hB
  rw [hCastValEqA, hPartitionElementEq] at h1
  have hY : (coord2 hj θ (θ * (sc.T ^ 2).toNNReal) F).Y (pair2 A hex.choose) =
      θ • (F.Y (fun o => join2 sc.n j (A o, hex.choose o)) ⊞₂
        (sc.T ^ 2).toNNReal • partitionValue w.A.toEquivariantModel hex.choose) := by
    rw [smul_box, ← mul_smul]
    rfl
  rw [hPushYEq, hY, stabilizer_proj_smul]
  show dist (θ • _) (θ • partitionValue w.A.toEquivariantModel A) ≤ _
  rw [MetricCone.dist_smul_smul2]
  gcongr
  exact (le_abs_self _).trans (Real.abs_le_sqrt h1)

def splitDigitFamilies {sc : InfiniteDepthScaling} {κ m : ℕ} {k : Fin (m + 1) → ℕ} (hk : ∀ i, sc.n ≤ k i) (θ ρ : ℝ≥0)
    (F : ∀ i, StructuralData w (ZMod (2 ^ k i))) :
    ∀ α : CoordIndex2 κ m, StructuralData w (ZMod (2 ^ sc.n) × ZMod (2 ^ (k α.2 - sc.n))) :=
  fun α => coord2 (hk α.2) θ ρ (F α.2)

theorem sqrt_sum_const_sq5 {σ : Type} [Fintype σ] (θ : ℝ≥0) (E : ℝ) :
    Real.sqrt (∑ _α : σ, ((θ : ℝ) * Real.sqrt E) ^ 2) = θ * Real.sqrt (Fintype.card σ * E) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases hE : 0 ≤ E
  · rw [mul_pow, Real.sq_sqrt hE, ← mul_assoc, mul_comm (Fintype.card σ : ℝ), mul_assoc,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg θ)]
  · push_neg at hE
    have h2 : (Fintype.card σ : ℝ) * E ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hE.le
    rw [Real.sqrt_eq_zero'.2 hE.le, Real.sqrt_eq_zero'.2 h2]
    simp

end SplitApprox

theorem push_split_controlledApprox {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {κ m : ℕ} {k : Fin (m + 1) → ℕ} (hk : ∀ i, sc.n ≤ k i)
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.VanishingWeights sc (2 ^ k i) a) (θ : ℝ≥0) {E : ℝ}
    (htop : ∀ i, ∀ B : SampleDomain → ZMod (2 ^ k i), Uniform2 B →
      dist (stabilizerProj (fun o => ((B o).val : ZMod (2 ^ sc.n)))
          ((J i).Y B ⊞₂ (sc.T ^ 2).toNNReal • partitionValue w.A.toEquivariantModel fun o => (B o).val / 2 ^ sc.n))
        (partitionValue w.A.toEquivariantModel fun o => ((B o).val : ZMod (2 ^ sc.n))) ^ 2 ≤ E) :
    TransferCertificate.ControlledApprox
      (TransferCertificate.push (TransferCertificate.add
        (TransferCertificate.comap2 (splitEquiv2 (κ := κ) hk) (TransferCertificate.uniform_fibers_equiv (splitEquiv2 (κ := κ) hk))
          (StructuralData.smul θ (StructuralData.stack fun α : CoordIndex2 κ m => (J α.2).toRationalApproximantFamily.toStructuralData)))
        (TransferCertificate.reweight (θ * (sc.T ^ 2).toNNReal) Prod.snd TransferCertificate.topPath)))
      (StructuralData.scaledPartitionFamily θ) (θ * Real.sqrt (Fintype.card (CoordIndex2 κ m) * E)) := by
  have hN := TransferCertificate.ControlledApprox.stack (F := fun α => TransferCertificate.push (SplitApprox.splitDigitFamilies (κ := κ) hk θ (θ * (sc.T ^ 2).toNNReal)
      (fun i => (J i).toRationalApproximantFamily.toStructuralData) α))
    (F' := fun _ : CoordIndex2 κ m => StructuralData.scaledPartitionFamily (w := w) (Γ := ZMod (2 ^ sc.n)) θ)
    fun α => SplitApprox.coord_controlledApprox (hk α.2) _ θ (htop α.2)
  rw [SplitApprox.sqrt_sum_const_sq5] at hN
  intro X hX
  obtain ⟨hXCoordUniform, hXJoint⟩ := (nondegenerate_family_iff (E := fun α o => X o α)).1 hX
  have hR : (StructuralData.scaledPartitionFamily (w := w) θ).Y X =
      (StructuralData.stack fun _ : CoordIndex2 κ m => StructuralData.scaledPartitionFamily (w := w) (Γ := ZMod (2 ^ sc.n)) θ).Y X := by
    show θ • partitionValue w.A.toEquivariantModel X = coneSum Finset.univ fun α => θ • partitionValue w.A.toEquivariantModel fun o => X o α
    rw [← PrimeCoordinates.smul_box_sum, ZeroEstimates.finset_box_sum_partition_eq_joint w.A hXJoint fun α => (hXCoordUniform α).1]
  rw [SplitApprox.push_eq_of_forall_augmented (y' := TransferCertificate.comap2 TransferCertificate.piProdEquiv (TransferCertificate.uniform_fibers_equiv TransferCertificate.piProdEquiv)
      (StructuralData.stack (SplitApprox.splitDigitFamilies (κ := κ) hk θ (θ * (sc.T ^ 2).toNNReal) fun i => (J i).toRationalApproximantFamily.toStructuralData))) X ?_,
    TransferCertificate.push_comap_stack_comm _ X hX, hR]
  · exact hN X hX
  intro U hU
  have hV : Uniform2 fun o => TransferCertificate.piProdEquiv (pair2 X U o) :=
    TransferCertificate.nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv TransferCertificate.piProdEquiv) _ hU
  have hUNondegenerate : Uniform2 U := (nondegenerate_pair_iff.1 hU).2.1
  obtain ⟨-, hUJoint⟩ := (nondegenerate_family_iff (E := fun α o => U o α)).1 hUNondegenerate
  have hP := GradedFamilyTransfer.stack_reweight_eval
    (fun α : CoordIndex2 κ m => TransferCertificate.comap2 _ (TransferCertificate.uniform_fibers_equiv (Equiv.ofBijective _ (join_bijective (hk α.2))))
      (StructuralData.smul θ (J α.2).toRationalApproximantFamily.toStructuralData))
    (fun _ => Prod.snd) (θ * (sc.T ^ 2).toNNReal) _ hV hUJoint
  refine Eq.trans ?_ hP.symm
  change (θ • StructuralData.lowerProfile _ _) ⊞₂ ((0 : w.A.M.F) ⊞₂ (θ * (sc.T ^ 2).toNNReal) • partitionValue w.A.toEquivariantModel _) = _
  rw [zero_box]
  unfold StructuralData.lowerProfile
  rw [PrimeCoordinates.smul_box_sum]
  rfl

end ZetaTheory.Filter.CoordinateSplitting3
