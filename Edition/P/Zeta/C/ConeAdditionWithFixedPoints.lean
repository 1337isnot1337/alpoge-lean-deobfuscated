/- Reading edition
Proves that adding a cone point and a scaled partition element reassociates over a
stabilizer-fixed point, and that unit twists with side-dependent shifts leave this sum
unchanged.
-/

module

public import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
import P.PrimeCoordinates.I.IteratedContractionShiftInvariance
import P.PrimeCoordinates.F.FixedProjectionsAndAckermannDistanceBounds
import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.PrimeCoordinates.I.IndependentFlatConeBoxSums
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GridApproximation

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W}

theorem add_cone_assoc_fixed (S : Scheme2 D) {n : ℕ} {σ Θ : Type} [Fintype σ] [DecidableEq σ] [Fintype Θ]
    {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, ZeroEstimates.IsDecreasingProfile n (A α)) (ϱ : ℝ≥0) {G : SampleDomain → σ → ZMod (p ^ n)}
    {T : SampleDomain → Θ} (hG : Uniform2 G) (hIndep59 : Indep G T) {y : W.M.F} (hy : Invariant2 T y) :
    (y ⊞₂ ZeroEstimates.Cone.coneSum2 S n A G) ⊞₂ ϱ • partitionValue W T = y ⊞₂ (ZeroEstimates.Cone.coneSum2 S n A G ⊞₂ ϱ • partitionValue W T) := by
  set c : SampleDomain → Unit := fun _ => () with hc
  have hTLoc : Loc T := hIndep59.2.1
  have hLocGT : Loc (pair2 G T) := Loc.pair2 hIndep59.1 hTLoc
  have hIndepPair : Indep c (pair2 G T) := (FiniteProbability.indep_const_unit hLocGT).symm
  have hIndepT : Indep c T := (FiniteProbability.indep_const_unit hTLoc).symm
  have hIndepGCT : Indep G (pair2 c T) := (Indep.box_assoc2 hIndepPair hIndep59).2
  have hm := (ZeroEstimates.Cone.cone_sum_equivariant_polar S hA).outputNode G hG
  have hmf : Invariant2 G (ZeroEstimates.Cone.coneSum2 S n A G) := ZeroEstimates.Cone.cone_sum_fixed_by_stabilizer S hA hG
  have h0 : InFixedPolar (0 : W.M.F) := MixedLift.zero_inFixedPolar
  have hFixedZero : Invariant2 c (0 : W.M.F) := fun g _ => action_zero g
  have hF : Invariant2 T (ϱ • partitionValue W T) := TowerApproximation.fixed_smul (partitionElement_fixedByStabilizer hTLoc) ϱ
  have e1 := EventMeasure.box_interchange_of_independence hIndepGCT hIndepT hm hmf h0 hFixedZero hy hF
  have e2 := EventMeasure.box_interchange_of_independence hIndepPair hIndep59 h0 hFixedZero hm hmf hy hF
  simp only [box_zero, zero_box] at e1 e2
  rw [box_comm y, ← e1, e2]

theorem twisted_cone_add_eq (S : Scheme2 D) {n : ℕ} {σ Θ : Type} [Fintype σ] [DecidableEq σ] [Fintype Θ]
    {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, ZeroEstimates.IsDecreasingProfile n (A α)) {ϱ : ℝ≥0} (hGammaLe10 : ∀ α, ∀ μ ∈ admissibleWindow p, A α 0 μ ≤ ϱ)
    {F : SampleDomain → σ → ZMod (p ^ n)} {T : SampleDomain → Θ} (hU : Uniform2 (pair2 F T)) {y : W.M.F} (hy : Invariant2 T y)
    (u : σ → (ZMod (p ^ n))ˣ) (φ : σ → Θ → ZMod (p ^ n)) :
    (y ⊞₂ ZeroEstimates.Cone.coneSum2 S n A fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (T ω)) ⊞₂ ϱ • partitionValue W T =
      (y ⊞₂ ZeroEstimates.Cone.coneSum2 S n A F) ⊞₂ ϱ • partitionValue W T := by
  classical
  obtain ⟨hNondegF, -, hIndep⟩ := nondegenerate_pair_iff.1 hU
  set e : Θ → (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) := fun t =>
    (Equiv.piCongrRight fun α => Units.mulLeft (u α)).trans (Equiv.addRight fun α => φ α t) with he
  obtain ⟨shift, hShearAux2⟩ := hIndep.shearMatrix hNondegF e
  have hF' : (fun ω => e (T ω) (F ω)) = fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (T ω) := by
    funext ω α
    rfl
  rw [hF'] at shift hShearAux2
  have hshift : ZeroEstimates.Cone.coneSum2 S n A (fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (T ω)) ⊞₂ ϱ • partitionValue W T =
      ZeroEstimates.Cone.coneSum2 S n A F ⊞₂ ϱ • partitionValue W T := by
    obtain ⟨shift2, hi'⟩ := hIndep.shearMatrix hNondegF fun _ => Equiv.piCongrRight fun α => Units.mulLeft (u α)
    have key := shift_eq_of_le_partition (ZeroEstimates.Cone.cone_sum_equivariant_polar S hA).eqv (ZeroEstimates.Cone.cone_sum_le_scaled_partition S hA hGammaLe10) shift2 hi'
      fun d α => φ α d
    have hNondegCoord : ∀ α, Uniform2 fun ω => F ω α := fun α =>
      hNondegF.comp (uniform_fibers_surjective_add_hom (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α) fun y => ⟨fun _ => y, rfl⟩)
    have hConeEq : ZeroEstimates.Cone.coneSum2 S n A (fun ω => (Equiv.piCongrRight fun α => Units.mulLeft (u α)) (F ω)) =
        ZeroEstimates.Cone.coneSum2 S n A F :=
      finsetBoxSum_congr fun α _ => ZeroEstimates.Cone.layered_digit_sum_mul_unit S (hA α) (u α) (hNondegCoord α)
    rw [hConeEq] at key
    exact key
  rw [add_cone_assoc_fixed S hA ϱ shift hShearAux2 hy, add_cone_assoc_fixed S hA ϱ hNondegF hIndep hy, hshift]

end ZetaTheory.GridApproximation
