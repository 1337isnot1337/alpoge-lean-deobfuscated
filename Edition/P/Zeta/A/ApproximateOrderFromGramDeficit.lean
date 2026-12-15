/- Reading edition
Combines approximate domination by a larger profile with a Gram deficit bound to derive
approximate domination of the smaller profile by an equivariant map.
-/

module

public import P.ZeroEstimates.L.LayeredProfileConeMetricsAndSteps
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
import P.Auxiliary.O.OrthogonalCoreCompatibleFamily
import P.Zeta.O.OrthogonalPartitionTranslations
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.Auxiliary.B.BoxMidpointGramIdentities
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections
import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
import P.CoordinateModels.M.MeetOperatorMonotonicity
import P.CoordinateModels.P.ProductLevelFunctionOrder
import P.Auxiliary.T.TripleFiltrationShiftedSteps

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.IsSaturated2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 800000 in
theorem approx_le_of_gram_deficit (hW : ZeroEstimates.StandardWindowConventions) {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, ZeroEstimates.IsDecreasingProfile n (a α))
    (hb : ∀ α, ZeroEstimates.IsDecreasingProfile n (b α)) (hab : ∀ α i, ∀ μ ∈ admissibleWindow p, a α i μ ≤ b α i μ)
    {h : (SampleDomain → σ → ZMod (p ^ n)) → W.M.F} (hh : Eqv h) {δ e : ℝ} (hδ : 0 ≤ δ)
    (hClose2 : ApproxLe δ h (ZeroEstimates.Cone.coneSum2 S n b))
    (he : ∀ E : SampleDomain → σ → ZMod (p ^ n), Uniform2 E →
      pairing2 (ZeroEstimates.Cone.coneSum2 S n b E) (ZeroEstimates.Cone.coneSum2 S n a E) - pairing2 (h E) (ZeroEstimates.Cone.coneSum2 S n a E) ≤ e) :
    ApproxLe (√(2 * e + 4 * δ * √(∑ α, ZeroEstimates.Cone.blockMinGram p n (a α) (a α)))) (ZeroEstimates.Cone.coneSum2 S n a) h := by
  classical
  set P := ZeroEstimates.Cone.coneSum2 S n a
  set M := ZeroEstimates.Cone.coneSum2 S n b
  set N := √(∑ α, ZeroEstimates.Cone.blockMinGram p n (a α) (a α)) with hNSpec
  have hPCondition : EquivariantPolarFamily P := ZeroEstimates.Cone.cone_sum_equivariant_polar S ha
  have hMCondition : EquivariantPolarFamily M := ZeroEstimates.Cone.cone_sum_equivariant_polar S hb
  have hPLeSelf : Le P P := ZeroEstimates.Cone.weighted_family_mono S ha ha fun _ _ _ _ => le_rfl
  have hPLeM : Le P M := ZeroEstimates.Cone.weighted_family_mono S ha hb hab
  have hNNonneg : 0 ≤ N := Real.sqrt_nonneg _
  have exists_norm_form : ∀ F : SampleDomain → σ → ZMod (p ^ n), Uniform2 F → norm2 (P F) = N := by
    intro F hF
    have h2 : norm2 (P F) ^ 2 = ∑ α, ZeroEstimates.Cone.blockMinGram p n (a α) (a α) := by
      rw [← MetricCone.inner_self]; exact ZeroEstimates.Cone.gram_cone_sum_eq_block_sum S ha ha hF
    rw [hNSpec, ← h2, Real.sqrt_sq (MetricCone.normOf_nonneg _)]
  have hba : ∀ α, ZeroEstimates.IsDecreasingProfile n ((b + a) α) := fun α => by
    obtain ⟨m1, ⟨firstBound, h1⟩, d1, hGramZero13⟩ := hb α
    obtain ⟨secondMaps, ⟨secondBound, h2⟩, d2, topGram⟩ := ha α
    refine ⟨fun m => (m1 m).add (secondMaps m), ⟨firstBound + secondBound, fun m μ => add_le_add (h1 m μ) (h2 m μ)⟩,
      fun m μ => add_le_add (d1 m μ) (d2 m μ), fun m hm => ?_⟩
    simp only [Pi.add_apply, hGramZero13 m hm, topGram m hm, add_zero]
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, ∀ α, ∀ μ ∈ admissibleWindow p, a α 0 μ ≤ K := by
    choose c hc using fun α => (ha α).2.1
    exact ⟨∑ α, c α, fun α μ _ =>
      (hc α 0 μ).trans (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ α))⟩
  have hPLeScaledPart : Le P fun F => K • partitionValue W F := ZeroEstimates.Cone.cone_sum_le_scaled_partition S ha hK
  have hScaledPartition : EquivariantPolarFamily fun F : SampleDomain → σ → ZMod (p ^ n) => K • partitionValue W F := AuxiliaryTheory.CoordinateModels.LevelFunctionOrder.symmetric_smul partition_equivariant_polar K
  have hZeroFixed : ∀ {Γ₁ : Type} (Z : SampleDomain → Γ₁), PrimeCoordinates.Invariant2 Z (0 : W.M.F) := by
    intro Γ₁ Z g _
    calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [MetricCone.zero_smul2]
      _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
      _ = 0 := by rw [MetricCone.zero_smul2]
  have hZeroInFixedPolar : PrimeCoordinates.InFixedPolar (0 : W.M.F) := by
    intro q _
    exact (MetricCone.gram_zero_left4 q).le
  have hCompDetermined : ∀ {Γ₁ Γ₂ : Type} (X : SampleDomain → Γ₁) (f : Γ₁ → Γ₂), determinedBy (fun ω => f (X ω)) X := by
    intro Γ₁ Γ₂ X f ω ω' hω
    exact congrArg f hω
  have hIndepTransfer2 : ∀ {Γ₁ Γ₂ : Type} [Fintype Γ₁] [Fintype Γ₂] {Z : SampleDomain → Γ₁} {Z' : SampleDomain → Γ₂}, Indep Z Z' →
      ∀ {x x' y : W.M.F}, PrimeCoordinates.InFixedPolar x → PrimeCoordinates.InFixedPolar x' → PrimeCoordinates.InFixedPolar (x ⊞₂ x') →
      PrimeCoordinates.Invariant2 Z x → PrimeCoordinates.Invariant2 Z x' → PrimeCoordinates.Invariant2 Z' y → (x ⊞₂ y) ⊞₂ x' = (x ⊞₂ x') ⊞₂ y := by
    intro Γ₁ Γ₂ _ _ Z Z' hi x x' y hx hx' hxx fx fx' compatibility_of_successive_data
    have := (indep_product_formulas hi hx hx' hxx fx fx' compatibility_of_successive_data (hZeroFixed Z')).2.2
    simpa only [MetricCone.box_zero] using this
  have hIndepTransfer : ∀ {Γ₁ Γ₂ : Type} [Fintype Γ₁] [Fintype Γ₂] {Z : SampleDomain → Γ₁} {Z' : SampleDomain → Γ₂}, Indep Z Z' →
      ∀ {x y y' : W.M.F}, PrimeCoordinates.InFixedPolar x → PrimeCoordinates.Invariant2 Z x → PrimeCoordinates.Invariant2 Z' y →
      PrimeCoordinates.Invariant2 Z' y' → (x ⊞₂ y) ⊞₂ y' = x ⊞₂ (y ⊞₂ y') := by
    intro Γ₁ Γ₂ _ _ Z Z' hi x y y' hx fx compatibility_of_successive_data hFixedY
    have hx0 : PrimeCoordinates.InFixedPolar (x ⊞₂ 0) := by rwa [MetricCone.box_zero x]
    have := (indep_product_formulas hi hx hZeroInFixedPolar hx0 fx (hZeroFixed Z) compatibility_of_successive_data hFixedY).2.2
    simpa only [MetricCone.box_zero, MetricCone.zero_box] using this
  rw [approx_le_iff_shift_invariant]
  intro T hT
  obtain ⟨G, hG, hGTIndep⟩ := exists_nondegenerate_indep ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))) hT.1
  have hPairNondeg : Uniform2 (pair2 G T) := nondegenerate_pair_iff.mpr ⟨hG, hT, hGTIndep⟩
  have mk : ∀ {Δ : Type} [Fintype Δ] [AddCommGroup Δ]
      (f : ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))) × (σ → ZMod (p ^ n)) → Δ),
      (∀ x y, f (x + y) = f x + f y) → Function.Surjective f → Uniform2 fun ω => f (G ω, T ω) :=
    fun f hf hs => AuxiliaryTheory.EffectiveMixedShimuraModelForm.HenselLift.nondegenerate_surjective_add_map hPairNondeg f hf hs
  set B : SampleDomain → σ → ZMod (p ^ n) := fun ω => (G ω).1
  set R : SampleDomain → σ → ZMod (p ^ n) := fun ω => (G ω).2
  set B₀ : SampleDomain → σ → ZMod (p ^ n) := fun ω => B ω - R ω
  set T₀ : SampleDomain → σ → ZMod (p ^ n) := fun ω => R ω + T ω
  set B' : SampleDomain → σ → ZMod (p ^ n) := fun ω => B ω + T ω
  have hBTNondeg : Uniform2 (pair2 B T) := mk (fun q => (q.1.1, q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1, 0), y.2), by ext <;> simp⟩
  have hTRNondeg : Uniform2 (pair2 T R) := mk (fun q => (q.2, q.1.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((0, y.2), y.1), by ext <;> simp⟩
  have hRTNondeg : Uniform2 (pair2 R T) := mk (fun q => (q.1.2, q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((0, y.1), y.2), by ext <;> simp⟩
  have hTZeroTNondeg : Uniform2 (pair2 T₀ T) := mk (fun q => (q.1.2 + q.2, q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((0, y.1 - y.2), y.2), by ext <;> simp⟩
  have hBZeroRNondeg : Uniform2 (pair2 B₀ R) := mk (fun q => (q.1.1 - q.1.2, q.1.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1 + y.2, y.2), 0), by ext <;> simp⟩
  have hBZeroTZeroNondeg : Uniform2 (pair2 B₀ T₀) := mk (fun q => (q.1.1 - q.1.2, q.1.2 + q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1, 0), y.2), by ext <;> simp⟩
  have hRBZeroTZeroNondeg : Uniform2 (pair2 R (pair2 B₀ T₀)) := mk (fun q => (q.1.2, (q.1.1 - q.1.2, q.1.2 + q.2))) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.2.1 + y.1, y.1), y.2.2 - y.1), by ext <;> simp⟩
  have hBZeroRTZeroNondeg : Uniform2 (pair2 (pair2 B₀ R) T₀) := mk (fun q => ((q.1.1 - q.1.2, q.1.2), q.1.2 + q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1.1 + y.1.2, y.1.2), y.2 - y.1.2), by ext <;> simp⟩
  have hBRTZeroNondeg : Uniform2 (pair2 B (pair2 R T₀)) := mk (fun q => (q.1.1, (q.1.2, q.1.2 + q.2))) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1, y.2.1), y.2.2 - y.2.1), by ext <;> simp⟩
  have hBRTNondeg : Uniform2 (pair2 B (pair2 R T)) := mk (fun q => (q.1.1, (q.1.2, q.2))) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1, y.2.1), y.2.2), by ext <;> simp⟩
  have hTRBPrimeNondeg : Uniform2 (pair2 (pair2 T R) B') := mk (fun q => ((q.2, q.1.2), q.1.1 + q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.2 - y.1.1, y.1.2), y.1.1), by ext <;> simp⟩
  have hTBPrimeNondeg : Uniform2 (pair2 T B') := mk (fun q => (q.2, q.1.1 + q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.2 - y.1, 0), y.1), by ext <;> simp⟩
  have hRBTNondeg : Uniform2 (pair2 R (pair2 B T)) := mk (fun q => (q.1.2, (q.1.1, q.2))) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.2.1, y.1), y.2.2), by ext <;> simp⟩
  have hBTRNondeg : Uniform2 (pair2 (pair2 B T) R) := mk (fun q => ((q.1.1, q.2), q.1.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1.1, y.2), y.1.2), by ext <;> simp⟩
  have hBRPairTNondeg : Uniform2 (pair2 (pair2 B R) T) := hPairNondeg
  have hB : Uniform2 B := (nondegenerate_pair_iff.mp hBTNondeg).1
  have hBTIndep : Indep B T := (nondegenerate_pair_iff.mp hBTNondeg).2.2
  have hR : Uniform2 R := (nondegenerate_pair_iff.mp hRTNondeg).1
  have hRTIndep : Indep R T := (nondegenerate_pair_iff.mp hRTNondeg).2.2
  have hB₀ : Uniform2 B₀ := (nondegenerate_pair_iff.mp hBZeroRNondeg).1
  have hT₀ : Uniform2 T₀ := (nondegenerate_pair_iff.mp hTZeroTNondeg).1
  have hB' : Uniform2 B' := (nondegenerate_pair_iff.mp hTBPrimeNondeg).2.1
  have hTBPrimeIndep : Indep T B' := (nondegenerate_pair_iff.mp hTBPrimeNondeg).2.2
  have hBZeroTZeroIndep := (nondegenerate_pair_iff.mp hBZeroTZeroNondeg).2.2
  have hRBZeroTZeroIndep := (nondegenerate_pair_iff.mp hRBZeroTZeroNondeg).2.2
  have hBZeroRTZeroIndep := (nondegenerate_pair_iff.mp hBZeroRTZeroNondeg).2.2
  have hBRTZeroIndep := (nondegenerate_pair_iff.mp hBRTZeroNondeg).2.2
  have hBRTIndep := (nondegenerate_pair_iff.mp hBRTNondeg).2.2
  have hBRPairTIndep := (nondegenerate_pair_iff.mp hBRPairTNondeg).2.2
  have hTRBPrimeIndep := (nondegenerate_pair_iff.mp hTRBPrimeNondeg).2.2
  have hRBTIndep := (nondegenerate_pair_iff.mp hRBTNondeg).2.2
  have hBTRIndep := (nondegenerate_pair_iff.mp hBTRNondeg).2.2
  have hPFixed : ∀ F : SampleDomain → σ → ZMod (p ^ n), Uniform2 F → PrimeCoordinates.Invariant2 F (P F) := fun F hF => hPCondition.eqv.perm_apply_eq_of_fixes_torsion hF
  have hMFixed : ∀ F : SampleDomain → σ → ZMod (p ^ n), Uniform2 F → PrimeCoordinates.Invariant2 F (M F) := fun F hF => hMCondition.eqv.perm_apply_eq_of_fixes_torsion hF
  have hScaledFixed : ∀ F : SampleDomain → σ → ZMod (p ^ n), Uniform2 F → PrimeCoordinates.Invariant2 F (K • partitionValue W F) :=
    fun F hF => hScaledPartition.eqv.perm_apply_eq_of_fixes_torsion hF
  have hPPolar : ∀ F : SampleDomain → σ → ZMod (p ^ n), Uniform2 F → PrimeCoordinates.InFixedPolar (P F) := fun F hF => hPCondition.outputNode F hF
  have iM : ∀ F : SampleDomain → σ → ZMod (p ^ n), Uniform2 F → PrimeCoordinates.InFixedPolar (M F) := fun F hF => hMCondition.outputNode F hF
  have hScaledPolar : ∀ F : SampleDomain → σ → ZMod (p ^ n), Uniform2 F → PrimeCoordinates.InFixedPolar (K • partitionValue W F) :=
    fun F hF => hScaledPartition.outputNode F hF
  have hhTFixed : PrimeCoordinates.Invariant2 T (h T) := hh.perm_apply_eq_of_fixes_torsion hT
  have hTZeroFixed : PrimeCoordinates.Invariant2 T₀ (h T₀) := hh.perm_apply_eq_of_fixes_torsion hT₀
  have hA : N ^ 2 + ∑ α, ZeroEstimates.Cone.blockMinGram p n (b α) (a α) - e ≤
      pairing2 ((P B₀ ⊞₂ h T₀) ⊞₂ M R) (P B₀ ⊞₂ P T₀) := by
    have hPBZeroPairFixed : PrimeCoordinates.Invariant2 (pair2 B₀ T₀) (P B₀) := (hPFixed B₀ hB₀).mono (hCompDetermined (pair2 B₀ T₀) Prod.fst)
    have hPTZeroPairFixed : PrimeCoordinates.Invariant2 (pair2 B₀ T₀) (P T₀) := (hPFixed T₀ hT₀).mono (hCompDetermined (pair2 B₀ T₀) Prod.snd)
    have hTZeroPairFixed : PrimeCoordinates.Invariant2 (pair2 B₀ T₀) (h T₀) := hTZeroFixed.mono (hCompDetermined (pair2 B₀ T₀) Prod.snd)
    have e1 : pairing2 ((P B₀ ⊞₂ h T₀) ⊞₂ M R) (P B₀ ⊞₂ P T₀) = pairing2 (P B₀ ⊞₂ h T₀) (P B₀ ⊞₂ P T₀) := by
      rw [MetricCone.box_comm (P B₀ ⊞₂ h T₀) (M R)]
      exact DigitPartitions.gram_box_indep hRBZeroTZeroIndep (iM R hR) (hMFixed R hR) (EquivariantPartitions.fixed_box hPBZeroPairFixed hTZeroPairFixed)
        (EquivariantPartitions.fixed_box hPBZeroPairFixed hPTZeroPairFixed)
    have e2 : pairing2 (P B₀) (h T₀) = 0 := by
      have := DigitPartitions.gram_box_indep hBZeroTZeroIndep (hPPolar B₀ hB₀) (hPFixed B₀ hB₀) (hZeroFixed T₀) hTZeroFixed
      rwa [MetricCone.box_zero (P B₀), MetricCone.gram_zero_left4] at this
    have hGramEq10 : pairing2 (P B₀ ⊞₂ h T₀) (P B₀) = N ^ 2 := by
      rw [MetricCone.inner_comm, MetricCone.MetricCone2.gram_box_self_right, e2, exists_norm_form B₀ hB₀, add_zero]
    have hGramShift : pairing2 (P B₀ ⊞₂ h T₀) (P T₀) = pairing2 (h T₀) (P T₀) :=
      DigitPartitions.gram_box_indep hBZeroTZeroIndep (hPPolar B₀ hB₀) (hPFixed B₀ hB₀) hTZeroFixed (hPFixed T₀ hT₀)
    have hET0 := he T₀ hT₀
    have hGramSum2 : pairing2 (M T₀) (P T₀) = ∑ α, ZeroEstimates.Cone.blockMinGram p n (b α) (a α) := ZeroEstimates.Cone.gram_cone_sum_eq_block_sum S hb ha hT₀
    have hInnerBox := MetricCone.inner_box_left_of_compatible (P B₀ ⊞₂ h T₀) (P B₀) (P T₀)
    linarith
  have hDistShifted : dist ((P B₀ ⊞₂ h T₀) ⊞₂ M R) ((P B ⊞₂ h T) ⊞₂ M R) ≤ δ := by
    have eB : (fun ω => B₀ ω + R ω) = B :=
      funext fun ω => show B ω - R ω + R ω = B ω from sub_add_cancel _ _
    have eT : (fun ω => T ω + R ω) = T₀ :=
      funext fun ω => show T ω + R ω = R ω + T ω from add_comm _ _
    have hle : P B ⊞₂ M R = P B₀ ⊞₂ M R := by rw [← eB]; exact hPLeM B₀ R hBZeroRNondeg
    have hDistHM : dist (h T₀ ⊞₂ M R) (h T ⊞₂ M R) ≤ δ := by rw [← eT]; exact hClose2 T R hTRNondeg
    have r1 : (P B₀ ⊞₂ h T₀) ⊞₂ M R = P B ⊞₂ (M R ⊞₂ h T₀) := by
      rw [hIndepTransfer2 hBZeroRTZeroIndep (hPPolar B₀ hB₀) (iM R hR) (AuxiliaryTheory.CoordinateModels.LevelFunctionOrder.inFixedPolar_box_of_nondegenerate hPCondition hMCondition hBZeroRNondeg)
        ((hPFixed B₀ hB₀).mono (hCompDetermined (pair2 B₀ R) Prod.fst)) ((hMFixed R hR).mono (hCompDetermined (pair2 B₀ R) Prod.snd)) hTZeroFixed, ← hle]
      exact hIndepTransfer hBRTZeroIndep (hPPolar B hB) (hPFixed B hB) ((hMFixed R hR).mono (hCompDetermined (pair2 R T₀) Prod.fst))
        (hTZeroFixed.mono (hCompDetermined (pair2 R T₀) Prod.snd))
    have r2 : (P B ⊞₂ h T) ⊞₂ M R = P B ⊞₂ (M R ⊞₂ h T) := by
      rw [hIndepTransfer2 hBRPairTIndep (hPPolar B hB) (iM R hR) (AuxiliaryTheory.CoordinateModels.LevelFunctionOrder.inFixedPolar_box_of_nondegenerate hPCondition hMCondition (nondegenerate_pair_iff.mp hBRPairTNondeg).1)
        ((hPFixed B hB).mono (hCompDetermined (pair2 B R) Prod.fst)) ((hMFixed R hR).mono (hCompDetermined (pair2 B R) Prod.snd)) hhTFixed]
      exact hIndepTransfer hBRTIndep (hPPolar B hB) (hPFixed B hB) ((hMFixed R hR).mono (hCompDetermined (pair2 R T) Prod.fst))
        (hhTFixed.mono (hCompDetermined (pair2 R T) Prod.snd))
    rw [r1, r2]
    calc dist (P B ⊞₂ (M R ⊞₂ h T₀)) (P B ⊞₂ (M R ⊞₂ h T))
        ≤ dist (P B) (P B) + dist (M R ⊞₂ h T₀) (M R ⊞₂ h T) := MetricCone.dist_box_eq_of_compatible _ _ _ _
      _ = dist (h T₀ ⊞₂ M R) (h T ⊞₂ M R) := by
          rw [dist_self, zero_add, MetricCone.box_comm (M R) (h T₀), MetricCone.box_comm (M R) (h T)]
      _ ≤ δ := hDistHM
  have hBoxComm : P B₀ ⊞₂ P T₀ = P T₀ ⊞₂ P B' := by
    have hSumEq : (fun ω => B₀ ω + T₀ ω) = B' :=
      funext fun ω => show B ω - R ω + (R ω + T ω) = B ω + T ω by abel
    rw [MetricCone.box_comm (P T₀) (P B'), ← hSumEq]
    exact (hPLeSelf B₀ T₀ hBZeroTZeroNondeg).symm
  have hBoxReplace : (P T₀ ⊞₂ P B') ⊞₂ K • partitionValue W (pair2 B T) = (P R ⊞₂ P B') ⊞₂ K • partitionValue W (pair2 B T) := by
    have hKerEq : Setoid.ker (pair2 B T) = Setoid.ker (pair2 T B') := by
      refine Setoid.ext fun ω ω' => ?_
      rw [Setoid.ker_def, Setoid.ker_def]
      constructor
      · intro h1
        have h2 : B ω = B ω' ∧ T ω = T ω' := Prod.mk.inj h1
        show (T ω, B ω + T ω) = (T ω', B ω' + T ω')
        rw [h2.1, h2.2]
      · intro h1
        have h2 : T ω = T ω' ∧ B ω + T ω = B ω' + T ω' := Prod.mk.inj h1
        have h3 := h2.2
        rw [← h2.1] at h3
        show (B ω, T ω) = (B ω', T ω')
        rw [add_right_cancel h3, h2.1]
    have hF : partitionValue W (pair2 B T) = partitionValue W (pair2 T B') := by unfold partitionValue; rw [hKerEq]
    have hPartitionSplit : partitionValue W (pair2 T B') = partitionValue W T ⊞₂ partitionValue W B' := (partitionElement_pair_of_indep hTBPrimeIndep).1
    have hFixedTR : PrimeCoordinates.Invariant2 (pair2 T R) (K • partitionValue W T) := (hScaledFixed T hT).mono (hCompDetermined (pair2 T R) Prod.fst)
    have n1 := indep_product_formulas hTRBPrimeIndep (hPPolar T₀ hT₀) (hScaledPolar T hT) (AuxiliaryTheory.CoordinateModels.LevelFunctionOrder.inFixedPolar_box_of_nondegenerate hPCondition hScaledPartition hTZeroTNondeg)
      ((hPFixed T₀ hT₀).mono (hCompDetermined (pair2 T R) fun q => q.2 + q.1)) hFixedTR (hPFixed B' hB') (hScaledFixed B' hB')
    have hIndepProd := indep_product_formulas hTRBPrimeIndep (hPPolar R hR) (hScaledPolar T hT) (AuxiliaryTheory.CoordinateModels.LevelFunctionOrder.inFixedPolar_box_of_nondegenerate hPCondition hScaledPartition hRTNondeg)
      ((hPFixed R hR).mono (hCompDetermined (pair2 T R) Prod.snd)) hFixedTR (hPFixed B' hB') (hScaledFixed B' hB')
    have hPT0EqPR : P T₀ ⊞₂ K • partitionValue W T = P R ⊞₂ K • partitionValue W T := shift_eq_of_le_partition hPCondition.eqv hPLeScaledPart hR hRTIndep id
    rw [hF, hPartitionSplit, MetricCone.smul_box, n1.2.2, hIndepProd.2.2, hPT0EqPR]
  obtain ⟨mappedB, hkMul, hLineFiber⟩ := Uniform2.exists_representative_of_blocks hBTNondeg hBTRIndep
  have hPairLoc : Loc (pair2 B T) := hBTNondeg.1
  have hLocProd := orthogonal_box_add hkMul hPairLoc
    (orthogonal_box_add hkMul hPairLoc (orthogonal_of_fixed_by_stabilizer hkMul ((hPFixed B hB).mono (hCompDetermined (pair2 B T) Prod.fst)))
      (orthogonal_of_fixed_by_stabilizer hkMul (hhTFixed.mono (hCompDetermined (pair2 B T) Prod.snd))))
    (orthogonal_of_adapted hkMul ((hMFixed R hR).agreeOff hLineFiber))
  have hLocR := orthogonal_box_add hkMul hPairLoc (orthogonal_of_adapted hkMul ((hPFixed R hR).agreeOff hLineFiber))
    (orthogonal_of_fixed_by_stabilizer hkMul ((hPFixed B' hB').mono (hCompDetermined (pair2 B T) fun q => q.1 + q.2)))
  have hBound := gram_box_smul_partition hkMul hPairLoc hLocProd hLocR K
  have hβ : pairing2 ((P B ⊞₂ h T) ⊞₂ M R) (P T₀ ⊞₂ P B') ≤ pairing2 ((P B ⊞₂ h T) ⊞₂ M R) (P R ⊞₂ P B') := by
    have hInnerBoxB := MetricCone.inner_box_left_of_compatible ((P B ⊞₂ h T) ⊞₂ M R) (P T₀ ⊞₂ P B') (K • partitionValue W (pair2 B T))
    rw [hBoxReplace, hBound, MetricCone.inner_smul_right2] at hInnerBoxB
    linarith
  have hGramEq : pairing2 ((P B ⊞₂ h T) ⊞₂ M R) (P R ⊞₂ P B') =
      pairing2 (P B ⊞₂ h T) (P B') + ∑ α, ZeroEstimates.Cone.blockMinGram p n (b α) (a α) := by
    have hSumInFixedPolar2 : PrimeCoordinates.InFixedPolar (M R ⊞₂ P R) := by
      have := (ZeroEstimates.Cone.cone_sum_equivariant_polar S hba).outputNode R hR
      rwa [ZeroEstimates.Cone.cone_add_eq_join S hb ha hR] at this
    have hIndepR := indep_product_formulas hRBTIndep (iM R hR) (hPPolar R hR) hSumInFixedPolar2 (hMFixed R hR) (hPFixed R hR)
      (EquivariantPartitions.fixed_box ((hPFixed B hB).mono (hCompDetermined (pair2 B T) Prod.fst)) (hhTFixed.mono (hCompDetermined (pair2 B T) Prod.snd)))
      ((hPFixed B' hB').mono (hCompDetermined (pair2 B T) fun q => q.1 + q.2))
    have hGramSum2 : pairing2 (M R) (P R) = ∑ α, ZeroEstimates.Cone.blockMinGram p n (b α) (a α) := ZeroEstimates.Cone.gram_cone_sum_eq_block_sum S hb ha hR
    rw [MetricCone.box_comm (P B ⊞₂ h T) (M R), hIndepR.2.1, hGramSum2]
    ring
  have hGramZero13 : pairing2 (P B) (h T) = 0 := by
    have := DigitPartitions.gram_box_indep hBTIndep (hPPolar B hB) (hPFixed B hB) (hZeroFixed T) hhTFixed
    rwa [MetricCone.box_zero (P B), MetricCone.gram_zero_left4] at this
  have topGram : pairing2 (P B') (h T) = 0 := by
    have := DigitPartitions.gram_box_indep hTBPrimeIndep.symm (hPPolar B' hB') (hPFixed B' hB') (hZeroFixed T) hhTFixed
    rwa [MetricCone.box_zero (P B'), MetricCone.gram_zero_left4] at this
  have hGramSelf : pairing2 (P B ⊞₂ h T) (h T) = norm2 (h T) ^ 2 := by
    rw [DigitPartitions.gram_box_indep hBTIndep (hPPolar B hB) (hPFixed B hB) hhTFixed hhTFixed, MetricCone.inner_self]
  have hPythag : norm2 (P B ⊞₂ h T) ^ 2 = N ^ 2 + norm2 (h T) ^ 2 := by
    rw [MetricCone.normOf_box_sq, hGramZero13, exists_norm_form B hB]; ring
  have hNormSq3 : norm2 (P B' ⊞₂ h T) ^ 2 = N ^ 2 + norm2 (h T) ^ 2 := by
    rw [MetricCone.normOf_box_sq, topGram, exists_norm_form B' hB']; ring
  have hS0 : norm2 (P B₀ ⊞₂ P T₀) ≤ 2 * N := by
    have h0 := MetricCone.dist_box_eq_of_compatible (P B₀) (P T₀) 0 0
    rw [MetricCone.box_zero (0 : W.M.F)] at h0
    have e1 : dist (P B₀) 0 = N := exists_norm_form B₀ hB₀
    have e2 : dist (P T₀) 0 = N := exists_norm_form T₀ hT₀
    have hGramEq10 : norm2 (P B₀ ⊞₂ P T₀) = dist (P B₀ ⊞₂ P T₀) 0 := rfl
    linarith
  have hCS : pairing2 (P B₀ ⊞₂ P T₀) ((P B₀ ⊞₂ h T₀) ⊞₂ M R) - pairing2 (P B₀ ⊞₂ P T₀) ((P B ⊞₂ h T) ⊞₂ M R) ≤
      2 * N * δ :=
    (MetricCone.inner_sub_le_norm_mul_dist _ _ _).trans (mul_le_mul hS0 hDistShifted dist_nonneg (by linarith))
  have c1 := MetricCone.inner_comm (P B₀ ⊞₂ P T₀) ((P B₀ ⊞₂ h T₀) ⊞₂ M R)
  have c2 : pairing2 (P B₀ ⊞₂ P T₀) ((P B ⊞₂ h T) ⊞₂ M R) = pairing2 ((P B ⊞₂ h T) ⊞₂ M R) (P T₀ ⊞₂ P B') := by
    rw [MetricCone.inner_comm, hBoxComm]
  have hInnerBoxPB := MetricCone.inner_box_left_of_compatible (P B ⊞₂ h T) (P B') (h T)
  have hd : dist (P B' ⊞₂ h T) (P B ⊞₂ h T) ^ 2 ≤ 2 * e + 4 * δ * N := by
    rw [MetricCone.dist_sq_eq_norm_sq_sub_inner, hPythag, hNormSq3, MetricCone.inner_comm]
    linarith
  refine approx_shift_of_one_input hPCondition.eqv hhTFixed hB hBTIndep ?_
  show dist (P B' ⊞₂ h T) (P B ⊞₂ h T) ≤ √(2 * e + 4 * δ * N)
  calc dist (P B' ⊞₂ h T) (P B ⊞₂ h T) = √(dist (P B' ⊞₂ h T) (P B ⊞₂ h T) ^ 2) :=
        (Real.sqrt_sq dist_nonneg).symm
    _ ≤ √(2 * e + 4 * δ * N) := Real.sqrt_le_sqrt hd

end ZetaTheory.IsSaturated2
