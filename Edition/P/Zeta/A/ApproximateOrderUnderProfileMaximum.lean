/- Reading edition
Combines approximate upper bounds for two decreasing profile families into a bound for
their pointwise maximum when a measurable cutoff satisfies two comparison inequalities.
-/

module

public import P.ZeroEstimates.L.LayeredProfileConeMetricsAndSteps
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
import P.Auxiliary.O.OrthogonalCoreCompatibleFamily
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.PrimeCoordinates.R.RenamingSupportsAndConjugationPart2
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.Auxiliary.B.BoxMidpointGramIdentities
import P.Zeta.P.ProfileMaximumMinimumBoxIdentity
import P.Zeta.P.ProfileSumInFixedPolar

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.IsSaturated2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem fixed_by_stabilizer_of_determined_by4 {Γ Δ : Type} {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} {y : W.M.F} (hy : Invariant2 Z y)
    (h : determinedBy Z Z') : Invariant2 Z' y :=
  fun g hg => hy g (RenamingInvariance.rename_eq_of_determinedBy h hg)

private theorem fixed_by_stabilizer_box2 {Γ : Type} {Z : SampleDomain → Γ} {x y : W.M.F} (hx : Invariant2 Z x) (hy : Invariant2 Z y) :
    Invariant2 Z (x ⊞₂ y) :=
  fun g hg => by rw [smul_box2, hx g hg, hy g hg]

private theorem fixed_by_stabilizer_smul3 {Γ : Type} {Z : SampleDomain → Γ} {x : W.M.F} (hx : Invariant2 Z x) (t : ℝ≥0) : Invariant2 Z (t • x) :=
  fun g hg => by rw [smul_comm g t x, hx g hg]

private theorem determined_by_pair_of_binary_map {Γ₁ Γ₂ Target7 : Type} {Z₁ : SampleDomain → Γ₁} {Z₂ : SampleDomain → Γ₂} (f : Γ₁ → Γ₂ → Target7) :
    determinedBy (fun ω => f (Z₁ ω) (Z₂ ω)) (pair2 Z₁ Z₂) := by
  intro ω ω' h
  simp only [pair2, Prod.mk.injEq] at h
  simp only [h.1, h.2]

private theorem nondegenerate_surjective_add_map2 {Γ₀ Γ₁ : Type} [Fintype Γ₀] [Fintype Γ₁] [AddCommGroup Γ₀] [AddCommGroup Γ₁]
    {X : SampleDomain → Γ₀} (hX : Uniform2 X) (f : Γ₀ →+ Γ₁) (hf : Function.Surjective f) {Y : SampleDomain → Γ₁}
    (hY : ∀ ω, Y ω = f (X ω)) : Uniform2 Y := by
  have hYEqComp : Y = f ∘ X := funext hY
  rw [hYEqComp]
  exact hX.comp (uniform_fibers_surjective_add_hom f hf)

private theorem is_decreasing_profile_max {a b : ℕ → ℝ → ℝ≥0} (ha : ZeroEstimates.IsDecreasingProfile n a) (hb : ZeroEstimates.IsDecreasingProfile n b) :
    ZeroEstimates.IsDecreasingProfile n fun i μ => max (a i μ) (b i μ) := by
  obtain ⟨m₁, ⟨B₁, hB₁⟩, d₁, z₁⟩ := ha
  obtain ⟨m₂, ⟨B₂, hB₂⟩, d₂, z₂⟩ := hb
  refine ⟨fun m => (m₁ m).max (m₂ m), ⟨max B₁ B₂, fun m μ => max_le_max (hB₁ m μ) (hB₂ m μ)⟩,
    fun m μ => max_le_max (d₁ m μ) (d₂ m μ), fun m hm => ?_⟩
  funext μ
  simp [z₁ m hm, z₂ m hm]

private theorem is_decreasing_profile_min {a b : ℕ → ℝ → ℝ≥0} (ha : ZeroEstimates.IsDecreasingProfile n a) (hb : ZeroEstimates.IsDecreasingProfile n b) :
    ZeroEstimates.IsDecreasingProfile n fun i μ => min (a i μ) (b i μ) := by
  obtain ⟨m₁, ⟨B₁, hB₁⟩, d₁, z₁⟩ := ha
  obtain ⟨m₂, -, d₂, z₂⟩ := hb
  refine ⟨fun m => (m₁ m).min (m₂ m), ⟨B₁, fun m μ => (min_le_left _ _).trans (hB₁ m μ)⟩,
    fun m μ => min_le_min (d₁ m μ) (d₂ m μ), fun m hm => ?_⟩
  funext μ
  simp [z₁ m hm, z₂ m hm]

theorem approx_le_max_of_cutoff (hW : ZeroEstimates.StandardWindowConventions) {ξ₁ ξ₂ : σ → ℕ → ℝ → ℝ≥0} (h₁ : ∀ α, ZeroEstimates.IsDecreasingProfile n (ξ₁ α))
    (h₂ : ∀ α, ZeroEstimates.IsDecreasingProfile n (ξ₂ α)) {K : ℝ≥0} (hK₁ : ∀ α i, ∀ μ ∈ admissibleWindow p, ξ₁ α i μ ≤ K)
    (hK₂ : ∀ α i, ∀ μ ∈ admissibleWindow p, ξ₂ α i μ ≤ K) {c : σ → ℝ → ℝ≥0} (hc : ∀ α, Measurable (c α))
    (affine_height_linear_forms_le_add_const : ∀ α i, ∀ μ ∈ admissibleWindow p, ξ₂ α i μ - c α μ ≤ ξ₁ α i μ - c α μ)
    (hMinLe5 : ∀ α i, ∀ μ ∈ admissibleWindow p, min (ξ₁ α i μ) (c α μ) ≤ min (ξ₂ α i μ) (c α μ))
    {h : (SampleDomain → σ → ZMod (p ^ n)) → W.M.F} (hh : Eqv h) {δ₁ δ₂ : ℝ}
    (hl₁ : ApproxLe δ₁ (ZeroEstimates.Cone.coneSum2 S n ξ₁) h) (hl₂ : ApproxLe δ₂ (ZeroEstimates.Cone.coneSum2 S n ξ₂) h) :
    ApproxLe (δ₁ + δ₂) (ZeroEstimates.Cone.coneSum2 S n fun α i μ => max (ξ₁ α i μ) (ξ₂ α i μ)) h := by
  classical
  intro E T hENondegenerate3
  have hmax : ∀ α, ZeroEstimates.IsDecreasingProfile n fun i μ => max (ξ₁ α i μ) (ξ₂ α i μ) :=
    fun α => is_decreasing_profile_max (h₁ α) (h₂ α)
  have hMin : ∀ α, ZeroEstimates.IsDecreasingProfile n fun i μ => min (ξ₁ α i μ) (ξ₂ α i μ) :=
    fun α => is_decreasing_profile_min (h₁ α) (h₂ α)
  obtain ⟨Δ, hΔ, hDeltaSpec⟩ := exists_nondegenerate_indep (σ → ZMod (p ^ n)) hENondegenerate3.1
  have hX : Uniform2 (pair2 Δ (pair2 E T)) := nondegenerate_pair_iff.2 ⟨hΔ, hENondegenerate3, hDeltaSpec⟩
  let projE := AddMonoidHom.fst (σ → ZMod (p ^ n)) ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)))
  let projT := (AddMonoidHom.fst (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))).comp
    (AddMonoidHom.snd (σ → ZMod (p ^ n)) ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))))
  let tt := (AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))).comp
    (AddMonoidHom.snd (σ → ZMod (p ^ n)) ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))))
  have u1 : Uniform2 (pair2 E Δ) := nondegenerate_surjective_add_map2 hX (projT.prod projE)
    (by rintro ⟨u, v⟩; exact ⟨(v, (u, 0)), by simp [projT, projE]⟩) (fun ω => by simp [projT, projE])
  have hSumDeltaNondeg : Uniform2 (pair2 (fun ω => E ω + T ω) Δ) := nondegenerate_surjective_add_map2 hX ((projT + tt).prod projE)
    (by rintro ⟨u, v⟩; exact ⟨(v, (u, 0)), by simp [projT, projE, tt]⟩) (fun ω => by simp [projT, projE, tt])
  have hDiffTNondeg : Uniform2 (pair2 (fun ω => E ω - Δ ω) T) := nondegenerate_surjective_add_map2 hX ((projT - projE).prod tt)
    (by rintro ⟨u, v⟩; exact ⟨(0, (u, v)), by simp [projT, projE, tt]⟩) (fun ω => by simp [projT, projE, tt])
  have u4 : Uniform2 (pair2 (fun ω => E ω + T ω - Δ ω) (pair2 E T)) := nondegenerate_surjective_add_map2 hX ((projT + tt - projE).prod (projT.prod tt))
    (by rintro ⟨w, u, v⟩; exact ⟨(u + v - w, (u, v)), by simp [projT, projE, tt]⟩) (fun ω => by simp [projT, projE, tt])
  have hEDiffTNondeg : Uniform2 (pair2 E (pair2 (fun ω => E ω - Δ ω) T)) := nondegenerate_surjective_add_map2 hX (projT.prod ((projT - projE).prod tt))
    (by rintro ⟨u, w, v⟩; exact ⟨(u - w, (u, v)), by simp [projT, projE, tt]⟩) (fun ω => by simp [projT, projE, tt])
  have hEDeltaTNondeg : Uniform2 (pair2 (pair2 E Δ) T) := nondegenerate_surjective_add_map2 hX ((projT.prod projE).prod tt)
    (by rintro ⟨⟨u, v⟩, w⟩; exact ⟨(v, (u, w)), by simp [projT, projE, tt]⟩) (fun ω => by simp [projT, projE, tt])
  have hSumDeltaTNondeg : Uniform2 (pair2 (pair2 (fun ω => E ω + T ω) Δ) T) := nondegenerate_surjective_add_map2 hX (((projT + tt).prod projE).prod tt)
    (by rintro ⟨⟨u, v⟩, w⟩; exact ⟨(v, (u - w, w)), by simp [projT, projE, tt]⟩) (fun ω => by simp [projT, projE, tt])
  have hEDiffNondeg : Uniform2 (pair2 E (fun ω => E ω - Δ ω)) := nondegenerate_surjective_add_map2 hX (projT.prod (projT - projE))
    (by rintro ⟨u, w⟩; exact ⟨(u - w, (u, 0)), by simp [projT, projE]⟩) (fun ω => by simp [projT, projE])
  have hSumSumDiffNondeg : Uniform2 (pair2 (fun ω => E ω + T ω) (fun ω => E ω + T ω - Δ ω)) := nondegenerate_surjective_add_map2 hX ((projT + tt).prod (projT + tt - projE))
    (by rintro ⟨u, w⟩; exact ⟨(u - w, (u, 0)), by simp [projT, projE, tt]⟩) (fun ω => by simp [projT, projE, tt])
  have hENondegenerate : Uniform2 E := (nondegenerate_pair_iff.1 hENondegenerate3).1
  have hTNondegenerate : Uniform2 T := (nondegenerate_pair_iff.1 hENondegenerate3).2.1
  have hSumNondegenerate : Uniform2 fun ω => E ω + T ω := (nondegenerate_pair_iff.1 hSumDeltaNondeg).1
  have hSumSubDeltaNondeg : Uniform2 fun ω => E ω + T ω - Δ ω := (nondegenerate_pair_iff.1 u4).1
  have hESubDeltaNondeg : Uniform2 fun ω => E ω - Δ ω := (nondegenerate_pair_iff.1 hDiffTNondeg).1
  have hFamilyNondegAux2 : ∀ {a : σ → ℕ → ℝ → ℝ≥0}, (∀ α, ZeroEstimates.IsDecreasingProfile n (a α)) → ∀ {F : SampleDomain → σ → ZMod (p ^ n)}, Uniform2 F →
      Invariant2 F (ZeroEstimates.Cone.coneSum2 S n a F) := fun ha _ hF => ZeroEstimates.Cone.cone_sum_fixed_by_stabilizer S ha hF
  have hFamilyNondegAux : ∀ {a : σ → ℕ → ℝ → ℝ≥0}, (∀ α, ZeroEstimates.IsDecreasingProfile n (a α)) → ∀ {F : SampleDomain → σ → ZMod (p ^ n)}, Uniform2 F →
      InFixedPolar (ZeroEstimates.Cone.coneSum2 S n a F) := fun ha F hF => (ZeroEstimates.Cone.cone_sum_equivariant_polar S ha).outputNode F hF
  have hFixedT : Invariant2 T (h T) := fun g hg => by rw [hh g T hTNondegenerate, hg]
  have hFixedTZero : Invariant2 T (0 : W.M.F) := fun g _ => action_zero g
  have hFixedScaledPartition : Invariant2 Δ (K • partitionValue W Δ) := fixed_by_stabilizer_smul3 (partitionElement_fixedByStabilizer hΔ.1) K
  have hPolarScaledPartition : InFixedPolar (K • partitionValue W Δ) := (polar_partitionElement hΔ.1).smul K
  have hFixedDeltaMinBox : Invariant2 Δ (ZeroEstimates.Cone.coneSum2 S n (fun α i μ => min (ξ₁ α i μ) (ξ₂ α i μ)) Δ ⊞₂ K • partitionValue W Δ) :=
    fixed_by_stabilizer_box2 (hFamilyNondegAux2 hMin hΔ) hFixedScaledPartition
  have hPartitionPolar := ProfileFixedPolar.profile_box_partition_in_fixed_polar S hW hMin K hΔ
  have hEDeltaCompare := ProfileMaxMinIdentity.profile_box_max_min_identity S hW h₁ h₂ hK₁ hK₂ hc affine_height_linear_forms_le_add_const hMinLe5 u1
  have hSumDeltaCompare := ProfileMaxMinIdentity.profile_box_max_min_identity S hW h₁ h₂ hK₁ hK₂ hc affine_height_linear_forms_le_add_const hMinLe5 hSumDeltaNondeg
  beta_reduce at hSumDeltaCompare
  set scaledPartition := K • partitionValue W Δ with hLeAux3
  set z := ZeroEstimates.Cone.coneSum2 S n (fun α i μ => min (ξ₁ α i μ) (ξ₂ α i μ)) Δ ⊞₂ scaledPartition with hz
  set P₁ := ZeroEstimates.Cone.coneSum2 S n ξ₁ with hP₁
  set P₂ := ZeroEstimates.Cone.coneSum2 S n ξ₂ with hP₂
  set Pm := ZeroEstimates.Cone.coneSum2 S n fun α i μ => max (ξ₁ α i μ) (ξ₂ α i μ) with hPm
  set U : SampleDomain → σ → ZMod (p ^ n) := fun ω => E ω + T ω with hU
  set V : SampleDomain → σ → ZMod (p ^ n) := fun ω => E ω + T ω - Δ ω with hV
  set E' : SampleDomain → σ → ZMod (p ^ n) := fun ω => E ω - Δ ω with hRenamed
  have hFixedPmU : Invariant2 (pair2 E T) (Pm U) := fixed_by_stabilizer_of_determined_by4 (hFamilyNondegAux2 hmax hSumNondegenerate) (determined_by_pair_of_binary_map fun a b => a + b)
  have hFixedPmE : Invariant2 (pair2 E T) (Pm E) := fixed_by_stabilizer_of_determined_by4 (hFamilyNondegAux2 hmax hENondegenerate) (Locality.fst_factors_through_pair E T)
  have hFixedHTPair : Invariant2 (pair2 E T) (h T) := fixed_by_stabilizer_of_determined_by4 hFixedT (Locality.snd_factors_through_pair E T)
  have hBoxDistAssoc := dist_box_and_assoc_of_indep hDeltaSpec hPartitionPolar hFixedDeltaMinBox (fixed_by_stabilizer_box2 hFixedPmU hFixedHTPair) (fixed_by_stabilizer_box2 hFixedPmE hFixedHTPair)
  have hDistPmU := dist_box_and_assoc_of_indep hDeltaSpec hPartitionPolar hFixedDeltaMinBox hFixedPmU hFixedHTPair
  have splitCoordEquiv := dist_box_and_assoc_of_indep hDeltaSpec hPartitionPolar hFixedDeltaMinBox hFixedPmE hFixedHTPair
  have hIndepEDelta : Indep E Δ := (nondegenerate_pair_iff.1 u1).2.2
  have hIndepUDelta : Indep U Δ := (nondegenerate_pair_iff.1 hSumDeltaNondeg).2.2
  have hIndepEDeltaT : Indep (pair2 E Δ) T := (nondegenerate_pair_iff.1 hEDeltaTNondeg).2.2
  have hIndepUDeltaT : Indep (pair2 U Δ) T := (nondegenerate_pair_iff.1 hSumDeltaTNondeg).2.2
  have hIndepECopy : Indep E E' := (nondegenerate_pair_iff.1 hEDiffNondeg).2.2
  have hIndepUV : Indep U V := (nondegenerate_pair_iff.1 hSumSumDiffNondeg).2.2
  have hVDeterminedByUDelta : determinedBy V (pair2 U Δ) := determined_by_pair_of_binary_map fun u d => u - d
  have hEPrimeDetermined : determinedBy E' (pair2 E Δ) := determined_by_pair_of_binary_map fun u d => u - d
  have hFixedUDeltaBox : Invariant2 (pair2 U Δ) (P₁ U ⊞₂ P₂ V) :=
    fixed_by_stabilizer_box2 (fixed_by_stabilizer_of_determined_by4 (hFamilyNondegAux2 h₁ hSumNondegenerate) (Locality.fst_factors_through_pair U Δ)) (fixed_by_stabilizer_of_determined_by4 (hFamilyNondegAux2 h₂ hSumSubDeltaNondeg) hVDeterminedByUDelta)
  have hFixedEDeltaBox : Invariant2 (pair2 E Δ) (P₁ E ⊞₂ P₂ E') :=
    fixed_by_stabilizer_box2 (fixed_by_stabilizer_of_determined_by4 (hFamilyNondegAux2 h₁ hENondegenerate) (Locality.fst_factors_through_pair E Δ)) (fixed_by_stabilizer_of_determined_by4 (hFamilyNondegAux2 h₂ hESubDeltaNondeg) hEPrimeDetermined)
  have hPolarUV : InFixedPolar (P₁ U ⊞₂ P₂ V) := (invariantPart_and_polar_box_of_indep hIndepUV (hFamilyNondegAux h₁ hSumNondegenerate) (hFamilyNondegAux2 h₁ hSumNondegenerate) (hFamilyNondegAux2 h₂ hSumSubDeltaNondeg)).2 (hFamilyNondegAux h₂ hSumSubDeltaNondeg)
  have hPolarEEPrime : InFixedPolar (P₁ E ⊞₂ P₂ E') := (invariantPart_and_polar_box_of_indep hIndepECopy (hFamilyNondegAux h₁ hENondegenerate) (hFamilyNondegAux2 h₁ hENondegenerate) (hFamilyNondegAux2 h₂ hESubDeltaNondeg)).2 (hFamilyNondegAux h₂ hESubDeltaNondeg)
  have hPolarUVExt : InFixedPolar ((P₁ U ⊞₂ P₂ V) ⊞₂ scaledPartition) := by
    rw [hSumDeltaCompare]; exact (invariantPart_and_polar_box_of_indep hIndepUDelta (hFamilyNondegAux hmax hSumNondegenerate) (hFamilyNondegAux2 hmax hSumNondegenerate) hFixedDeltaMinBox).2 hPartitionPolar
  have hPolarEEPrimeExt : InFixedPolar ((P₁ E ⊞₂ P₂ E') ⊞₂ scaledPartition) := by
    rw [hEDeltaCompare]; exact (invariantPart_and_polar_box_of_indep hIndepEDelta (hFamilyNondegAux hmax hENondegenerate) (hFamilyNondegAux2 hmax hENondegenerate) hFixedDeltaMinBox).2 hPartitionPolar
  have hProductUV := (indep_product_formulas hIndepUDeltaT hPolarUV hPolarScaledPartition hPolarUVExt hFixedUDeltaBox (fixed_by_stabilizer_of_determined_by4 hFixedScaledPartition (Locality.snd_factors_through_pair U Δ)) hFixedT hFixedTZero).2.2
  have hProductEEPrime := (indep_product_formulas hIndepEDeltaT hPolarEEPrime hPolarScaledPartition hPolarEEPrimeExt hFixedEDeltaBox (fixed_by_stabilizer_of_determined_by4 hFixedScaledPartition (Locality.snd_factors_through_pair E Δ)) hFixedT hFixedTZero).2.2
  simp only [box_zero] at hProductUV hProductEEPrime
  have hIndepVPairET : Indep V (pair2 E T) := (nondegenerate_pair_iff.1 u4).2.2
  have hFixedPOneU : Invariant2 (pair2 E T) (P₁ U) := fixed_by_stabilizer_of_determined_by4 (hFamilyNondegAux2 h₁ hSumNondegenerate) (determined_by_pair_of_binary_map fun a b => a + b)
  have hFixedPOneE : Invariant2 (pair2 E T) (P₁ E) := fixed_by_stabilizer_of_determined_by4 (hFamilyNondegAux2 h₁ hENondegenerate) (Locality.fst_factors_through_pair E T)
  have hDistBoxUV := dist_box_and_assoc_of_indep hIndepVPairET (hFamilyNondegAux h₂ hSumSubDeltaNondeg) (hFamilyNondegAux2 h₂ hSumSubDeltaNondeg) hFixedPOneU hFixedHTPair
  have hDistBoxEV := dist_box_and_assoc_of_indep hIndepVPairET (hFamilyNondegAux h₂ hSumSubDeltaNondeg) (hFamilyNondegAux2 h₂ hSumSubDeltaNondeg) hFixedPOneE hFixedHTPair
  have hBoxDistAssocV := dist_box_and_assoc_of_indep hIndepVPairET (hFamilyNondegAux h₂ hSumSubDeltaNondeg) (hFamilyNondegAux2 h₂ hSumSubDeltaNondeg) (fixed_by_stabilizer_box2 hFixedPOneU hFixedHTPair) (fixed_by_stabilizer_box2 hFixedPOneE hFixedHTPair)
  have hDistLeDeltaOne : dist ((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ V) ⊞₂ h T) ≤ δ₁ := by
    rw [box_comm (P₁ U), box_comm (P₁ E), ← hDistBoxUV.2, ← hDistBoxEV.2, hBoxDistAssocV.1]
    exact hl₁ E T hENondegenerate3
  have hIndepEPairCopyT : Indep E (pair2 E' T) := (nondegenerate_pair_iff.1 hEDiffTNondeg).2.2
  have hVDetermined : determinedBy V (pair2 E' T) := by
    intro ω ω' hw
    simp only [pair2, Prod.mk.injEq, hRenamed] at hw
    simp only [hV]
    calc E ω + T ω - Δ ω = (E ω - Δ ω) + T ω := by abel
      _ = (E ω' - Δ ω') + T ω' := by rw [hw.1, hw.2]
      _ = E ω' + T ω' - Δ ω' := by abel
  have hFixedPTwoV : Invariant2 (pair2 E' T) (P₂ V) := fixed_by_stabilizer_of_determined_by4 (hFamilyNondegAux2 h₂ hSumSubDeltaNondeg) hVDetermined
  have hFixedPTwoEPrime : Invariant2 (pair2 E' T) (P₂ E') := fixed_by_stabilizer_of_determined_by4 (hFamilyNondegAux2 h₂ hESubDeltaNondeg) (Locality.fst_factors_through_pair E' T)
  have hFixedHTPairPrime : Invariant2 (pair2 E' T) (h T) := fixed_by_stabilizer_of_determined_by4 hFixedT (Locality.snd_factors_through_pair E' T)
  have hDistBoxVE := dist_box_and_assoc_of_indep hIndepEPairCopyT (hFamilyNondegAux h₁ hENondegenerate) (hFamilyNondegAux2 h₁ hENondegenerate) hFixedPTwoV hFixedHTPairPrime
  have hDistBoxEPrimeE := dist_box_and_assoc_of_indep hIndepEPairCopyT (hFamilyNondegAux h₁ hENondegenerate) (hFamilyNondegAux2 h₁ hENondegenerate) hFixedPTwoEPrime hFixedHTPairPrime
  have hBoxDistAssocE := dist_box_and_assoc_of_indep hIndepEPairCopyT (hFamilyNondegAux h₁ hENondegenerate) (hFamilyNondegAux2 h₁ hENondegenerate) (fixed_by_stabilizer_box2 hFixedPTwoV hFixedHTPairPrime) (fixed_by_stabilizer_box2 hFixedPTwoEPrime hFixedHTPairPrime)
  have hDistLeDeltaTwo : dist ((P₁ E ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ E') ⊞₂ h T) ≤ δ₂ := by
    rw [← hDistBoxVE.2, ← hDistBoxEPrimeE.2, hBoxDistAssocE.1]
    have h5 := hl₂ E' T hDiffTNondeg
    have hCopyAddTEqV : (fun ω => E' ω + T ω) = V := by
      funext ω; simp only [hV, hRenamed]; abel
    rw [hCopyAddTEqV] at h5
    exact h5
  calc dist (Pm U ⊞₂ h T) (Pm E ⊞₂ h T)
      = dist (z ⊞₂ (Pm U ⊞₂ h T)) (z ⊞₂ (Pm E ⊞₂ h T)) := hBoxDistAssoc.1.symm
    _ = dist (((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ⊞₂ scaledPartition) (((P₁ E ⊞₂ P₂ E') ⊞₂ h T) ⊞₂ scaledPartition) := by
        rw [hDistPmU.2, splitCoordEquiv.2, box_comm z (Pm U), box_comm z (Pm E), ← hSumDeltaCompare, ← hEDeltaCompare, hProductUV, hProductEEPrime]
    _ ≤ dist ((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ E') ⊞₂ h T) + dist scaledPartition scaledPartition :=
        MetricCone.MetricCone2.dist_box_eq_of_compatible _ _ _ _
    _ = dist ((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ E') ⊞₂ h T) := by rw [dist_self, add_zero]
    _ ≤ dist ((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ V) ⊞₂ h T) +
          dist ((P₁ E ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ E') ⊞₂ h T) := dist_triangle _ _ _
    _ ≤ δ₁ + δ₂ := add_le_add hDistLeDeltaOne hDistLeDeltaTwo

end ZetaTheory.IsSaturated2
