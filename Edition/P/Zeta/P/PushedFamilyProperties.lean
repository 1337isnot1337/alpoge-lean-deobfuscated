/- Reading edition
Establishes that the pushed graded family evaluates as a projection of shifted data plus a
weighted prefix part, and inherits controlled approximation, asymptotic monotonicity, Witt
inputs and unselected-factor bounds.
-/

module

public import P.Zeta.P.PushedGradedFamilyConstruction
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.P.PairedFamilyApproximation
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections
public import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates
public import P.Auxiliary.J.JointMeasureTranslationAndIndicators
public import P.Auxiliary.F.FiniteRangeFiltrationIntegrals
public import P.ZeroEstimates.P.PredictionErrorAndPartitionDistance
public import P.ZeroEstimates.C.CenteredFiltrationsAndAdjustedCostBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

namespace PushedFamilyProperties

section Vars

variable {Γ₁ Γ₂ : Type}

theorem loc_of_factors_through {Z : SampleDomain → Γ₁} {Z' : SampleDomain → Γ₂} (h : Loc Z) (h' : determinedBy Z' Z) : Loc Z' := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun x y hxy => h' x y (hI hxy)⟩

theorem loc_pair {Z : SampleDomain → Γ₁} {Z' : SampleDomain → Γ₂} (h : Loc Z) (h' : Loc Z') : Loc (pair2 Z Z') := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, hJSpec⟩ := h'
  refine ⟨I ∪ J, fun x y hxy => ?_⟩
  have h1 : Z x = Z y := hI fun i hi => hxy i (by rw [Finset.coe_union]; exact Or.inl hi)
  have h2 : Z' x = Z' y := hJSpec fun i hi => hxy i (by rw [Finset.coe_union]; exact Or.inr hi)
  show (Z x, Z' x) = (Z y, Z' y)
  rw [h1, h2]

theorem probability_mono5 {P P' : SampleDomain → Prop} (h : ∀ o, P o → P' o) : prob P ≤ prob P' :=
  measureReal_mono (fun o ho => h o ho) (measure_ne_top _ _)

end Vars

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

def chart2 (v : IntegralProjectivePoint) : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) where
  toFun p := (p.1, addLift p.2 (transformRows v (lift p.1)))
  invFun p := (p.1, addLift p.2 (-transformRows v (lift p.1)))
  left_inv p := Prod.ext rfl (funext fun α => by simp [addLift])
  right_inv p := Prod.ext rfl (funext fun α => by simp [addLift])

theorem nondegenerate_pair_shift (v : IntegralProjectivePoint) {X : SampleDomain → ∀ α, ZMod (q' α)} {U : SampleDomain → ∀ α, ZMod (q α)} (h : Uniform2 (pair2 X U)) :
    Uniform2 (pair2 X fun o => addLift (U o) (transformRows v (lift (X o)))) :=
  Locality.nondegenerate_comp_equiv h (chart2 v)

theorem nondegenerate_pair_neg_shift (v : IntegralProjectivePoint) {X : SampleDomain → ∀ α, ZMod (q' α)} {A : SampleDomain → ∀ α, ZMod (q α)}
    (h : Uniform2 (pair2 X A)) : Uniform2 (pair2 X fun o => addLift (A o) (-transformRows v (lift (X o)))) :=
  Locality.nondegenerate_comp_equiv h (chart2 v).symm

def prefixWeightedPart (ρ₀ : ℝ≥0) (U : SampleDomain → ∀ α, ZMod (q α)) : w.A.M.F :=
  coneSum (Finset.range r) (fun i => partitionValue w.A.toEquivariantModel fun o => prefixRestrict i (U o)) ⊞₂
    ρ₀ • partitionValue w.A.toEquivariantModel U

theorem prefixWeightedPart_fixed (ρ₀ : ℝ≥0) {U : SampleDomain → ∀ α, ZMod (q α)} (hU : Loc U) : Invariant2 U (prefixWeightedPart (w := w) ρ₀ U) := by
  refine EquivariantPartitions.fixed_box ?_ (EquivariantPartitions.fixed_smul (partitionElement_fixedByStabilizer hU) ρ₀)
  exact IsBoxCone.coneSum (stabilizer_fixed_closed_subcone U).1 fun i _ =>
    Invariant2.mono (partitionElement_fixedByStabilizer (loc_of_factors_through hU fun _ _ h => congrArg (prefixRestrict i) h)) fun _ _ h => congrArg (prefixRestrict i) h

theorem prefixWeightedPart_mean_zero (ρ₀ : ℝ≥0) {U : SampleDomain → ∀ α, ZMod (q α)} (hU : Loc U) : (prefixWeightedPart (w := w) ρ₀ U).mean2 = 0 := by
  unfold prefixWeightedPart
  rw [Filtration2.degree_box, Filtration2.degree_smul, TransferCertificate.partitionElement_firstMoment_zero _ hU, mul_zero, add_zero, ZeroEstimates.firstMoment_finsetBoxSum]
  exact Finset.sum_eq_zero fun i _ =>
    TransferCertificate.partitionElement_firstMoment_zero _ (loc_of_factors_through hU fun _ _ h => congrArg (prefixRestrict i) h)

theorem dist_partition_maps_le {T : Type} (π : (∀ α, ZMod (q α)) → T) {U U' : SampleDomain → ∀ α, ZMod (q α)} (hU : Loc U)
    (hU' : Loc U') {τ S : ℝ} (hτ : 0 ≤ τ) (h : prob (fun o => U o ≠ U' o) ≤ τ)
    (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    dist (partitionValue w.A.toEquivariantModel fun o => π (U o)) (partitionValue w.A.toEquivariantModel fun o => π (U' o)) ≤ 2 * hKBound6 τ S := by
  classical
  have hl : ∀ {V : SampleDomain → ∀ α, ZMod (q α)}, Loc V → Loc fun o => π (V o) := fun hV =>
    loc_of_factors_through hV fun _ _ h => congrArg π h
  have hp : ∀ {V V' : SampleDomain → ∀ α, ZMod (q α)}, prob (fun o => V o ≠ V' o) ≤ τ →
      prob (fun o => π (V o) ≠ id (π (V' o))) ≤ τ := fun hV =>
    (probability_mono5 fun o ho he => ho (by rw [he]; rfl)).trans hV
  have h' : prob (fun o => U' o ≠ U o) ≤ τ :=
    (probability_mono5 fun o ho he => ho he.symm).trans h
  have hc : Real.log ((Finset.univ.image π).card : ℝ) ≤ S := by
    have h1 : ((Finset.univ.image π).card : ℝ) ≤ ∏ α, (q α : ℝ) := by
      have := Finset.card_image_le (s := Finset.univ) (f := π)
      rw [Finset.card_univ, Fintype.card_pi] at this
      simp only [ZMod.card] at this
      exact_mod_cast this
    have h0 : (0 : ℝ) < (Finset.univ.image π).card := by
      exact_mod_cast Finset.card_pos.mpr (Finset.univ_nonempty.image π)
    exact (Real.log_le_log h0 h1).trans hS
  exact ZeroEstimates.dist_partition_le_of_mutual_approx w.A.toEquivariantModel (hl hU) (hl hU') id id (Finset.univ.image π)
    (Finset.univ.image π) (fun o => Finset.mem_image_of_mem π (Finset.mem_univ _))
    (fun o => Finset.mem_image_of_mem π (Finset.mem_univ _)) hτ (hp h) (hp h') hc hc

theorem dist_prefixWeightedPart_le (ρ₀ : ℝ≥0) {U U' : SampleDomain → ∀ α, ZMod (q α)} (hU : Loc U) (hU' : Loc U') {τ S : ℝ}
    (hτ : 0 ≤ τ) (h : prob (fun o => U o ≠ U' o) ≤ τ) (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    dist (prefixWeightedPart (w := w) ρ₀ U) (prefixWeightedPart ρ₀ U') ≤ 2 * ((r : ℝ) + ρ₀) * hKBound6 τ S := by
  have hDistSeq : ∀ i : ℕ, dist (partitionValue w.A.toEquivariantModel fun o => prefixRestrict i (U o))
      (partitionValue w.A.toEquivariantModel fun o => prefixRestrict i (U' o)) ≤ 2 * hKBound6 τ S := fun i =>
    dist_partition_maps_le (prefixRestrict i) hU hU' hτ h hS
  have hDistLe : dist (partitionValue w.A.toEquivariantModel U) (partitionValue w.A.toEquivariantModel U') ≤ 2 * hKBound6 τ S :=
    dist_partition_maps_le id hU hU' hτ h hS
  unfold prefixWeightedPart
  calc _ ≤ dist (coneSum (Finset.range r) fun i => partitionValue w.A.toEquivariantModel fun o => prefixRestrict i (U o))
          (coneSum (Finset.range r) fun i => partitionValue w.A.toEquivariantModel fun o => prefixRestrict i (U' o)) +
        dist (ρ₀ • partitionValue w.A.toEquivariantModel U) (ρ₀ • partitionValue w.A.toEquivariantModel U') := MetricCone.dist_box_eq_of_compatible _ _ _ _
    _ ≤ ∑ i ∈ Finset.range r, dist (partitionValue w.A.toEquivariantModel fun o => prefixRestrict i (U o))
          (partitionValue w.A.toEquivariantModel fun o => prefixRestrict i (U' o)) +
        ρ₀ * dist (partitionValue w.A.toEquivariantModel U) (partitionValue w.A.toEquivariantModel U') :=
      add_le_add (dist_finset_box_sum_le_sum_dist _ _ _) (le_of_eq (MetricCone.dist_smul_smul _ _ _))
    _ ≤ ∑ _i ∈ Finset.range r, 2 * hKBound6 τ S + ρ₀ * (2 * hKBound6 τ S) :=
      add_le_add (Finset.sum_le_sum fun i _ => hDistSeq i) (mul_le_mul_of_nonneg_left hDistLe ρ₀.2)
    _ = 2 * ((r : ℝ) + ρ₀) * hKBound6 τ S := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

theorem pushedFamily_eval_eq (v : IntegralProjectivePoint) (ρ₀ : ℝ≥0) (Y : StructuralData w (∀ α, ZMod (q α))) {X : SampleDomain → ∀ α, ZMod (q' α)}
    {U : SampleDomain → ∀ α, ZMod (q α)} (h : Uniform2 (pair2 X U)) :
    (pushNodeFamily q' v ρ₀ Y).Y X = stabilizerProj X (Y.Y (fun o => addLift (U o) (transformRows v (lift (X o)))) ⊞₂ prefixWeightedPart ρ₀ U) :=
  TransferCertificate.push_apply_of_nondegenerate_pair (pairedFamily v ρ₀ Y) X U h

theorem pushedFamily_eval_eq_neg (v : IntegralProjectivePoint) (ρ₀ : ℝ≥0) (Y : StructuralData w (∀ α, ZMod (q α))) {X : SampleDomain → ∀ α, ZMod (q' α)}
    {A : SampleDomain → ∀ α, ZMod (q α)} (h : Uniform2 (pair2 X A)) :
    (pushNodeFamily q' v ρ₀ Y).Y X =
      stabilizerProj X (Y.Y A ⊞₂ prefixWeightedPart ρ₀ fun o => addLift (A o) (-transformRows v (lift (X o)))) := by
  rw [pushedFamily_eval_eq v ρ₀ Y (nondegenerate_pair_neg_shift v h)]
  have hb : (fun o => addLift (addLift (A o) (-transformRows v (lift (X o)))) (transformRows v (lift (X o)))) = A :=
    funext fun o => funext fun α => by simp [addLift]
  rw [hb]

end PushedFamilyProperties

open PushedFamilyProperties

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem controlledApprox_pushed (v : IntegralProjectivePoint) (ρ₀ : ℝ≥0) {Y Y' : StructuralData w (∀ α, ZMod (q α))} {e : ℝ} (h : ControlledApprox Y Y' e) :
    ControlledApprox (pushNodeFamily q' v ρ₀ Y) (pushNodeFamily q' v ρ₀ Y') e := by
  intro X hX
  obtain ⟨U, hU, hUX⟩ := exists_nondegenerate_indep (∀ α, ZMod (q α)) hX.1
  have hPairNondeg20 : Uniform2 (pair2 X U) := nondegenerate_pair_iff.mpr ⟨hX, hU, hUX.symm⟩
  have hA := Locality.nondegenerate_snd_of_pair (nondegenerate_pair_shift v hPairNondeg20)
  rw [pushedFamily_eval_eq v ρ₀ Y hPairNondeg20, pushedFamily_eval_eq v ρ₀ Y' hPairNondeg20]
  exact (EquivariantPartitions.dist_proj_le2 _ _ _).trans ((EquivariantPartitions.dist_box_le_left _ _ _).trans (h _ hA))

theorem asympMonotone_pushed (v : IntegralProjectivePoint) (ρ₀ : ℝ≥0) (Y : StructuralData w (∀ α, ZMod (q α))) {S : ℝ}
    (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    AsympMonotone (pushNodeFamily q' v ρ₀ Y) S (2 * (r + ρ₀)) 0 := by
  intro X X' hX hX' τ hTauProp _ hτ
  obtain ⟨A, hA, hAX⟩ := exists_nondegenerate_indep (∀ α, ZMod (q α)) (loc_pair hX.1 hX'.1)
  have hPairNondeg : Uniform2 (pair2 X A) := nondegenerate_pair_iff.mpr
    ⟨hX, hA, (hAX.mono (Locality.factors_through_self A) (Locality.fst_factors_through_pair X X')).symm⟩
  have hNondegXPrimeA : Uniform2 (pair2 X' A) := nondegenerate_pair_iff.mpr
    ⟨hX', hA, (hAX.mono (Locality.factors_through_self A) (Locality.snd_factors_through_pair X X')).symm⟩
  have hShiftCompat : ∀ Z : SampleDomain → ∀ α, ZMod (q' α),
      determinedBy (fun o => addLift (A o) (-transformRows v (lift (Z o)))) (pair2 A Z) := fun Z ω ω' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    simp only [h1, h2]
  have hloc : ∀ Z : SampleDomain → ∀ α, ZMod (q' α), Loc Z → Loc fun o => addLift (A o) (-transformRows v (lift (Z o))) :=
    fun Z hDataZ => loc_of_factors_through (loc_pair hA.1 hDataZ) (hShiftCompat Z)
  have hfix : ∀ Z : SampleDomain → ∀ α, ZMod (q' α), Loc Z →
      Invariant2 (pair2 A Z) (Y.Y A ⊞₂ prefixWeightedPart ρ₀ fun o => addLift (A o) (-transformRows v (lift (Z o)))) := fun Z hDataZ =>
    EquivariantPartitions.fixed_box (Invariant2.mono (Y.fix A hA) (Locality.fst_factors_through_pair A Z))
      (Invariant2.mono (prefixWeightedPart_fixed ρ₀ (hloc Z hDataZ)) (hShiftCompat Z))
  rw [pushedFamily_eval_eq_neg v ρ₀ Y hPairNondeg, pushedFamily_eval_eq_neg v ρ₀ Y hNondegXPrimeA,
    ← EquivariantPartitions.proj_eq_of_indep_factor hAX (Locality.fst_factors_through_pair X X') (hfix X hX.1),
    ← EquivariantPartitions.proj_eq_of_indep_factor hAX (Locality.snd_factors_through_pair X X') (hfix X' hX'.1)]
  have hDisagree : prob (fun o => addLift (A o) (-transformRows v (lift (X o))) ≠ addLift (A o) (-transformRows v (lift (X' o))))
      ≤ τ := (probability_mono5 fun o ho he => ho (by rw [he])).trans hτ
  have hd := dist_prefixWeightedPart_le (w := w) ρ₀ (hloc X hX.1) (hloc X' hX'.1) hTauProp hDisagree hS
  calc _ ≤ _ := EquivariantPartitions.dist_proj_le2 _ _ _
    _ ≤ _ := EquivariantPartitions.dist_box_le_right _ _ _
    _ ≤ 2 * ((r : ℝ) + ρ₀) * hKBound6 τ S := hd
    _ = 0 + 2 * ((r : ℝ) + ρ₀) * hKBound6 τ S := (zero_add _).symm

theorem wittInputs_pushed {S S₁ δ : ℝ} (hr : ApproxRegime S S₁ δ) (v : IntegralProjectivePoint) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ S₁)
    {σ : ℝ} (hσ : 1 ≤ σ) (hSigmaLeSOne : σ ≤ S₁) (hH : Real.log (∏ α, (q α : ℝ)) ≤ σ ^ 2)
    {Y : StructuralData w (∀ α, ZMod (q α))} {R D o : ℝ} (hR : R + 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) + r + 2 ≤ S₁)
    (hD : D + (r + 2) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9) (h : HasUniformPathApproximation Y R D o) :
    HasUniformPathApproximation (pushNodeFamily q' v ρ₀ Y) (R + 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) + r + 2)
      (D + (r + 2) * S₁ ^ 6 * Real.log S) (o + (2 * (r + ρ₀) + r + 3) * δ) := by
  have h0 : 0 ≤ S₁ ^ 6 * Real.log S :=
    mul_nonneg (pow_nonneg (by linarith [hr.hBase3]) 6) (Real.log_nonneg (by linarith [hr.hHundredLe7]))
  have hpre := PairedFamilyApproximation.paired_family_approx_bounds (q' := q') hr v ρ₀ hρ hσ hSigmaLeSOne hH (by linarith) (by linarith) h
  refine pathApprox_mono (pathApprox_push hr (by linarith) (by linarith) hpre) ?_ ?_ ?_
  · linarith [hr.hInvLeOne]
  · linarith
  · linarith

theorem unselectedFactor_pushed_le (v : IntegralProjectivePoint) (ρ₀ : ℝ≥0) (Y : StructuralData w (∀ α, ZMod (q α))) :
    familyNorm (pushNodeFamily q' v ρ₀ Y) ≤ familyNorm Y := by
  obtain ⟨X, -, -, hX, -⟩ := exists_disjoint_uniform_copy (∀ α, ZMod (q' α)) ∅
  obtain ⟨U, hU, hUX⟩ := exists_nondegenerate_indep (∀ α, ZMod (q α)) hX.1
  have hPairNondeg20 : Uniform2 (pair2 X U) := nondegenerate_pair_iff.mpr ⟨hX, hU, hUX.symm⟩
  have hA := Locality.nondegenerate_snd_of_pair (nondegenerate_pair_shift v hPairNondeg20)
  rw [TransferCertificate.unselectedFactor_eq_normFromZero _ X hX, TransferCertificate.unselectedFactor_eq_normFromZero Y _ hA, pushedFamily_eval_eq v ρ₀ Y hPairNondeg20]
  have hQ : stabilizerProj X (prefixWeightedPart (w := w) ρ₀ U) = 0 := by
    rw [stabilizer_proj_eq_fixed_of_indep hUX.symm (prefixWeightedPart_fixed ρ₀ hU.1)]
    have hm := ForwardStep.norm_global_proj_le_add_dist (A := w.A) (prefixWeightedPart ρ₀ U)
    rw [prefixWeightedPart_mean_zero ρ₀ hU.1, abs_zero] at hm
    exact MetricCone.normOf_eq_zero.mp (le_antisymm hm (MetricCone.normOf_nonneg _))
  calc norm2 (stabilizerProj X (Y.Y _ ⊞₂ prefixWeightedPart ρ₀ U)) = dist (stabilizerProj X (Y.Y _ ⊞₂ prefixWeightedPart ρ₀ U)) (stabilizerProj X (prefixWeightedPart ρ₀ U)) := by
        rw [hQ]; rfl
    _ ≤ dist (Y.Y _ ⊞₂ prefixWeightedPart ρ₀ U) (prefixWeightedPart ρ₀ U) := EquivariantPartitions.dist_proj_le2 _ _ _
    _ = norm2 (Y.Y _) := by rw [MetricCone.box_comm, dist_comm, MetricCone.dist_self_box]

end ZetaTheory.GradedFlag
