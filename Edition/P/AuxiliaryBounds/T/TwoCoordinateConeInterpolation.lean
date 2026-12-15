/- Reading edition
Separates two coordinates from a cone sum and derives an interpolation identity at
infinity by transferring weight between their profiles and swapping the coordinates.
-/

module
public import P.AuxiliaryBounds.C.ConeFibreInterpolationTransfer
public import P.AuxiliaryBounds.T.TowerConstantsAndTransferSites
import P.AuxiliaryBounds.S.ShearPairShiftedSteps
import P.AuxiliaryBounds.P.PrimeShiftInvarianceAndBranchPoints
import P.PrimeCoordinates.R.RenamingGroupFixedProjection
import P.AuxiliaryBounds.I.ImportedPlaneHeightOrderTransfer
import P.Auxiliary.F.FiniteBoxSumsAndGramPairings

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.TwoCoordinateInterpolation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.Cone.SaturatedFiltration

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : SampleDomain → σ → ZMod (p ^ n)}

omit [W.IsDense] in
theorem layered_digit_sum_eq_cut_out (a : ℕ → ℝ → ℝ≥0) (E : SampleDomain → ZMod (p ^ n)) :
    layeredDigitSum S n a E = layeredDigitSum S n (fun m => ZeroEstimates.cut2 p (a m)) E := by
  have h : ∀ m, ZeroEstimates.cut2 p (a m - a (m + 1)) = ZeroEstimates.cut2 p (ZeroEstimates.cut2 p (a m) - ZeroEstimates.cut2 p (a (m + 1))) := by
    intro m
    funext μ
    simp only [ZeroEstimates.cut2, Set.indicator, Pi.sub_apply]
    split_ifs <;> simp
  unfold layeredDigitSum
  congr 1
  funext m
  rw [h m]

omit [Fact p.Prime] in
theorem cut_out_idempotent (f : ℝ → ℝ≥0) : ZeroEstimates.cut2 p (ZeroEstimates.cut2 p f) = ZeroEstimates.cut2 p f := by
  funext μ
  simp only [ZeroEstimates.cut2, Set.indicator]
  split_ifs <;> rfl

abbrev RemainingIndices (α γ : σ) : Type := {β : σ // β ≠ α ∧ β ≠ γ}

theorem cone_sum_split_pair (hA : ∀ β, IsDecreasingProfile n (A β)) {α γ : σ} (hαγ : α ≠ γ) {G : SampleDomain → σ → ZMod (p ^ n)}
    (hG : Uniform2 G) :
    coneSum2 S n A G = (layeredDigitSum S n (A α) (fun ω => G ω α) ⊞₂ layeredDigitSum S n (A γ) (fun ω => G ω γ)) ⊞₂
      coneSum2 S n (fun β : RemainingIndices α γ => A β) (fun ω β => G ω β) := by
  obtain ⟨ℒ, hLSpec, hmem, -, -⟩ := S.exists_flat_subcone_orthogonal_cones (E := fun β ω => G ω β) hG
  have hu : ∀ β, layeredDigitSum S n (A β) (fun ω => G ω β) ∈ ℒ := fun β => hmem β _ (layered_digit_sum_mem_cone S (hA β))
  have huniv : (Finset.univ : Finset σ) =
      insert α (insert γ (Finset.univ.map (Function.Embedding.subtype _ : RemainingIndices α γ ↪ σ))) := by
    ext β
    by_cases h1 : β = α
    · simp [h1]
    by_cases h2 : β = γ
    · simp [h2]
    · simp [h1, h2]
  have hGammaNotMem : γ ∉ Finset.univ.map (Function.Embedding.subtype _ : RemainingIndices α γ ↪ σ) := by simp
  have hnα : α ∉ insert γ (Finset.univ.map (Function.Embedding.subtype _ : RemainingIndices α γ ↪ σ)) := by
    simp [hαγ]
  simp only [coneSum2]
  rw [huniv, finset_box_sum_insert_of_flat hLSpec hnα (fun i _ => hu i), finset_box_sum_insert_of_flat hLSpec hGammaNotMem (fun i _ => hu i),
    hLSpec.cone_sum_map _ (fun i _ => hu _), ← hLSpec.box_assoc2 (hu α) (hu γ) (hLSpec.finsetBoxSum_mem fun i _ => hu _)]
  rfl

omit [W.IsDense] in
theorem nondegenerate_remaining_and_pair (hF : Uniform2 F) {α γ : σ} (hαγ : α ≠ γ) :
    Uniform2 (pair2 (fun ω (β : RemainingIndices α γ) => F ω β) (pair2 (fun ω => F ω α) (fun ω => F ω γ))) := by
  let f : (σ → ZMod (p ^ n)) →+ (RemainingIndices α γ → ZMod (p ^ n)) × (ZMod (p ^ n) × ZMod (p ^ n)) :=
    { toFun := fun g => (fun β => g β, (g α, g γ)), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hs : Function.Surjective f := by
    rintro ⟨r, x, y⟩
    refine ⟨fun β => if h : β = α then x else if h' : β = γ then y else r ⟨β, h, h'⟩, ?_⟩
    refine Prod.ext (funext fun β => ?_) (Prod.ext ?_ ?_)
    · simp [f, β.2.1, β.2.2]
    · simp [f]
    · simp [f, hαγ.symm]
  exact hF.comp (uniform_fibers_surjective_add_hom f hs)

omit [W.IsDense] in
theorem nondegenerate_coordinate_shear (hF : Uniform2 F) {α γ : σ} (hαγ : α ≠ γ) (c : ZMod (p ^ n)) :
    Uniform2 fun ω => Function.update (F ω) α (F ω α + c * F ω γ) := by
  let e : (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) :=
    { toFun := fun g => Function.update g α (g α + c * g γ)
      invFun := fun g => Function.update g α (g α - c * g γ)
      left_inv := fun g => by
        funext β
        by_cases h : β = α
        · rw [h]; simp [Function.update_of_ne hαγ.symm]
        · simp [Function.update_of_ne h]
      right_inv := fun g => by
        funext β
        by_cases h : β = α
        · rw [h]; simp [Function.update_of_ne hαγ.symm]
        · simp [Function.update_of_ne h] }
  exact Locality.nondegenerate_comp_equiv hF e

omit [W.IsDense] in
theorem nondegenerate_coordinate_swap (hF : Uniform2 F) (α γ : σ) : Uniform2 fun ω β => F ω (Equiv.swap α γ β) := by
  let e : (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) :=
    { toFun := fun g β => g (Equiv.swap α γ β)
      invFun := fun g β => g (Equiv.swap α γ β)
      left_inv := fun g => by funext β; simp
      right_inv := fun g => by funext β; simp }
  exact Locality.nondegenerate_comp_equiv hF e

omit [W.IsDense] in
theorem indep_pair_remaining_and_external {Δ : Type} {Z : SampleDomain → Δ} (hF : Uniform2 F) (hDataZ : Indep F Z) {α γ : σ} (hαγ : α ≠ γ) :
    Indep (pair2 (fun ω => F ω α) (fun ω => F ω γ)) (pair2 Z (fun ω (β : RemainingIndices α γ) => F ω β)) := by
  have h' := (nondegenerate_pair_iff.1 (nondegenerate_remaining_and_pair hF hαγ)).2.2
  have h : Indep Z (pair2 (fun ω (β : RemainingIndices α γ) => F ω β) (pair2 (fun ω => F ω α) (fun ω => F ω γ))) :=
    hDataZ.symm.mono (fun _ _ e => e) (fun ω ω' e => by simp only [pair2, e])
  exact (Indep.box_assoc2 h h').1.symm

theorem cone_sum_projective_update {B : σ → ℕ → ℝ → ℝ≥0} (hB : ∀ β, IsDecreasingProfile n (B β)) (hF : Uniform2 F) {α γ : σ}
    (hαγ : α ≠ γ) (v : ZMod p) :
    coneSum2 S n B (fun ω => Function.update (F ω) α
      (projectiveForm (fun ω' => F ω' α) (fun ω' => F ω' γ) (v : OnePoint (ZMod p)) ω)) =
      pairedCone S n (B α) (B γ) (fun ω => F ω α) (fun ω => F ω γ) v ⊞₂
        coneSum2 S n (fun β : RemainingIndices α γ => B β) fun ω β => F ω β := by
  have hl : ∀ ω, projectiveForm (fun ω' => F ω' α) (fun ω' => F ω' γ) (v : OnePoint (ZMod p)) ω =
      F ω α + ((v.val : ℕ) : ZMod (p ^ n)) * F ω γ := fun ω => rfl
  simp only [hl]
  rw [cone_sum_split_pair S hB hαγ (nondegenerate_coordinate_shear hF hαγ ((v.val : ℕ) : ZMod (p ^ n)))]
  simp only [Function.update_self, Function.update_of_ne hαγ.symm]
  have hr : (fun ω (β : RemainingIndices α γ) =>
      Function.update (F ω) α (F ω α + ((v.val : ℕ) : ZMod (p ^ n)) * F ω γ) β) =
      fun ω (β : RemainingIndices α γ) => F ω β := by
    funext ω β
    exact Function.update_of_ne β.2.1 _ _
  rw [hr]
  rfl

theorem cone_sum_swap_eq_infty_add_remaining {B : σ → ℕ → ℝ → ℝ≥0} (hB : ∀ β, IsDecreasingProfile n (B β)) (hF : Uniform2 F) {α γ : σ}
    (hαγ : α ≠ γ) :
    coneSum2 S n B (fun ω β => F ω (Equiv.swap α γ β)) =
      pairedCone S n (B α) (B γ) (fun ω => F ω α) (fun ω => F ω γ) OnePoint.infty ⊞₂
        coneSum2 S n (fun β : RemainingIndices α γ => B β) fun ω β => F ω β := by
  rw [cone_sum_split_pair S hB hαγ (nondegenerate_coordinate_swap hF α γ)]
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hr : (fun ω (β : RemainingIndices α γ) => F ω (Equiv.swap α γ β)) = fun ω (β : RemainingIndices α γ) => F ω β := by
    funext ω β
    rw [Equiv.swap_apply_of_ne_of_ne β.2.1 β.2.2]
  rw [hr]
  rfl

omit [W.IsDense] in
theorem cone_sum_update_pair_eq_cut_out {α γ : σ} (hαγ : α ≠ γ) (a' c' : ℕ → ℝ → ℝ≥0) (G : SampleDomain → σ → ZMod (p ^ n)) :
    coneSum2 S n (Function.update (Function.update A α a') γ c') G =
      coneSum2 S n (Function.update (Function.update A α (fun m => ZeroEstimates.cut2 p (a' m))) γ
        (fun m => ZeroEstimates.cut2 p (c' m))) G := by
  unfold coneSum2
  congr 1
  funext β
  rw [layered_digit_sum_eq_cut_out S, layered_digit_sum_eq_cut_out S (Function.update (Function.update A α _) γ _ β)]
  congr 1
  funext m
  by_cases h2 : β = γ
  · rw [h2]
    simp [cut_out_idempotent]
  by_cases h1 : β = α
  · rw [h1]
    simp [Function.update_of_ne hαγ, cut_out_idempotent]
  · simp [Function.update_of_ne h1, Function.update_of_ne h2]

theorem fibre_interp_infty_transfer_swap (hW : StandardWindowConventions) (hA : ∀ β, IsDecreasingProfile n (A β)) {α γ : σ} (hαγ : α ≠ γ)
    (hac : ∀ i, ∀ μ ∈ admissibleInterval p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ admissibleInterval p, A α m μ = A γ m μ ∨
      (2 * μ / N.card ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ))
    (hN : ∀ v ∈ N, v ≠ OnePoint.infty) (hF : Uniform2 F) {Δ : Type} {Z : SampleDomain → Δ} (hDataZ : Indep F Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, Invariant2 Z (y v)) :
    fibreInterp p N (fun v => coneSum2 S n A (fun ω => Function.update (F ω) α
        (projectiveForm (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y v) OnePoint.infty =
      (N.card : ℝ≥0) • coneSum2 S n (Function.update (Function.update A α (A α - transferAmount N.card (A α) (A γ))) γ
        (A γ + transferAmount N.card (A α) (A γ))) (fun ω β => F ω (Equiv.swap α γ β)) ⊞₂
        fibreInterp p N y OnePoint.infty := by
  have hu := nondegenerate_remaining_and_pair hF hαγ
  have hE : Uniform2 (pair2 (fun ω => F ω α) (fun ω => F ω γ)) := Locality.nondegenerate_snd_of_pair hu
  have hNondegRestrictedF : Uniform2 fun ω (β : RemainingIndices α γ) => F ω β := Locality.nondegenerate_fst_of_pair hu
  have hind := indep_pair_remaining_and_external hF hDataZ hαγ
  have hIndepRestrictedFZ : Indep (fun ω (β : RemainingIndices α γ) => F ω β) Z :=
    hDataZ.mono (fun ω ω' e => by simp only [e]) (fun _ _ e => e)
  have hRestrictedA : ∀ β : RemainingIndices α γ, IsDecreasingProfile n (A β) := fun β => hA β
  have hRestrictedInFixedPolar : InFixedPolar (coneSum2 S n (fun β : RemainingIndices α γ => A β) fun ω β => F ω β) := (cone_sum_equivariant_polar S hRestrictedA).outputNode _ hNondegRestrictedF
  have hRestrictedFixed : Invariant2 (fun ω (β : RemainingIndices α γ) => F ω β) (coneSum2 S n (fun β : RemainingIndices α γ => A β) fun ω β => F ω β) :=
    cone_sum_fixed_by_stabilizer S hRestrictedA hNondegRestrictedF
  have hFixedMono := hRestrictedFixed.mono (Locality.snd_factors_through_pair Z (fun ω (β : RemainingIndices α γ) => F ω β))
  have hyf : ∀ v ∈ N, Invariant2 (pair2 Z fun ω (β : RemainingIndices α γ) => F ω β) (y v) :=
    fun v hWitness => (hy v hWitness).mono (Locality.fst_factors_through_pair _ _)
  obtain ⟨ha', hc', -⟩ := constant_mix_shifted_admissible hW (hA α) (hA γ) hac hk hd
  have hL : ∀ v ∈ N, coneSum2 S n A (fun ω => Function.update (F ω) α
      (projectiveForm (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y v =
      pairedCone S n (A α) (A γ) (fun ω => F ω α) (fun ω => F ω γ) v ⊞₂
        ((coneSum2 S n (fun β : RemainingIndices α γ => A β) fun ω β => F ω β) ⊞₂ y v) := by
    intro v hWitness
    induction v using OnePoint.rec with
    | infty => exact absurd rfl (hN _ hWitness)
    | coe v =>
      rw [cone_sum_projective_update S hA hF hαγ v]
      obtain ⟨hFinitePointPolar, hFinitePointFixed⟩ := shiftedStep_polar_and_fixed S (hA α) (hA γ) hE (v : OnePoint (ZMod p))
      exact (dist_box_and_assoc_of_indep hind hFinitePointPolar hFinitePointFixed hFixedMono (hyf _ hWitness)).2.symm
  have hc := fibreInterp_pairedCone_add_fixed S hW (hA α) (hA γ) hac hk hd hE hind
    (y := fun v => (coneSum2 S n (fun β : RemainingIndices α γ => A β) fun ω β => F ω β) ⊞₂ y v)
    (fun v hWitness => EventMeasure.fixed_box hFixedMono (hyf v hWitness)) OnePoint.infty
  rw [ImportedGap.projective_op_congr N _ hL, hc, fibre_interp_independent_shift N hIndepRestrictedFZ hRestrictedInFixedPolar hRestrictedFixed hy]
  have hX' : pairedCone S n (A α - transferAmount N.card (A α) (A γ)) (A γ + transferAmount N.card (A α) (A γ))
      (fun ω => F ω α) (fun ω => F ω γ) OnePoint.infty =
      pairedCone S n (fun m => ZeroEstimates.cut2 p (A α m - transferAmount N.card (A α) (A γ) m))
        (fun m => ZeroEstimates.cut2 p (A γ m + transferAmount N.card (A α) (A γ) m))
        (fun ω => F ω α) (fun ω => F ω γ) OnePoint.infty := by
    unfold pairedCone component2
    rw [layered_digit_sum_eq_cut_out S (A α - _), layered_digit_sum_eq_cut_out S (A γ + _)]
    rfl
  obtain ⟨hInfinityPolar, hInfinityFixed⟩ := shiftedStep_polar_and_fixed S ha' hc' hE OnePoint.infty
  rw [hX', (dist_box_and_assoc_of_indep hind (hInfinityPolar.smul _) (EventMeasure.fixed_smul hInfinityFixed _) (EventMeasure.fixed_smul hFixedMono _)
    (ProjectiveAction.fixedByStabilizer_interp hyf _)).2, ← smul_box, cone_sum_update_pair_eq_cut_out S hαγ]
  have hB : ∀ β, IsDecreasingProfile n (Function.update (Function.update A α
      (fun m => ZeroEstimates.cut2 p ((A α - transferAmount N.card (A α) (A γ)) m))) γ
      (fun m => ZeroEstimates.cut2 p ((A γ + transferAmount N.card (A α) (A γ)) m)) β) := by
    intro β
    by_cases h2 : β = γ
    · rw [h2]
      simpa using hc'
    by_cases h1 : β = α
    · rw [h1]
      simpa [Function.update_of_ne hαγ] using ha'
    · simpa [Function.update_of_ne h1, Function.update_of_ne h2] using hA β
  rw [cone_sum_swap_eq_infty_add_remaining S hB hF hαγ]
  simp only [Function.update_self, Function.update_of_ne hαγ]
  congr 3
  congr 1
  funext β
  simp [Function.update_of_ne β.2.1, Function.update_of_ne β.2.2]

end ZeroEstimates.Cone.TwoCoordinateInterpolation
