/- Reading edition
Shows layered digit sums ignore cut-off outside the window, splits multi-index sums along
a pair of coordinates, and rebalances profiles through pencil interpolation with a
matching norm identity.
-/

module
public import P.AuxiliaryBounds.C.ConeFibreInterpolationTransfer
public import P.AuxiliaryBounds.T.TowerConstantsAndTransferSites
public import P.AuxiliaryBounds.S.ShearPairShiftedSteps
public import P.AuxiliaryBounds.P.PrimeShiftInvarianceAndBranchPoints
public import P.PrimeCoordinates.R.RenamingGroupFixedProjection
public import P.AuxiliaryBounds.I.ImportedPlaneHeightOrderTransfer
public import P.Auxiliary.F.FiniteBoxSumsAndGramPairings

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}
variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : SampleDomain → σ → ZMod (p ^ n)}

omit [W.IsDense] in
theorem layeredDigitSum_cutOut (a : ℕ → ℝ → ℝ≥0) (E : SampleDomain → ZMod (p ^ n)) :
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
private theorem cutOut_idempotent (f : ℝ → ℝ≥0) : ZeroEstimates.cut2 p (ZeroEstimates.cut2 p f) = ZeroEstimates.cut2 p f := by
  funext μ
  simp only [ZeroEstimates.cut2, Set.indicator]
  split_ifs <;> rfl

private abbrev ComplementOfTwo (α γ : σ) : Type := {β : σ // β ≠ α ∧ β ≠ γ}

private theorem multiDigitSum_split_pair (hA : ∀ β, IsDecreasingProfile n (A β)) {α γ : σ} (hαγ : α ≠ γ) {G : SampleDomain → σ → ZMod (p ^ n)}
    (hG : Uniform2 G) :
    coneSum2 S n A G = (layeredDigitSum S n (A α) (fun ω => G ω α) ⊞₂ layeredDigitSum S n (A γ) (fun ω => G ω γ)) ⊞₂
      coneSum2 S n (fun β : ComplementOfTwo α γ => A β) (fun ω β => G ω β) := by
  obtain ⟨ℒ, hLSpec, hmem, -, -⟩ := S.exists_flat_subcone_orthogonal_cones (E := fun β ω => G ω β) hG
  have hu : ∀ β, layeredDigitSum S n (A β) (fun ω => G ω β) ∈ ℒ := fun β => hmem β _ (layered_digit_sum_mem_cone S (hA β))
  have huniv : (Finset.univ : Finset σ) =
      insert α (insert γ (Finset.univ.map (Function.Embedding.subtype _ : ComplementOfTwo α γ ↪ σ))) := by
    ext β
    by_cases h1 : β = α
    · simp [h1]
    by_cases h2 : β = γ
    · simp [h2]
    · simp [h1, h2]
  have hGammaNotMem : γ ∉ Finset.univ.map (Function.Embedding.subtype _ : ComplementOfTwo α γ ↪ σ) := by simp
  have hnα : α ∉ insert γ (Finset.univ.map (Function.Embedding.subtype _ : ComplementOfTwo α γ ↪ σ)) := by
    simp [hαγ]
  simp only [coneSum2]
  rw [huniv, finset_box_sum_insert_of_flat hLSpec hnα (fun i _ => hu i), finset_box_sum_insert_of_flat hLSpec hGammaNotMem (fun i _ => hu i),
    hLSpec.cone_sum_map _ (fun i _ => hu _), ← hLSpec.box_assoc2 (hu α) (hu γ) (hLSpec.finsetBoxSum_mem fun i _ => hu _)]
  rfl

omit [W.IsDense] in
private theorem nondegenerate_pair_complement_two_coords (hF : Uniform2 F) {α γ : σ} (hαγ : α ≠ γ) :
    Uniform2 (pair2 (fun ω (β : ComplementOfTwo α γ) => F ω β) (pair2 (fun ω => F ω α) (fun ω => F ω γ))) := by
  let f : (σ → ZMod (p ^ n)) →+ (ComplementOfTwo α γ → ZMod (p ^ n)) × (ZMod (p ^ n) × ZMod (p ^ n)) :=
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
private theorem nondegenerate_update_add (hF : Uniform2 F) {α γ : σ} (hαγ : α ≠ γ) (c : ZMod (p ^ n)) :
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
private theorem indep_pair_rest {Δ : Type} {Z : SampleDomain → Δ} (hF : Uniform2 F) (hDataZ : Indep F Z) {α γ : σ} (hαγ : α ≠ γ) :
    Indep (pair2 (fun ω => F ω α) (fun ω => F ω γ)) (pair2 Z (fun ω (β : ComplementOfTwo α γ) => F ω β)) := by
  have h' := (nondegenerate_pair_iff.1 (nondegenerate_pair_complement_two_coords hF hαγ)).2.2
  have h : Indep Z (pair2 (fun ω (β : ComplementOfTwo α γ) => F ω β) (pair2 (fun ω => F ω α) (fun ω => F ω γ))) :=
    hDataZ.symm.mono (fun _ _ e => e) (fun ω ω' e => by simp only [pair2, e])
  exact (Indep.box_assoc2 h h').1.symm

private theorem multiDigitSum_update_pencil {B : σ → ℕ → ℝ → ℝ≥0} (hB : ∀ β, IsDecreasingProfile n (B β)) (hF : Uniform2 F) {α γ : σ}
    (hαγ : α ≠ γ) (v : ZMod p) :
    coneSum2 S n B (fun ω => Function.update (F ω) α
      (projectiveForm (fun ω' => F ω' α) (fun ω' => F ω' γ) (v : OnePoint (ZMod p)) ω)) =
      pairedCone S n (B α) (B γ) (fun ω => F ω α) (fun ω => F ω γ) v ⊞₂
        coneSum2 S n (fun β : ComplementOfTwo α γ => B β) fun ω β => F ω β := by
  have hl : ∀ ω, projectiveForm (fun ω' => F ω' α) (fun ω' => F ω' γ) (v : OnePoint (ZMod p)) ω =
      F ω α + ((v.val : ℕ) : ZMod (p ^ n)) * F ω γ := fun ω => rfl
  simp only [hl]
  rw [multiDigitSum_split_pair S hB hαγ (nondegenerate_update_add hF hαγ ((v.val : ℕ) : ZMod (p ^ n)))]
  simp only [Function.update_self, Function.update_of_ne hαγ.symm]
  have hr : (fun ω (β : ComplementOfTwo α γ) => Function.update (F ω) α (F ω α + ((v.val : ℕ) : ZMod (p ^ n)) * F ω γ) β) =
      fun ω (β : ComplementOfTwo α γ) => F ω β := by
    funext ω β
    exact Function.update_of_ne β.2.1 _ _
  rw [hr]
  rfl

omit [W.IsDense] in
theorem multiDigitSum_cutOut_update {α γ : σ} (hαγ : α ≠ γ) (a' c' : ℕ → ℝ → ℝ≥0) (G : SampleDomain → σ → ZMod (p ^ n)) :
    coneSum2 S n (Function.update (Function.update A α a') γ c') G =
      coneSum2 S n (Function.update (Function.update A α (fun m => ZeroEstimates.cut2 p (a' m))) γ
        (fun m => ZeroEstimates.cut2 p (c' m))) G := by
  unfold coneSum2
  congr 1
  funext β
  rw [layeredDigitSum_cutOut S, layeredDigitSum_cutOut S (Function.update (Function.update A α _) γ _ β)]
  congr 1
  funext m
  by_cases h2 : β = γ
  · rw [h2]
    simp [cutOut_idempotent]
  by_cases h1 : β = α
  · rw [h1]
    simp [Function.update_of_ne hαγ, cutOut_idempotent]
  · simp [Function.update_of_ne h1, Function.update_of_ne h2]

omit [Fact p.Prime] [Fintype σ] in
theorem decreasing_update_update (hA : ∀ β, IsDecreasingProfile n (A β)) {α γ : σ} (hαγ : α ≠ γ) {a' c' : ℕ → ℝ → ℝ≥0}
    (ha' : IsDecreasingProfile n fun m => ZeroEstimates.cut2 p (a' m)) (hc' : IsDecreasingProfile n fun m => ZeroEstimates.cut2 p (c' m)) (β : σ) :
    IsDecreasingProfile n (Function.update (Function.update A α (fun m => ZeroEstimates.cut2 p (a' m))) γ
      (fun m => ZeroEstimates.cut2 p (c' m)) β) := by
  by_cases h2 : β = γ
  · rw [h2]
    simpa using hc'
  by_cases h1 : β = α
  · rw [h1]
    simpa [Function.update_of_ne hαγ] using ha'
  · simpa [Function.update_of_ne h1, Function.update_of_ne h2] using hA β

omit [Fact p.Prime] [Fintype σ] in
private theorem cutOut_update_update {α γ : σ} (hαγ : α ≠ γ) (a' c' : ℕ → ℝ → ℝ≥0) (β : σ) (i : ℕ) :
    ZeroEstimates.cut2 p (Function.update (Function.update A α (fun m => ZeroEstimates.cut2 p (a' m))) γ
      (fun m => ZeroEstimates.cut2 p (c' m)) β i) = ZeroEstimates.cut2 p (Function.update (Function.update A α a') γ c' β i) := by
  by_cases h2 : β = γ
  · rw [h2]
    simp [cutOut_idempotent]
  by_cases h1 : β = α
  · rw [h1]
    simp [Function.update_of_ne hαγ, cutOut_idempotent]
  · simp [Function.update_of_ne h1, Function.update_of_ne h2]

theorem pencil_branch_eq {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c)
    (h : ∀ m, ∀ μ ∈ admissibleInterval p, a (m + 1) μ ≤ c m μ) (hE : Uniform2 (pair2 E₁ E₂)) (v : ℤ) :
    pairedCone S n a c E₁ E₂ (WeightedStepFiberCompatibility.branchSpace p v) =
      layeredDigitSum S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ layeredDigitSum S n c E₂ := by
  rw [layeredDigitSum_shear_congr_mod S ha hc h hE (v' := (((v : ZMod p).val : ℕ) : ℤ)) (by simp)]
  simp only [Int.cast_natCast]
  rfl

theorem multiDigitSum_update_shift_eq {B : σ → ℕ → ℝ → ℝ≥0} (hB : ∀ β, IsDecreasingProfile n (B β)) (hF : Uniform2 F) {α γ : σ}
    (hαγ : α ≠ γ) (h : ∀ m, ∀ μ ∈ admissibleInterval p, B α (m + 1) μ ≤ B γ m μ) (v : ℤ) :
    coneSum2 S n B (fun ω => Function.update (F ω) α (F ω α + (v : ZMod (p ^ n)) * F ω γ)) =
      coneSum2 S n B (fun ω => Function.update (F ω) α
        (projectiveForm (fun ω' => F ω' α) (fun ω' => F ω' γ) (WeightedStepFiberCompatibility.branchSpace p v) ω)) := by
  have hE : Uniform2 (pair2 (fun ω => F ω α) (fun ω => F ω γ)) := Locality.nondegenerate_snd_of_pair (nondegenerate_pair_complement_two_coords hF hαγ)
  rw [multiDigitSum_update_pencil S hB hF hαγ, multiDigitSum_split_pair S hB hαγ (nondegenerate_update_add hF hαγ _),
    pencil_branch_eq S (hB α) (hB γ) h hE v]
  simp only [Function.update_self, Function.update_of_ne hαγ.symm]
  have hr : (fun ω (β : ComplementOfTwo α γ) => Function.update (F ω) α (F ω α + (v : ZMod (p ^ n)) * F ω γ) β) =
      fun ω (β : ComplementOfTwo α γ) => F ω β := by
    funext ω β
    exact Function.update_of_ne β.2.1 _ _
  rw [hr]

theorem pencil_interp_rebalance (hW : StandardWindowConventions) (hA : ∀ β, IsDecreasingProfile n (A β)) {α γ : σ} (hαγ : α ≠ γ)
    (hac : ∀ i, ∀ μ ∈ admissibleInterval p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ admissibleInterval p, A α m μ = A γ m μ ∨
      (2 * μ / N.card ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ))
    (hN : ∀ v ∈ N, v ≠ OnePoint.infty) (hF : Uniform2 F) {Δ : Type} {Z : SampleDomain → Δ} (hDataZ : Indep F Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, Invariant2 Z (y v)) (s : ZMod p) :
    fibreInterp p N (fun v => coneSum2 S n A (fun ω => Function.update (F ω) α (projectiveForm (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y v) s =
      (N.card : ℝ≥0) • coneSum2 S n (Function.update (Function.update A α (A α - transferAmount N.card (A α) (A γ))) γ (A γ + transferAmount N.card (A α) (A γ))) (fun ω => Function.update (F ω) α (projectiveForm (fun ω' => F ω' α) (fun ω' => F ω' γ) (s : OnePoint (ZMod p)) ω)) ⊞₂ fibreInterp p N y s := by
  have hu := nondegenerate_pair_complement_two_coords hF hαγ
  have hE : Uniform2 (pair2 (fun ω => F ω α) (fun ω => F ω γ)) := Locality.nondegenerate_snd_of_pair hu
  have hNondeg : Uniform2 fun ω (β : ComplementOfTwo α γ) => F ω β := Locality.nondegenerate_fst_of_pair hu
  have hind := indep_pair_rest hF hDataZ hαγ
  have hIndep : Indep (fun ω (β : ComplementOfTwo α γ) => F ω β) Z :=
    hDataZ.mono (fun ω ω' e => by simp only [e]) (fun _ _ e => e)
  have hAAll : ∀ β : ComplementOfTwo α γ, IsDecreasingProfile n (A β) := fun β => hA β
  have hPolar : InFixedPolar (coneSum2 S n (fun β : ComplementOfTwo α γ => A β) fun ω β => F ω β) := (cone_sum_equivariant_polar S hAAll).outputNode _ hNondeg
  have hRel : Invariant2 (fun ω (β : ComplementOfTwo α γ) => F ω β) (coneSum2 S n (fun β : ComplementOfTwo α γ => A β) fun ω β => F ω β) :=
    cone_sum_fixed_by_stabilizer S hAAll hNondeg
  have hMono := hRel.mono (Locality.snd_factors_through_pair Z (fun ω (β : ComplementOfTwo α γ) => F ω β))
  have hyf : ∀ v ∈ N, Invariant2 (pair2 Z fun ω (β : ComplementOfTwo α γ) => F ω β) (y v) :=
    fun v hWitness => (hy v hWitness).mono (Locality.fst_factors_through_pair _ _)
  obtain ⟨ha', hc', -⟩ := constant_mix_shifted_admissible hW (hA α) (hA γ) hac hk hd
  have hL : ∀ v ∈ N, coneSum2 S n A (fun ω => Function.update (F ω) α
      (projectiveForm (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y v =
      pairedCone S n (A α) (A γ) (fun ω => F ω α) (fun ω => F ω γ) v ⊞₂
        ((coneSum2 S n (fun β : ComplementOfTwo α γ => A β) fun ω β => F ω β) ⊞₂ y v) := by
    intro v hWitness
    induction v using OnePoint.rec with
    | infty => exact absurd rfl (hN _ hWitness)
    | coe v =>
      rw [multiDigitSum_update_pencil S hA hF hαγ v]
      obtain ⟨hSatFirst, hSatSecond2⟩ := SaturatedFiltration.shiftedStep_polar_and_fixed S (hA α) (hA γ) hE (v : OnePoint (ZMod p))
      exact (dist_box_and_assoc_of_indep hind hSatFirst hSatSecond2 hMono (hyf _ hWitness)).2.symm
  have hc := fibreInterp_pairedCone_add_fixed S hW (hA α) (hA γ) hac hk hd hE hind
    (y := fun v => (coneSum2 S n (fun β : ComplementOfTwo α γ => A β) fun ω β => F ω β) ⊞₂ y v)
    (fun v hWitness => EventMeasure.fixed_box hMono (hyf v hWitness)) (s : OnePoint (ZMod p))
  rw [ImportedGap.projective_op_congr N _ hL, hc, fibre_interp_independent_shift N hIndep hPolar hRel hy]
  have hX' : pairedCone S n (A α - transferAmount N.card (A α) (A γ)) (A γ + transferAmount N.card (A α) (A γ))
      (fun ω => F ω α) (fun ω => F ω γ) (s : OnePoint (ZMod p)) =
      pairedCone S n (fun m => ZeroEstimates.cut2 p (A α m - transferAmount N.card (A α) (A γ) m))
        (fun m => ZeroEstimates.cut2 p (A γ m + transferAmount N.card (A α) (A γ) m))
        (fun ω => F ω α) (fun ω => F ω γ) (s : OnePoint (ZMod p)) := by
    unfold pairedCone component2
    rw [layeredDigitSum_cutOut S (A α - _), layeredDigitSum_cutOut S (A γ + _)]
    rfl
  obtain ⟨hSatFirst2, hSatSecond⟩ := SaturatedFiltration.shiftedStep_polar_and_fixed S ha' hc' hE (s : OnePoint (ZMod p))
  rw [hX', (dist_box_and_assoc_of_indep hind (hSatFirst2.smul _) (EventMeasure.fixed_smul hSatSecond _) (EventMeasure.fixed_smul hMono _)
    (ProjectiveAction.fixedByStabilizer_interp hyf _)).2, ← smul_box, multiDigitSum_cutOut_update S hαγ]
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
  rw [multiDigitSum_update_pencil S hB hF hαγ s]
  simp only [Function.update_self, Function.update_of_ne hαγ]
  congr 3
  congr 1
  funext β
  simp [Function.update_of_ne β.2.1, Function.update_of_ne β.2.2]

theorem norm_pencil_interp_rebalance (hW : StandardWindowConventions) (hA : ∀ β, IsDecreasingProfile n (A β)) {α γ : σ} (hαγ : α ≠ γ)
    (hac : ∀ i, ∀ μ ∈ admissibleInterval p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ admissibleInterval p, A α m μ = A γ m μ ∨
      (2 * μ / N.card ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ))
    (hN : ∀ v ∈ N, v ≠ OnePoint.infty) (hF : Uniform2 F) {Δ : Type} {Z : SampleDomain → Δ} (hDataZ : Indep F Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, Invariant2 Z (y v)) (s : ZMod p) :
    norm2 (fibreInterp p N (fun v => coneSum2 S n A (fun ω => Function.update (F ω) α (projectiveForm (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y v) s) ^ 2 =
      (N.card : ℝ) ^ 2 * ∑ β, blockMinGram p n ((Function.update (Function.update A α (A α - transferAmount N.card (A α) (A γ))) γ (A γ + transferAmount N.card (A α) (A γ))) β) ((Function.update (Function.update A α (A α - transferAmount N.card (A α) (A γ))) γ (A γ + transferAmount N.card (A α) (A γ))) β) + norm2 (fibreInterp p N y s) ^ 2 := by
  obtain ⟨ha', hc', -⟩ := constant_mix_shifted_admissible hW (hA α) (hA γ) hac hk hd
  have hB := decreasing_update_update (a' := A α - transferAmount N.card (A α) (A γ))
    (c' := A γ + transferAmount N.card (A α) (A γ)) hA hαγ ha' hc'
  have hU : Uniform2 fun ω => Function.update (F ω) α
      (projectiveForm (fun ω' => F ω' α) (fun ω' => F ω' γ) (s : OnePoint (ZMod p)) ω) :=
    nondegenerate_update_add hF hαγ ((s.val : ℕ) : ZMod (p ^ n))
  have hi : Indep (fun ω => Function.update (F ω) α
      (projectiveForm (fun ω' => F ω' α) (fun ω' => F ω' γ) (s : OnePoint (ZMod p)) ω)) Z :=
    hDataZ.mono (fun ω ω' e => by simp only [projectiveForm, e]) (fun _ _ e => e)
  rw [pencil_interp_rebalance S hW hA hαγ hac hk hd hN hF hDataZ hy s, multiDigitSum_cutOut_update S hαγ]
  have h0 := gram_eq_zero_of_indep hi (((cone_sum_equivariant_polar S hB).outputNode _ hU).smul (N.card : ℝ≥0)) (EventMeasure.fixed_smul (cone_sum_fixed_by_stabilizer S hB hU) _)
    (ProjectiveAction.fixedByStabilizer_interp hy (s : OnePoint (ZMod p)))
  rw [normOf_box_sq, h0, normOf_smul, mul_pow, ← SaturatedFiltration.gram_self_eq_normSq, gram_cone_sum_eq_block_sum S hB hB hU]
  simp only [blockMinGram, cutOut_update_update hαγ, NNReal.coe_natCast]
  ring

end ZeroEstimates.Cone
