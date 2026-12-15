/- Reading edition
Combines weighted projective support estimates across digit levels to bound the squared
interpolation norm by logarithmic integrals and the squared norm of an independent
contribution.
-/

module
public import P.ZeroEstimates.F.FibreInterpolationGramEstimates
public import P.ZeroEstimates.S.ShiftedStepDecompositionAtPrimeFrame
public import P.ZeroEstimates.D.DigitSumApproximationAndEvenMoments
public import P.ZeroEstimates.I.IndependentSupportFiberInterpNorm
public import P.ZeroEstimates.P.ProjectiveDigitSupportApproximation
public import P.PrimeCoordinates.S.ShearMatricesAndProjectivePencils
public import P.PrimeCoordinates.F.FibreInterpolationNormRigidity
public import P.PrimeCoordinates.D.DigitFlatSubconeForUniformFamilies
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3
public import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections
public import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.L.LiftCompatibilityForPairCombinations
public import P.PrimeCoordinates.D.DigitExpansionsOfPolarFamilies
public import P.PrimeCoordinates.F.FibreInterpolationOverPrimeProjectiveLine

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ConeSlice

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

omit [W.IsDense] in
private theorem cancels_on_steps_finset_box_sum {Ξ targetElement : W.M.F} (h : Filtration2.IsOpposite Ξ targetElement) {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, Filtration2.CancelsOnSteps Ξ targetElement (u i)) : Filtration2.CancelsOnSteps Ξ targetElement (coneSum s u) := by
  unfold coneSum
  have hl : ∀ i ∈ s.toList, Filtration2.CancelsOnSteps Ξ targetElement (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact h.compatible_const 0
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.compatible_box (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

omit [W.IsDense] in
private theorem fixed_by_stabilizer_zero3 {Γ : Type} (Z : SampleDomain → Γ) : PrimeCoordinates.Invariant2 Z (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [MetricCone.zero_smul2]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [MetricCone.zero_smul2]

omit [W.IsDense] in
private theorem fixed_by_stabilizer_finset_box_sum2 {Γ : Type} {Z : SampleDomain → Γ} {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, PrimeCoordinates.Invariant2 Z (u i)) : PrimeCoordinates.Invariant2 Z (coneSum s u) := by
  unfold coneSum
  have hl : ∀ i ∈ s.toList, PrimeCoordinates.Invariant2 Z (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact fixed_by_stabilizer_zero3 Z
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact EquivariantPartitions.fixed_box (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

private theorem add_assoc_of_indep_fixed2 {Γ Δ : Type} {Z₁ : SampleDomain → Γ} {Z₂ : SampleDomain → Δ} (hi : PrimeCoordinates.Indep Z₁ Z₂)
    {x x' y : W.M.F} (hx : InFixedPolar x) (hx' : InFixedPolar x') (hxx : InFixedPolar (x ⊞₂ x')) (fx : PrimeCoordinates.Invariant2 Z₁ x)
    (fx' : PrimeCoordinates.Invariant2 Z₁ x') (hy : PrimeCoordinates.Invariant2 Z₂ y) : (x ⊞₂ x') ⊞₂ y = x ⊞₂ (x' ⊞₂ y) := by
  have h := (indep_product_formulas hi hx hx' hxx fx fx' (fixed_by_stabilizer_zero3 Z₂) hy).2.2
  rw [box_zero, zero_box] at h
  exact h.symm

omit [W.IsDense] in
private theorem controlled_approx_refl (Ξ x : W.M.F) : PrimeCoordinates.ControlledApprox Ξ x x :=
  le_antisymm ((asymptotic_dist_le_dist Ξ x x).trans (by simp)) (asymptotic_dist_nonneg Ξ x x)

omit [Fact p.Prime] [W.IsDense] in
private theorem admissible_weight_sub {α β : ℝ → ℝ≥0} (hα : isAdmissibleWeight p α) (hβ : isAdmissibleWeight p β) : isAdmissibleWeight p (α - β) := by
  refine ⟨hα.1.sub hβ.1, ?_⟩
  obtain ⟨B, hB⟩ := hα.2
  refine ⟨B, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact tsub_le_self.trans (hB ⟨μ, hμ, rfl⟩)

private theorem exists_flat_subcone_shear (hE : Uniform2 (pair2 E₁ E₂)) (v : OnePoint (ZMod p)) :
    ∃ 𝒦 : Set W.M.F, FlatSubcone 𝒦 ∧
      (∀ γ i, isAdmissibleWeight p γ → i < n → D.digitPartition γ (projectiveForm (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂) v) ∈ 𝒦 ∧
        D.digitPartition γ (projectiveCompanion (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂) v) ∈ 𝒦) ∧
      ∀ x ∈ 𝒦, InFixedPolar x ∧ PrimeCoordinates.Invariant2 (pair2 E₁ E₂) x := by
  have hd := Uniform2.digits_pair hE
  set G : SampleDomain → Fin 2 × Fin n → ZMod p := fun ω a => (slotCompression p ↑a.2 ∘ ![E₁, E₂] a.1) ω with hG
  obtain ⟨T, hTBound, hFirst⟩ : ∃ T : (Fin 2 × Fin n → ZMod p) ≃ (Fin 2 × Fin n → ZMod p),
      (∀ x (i : Fin n), T x (0, i) = projectiveForm (fun _ : Unit => x (0, i)) (fun _ => x (1, i)) v ()) ∧
      (∀ x (i : Fin n), T x (1, i) = projectiveCompanion (fun _ : Unit => x (0, i)) (fun _ => x (1, i)) v ()) := by
    cases v with
    | infty =>
      refine ⟨⟨fun x a => x (Fin.rev a.1, a.2), fun x a => x (Fin.rev a.1, a.2), ?_, ?_⟩, ?_, ?_⟩
      · intro x; funext a; simp
      · intro x; funext a; simp
      · intro x i; rfl
      · intro x i; rfl
    | coe s =>
      refine ⟨⟨fun x a => if a.1 = 0 then x (0, a.2) + (s.val : ZMod p) * x (1, a.2) else x a,
        fun x a => if a.1 = 0 then x (0, a.2) - (s.val : ZMod p) * x (1, a.2) else x a, fun x => ?_, fun x => ?_⟩,
        ?_, ?_⟩
      · funext ⟨α, i⟩; fin_cases α <;> simp
      · funext ⟨α, i⟩; fin_cases α <;> simp
      · intro x i; simp [projectiveForm]
      · intro x i; simp [projectiveCompanion]
  have hU : Uniform2 fun ω => T (G ω) := Locality.nondegenerate_comp_equiv hd T
  obtain ⟨𝒦, hFlatFirst, hFlatSecond, hfix, -⟩ := D.flat (E := fun a ω => T (G ω) a) hU
  refine ⟨𝒦, hFlatFirst, fun γ i hγ hi => ⟨?_, ?_⟩, fun x hx => ⟨(hfix x hx).1, (hfix x hx).2.mono ?_⟩⟩
  · have h : projectiveForm (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂) v = fun ω => T (G ω) (0, ⟨i, hi⟩) := by
      funext ω; rw [hTBound]; cases v <;> simp [projectiveForm, hG]
    rw [h]; exact hFlatSecond γ _ hγ
  · have h : projectiveCompanion (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂) v = fun ω => T (G ω) (1, ⟨i, hi⟩) := by
      funext ω; rw [hFirst]; cases v <;> simp [projectiveCompanion, hG]
    rw [h]; exact hFlatSecond γ _ hγ
  · intro ω ω' h
    simp only [Prod.mk.injEq] at h
    have hGEq : G ω = G ω' := by
      funext ⟨α, i⟩; fin_cases α <;> simp [hG, h.1, h.2]
    funext a; simp only [hGEq]

private theorem weightedSupport_shear_split {e e' : SampleDomain → ZMod p} (he : Uniform2 (pair2 e e')) {α β : ℝ → ℝ≥0} (hα : isAdmissibleWeight p α)
    (hβ : isAdmissibleWeight p β) (hle : β ≤ α) (v : OnePoint (ZMod p)) :
    D.digitPartition α (projectiveForm e e' v) ⊞₂ D.digitPartition β (projectiveCompanion e e' v) =
      D.digitPartition (α - β) (projectiveForm e e' v) ⊞₂ (D.digitPartition β e ⊞₂ D.digitPartition β e') := by
  have hd : isAdmissibleWeight p (α - β) := by
    refine ⟨hα.1.sub hβ.1, ?_⟩
    obtain ⟨B, hB⟩ := hα.2
    refine ⟨B, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    exact tsub_le_self.trans (hB ⟨μ, hμ, rfl⟩)
  have hl := nondegenerate_shear (p := p) he v
  have hFirstNondeg : Uniform2 (projectiveForm e e' v) := (nondegenerate_pair_iff.mp hl.1).1
  obtain ⟨𝒦, hK, hmem, -⟩ := D.flat (E := ![projectiveForm e e' v, projectiveCompanion e e' v]) (Uniform2.fin_two_of_pair hl.1)
  have h1 : D.digitPartition (α - β) (projectiveForm e e' v) ∈ 𝒦 := by simpa using hmem _ 0 hd
  have h2 : D.digitPartition β (projectiveForm e e' v) ∈ 𝒦 := by simpa using hmem _ 0 hβ
  have h3 : D.digitPartition β (projectiveCompanion e e' v) ∈ 𝒦 := by simpa using hmem _ 1 hβ
  have hsplit : D.digitPartition α (projectiveForm e e' v) = D.digitPartition (α - β) (projectiveForm e e' v) ⊞₂ D.digitPartition β (projectiveForm e e' v) := by
    rw [← D.add hd hβ hFirstNondeg, tsub_add_cancel_of_le hle]
  rw [hsplit, hK.box_assoc2 h1 h2 h3, weightedSupport_pair_box D he hβ v]

private theorem integral_slot_identity (hp : 3 ≤ p) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}
    (hca : ∀ v i, ∀ μ ∈ admissibleWindow p, c v i μ ≤ a v i μ) (i : ℕ) :
    ∫ μ, (2 * (∑ v ∈ N, (((ZeroEstimates.cut2 p (a v i) - ZeroEstimates.cut2 p (c v i)) μ : ℝ) / 2 + ZeroEstimates.cut2 p (c v i) μ)) ^ 2 +
        ((μ.toNNReal * limitDensity N (fun v => (ZeroEstimates.cut2 p (a v i) - ZeroEstimates.cut2 p (c v i)) μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 /
          2) ∂D.m =
      ∫ μ in admissibleWindow p, ((1 / 2) * (∑ v ∈ N, ((a v i μ : ℝ) + c v i μ)) ^ 2 +
        (1 / 2) * (scaledNormalizedWeight N (a - c) i μ : ℝ) ^ 2) ∂logMeasure p := by
  have hIntervalMeasurable : MeasurableSet (admissibleWindow p) := measurableSet_Ioo
  rw [D.measure_eq_canonical hp, ← integral_indicator hIntervalMeasurable]
  congr 1
  funext μ
  by_cases hμ : μ ∈ admissibleWindow p
  · rw [Set.indicator_of_mem hμ]
    simp only [ZeroEstimates.cut2, Pi.sub_apply, Set.indicator_of_mem hμ, scaledNormalizedWeight]
    have hs : ∑ v ∈ N, (((a v i μ - c v i μ : ℝ≥0) : ℝ) / 2 + (c v i μ : ℝ)) =
        (∑ v ∈ N, ((a v i μ : ℝ) + c v i μ)) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [NNReal.coe_sub (hca v i μ hμ)]
      ring
    rw [hs]
    ring
  · rw [Set.indicator_of_notMem hμ]
    have h0 : limitDensity N (fun _ => (0 : ℝ≥0)) = 0 := le_antisymm ((limitDensity_le_sum N _).trans (by simp)) bot_le
    simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ, h0]

omit [W.IsDense] in
private theorem fixed_weightedSupport_companion {e e' : SampleDomain → ZMod p} (he : Uniform2 (pair2 e e')) {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ)
    (v : OnePoint (ZMod p)) : PrimeCoordinates.Invariant2 (pair2 e e') (D.digitPartition γ (projectiveCompanion e e' v)) := by
  cases v with
  | infty =>
    have h := weightedSupport_fixed D he hγ ((0 : ZMod p) : OnePoint (ZMod p))
    have hl : projectiveForm e e' ((0 : ZMod p) : OnePoint (ZMod p)) = e := by funext ω; simp [projectiveForm]
    rw [hl] at h
    simpa [projectiveCompanion] using h
  | coe s => simpa [projectiveCompanion, projectiveForm] using weightedSupport_fixed D he hγ OnePoint.infty

omit [W.IsDense] in
private theorem slotCompression_determinedBy_lowResidues {Δ : Type} (Z : SampleDomain → Δ) {i k : ℕ} (hik : i < k) (hUpper13 : k ≤ n) :
    determinedBy (pair2 (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂)) (pair2 Z (reduceCoords k ![E₁, E₂])) := by
  intro ω ω' h
  have hL := congrArg Prod.snd h
  have h0 := congrFun hL 0
  have h1 := congrFun hL 1
  simp only [reduceCoords, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  simp only [pair2, Function.comp]
  rw [← digit_reduce hik hUpper13 (E₁ ω), ← digit_reduce hik hUpper13 (E₂ ω), h0, h1, digit_reduce hik hUpper13, digit_reduce hik hUpper13]

private theorem norm_fibreInterp_sq_le_aux (hE : Uniform2 (pair2 E₁ E₂)) {Δ : Type} {Z : SampleDomain → Δ}
    (hDataZ : PrimeCoordinates.Indep (pair2 E₁ E₂) Z) {α β : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (hα : ∀ v i, isAdmissibleWeight p (α v i))
    (hβ : ∀ v i, isAdmissibleWeight p (β v i)) (hle : ∀ v i, β v i ≤ α v i) (s : OnePoint (ZMod p)) (k : ℕ) (hk : k ≤ n) :
    ∀ {y : OnePoint (ZMod p) → W.M.F}, (∀ v ∈ N, PrimeCoordinates.Invariant2 Z (y v)) →
      norm2 (fibreInterp p N (fun v => coneSum (Finset.range k) (fun i => D.digitPartition (α v i) (projectiveForm (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂) v) ⊞₂
              D.digitPartition (β v i) (projectiveCompanion (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂) v)) ⊞₂ y v) s) ^ 2 =
        ∑ i ∈ Finset.range k, ∫ μ, (2 * (∑ v ∈ N, (((α v i - β v i) μ : ℝ) / 2 + β v i μ)) ^ 2 +
          ((μ.toNNReal * limitDensity N (fun v => (α v i - β v i) μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 / 2) ∂D.m +
        norm2 (fibreInterp p N y s) ^ 2 := by
  induction k with
  | zero =>
    intro y hy
    simp [coneSum, zero_box]
  | succ k ih =>
    intro y hy
    have hUpper13 : k < n := hk
    have he : Uniform2 (pair2 (slotCompression p k ∘ E₁) (slotCompression p k ∘ E₂)) := DigitPartitions.nondegenerate_slot_pair hE hUpper13
    have hPairNondeg14 : Uniform2 fun ω α => ![E₁, E₂] α ω := Uniform2.fin_two_of_pair hE
    have hSlotAtK := indep_lowResidues_highDigits hPairNondeg14 (i := k) hUpper13.le
    have hf1 : determinedBy (pair2 (slotCompression p k ∘ E₁) (slotCompression p k ∘ E₂)) (highDigits k ![E₁, E₂]) := by
      intro ω ω' h
      have h0 := congrFun h ⟨((0 : Fin 2), ⟨k, hUpper13⟩), le_rfl⟩
      have h1 := congrFun h ⟨((1 : Fin 2), ⟨k, hUpper13⟩), le_rfl⟩
      simp only [highDigits, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      simp only [pair2, Function.comp, h0, h1]
    have hi1 : PrimeCoordinates.Indep (pair2 (slotCompression p k ∘ E₁) (slotCompression p k ∘ E₂)) (reduceCoords k ![E₁, E₂]) :=
      hSlotAtK.symm.mono hf1 (fun _ _ h => h)
    have hPairDetermined : determinedBy (pair2 (pair2 (slotCompression p k ∘ E₁) (slotCompression p k ∘ E₂)) (reduceCoords k ![E₁, E₂])) (pair2 E₁ E₂) := by
      intro ω ω' h
      have h1 : E₁ ω = E₁ ω' := congrArg Prod.fst h
      have h2 : E₂ ω = E₂ ω' := congrArg Prod.snd h
      refine Prod.ext (Prod.ext (by simp [h1]) (by simp [h2])) (funext fun α => ?_)
      fin_cases α <;> simp [reduceCoords, h1, h2]
    have hIndepMono := hDataZ.mono hPairDetermined (fun _ _ h => h)
    have hind := (Indep.box_assoc2 hIndepMono.symm hi1).2
    have hLowerSlotsFixed : ∀ v, ∀ i < k, PrimeCoordinates.Invariant2 (pair2 Z (reduceCoords k ![E₁, E₂]))
        (D.digitPartition (α v i) (projectiveForm (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂) v) ⊞₂
          D.digitPartition (β v i) (projectiveCompanion (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂) v)) := by
      intro v i hi
      have hCompressedPairNondeg : Uniform2 (pair2 (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂)) := DigitPartitions.nondegenerate_slot_pair hE (by omega)
      exact (EquivariantPartitions.fixed_box (weightedSupport_fixed D hCompressedPairNondeg (hα v i) v) (fixed_weightedSupport_companion hCompressedPairNondeg (hβ v i) v)).mono
        (slotCompression_determinedBy_lowResidues Z hi hUpper13.le)
    have hFixedOnN : ∀ v ∈ N, PrimeCoordinates.Invariant2 (pair2 Z (reduceCoords k ![E₁, E₂]))
        (coneSum (Finset.range k) (fun i => D.digitPartition (α v i) (projectiveForm (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂) v) ⊞₂
          D.digitPartition (β v i) (projectiveCompanion (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂) v)) ⊞₂ y v) := by
      intro v hWitness
      exact EquivariantPartitions.fixed_box (fixed_by_stabilizer_finset_box_sum2 _ _ fun i hi => hLowerSlotsFixed v i (Finset.mem_range.mp hi))
        ((hy v hWitness).mono (fun _ _ h => congrArg Prod.fst h))
    have hsplit : ∀ v ∈ N,
        coneSum (Finset.range (k + 1)) (fun i => D.digitPartition (α v i) (projectiveForm (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂) v) ⊞₂
          D.digitPartition (β v i) (projectiveCompanion (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂) v)) ⊞₂ y v =
        (D.digitPartition (α v k - β v k) (projectiveForm (slotCompression p k ∘ E₁) (slotCompression p k ∘ E₂) v) ⊞₂
          (D.digitPartition (β v k) (slotCompression p k ∘ E₁) ⊞₂ D.digitPartition (β v k) (slotCompression p k ∘ E₂))) ⊞₂
          (coneSum (Finset.range k) (fun i => D.digitPartition (α v i) (projectiveForm (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂) v) ⊞₂
            D.digitPartition (β v i) (projectiveCompanion (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂) v)) ⊞₂ y v) := by
      intro v hWitness
      obtain ⟨𝒦, hCone5, hmem, hKSpec12⟩ := exists_flat_subcone_shear (D := D) hE v
      have hP : ∀ i < n, (D.digitPartition (α v i) (projectiveForm (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂) v) ⊞₂
          D.digitPartition (β v i) (projectiveCompanion (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂) v)) ∈ 𝒦 := fun i hi =>
        hCone5.box _ (hmem _ i (hα v i) hi).1 _ (hmem _ i (hβ v i) hi).2
      have hR : coneSum (Finset.range k) (fun i => D.digitPartition (α v i) (projectiveForm (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂) v) ⊞₂
          D.digitPartition (β v i) (projectiveCompanion (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂) v)) ∈ 𝒦 :=
        hCone5.finsetBoxSum_mem fun i hi => hP i (by simp at hi; omega)
      rw [DigitPartitionGeometry.box_sum_range_succ hCone5 (fun i hi => hP i (by omega)), box_comm (coneSum _ _)]
      rw [add_assoc_of_indep_fixed2 hDataZ (hKSpec12 _ (hP k hUpper13)).1 (hKSpec12 _ hR).1 (hKSpec12 _ (hCone5.box _ (hP k hUpper13) _ hR)).1
        (hKSpec12 _ (hP k hUpper13)).2 (hKSpec12 _ hR).2 (hy v hWitness)]
      rw [weightedSupport_shear_split he (hα v k) (hβ v k) (hle v k) v]
    have hCoeffDifferenceResult := norm_sq_fibre_interp_eq D he hind N (fun v => α v k - β v k) (fun v => β v k)
      (fun v => admissible_weight_sub (hα v k) (hβ v k)) (fun v => hβ v k) hFixedOnN s
    rw [projective_op_congr hsplit s, hCoeffDifferenceResult, ih (by omega) hy, Finset.sum_range_succ]
    ring

theorem norm_fibreInterp_shiftedStep_sq_le {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, IsDecreasingProfile n (a v)) (hc : ∀ v, IsDecreasingProfile n (c v))
    (hca : ∀ v i, ∀ μ ∈ admissibleWindow p, c v i μ ≤ a v i μ) (hE : Uniform2 (pair2 E₁ E₂)) {Δ : Type} {Z : SampleDomain → Δ}
    (hDataZ : Indep (pair2 E₁ E₂) Z) {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, Invariant2 Z (y v)) (s : OnePoint (ZMod p)) :
    norm2 (fibreInterp p N (fun v => pairedCone S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s) ^ 2 ≤
      ∑ m ∈ Finset.range n, ∫ μ in admissibleWindow p, ((1 / 2) * (∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) ^ 2 +
        (1 / 2) * (scaledNormalizedWeight N (a - c) m μ : ℝ) ^ 2) ∂logMeasure p + norm2 (fibreInterp p N y s) ^ 2 := by

  rcases n with _ | j
  · have h0 : ∀ v, pairedCone S 0 (a v) (c v) E₁ E₂ v ⊞₂ y v = y v := by
      intro v
      simp [pairedCone, component2, layeredDigitSum, coneSum, zero_box]
    simp only [h0, Finset.range_zero, Finset.sum_empty, zero_add, le_refl]
  · have hp : 3 ≤ p := le_trans (by norm_num) S.hScaledBound8
    have hPairNondeg14 : Uniform2 fun ω α => ![E₁, E₂] α ω := Uniform2.fin_two_of_pair hE
    have hFamilyIndepZ : PrimeCoordinates.Indep (fun ω α => ![E₁, E₂] α ω) Z := hDataZ.mono (by
      intro ω ω' h
      have h1 : E₁ ω = E₁ ω' := congrArg Prod.fst h
      have h2 : E₂ ω = E₂ ω' := congrArg Prod.snd h
      funext α
      fin_cases α <;> simp [h1, h2]) (fun _ _ h => h)
    obtain ⟨B, hB, hBAux⟩ := Uniform2.exists_representative_of_blocks hPairNondeg14 hFamilyIndepZ
    obtain ⟨targetElement, hStepLevelCondition, -, -, hoff, hResidueSum⟩ := exists_opposite_family_residue_sum (W := W) hPairNondeg14 hB
    have hWeightCLeA : ∀ v i, ZeroEstimates.cut2 p (c v i) ≤ ZeroEstimates.cut2 p (a v i) := by
      intro v i μ
      unfold ZeroEstimates.cut2
      by_cases hμ : μ ∈ admissibleWindow p
      · rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ]
        exact hca v i μ hμ
      · rw [Set.indicator_of_notMem hμ, Set.indicator_of_notMem hμ]
    have hPrefixSumEq : ∀ v, projectiveLayerSum D (j + 1) (a v) (c v) E₁ E₂ v = coneSum (Finset.range (j + 1)) (fun i =>
        D.digitPartition (ZeroEstimates.cut2 p (a v i)) (projectiveForm (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂) v) ⊞₂
          D.digitPartition (ZeroEstimates.cut2 p (c v i)) (projectiveCompanion (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂) v)) := by
      intro v
      obtain ⟨𝒦, hCone5, hmem, -⟩ := exists_flat_subcone_shear (D := D) hE v
      rw [hCone5.finsetBoxSum_box (fun i hi => (hmem _ i (admissible_cut_out (ha v) i) (Finset.mem_range.mp hi)).1)
        (fun i hi => (hmem _ i (admissible_cut_out (hc v) i) (Finset.mem_range.mp hi)).2)]
      rfl
    have hfd : ∀ i, determinedBy (pair2 (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂)) (fun ω α => slotCompression p i (![E₁, E₂] α ω)) := by
      intro i ω ω' h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      simp only [pair2, Function.comp, h0, h1]
    have hPrefixCancels : ∀ v, Filtration2.CancelsOnSteps (familyPrefixPartitionSum W (j + 1) ![E₁, E₂]) targetElement (projectiveLayerSum D (j + 1) (a v) (c v) E₁ E₂ v) := by
      intro v
      rw [hPrefixSumEq v]
      refine cancels_on_steps_finset_box_sum hStepLevelCondition _ _ fun i hi => hStepLevelCondition.compatible_box ?_ ?_
      · exact hResidueSum i (Finset.mem_range.mp hi) _
          ((weightedSupport_fixed D (DigitPartitions.nondegenerate_slot_pair hE (Finset.mem_range.mp hi)) (admissible_cut_out (ha v) i) v).mono (hfd i))
      · exact hResidueSum i (Finset.mem_range.mp hi) _
          ((fixed_weightedSupport_companion (DigitPartitions.nondegenerate_slot_pair hE (Finset.mem_range.mp hi)) (admissible_cut_out (hc v) i) v).mono (hfd i))
    have hPrefixAddYCancels : ∀ v ∈ N, Filtration2.CancelsOnSteps (familyPrefixPartitionSum W (j + 1) ![E₁, E₂]) targetElement (projectiveLayerSum D (j + 1) (a v) (c v) E₁ E₂ v ⊞₂ y v) :=
      fun v hWitness => hStepLevelCondition.compatible_box (hPrefixCancels v) (hoff _ ((hy v hWitness).agreeOff hBAux))
    have hPrefixAddYProperty : ∀ v ∈ N, PrimeCoordinates.ControlledApprox (familyPrefixPartitionSum W (j + 1) ![E₁, E₂]) (pairedCone S (j + 1) (a v) (c v) E₁ E₂ v ⊞₂ y v)
        (projectiveLayerSum D (j + 1) (a v) (c v) E₁ E₂ v ⊞₂ y v) := by
      intro v hWitness
      refine (gram_le_and_approx_box_of_approx hStepLevelCondition (hPrefixCancels v) (hoff _ ((hy v hWitness).agreeOff hBAux))
        (controlledApprox_projectiveLayerSum S (ha v) (hc v) hE v) (controlled_approx_refl _ _)).2 ?_
      obtain ⟨𝒦, hCone5, hmem, hKSpec12⟩ := exists_flat_subcone_shear (D := D) hE v
      have hdl : projectiveLayerSum D (j + 1) (a v) (c v) E₁ E₂ v ∈ 𝒦 := by
        rw [hPrefixSumEq v]
        exact hCone5.finsetBoxSum_mem fun i hi => hCone5.box _ (hmem _ i (admissible_cut_out (ha v) i) (Finset.mem_range.mp hi)).1 _
          (hmem _ i (admissible_cut_out (hc v) i) (Finset.mem_range.mp hi)).2
      have hl := nondegenerate_shear (p := p) hE v
      have hPrefixInFixedPolar : InFixedPolar (pairedCone S (j + 1) (a v) (c v) E₁ E₂ v) :=
        DigitPartitions.inFixedPolar_box_of_symmetric (equivariant_polar_layered_digit_sum S (ha v)) (equivariant_polar_layered_digit_sum S (hc v)) hl.1
      have hfl : PrimeCoordinates.Invariant2 (pair2 E₁ E₂) (pairedCone S (j + 1) (a v) (c v) E₁ E₂ v) :=
        EquivariantPartitions.fixed_box ((fixedByStabilizer_layeredDigitSum S (ha v) hl.1.toPaired).mono fun ω ω' h => congrArg Prod.fst (hl.2.1 ω ω' h))
          ((fixedByStabilizer_layeredDigitSum S (hc v) hl.1.snd).mono fun ω ω' h => congrArg Prod.snd (hl.2.1 ω ω' h))
      rw [gram_eq_zero_of_indep hDataZ (hKSpec12 _ hdl).1 (hKSpec12 _ hdl).2 (hy v hWitness), gram_eq_zero_of_indep hDataZ hPrefixInFixedPolar hfl (hy v hWitness)]
    have h1 := (fibre_interp_norm_le_and_control hStepLevelCondition N hPrefixAddYCancels hPrefixAddYProperty s).1
    have hcong : fibreInterp p N (fun v => projectiveLayerSum D (j + 1) (a v) (c v) E₁ E₂ v ⊞₂ y v) s =
        fibreInterp p N (fun v => coneSum (Finset.range (j + 1)) (fun i =>
          D.digitPartition (ZeroEstimates.cut2 p (a v i)) (projectiveForm (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂) v) ⊞₂
            D.digitPartition (ZeroEstimates.cut2 p (c v i)) (projectiveCompanion (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂) v)) ⊞₂ y v) s :=
      projective_op_congr (fun v _ => by rw [hPrefixSumEq v]) s
    rw [hcong] at h1
    have h2 := norm_fibreInterp_sq_le_aux (D := D) (N := N) hE hDataZ (α := fun v i => ZeroEstimates.cut2 p (a v i))
      (β := fun v i => ZeroEstimates.cut2 p (c v i)) (fun v i => admissible_cut_out (ha v) i) (fun v i => admissible_cut_out (hc v) i) hWeightCLeA s
      (j + 1) le_rfl hy
    have h3 := pow_le_pow_left₀ (normOf_nonneg _) h1 2
    rw [h2] at h3
    refine h3.trans (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl fun i _ => integral_slot_identity (D := D) hp hca i

end ZeroEstimates.Cone
