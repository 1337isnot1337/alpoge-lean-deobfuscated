/- Reading edition
Decomposes coordinates into p-adic digits, proves digit nondegeneracy and independence,
and inductively bounds the squared norm of fibre interpolations by summed level energies.
-/

module
public import P.Zeta.L.LevelOneInterpolationEnergy
public import P.Zeta.S.ShellNormDigitReduction
public import P.Zeta.F.FlatSubconesForDigitSupports
public import P.Zeta.L.LevelOneShellEnergyBound
public import P.PrimeCoordinates.D.DigitFlatSubconeForUniformFamilies
public import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombination
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3
public import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.P.PAdicDigitsAndFinitaryLinearActions
public import P.PrimeCoordinates.F.FibreInterpolationOverPrimeProjectiveLine

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels EnergyBounds

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ}
  {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}

omit [W.IsDense] in
private theorem fixedByStabilizer_zero_point {Γ : Type} (Y : SampleDomain → Γ) : Invariant2 Y (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [MetricCone.zero_smul2]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [MetricCone.zero_smul2]

omit [W.IsDense] in
private theorem fixedByStabilizer_boxSum2 {Γ : Type} {Y : SampleDomain → Γ} {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, Invariant2 Y (u i)) : Invariant2 Y (coneSum s u) := by
  unfold coneSum
  have hl : ∀ i ∈ s.toList, Invariant2 Y (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact fixedByStabilizer_zero_point Y
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact EquivariantPartitions.fixed_box (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

private theorem linearRowTable_decreasing {a b : ℕ → ℝ → ℝ≥0} (ha : ZeroEstimates.IsDecreasingProfile n a) (hb : ZeroEstimates.IsDecreasingProfile n b) :
    IsDecreasingTable n (linearRowTable r a b) := by
  intro i
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, hd', hz'⟩ := hb
  refine ⟨fun m => ((hm m).const_smul _).add (hm' m), ⟨(r - (i : ℕ)) • B + B', fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · simp only [linearRowTable, Pi.add_apply, Pi.smul_apply]
    exact add_le_add (nsmul_le_nsmul_right (hB m μ) _) (hB' m μ)
  · simp only [linearRowTable, Pi.add_apply, Pi.smul_apply]
    exact add_le_add (nsmul_le_nsmul_right (hd m μ) _) (hd' m μ)
  · simp only [linearRowTable, hz m hm, hz' m hm, _root_.smul_zero, add_zero]

private theorem admissible_of_decreasing_profile {a : ℕ → ℝ → ℝ≥0} (ha : ZeroEstimates.IsDecreasingProfile n a) (j : ℕ) : isAdmissibleWeight p (a j) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  exact ⟨hm j, ⟨B, by rintro _ ⟨μ, -, rfl⟩; exact hB j μ⟩⟩

private theorem admissible_row_combination {a b : ℕ → ℝ → ℝ≥0} (ha : ZeroEstimates.IsDecreasingProfile n a) (hb : ZeroEstimates.IsDecreasingProfile n b) (j : ℕ)
    (i : Fin (r + 1)) : isAdmissibleWeight p (tiltedWeight2 r (a j) (b j) i) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, -, -⟩ := hb
  refine ⟨((hm j).const_smul _).add (hm' j), ⟨(r - (i : ℕ)) • B + B', ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  simp only [tiltedWeight2, Pi.add_apply, Pi.smul_apply]
  exact add_le_add (nsmul_le_nsmul_right (hB j μ) _) (hB' j μ)

private theorem digit_determined_by_low_residues {j k : ℕ} (hjk : j < k) (hUpper13 : k ≤ n) :
    determinedBy (digitLayer Z j) (reduceCoords k fun α ω => Z ω α) := by
  intro ω ω' h
  funext α
  have h1 := congrFun h α
  simp only [digitLayer]
  rw [← digit_reduce hjk hUpper13 (Z ω α), ← digit_reduce hjk hUpper13 (Z ω' α)]
  exact congrArg (slotCompression p j) h1

private theorem nondegenerate_digit (hDataZ : Uniform2 Z) {k : ℕ} (hk : k < n) : Uniform2 (digitLayer Z k) := by
  have hG := PrimeCoordinates.nondegenerate_digit_family (E := fun α ω => Z ω α) hDataZ
  let f : (Fin (r + 1) × Fin n → ZMod p) →+ (Fin (r + 1) → ZMod p) :=
    { toFun := fun x α => x (α, ⟨k, hk⟩), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun y => ⟨fun a => y a.1, rfl⟩
  exact hG.comp (uniform_fibers_surjective_add_hom f hf)

private theorem indep_digit_of_indep (hDataZ : Uniform2 Z) {Δ : Type} {Z' : SampleDomain → Δ} (hZZPrime : Indep Z Z') {k : ℕ} (hk : k < n) :
    Indep (digitLayer Z k) (pair2 Z' (reduceCoords k fun α ω => Z ω α)) := by
  have hLowResiduesAux := indep_lowResidues_highDigits (E := fun α ω => Z ω α) hDataZ (i := k) hk.le
  have hf1 : determinedBy (digitLayer Z k) (highDigits k fun α ω => Z ω α) := by
    intro ω ω' h
    funext α
    exact congrFun h ⟨(α, ⟨k, hk⟩), le_rfl⟩
  have hi1 : Indep (digitLayer Z k) (reduceCoords k fun α ω => Z ω α) :=
    hLowResiduesAux.symm.mono hf1 (Locality.factors_through_self _)
  have hPairRelationZ : determinedBy (pair2 (digitLayer Z k) (reduceCoords k fun α ω => Z ω α)) Z := by
    intro ω ω' h
    exact Prod.ext (funext fun α => congrArg (slotCompression p k) (congrFun h α))
      (funext fun α => congrArg (reduce2 p k) (congrFun h α))
  have hIndepZPrimePair : Indep Z' (pair2 (digitLayer Z k) (reduceCoords k fun α ω => Z ω α)) :=
    hZZPrime.symm.mono (Locality.factors_through_self _) hPairRelationZ
  exact (Indep.box_assoc2 hIndepZPrimePair hi1).2

include S in
private theorem norm_sq_fibreInterp_partial_le (hW : ZeroEstimates.StandardWindowConventions) (hDataZ : Uniform2 Z) {Δ : Type} {Z' : SampleDomain → Δ}
    (hZZPrime : Indep Z Z') (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (hω : ∀ v, ZeroEstimates.IsDecreasingProfile n (ω v)) (hc : ∀ v, ZeroEstimates.IsDecreasingProfile n (c v))
    (ℓ : OnePoint (ZMod p) → IntegralProjectivePoint) (hℓ : ∀ v, (ℓ v).weightLevelSet p = v) (s : OnePoint (ZMod p)) (k : ℕ) :
    k ≤ n → ∀ {y : OnePoint (ZMod p) → W.M.F}, (∀ v ∈ N, Invariant2 Z' (y v)) →
      norm2 (fibreInterp p N (fun v => coneSum (Finset.range k) (fun j =>
              layerSupportSum D (tiltedWeight2 r (ω v j) (c v j)) (digitLayer Z j) (ℓ v)) ⊞₂ y v) s) ^ 2 ≤
        ∑ j ∈ Finset.range k, nodeEnergyBound p r N ω c j + norm2 (fibreInterp p N y s) ^ 2 := by
  induction k with
  | zero =>
    intro _ y _
    simp [coneSum, zero_box]
  | succ k ih =>
    intro hk y hy
    have hUpper13 : k < n := hk
    have hsplit : ∀ v ∈ N,
        coneSum (Finset.range (k + 1)) (fun j => layerSupportSum D (tiltedWeight2 r (ω v j) (c v j)) (digitLayer Z j) (ℓ v)) ⊞₂ y v =
          layerSupportSum D (tiltedWeight2 r (ω v k) (c v k)) (digitLayer Z k) (ℓ v) ⊞₂
            (coneSum (Finset.range k) (fun j => layerSupportSum D (tiltedWeight2 r (ω v j) (c v j)) (digitLayer Z j) (ℓ v)) ⊞₂ y v) := by
      intro v hWitness
      obtain ⟨𝒦, hFamilyProperty, hmem, hFamilyAux⟩ := exists_flatSubcone_digitSupport (D := D) hDataZ (ℓ v)
      have hP : ∀ j < n, layerSupportSum D (tiltedWeight2 r (ω v j) (c v j)) (digitLayer Z j) (ℓ v) ∈ 𝒦 :=
        fun j hj => hmem _ (admissible_row_combination (hω v) (hc v) j) j hj
      have hB : coneSum (Finset.range k) (fun j => layerSupportSum D (tiltedWeight2 r (ω v j) (c v j)) (digitLayer Z j) (ℓ v)) ∈ 𝒦 :=
        hFamilyProperty.finsetBoxSum_mem fun j hj => hP j (by simp at hj; omega)
      rw [DigitPartitionGeometry.box_sum_range_succ hFamilyProperty (fun j hj => hP j (by omega)), box_comm (coneSum _ _)]
      have h := (indep_product_formulas hZZPrime (hFamilyAux _ (hP k hUpper13)).1 (hFamilyAux _ hB).1
        (hFamilyAux _ (hFamilyProperty.box _ (hP k hUpper13) _ hB)).1 (hFamilyAux _ (hP k hUpper13)).2 (hFamilyAux _ hB).2
        (fixedByStabilizer_zero_point Z') (hy v hWitness)).2.2
      rw [box_zero, zero_box] at h
      exact h.symm
    have hPairFixedByStabilizer : ∀ v ∈ N, Invariant2 (pair2 Z' (reduceCoords k fun α ω => Z ω α))
        (coneSum (Finset.range k) (fun j => layerSupportSum D (tiltedWeight2 r (ω v j) (c v j)) (digitLayer Z j) (ℓ v)) ⊞₂ y v) := by
      intro v hWitness
      refine EquivariantPartitions.fixed_box (fixedByStabilizer_boxSum2 _ _ fun j hj => ?_)
        ((hy v hWitness).mono (Locality.fst_factors_through_pair _ _))
      have hj' := Finset.mem_range.mp hj
      exact (((digitSupport_polar_and_fixed (D := D) (nondegenerate_digit hDataZ (by omega)) (admissible_row_combination (hω v) (hc v) j)
        (ℓ v)).2.mono (digit_determined_by_low_residues hj' hUpper13.le))).mono (Locality.snd_factors_through_pair _ _)
    have hNeighborhoodEstimate := norm_sq_interp_layerSum_le (D := D) hW S (nondegenerate_digit hDataZ hUpper13) (indep_digit_of_indep hDataZ hZZPrime hUpper13) N
      (fun v => ω v k) (fun v => c v k) (fun v => admissible_of_decreasing_profile (hω v) k) (fun v => admissible_of_decreasing_profile (hc v) k)
      ℓ hℓ hPairFixedByStabilizer s
    have hb : nodeEnergyBound p r N (fun v => ZeroEstimates.Cone.prefixProfile 1 (ω v k)) (fun v => ZeroEstimates.Cone.prefixProfile 1 (c v k)) 0 =
        nodeEnergyBound p r N ω c k := by
      simp [nodeEnergyBound, ZeroEstimates.Cone.scaledNormalizedWeight, ZeroEstimates.Cone.prefixProfile]
    have hInductiveEstimate := ih hUpper13.le hy
    rw [projective_op_congr hsplit s, Finset.sum_range_succ]
    linarith

theorem norm_sq_fibreInterp_le_energy (hW : ZeroEstimates.StandardWindowConventions) (hn : 1 ≤ n) (hDataZ : Uniform2 Z) {Δ : Type} {Z' : SampleDomain → Δ}
    (hZZPrime : Indep Z Z') (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (hω : ∀ v, ZeroEstimates.IsDecreasingProfile n (ω v)) (hc : ∀ v, ZeroEstimates.IsDecreasingProfile n (c v))
    (ℓ : OnePoint (ZMod p) → IntegralProjectivePoint) (hℓ : ∀ v, (ℓ v).weightLevelSet p = v) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, Invariant2 Z' (y v)) (s : OnePoint (ZMod p)) :
    norm2 (fibreInterp p N (fun v => nodeShellPoint S n (linearRowTable r (ω v) (c v)) Z (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      ∑ j ∈ Finset.range n, nodeEnergyBound p r N ω c j + norm2 (fibreInterp p N y s) ^ 2 := by
  have h1 := norm_interp_shell_le_digitSum (D := D) S hDataZ hZZPrime N (fun v => linearRowTable r (ω v) (c v))
    (fun v => linearRowTable_decreasing (hω v) (hc v)) ℓ hy s
  exact (pow_le_pow_left₀ (normOf_nonneg _) h1 2).trans
    (norm_sq_fibreInterp_partial_le (D := D) S hW hDataZ hZZPrime N ω c hω hc ℓ hℓ s n le_rfl hy)

end ZetaTheory.ProjectiveLineShells
