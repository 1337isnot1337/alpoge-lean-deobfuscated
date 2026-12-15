/- Reading edition
Computes Gram pairings for scaled profiles, bounds the squared norm of their fibre
interpolation, and constructs flat subcones with orthogonal contributions from distinct
copies.
-/

module
public import P.Zeta.T.ThreeNodeProfileEnergy
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
public import P.PrimeCoordinates.F.FibreInterpolationOverPrimeProjectiveLine
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.PrimeCoordinates.T.TransportedProjectiveLinePairs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ThreeNodeInterpolation

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ}


theorem smul_profile_eq_weight_table (t : ℝ≥0) (γ : ℝ → ℝ≥0) :
    t • descendingProfileFamily r n γ = linearRowTable r (t • ZeroEstimates.Cone.prefixProfile n γ) 0 := by
  funext i j μ
  simp only [descendingProfileFamily, linearRowTable, Pi.smul_apply, Pi.zero_apply, add_zero, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
    Pi.natCast_apply]
  ring

theorem smul_profile_apply (t : ℝ≥0) (γ : ℝ → ℝ≥0) (i : Fin (r + 1)) :
    (t • descendingProfileFamily r n γ) i = (t * ((r - (i : ℕ) : ℕ) : ℝ≥0)) • ZeroEstimates.Cone.prefixProfile n γ := by
  show t • ((r - (i : ℕ)) • ZeroEstimates.Cone.prefixProfile n γ) = _
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0, smul_smul]

theorem decreasing_scaled_indicator_table {J : Set ℝ} (hIndexJ : MeasurableSet J) (t : ℝ≥0) :
    IsDecreasingTable n (t • descendingProfileFamily r n (J.indicator fun _ => (1 : ℝ≥0))) := fun i => by
  rw [smul_profile_apply]; exact is_decreasing_profile_smul_indicator hIndexJ _

theorem gram_node_constant_profile {J : Set ℝ} (hIndexJ : MeasurableSet J) {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}
    (hDataZ : Uniform2 Z) (t level2 : ℝ≥0) (w : IntegralProjectivePoint) :
    pairing2 (nodeShellPoint S n (t • descendingProfileFamily r n (J.indicator fun _ => (1 : ℝ≥0))) Z w)
      (ZeroEstimates.Cone.coneSum2 S n (fun _ : Fin (r + 1) =>
        (level2 * r) • ZeroEstimates.Cone.prefixProfile n (J.indicator fun _ => (1 : ℝ≥0))) Z) =
      n * t * level2 * r * logInner p (ZeroEstimates.cut2 p (J.indicator fun _ => (1 : ℝ≥0)))
        (ZeroEstimates.cut2 p (J.indicator fun _ => (1 : ℝ≥0))) * (r * (r + 1) / 2) := by
  have hConeBound : IsDecreasingTable n (fun _ : Fin (r + 1) =>
      (level2 * r) • ZeroEstimates.Cone.prefixProfile n (J.indicator fun _ => (1 : ℝ≥0))) := fun _ => is_decreasing_profile_smul_indicator hIndexJ _
  rw [← nodeShellPoint_of_constant_rows S hConeBound (fun _ => rfl) hDataZ w, gram_nodeShellPoint_same S (decreasing_scaled_indicator_table hIndexJ t) hConeBound hDataZ]
  unfold tableGram
  simp only [smul_profile_apply, block_min_gram_smul_eq_mul_log_inner, NNReal.coe_mul, NNReal.coe_natCast]
  rw [← sum_reverse_indices r, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem gram_constant_profile_self {J : Set ℝ} (hIndexJ : MeasurableSet J) {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}
    (hDataZ : Uniform2 Z) (level2 : ℝ≥0) :
    pairing2 (ZeroEstimates.Cone.coneSum2 S n (fun _ : Fin (r + 1) =>
             (level2 * r) • ZeroEstimates.Cone.prefixProfile n (J.indicator fun _ => (1 : ℝ≥0))) Z)
      (ZeroEstimates.Cone.coneSum2 S n (fun _ : Fin (r + 1) =>
        (level2 * r) • ZeroEstimates.Cone.prefixProfile n (J.indicator fun _ => (1 : ℝ≥0))) Z) =
      (r + 1) * (n * (((r : ℝ) * level2) ^ 2 * logInner p (ZeroEstimates.cut2 p (J.indicator fun _ => (1 : ℝ≥0)))
        (ZeroEstimates.cut2 p (J.indicator fun _ => (1 : ℝ≥0))))) := by
  rw [ZeroEstimates.Cone.gram_cone_sum_eq_block_sum S (fun _ => is_decreasing_profile_smul_indicator hIndexJ _) (fun _ => is_decreasing_profile_smul_indicator hIndexJ _) hDataZ]
  simp only [block_min_gram_smul_eq_mul_log_inner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem fibreInterp_norm_sq_le (hW : ZeroEstimates.StandardWindowConventions) (hn : 1 ≤ n) (hp : 7 ≤ p)
    {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) {level2 : ℝ≥0} {J : Set ℝ}
    (hIndexJ : MeasurableSet J) (hJSubset2 : J ⊆ Set.Ici (2 * (level2 : ℝ)) ∩ admissibleWindow p) {Δ : Type} {Z' : SampleDomain → Δ}
    (hZZPrime : Indep Z Z') {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ nodeLevels p, Invariant2 Z' (y v))
    (s : OnePoint (ZMod p)) :
    norm2 (fibreInterp p (nodeLevels p) (fun x => nodeShellPoint S n ((level2 * (complementWeight (nodeIndex p x)).toNNReal) •
            descendingProfileFamily r n (J.indicator fun _ => (1 : ℝ≥0))) Z (nodeOfIndex2 (nodeIndex p x)) ⊞₂ y x) s) ^ 2 ≤
      n * ((r + 1) * r ^ 2 * Real.log p + (r + 1) * ((r : ℝ) * level2) ^ 2 *
        logInner p (ZeroEstimates.cut2 p (J.indicator fun _ => (1 : ℝ≥0))) (ZeroEstimates.cut2 p (J.indicator fun _ => (1 : ℝ≥0)))) +
      norm2 (fibreInterp p (nodeLevels p) y s) ^ 2 := by
  classical
  have h := norm_sq_fibreInterp_le_energy S hW hn hDataZ hZZPrime (nodeLevels p)
    (fun x => (level2 * (complementWeight (nodeIndex p x)).toNNReal) • ZeroEstimates.Cone.prefixProfile n (J.indicator fun _ => (1 : ℝ≥0)))
    (fun _ => 0) (fun _ => is_decreasing_profile_smul_indicator hIndexJ _) (fun _ => is_decreasing_profile_zero3) (liftProjectivePoint p) weightLevelSet_rowPoint hy s
  have hPointBound : fibreInterp p (nodeLevels p) (fun x => nodeShellPoint S n ((level2 * (complementWeight (nodeIndex p x)).toNNReal) •
        descendingProfileFamily r n (J.indicator fun _ => (1 : ℝ≥0))) Z (nodeOfIndex2 (nodeIndex p x)) ⊞₂ y x) s =
      fibreInterp p (nodeLevels p) (fun v => nodeShellPoint S n (linearRowTable r ((level2 * (complementWeight (nodeIndex p v)).toNNReal) •
        ZeroEstimates.Cone.prefixProfile n (J.indicator fun _ => (1 : ℝ≥0))) 0) Z (liftProjectivePoint p v) ⊞₂ y v) s := by
    refine projective_op_congr (fun x hx => ?_) _
    rw [liftProjectivePoint, if_pos hx, ← smul_profile_eq_weight_table]
  rw [hPointBound]
  refine le_trans h (add_le_add_left ?_ _)
  refine le_trans (Finset.sum_le_sum fun j hj =>
    three_node_profile_energy_le (r := r) (n := n) hW hp hIndexJ hJSubset2 (Finset.mem_range.1 hj)) ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem exists_flat_subcone_reindexed_copies {κ : ℕ} {Z : SampleDomain → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z)
    (e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n))) :
    ∃ ℒ : Set W.M.F, FlatSubcone ℒ ∧
      (∀ a : ProfileFamily r, IsDecreasingTable n a → ∀ k, ZeroEstimates.Cone.coneSum2 S n a (fun ω => e (Z ω k)) ∈ ℒ) ∧
      (∀ a b : ProfileFamily r, IsDecreasingTable n a → IsDecreasingTable n b → ∀ k l, k ≠ l →
        pairing2 (ZeroEstimates.Cone.coneSum2 S n a (fun ω => e (Z ω k))) (ZeroEstimates.Cone.coneSum2 S n b (fun ω => e (Z ω l))) = 0) := by
  classical
  let Φ : (Fin κ → Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin κ × Fin (r + 1) → ZMod (p ^ n)) :=
    (Equiv.piCongrRight fun _ => e).trans (Equiv.curry (Fin κ) (Fin (r + 1)) (ZMod (p ^ n))).symm
  have hΦ : Uniform2 (Φ ∘ Z) := hDataZ.comp (uniform_fibers_equiv Φ)
  obtain ⟨ℒ, hFlatSubcone, hmem, -, hUniformExists⟩ := S.exists_common_flat_orthogonal_cone (E := fun α ω => Φ (Z ω) α) hΦ
  have hConeEq : ∀ (a : ProfileFamily r) (k : Fin κ), ZeroEstimates.Cone.coneSum2 S n a (fun ω => e (Z ω k)) =
      coneSum Finset.univ fun i => ZeroEstimates.layeredDigitSum S n (a i) (fun ω => Φ (Z ω) (k, i)) := fun a k => rfl
  refine ⟨ℒ, hFlatSubcone, fun a ha k => ?_, fun a b ha hb k l hkLeLam => ?_⟩
  · rw [hConeEq a k]
    exact hFlatSubcone.finsetBoxSum_mem fun i _ => hmem (k, i) _ (ZeroEstimates.Cone.layered_digit_sum_mem_cone S (ha i))
  · rw [hConeEq a k, hConeEq b l, hFlatSubcone.inner_cone_sum_cone_sum (fun i _ => hmem (k, i) _ (ZeroEstimates.Cone.layered_digit_sum_mem_cone S (ha i)))
      (fun i _ => hmem (l, i) _ (ZeroEstimates.Cone.layered_digit_sum_mem_cone S (hb i)))]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    exact hUniformExists (k, i) (l, j) _ _ (fun h => hkLeLam (congrArg Prod.fst h)) (ZeroEstimates.Cone.layered_digit_sum_mem_cone S (ha i))
      (ZeroEstimates.Cone.layered_digit_sum_mem_cone S (hb j))

theorem exists_flat_subcone_node_copies {κ : ℕ} {Z : SampleDomain → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z)
    (w : IntegralProjectivePoint) :
    ∃ ℒ : Set W.M.F, FlatSubcone ℒ ∧
      (∀ a : ProfileFamily r, IsDecreasingTable n a → ∀ k, nodeShellPoint S n a (fun ω => Z ω k) w ∈ ℒ) ∧
      (∀ a b : ProfileFamily r, IsDecreasingTable n a → IsDecreasingTable n b → ∀ k l, k ≠ l →
        pairing2 (nodeShellPoint S n a (fun ω => Z ω k) w) (nodeShellPoint S n b (fun ω => Z ω l) w) = 0) := by
  classical
  cases w with
  | none =>
    obtain ⟨ℒ, hFlatSubcone, hmem, hUniformExists⟩ := exists_flat_subcone_reindexed_copies S hDataZ (Equiv.refl _)
    exact ⟨ℒ, hFlatSubcone, fun a ha k => hmem (a ∘ Fin.rev) (fun i => ha _) k,
      fun a b ha hb k l hkLeLam => hUniformExists _ _ (fun i => ha _) (fun i => hb _) k l hkLeLam⟩
  | some v =>
    let C := pascalShiftMatrix r ((v : ℤ) : ZMod (p ^ n))
    have hC : IsUnit C.det := by rw [det_binomial_matrix]; exact isUnit_one
    let e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)) :=
      { toFun := fun x => Matrix.mulVec C x
        invFun := fun x => Matrix.mulVec C⁻¹ x
        left_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hC]
        right_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hC] }
    obtain ⟨ℒ, hFlatSubcone, hmem, hUniformExists⟩ := exists_flat_subcone_reindexed_copies S hDataZ e
    exact ⟨ℒ, hFlatSubcone, fun a ha k => hmem a ha k, fun a b ha hb k l hkLeLam => hUniformExists a b ha hb k l hkLeLam⟩

end ZetaTheory.ThreeNodeInterpolation
