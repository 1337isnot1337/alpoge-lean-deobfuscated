/- Reading edition
Bounds shifted level profiles by multiples of r and identifies the Gram pairing of a cone
evaluation with total mass. It then bounds the squared distance between the normalized
three point interpolation and the tangent cone evaluation. Warning: the
`definedAtLevel` lemma names bound entries of the total degree cutoff monomial table,
possibly after shifting rows, and `coneSum2` and `Scheme2` are shared names.
-/

module
public import P.Zeta.B.BoundedShiftInterpolationProfiles
import P.Zeta.S.ShiftedProfilesAndInterpolationBounds
import P.Zeta.A.ApproximateOrderUnderProfileMaximum
import P.Zeta.S.SquaredDistanceFromPartitionGramGap
import P.ZeroEstimates.P.PartitionPairingsAndSignedDigits
import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.IsSaturated2

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W}

private theorem approx_le_mono {r n : ℕ} {x y : (SampleDomain → Fin (r + 1) → ZMod (p ^ n)) → W.M.F} {δ δ' : ℝ}
    (h : ApproxLe δ x y) (hle : δ ≤ δ') : ApproxLe δ' x y := by
  intro E E' hE
  exact (h E E' hE).trans hle

private theorem gram_coneEval_partition_eq_mass_sum {σ : Type} [Fintype σ] [DecidableEq σ] (S : AuxiliaryTheory.CoordinateModels.Scheme2 D) {n : ℕ}
    {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, ZeroEstimates.IsDecreasingProfile n (A α)) {E : SampleDomain → σ → ZMod (p ^ n)} (hE : Uniform2 E) :
    pairing2 (ZeroEstimates.Cone.coneSum2 S n A E) (partitionValue W E) = ∑ α, ZeroEstimates.Cone.mass2 p n (A α) := by
  classical
  have hCoordUniform : ∀ α, Uniform2 fun ω => E ω α := fun α => ((nondegenerate_family_iff (E := fun α ω => E ω α)).1 hE).1 α
  have hCoordFactorsThroughE : ∀ α, determinedBy (fun ω => E ω α) E := fun α ω ω' h => congrFun h α
  have hGramEqMass : ∀ α, pairing2 (partitionValue W E) (ZeroEstimates.layeredDigitSum S n (A α) fun ω => E ω α) = ZeroEstimates.Cone.mass2 p n (A α) := by
    intro α
    obtain ⟨m, Y, hind, h₁, h₂⟩ := ZeroEstimates.Cone.exists_independent_refinement hE (hCoordUniform α) (hCoordFactorsThroughE α)
    rw [partitionElement_eq_of_refines h₂ h₁]
    exact ZeroEstimates.Cone.gram_indep_pair_layered_sum_eq_mass S (hA α) (hCoordUniform α) hind
  have hfix : ∀ α ∈ (Finset.univ : Finset σ).toList, Invariant2 E (ZeroEstimates.layeredDigitSum S n (A α) fun ω => E ω α) :=
    fun α _ => ((ZeroEstimates.Cone.equivariant_polar_layered_digit_sum S (hA α)).eqv.perm_apply_eq_of_fixes_torsion (hCoordUniform α)).mono (hCoordFactorsThroughE α)
  have h := (ZeroEstimates.Cone.foldr_add_fixed_and_gram_sum hE (fun α => ZeroEstimates.layeredDigitSum S n (A α) fun ω => E ω α) _ hfix).2
  rw [inner_comm]
  show pairing2 _ (coneSum Finset.univ fun α => ZeroEstimates.layeredDigitSum S n (A α) fun ω => E ω α) = _
  rw [coneSum, h, Finset.sum_map_toList]
  exact Finset.sum_congr rfl fun α _ => hGramEqMass α

private theorem definedAtLevel_le_six_mul (r k : ℕ) (f : ℝ → ℕ) (i : Fin (r - k + 1)) (j : ℕ) (μ : ℝ) :
    totalDegreeCutoffMonomialTable r (r - k) k f i j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
  unfold totalDegreeCutoffMonomialTable
  split_ifs
  · exact Nat.cast_le.mpr (by omega)
  · positivity

private theorem routing_definedAtLevel_le (r k : ℕ) (f : ℝ → ℕ) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    shiftMonomialRows r k (totalDegreeCutoffMonomialTable r (r - k) k f) i j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
  unfold shiftMonomialRows
  split_ifs
  · exact definedAtLevel_le_six_mul r k f _ j μ
  · positivity

private theorem supProfile_le_six_mul (r k : ℕ) (f : ℝ → ℕ) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    shiftedProfileSup r k f i j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
  unfold shiftedProfileSup
  exact Finset.sup_le fun k' _ => routing_definedAtLevel_le r k' f i j μ

private theorem tangentProfile_le_ten_mul (r : ℕ) (f : ℝ → ℕ) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    columnCutoffMonomialTable r f i j μ ≤ ((10 * r : ℕ) : ℝ≥0) := by
  unfold columnCutoffMonomialTable
  split_ifs
  · exact Nat.cast_le.mpr (by omega)
  · positivity

private theorem supProfile_zero_eq (r : ℕ) (f : ℝ → ℕ) : shiftedProfileSup r 0 f = shiftMonomialRows r 0 (totalDegreeCutoffMonomialTable r (r - 0) 0 f) := by
  funext i j μ
  simp only [shiftedProfileSup, zero_add, Finset.range_one, Finset.sup_singleton]

private theorem supProfile_succ_eq_max (r k : ℕ) (f : ℝ → ℕ) :
    shiftedProfileSup r (k + 1) f = fun i j μ =>
      max (shiftedProfileSup r k f i j μ) (shiftMonomialRows r (k + 1) (totalDegreeCutoffMonomialTable r (r - (k + 1)) (k + 1) f) i j μ) := by
  funext i j μ
  simp only [shiftedProfileSup]
  rw [show Finset.range (k + 1 + 1) = insert (k + 1) (Finset.range (k + 1)) by
      ext x; simp only [Finset.mem_insert, Finset.mem_range]; omega,
    Finset.sup_insert, sup_comm]

theorem dist_sq_tangentCone_le (S : AuxiliaryTheory.CoordinateModels.Scheme2 D) (hW : ZeroEstimates.StandardWindowConventions) (hp : 7 ≤ p) {r n : ℕ} (hr : 1 ≤ r) (hpr : r < p)
    (hn : 1 ≤ n) {ϖ : ℝ≥0} (hϖ : 0 < ϖ) {f : ℝ → ℕ} (hf : AdmissibleBandProfile p n ϖ f) {δ : ℝ} (hδ : 0 ≤ δ)
    (hApproxLeAll : ∀ k ≤ r, ApproxLe δ (ZeroEstimates.Cone.coneSum2 S n (shiftMonomialRows r k (totalDegreeCutoffMonomialTable r (r - k) k f))) (normalizedThreePointFibreInterp S n ϖ r 0 f))
    (h0 : ∀ E : SampleDomain → Fin (r + 1) → ZMod (p ^ n), Uniform2 E → norm2 (fixedProj (normalizedThreePointFibreInterp S n ϖ r 0 f E)) ≤ δ)
    {E : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hE : Uniform2 E) :
    dist (normalizedThreePointFibreInterp S n ϖ r 0 f E) (ZeroEstimates.Cone.coneSum2 S n (columnCutoffMonomialTable r f) E) ^ 2 ≤
      10 * (r + 1) * δ * (10 * r * norm2 (partitionValue W E) + norm2 (normalizedThreePointFibreInterp S n ϖ r 0 f E) + norm2 (ZeroEstimates.Cone.coneSum2 S n (columnCutoffMonomialTable r f) E) +
        (r + 1) * δ) := by
  have hh : Eqv (normalizedThreePointFibreInterp S n ϖ r 0 f) := three_point_interp_equivariant (m := r) (k := 0) S hW hp hn hϖ hf
  have key : ∀ k, k ≤ r → ApproxLe (((k : ℝ) + 1) * δ) (ZeroEstimates.Cone.coneSum2 S n (shiftedProfileSup r k f)) (normalizedThreePointFibreInterp S n ϖ r 0 f) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [supProfile_zero_eq]
      convert hApproxLeAll 0 (Nat.zero_le _) using 1
      simp
    | succ k ih =>
      intro hHyp
      obtain ⟨c, hc, hInd, hCFinal⟩ := exists_cutoff_shifted_sup_succ (r := r) hf (k := k) (by omega)
      have hmax := approx_le_max_of_cutoff S hW (ξ₁ := shiftedProfileSup r k f) (ξ₂ := shiftMonomialRows r (k + 1) (totalDegreeCutoffMonomialTable r (r - (k + 1)) (k + 1) f))
        (decreasing_rows_shifted_sup hf) (decreasing_rows_shift (decreasingTable_levelTable hf)) (K := ((6 * r : ℕ) : ℝ≥0))
        (fun α i μ _ => supProfile_le_six_mul r k f α i μ) (fun α i μ _ => routing_definedAtLevel_le r (k + 1) f α i μ)
        hc hInd hCFinal hh (ih (by omega)) (hApproxLeAll (k + 1) hHyp)
      rw [supProfile_succ_eq_max]
      convert hmax using 1
      push_cast
      ring
  have hT : ApproxLe (((r : ℝ) + 1) * δ) (ZeroEstimates.Cone.coneSum2 S n (columnCutoffMonomialTable r f)) (normalizedThreePointFibreInterp S n ϖ r 0 f) := by
    have hTangentEq : shiftedProfileSup r r f = columnCutoffMonomialTable r f := funext fun i => funext fun j => funext fun μ => shifted_sup_eq_full_profile i j μ
    have := key r le_rfl
    rwa [hTangentEq] at this
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hScaledDeltaNonneg : 0 ≤ ((r : ℝ) + 1) * δ := by positivity
  have hBoundBox : ApproxLe (((r : ℝ) + 1) * δ) (normalizedThreePointFibreInterp S n ϖ r 0 f) fun E => ((10 * r : ℕ) : ℝ≥0) • partitionValue W E :=
    approx_le_mono (interp_approx_le_ten_mul_partition S hW hp hn hϖ hf) hScaledDeltaNonneg
  have hNormBound : ∀ E : SampleDomain → Fin (r + 1) → ZMod (p ^ n), Uniform2 E → norm2 (fixedProj (normalizedThreePointFibreInterp S n ϖ r 0 f E)) ≤ ((r : ℝ) + 1) * δ :=
    fun E hE => (h0 E hE).trans (le_mul_of_one_le_left hδ (by linarith))
  have hTangentEstimate := dist_sq_le_partition_gram_gap S hW (b := columnCutoffMonomialTable r f) (decreasing_rows_full_profile hf) (K := ((10 * r : ℕ) : ℝ≥0))
    (fun α i μ _ => tangentProfile_le_ten_mul r f α i μ) hh hScaledDeltaNonneg hT hBoundBox hNormBound hE
  have hm : pairing2 (normalizedThreePointFibreInterp S n ϖ r 0 f E) (partitionValue W E) = pairing2 (ZeroEstimates.Cone.coneSum2 S n (columnCutoffMonomialTable r f) E) (partitionValue W E) := by
    rw [gram_interp_partition_eq_mass S hW hp hn hϖ hf hE, gram_coneEval_partition_eq_mass_sum S (decreasing_rows_full_profile hf) hE, ← full_profile_mass_eq (r := r) hf]
    rfl
  rw [hm, sub_self, mul_zero, zero_add] at hTangentEstimate
  rw [dist_comm]
  convert hTangentEstimate using 1
  push_cast
  ring

end ZetaTheory.Full2
