/- Reading edition
Shows layered digit sums, cone sums and monomial sums depend only on weights inside the
admissible window, then bounds the distance between interpolated fibre sums and cone sums
by an explicit square root.
-/

module
public import P.Zeta.P.ProfileControlledApproxEstimate
public import P.Zeta.F.FibreInterpConeDistanceBound
public import P.Zeta.S.ShellPointTriangularInvariance

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.UniformProfileFilter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W}

private theorem layeredDigitSum_congr_on_window (S : AuxiliaryTheory.CoordinateModels.Scheme2 D) (n : ℕ) {a a' : ℕ → ℝ → ℝ≥0}
    (h : ∀ j, ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow p, a j μ = a' j μ) (E : SampleDomain → ZMod (p ^ n)) :
    ZeroEstimates.layeredDigitSum S n a E = ZeroEstimates.layeredDigitSum S n a' E := by
  unfold ZeroEstimates.layeredDigitSum
  refine finsetBoxSum_congr fun j _ => ?_
  congr 1
  funext μ
  by_cases hμ : μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow p
  · simp [ZeroEstimates.cut2, Set.indicator_of_mem hμ, h j μ hμ, h (j + 1) μ hμ]
  · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]

private theorem cone_congr_on_window (S : AuxiliaryTheory.CoordinateModels.Scheme2 D) (n : ℕ) {σ : Type} [Fintype σ] {a a' : σ → ℕ → ℝ → ℝ≥0}
    (h : ∀ α j, ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow p, a α j μ = a' α j μ) (E : SampleDomain → σ → ZMod (p ^ n)) :
    ZeroEstimates.Cone.coneSum2 S n a E = ZeroEstimates.Cone.coneSum2 S n a' E := by
  unfold ZeroEstimates.Cone.coneSum2
  exact finsetBoxSum_congr fun α _ => layeredDigitSum_congr_on_window S n (h α) _

private theorem monomial_congr_on_window (S : AuxiliaryTheory.CoordinateModels.Scheme2 D) (n : ℕ) {r : ℕ} {a a' : ProfileFamily r}
    (h : ∀ i j, ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow p, a i j μ = a' i j μ) (Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)) (v : IntegralProjectivePoint) :
    nodeShellPoint S n a Z v = nodeShellPoint S n a' Z v := by
  cases v with
  | none => exact cone_congr_on_window S n (fun i => h (Fin.rev i)) Z
  | some t => exact cone_congr_on_window S n h _

private theorem weight_mul_auxNode_eq (ϖ : ℝ≥0) (v : Fin 3) : ϖ * nodeWeight (nodeOfIndex2 v) = 5 * ϖ * (complementWeight v).toNNReal := by
  apply NNReal.eq
  fin_cases v <;> simp [nodeWeight, nodeOfIndex2, complementWeight, A] <;> norm_num <;> ring

theorem dist_fibreInterp_cone_le (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {κ m : ℕ}
    (hMLtP : m < (P : ℕ)) {ϖ : ℝ≥0} (hϖ : 1 ≤ ϖ) {𝒥 : Set ℝ} (hMeasurable3 : MeasurableSet 𝒥)
    (hSetBound2 : 𝒥 ⊆ Set.Ici (10 * (ϖ : ℝ))) (E : CoordIndex2 κ m → SampleDomain → ZMod ((P : ℕ) ^ sc.n))
    (hE : Uniform2 fun o α => E α o) :
    dist ((w.core P).shiftIncrement (ϖ⁻¹ • fibreInterp (P : ℕ) (nodeLevels P) (fun x => (ϖ * nodeWeight (nodeOfIndex2 (nodeIndex P x))) •
        coneSum Finset.univ fun k : Fin κ =>
          nodeShellPoint (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) •
            ZeroEstimates.Cone.prefixProfile sc.n (𝒥.indicator fun _ => (1 : ℝ≥0)))
            (fun o i => E (k, i) o) (nodeOfIndex2 (nodeIndex P x))) (IntegralProjectivePoint.weightLevelSet P (some 0))))
      ((w.core P).shiftIncrement (((5 * m : ℕ) : ℝ≥0) • coneSum Finset.univ fun k : Fin κ =>
        ZeroEstimates.Cone.coneSum2 (w.sys P h7) sc.n
          (fun _ : Fin (m + 1) => ZeroEstimates.Cone.prefixProfile sc.n (𝒥.indicator fun _ => (1 : ℝ≥0)))
          (fun o i => E (k, i) o))) ≤
      Real.sqrt (κ * ((m + 1) * m ^ 2 * sc.n * Real.log P)) / ϖ := by
  have hSetEqIoo : AuxiliaryTheory.CoordinateModels.admissibleWindow (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ) := w.uniform_zilber_pink_of_reduction.1 P
  have hVarpiNeZero : ϖ ≠ 0 := (lt_of_lt_of_le one_pos hϖ).ne'
  set γ : ℝ → ℝ≥0 := 𝒥.indicator fun _ => (1 : ℝ≥0) with hGammaDef2
  set J' : Set ℝ := 𝒥 ∩ AuxiliaryTheory.CoordinateModels.admissibleWindow (P : ℕ) with hJ'
  set γ' : ℝ → ℝ≥0 := J'.indicator fun _ => (1 : ℝ≥0) with hIndicator4
  have hγ : ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow (P : ℕ), γ μ = γ' μ := by
    intro μ hμ
    by_cases h : μ ∈ 𝒥
    · rw [hGammaDef2, hIndicator4, Set.indicator_of_mem h, Set.indicator_of_mem (show μ ∈ J' from ⟨h, hμ⟩)]
    · rw [hGammaDef2, hIndicator4, Set.indicator_of_notMem h,
        Set.indicator_of_notMem (show μ ∉ J' from fun h' => h h'.1)]
  have hWindowSpec : ∀ j, ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow (P : ℕ),
      ZeroEstimates.Cone.prefixProfile sc.n γ j μ = ZeroEstimates.Cone.prefixProfile sc.n γ' j μ := by
    intro j μ hμ
    unfold ZeroEstimates.Cone.prefixProfile
    split_ifs
    · exact hγ μ hμ
    · rfl
  have hJMeasurable : MeasurableSet J' := hMeasurable3.inter (hSetEqIoo ▸ measurableSet_Ioo)
  have hmeas : Measurable γ' := measurable_const.indicator hJMeasurable
  have hGammaBounded : ∃ B : ℝ≥0, ∀ μ, γ' μ ≤ B := ⟨1, fun μ => by
    rw [hIndicator4]; unfold Set.indicator; split_ifs <;> simp⟩
  have hst : ZeroEstimates.IsDecreasingProfile sc.n (ZeroEstimates.Cone.prefixProfile sc.n γ') := ZeroEstimates.Cone.isDecreasingProfile_truncatedRamp hmeas hGammaBounded le_rfl
  have hUT : IsDecreasingTable sc.n (descendingProfileFamily m sc.n γ') := fun i => by
    unfold descendingProfileFamily
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0]
    obtain ⟨h1, ⟨B, h2⟩, h3, h4⟩ := hst
    refine ⟨fun j => by rw [Pi.smul_apply]; exact (h1 j).const_smul _, ⟨((m - (i : ℕ) : ℕ) : ℝ≥0) * B, fun j μ => ?_⟩,
      fun j μ => ?_, fun j hj => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h2 j μ) (by positivity)
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h3 j μ) (by positivity)
    · rw [Pi.smul_apply, h4 j hj, _root_.smul_zero]
  set Z : SampleDomain → Fin κ → Fin (m + 1) → ZMod ((P : ℕ) ^ sc.n) := fun ω k i => E (k, i) ω with blockMatrix
  have hZNondeg : Uniform2 Z := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hE (Equiv.curry _ _ _)
  have hZCoordNondeg : ∀ k, Uniform2 fun ω => Z ω k := Uniform2.one2 (E := fun k ω => Z ω k) hZNondeg
  have hJSubsetWindow : J' ⊆ Set.Ici (2 * (((5 : ℝ≥0) * ϖ : ℝ≥0) : ℝ)) ∩ AuxiliaryTheory.CoordinateModels.admissibleWindow (P : ℕ) := by
    intro μ hμ
    refine ⟨?_, hμ.2⟩
    have := hSetBound2 hμ.1
    simp only [Set.mem_Ici] at this ⊢
    push_cast
    linarith
  have key := fibreInterp_sum_dist_sq_le (w.sys P h7) w.uniform_zilber_pink_of_reduction sc.one_le_n h7 hMLtP hZNondeg hJMeasurable hJSubsetWindow
  have hL : (fun x => (ϖ * nodeWeight (nodeOfIndex2 (nodeIndex P x))) • coneSum Finset.univ fun k : Fin κ =>
      nodeShellPoint (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • ZeroEstimates.Cone.prefixProfile sc.n γ)
        (fun o i => E (k, i) o) (nodeOfIndex2 (nodeIndex P x))) =
      fun x => coneSum Finset.univ fun k : Fin κ =>
        nodeShellPoint (w.sys P h7) sc.n (((5 : ℝ≥0) * ϖ * (complementWeight (nodeIndex P x)).toNNReal) • descendingProfileFamily m sc.n γ')
          (fun ω => Z ω k) (nodeOfIndex2 (nodeIndex P x)) := by
    funext x
    rw [weight_mul_auxNode_eq, smul_box_sum]
    refine finsetBoxSum_congr fun k _ => ?_
    rw [windowTerm_smul (w.sys P h7) hUT _ (hZCoordNondeg k)]
    congr 1
    refine monomial_congr_on_window (w.sys P h7) sc.n (fun i j μ hμ => ?_) _ _
    simp only [descendingProfileFamily, Pi.smul_apply]
    rw [hWindowSpec j μ hμ]
  have hConeSum : (coneSum Finset.univ fun k : Fin κ => ZeroEstimates.Cone.coneSum2 (w.sys P h7) sc.n
      (fun _ : Fin (m + 1) => ZeroEstimates.Cone.prefixProfile sc.n γ) (fun o i => E (k, i) o)) =
      coneSum Finset.univ fun k : Fin κ => ZeroEstimates.Cone.coneSum2 (w.sys P h7) sc.n
        (fun _ : Fin (m + 1) => ZeroEstimates.Cone.prefixProfile sc.n γ') fun ω => Z ω k :=
    finsetBoxSum_congr fun k _ => cone_congr_on_window (w.sys P h7) sc.n (fun _ j μ hμ => hWindowSpec j μ hμ) _
  have hConeSum2 : (coneSum Finset.univ fun k : Fin κ => ZeroEstimates.Cone.coneSum2 (w.sys P h7) sc.n
      (fun _ : Fin (m + 1) => ((5 : ℝ≥0) * ϖ * (m : ℝ≥0)) • ZeroEstimates.Cone.prefixProfile sc.n γ') fun ω => Z ω k) =
      ((5 : ℝ≥0) * ϖ * (m : ℝ≥0)) • coneSum Finset.univ fun k : Fin κ => ZeroEstimates.Cone.coneSum2 (w.sys P h7) sc.n
        (fun _ : Fin (m + 1) => ZeroEstimates.Cone.prefixProfile sc.n γ') fun ω => Z ω k := by
    rw [smul_box_sum]
    exact finsetBoxSum_congr fun k _ => ZeroEstimates.Cone.cone_sum_smul (w.sys P h7) (fun _ => hst) _ (hZCoordNondeg k)
  have hc : ((5 * m : ℕ) : ℝ≥0) = ϖ⁻¹ * ((5 : ℝ≥0) * ϖ * (m : ℝ≥0)) := by
    field_simp
    push_cast
    ring
  rw [hL, hConeSum, hc, ← smul_smul, ← hConeSum2, (w.core P).isometry_pushforward.dist_eq, MetricCone.dist_smul_smul,
    div_eq_inv_mul, NNReal.coe_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (le_abs_self _).trans (Real.abs_le_sqrt key)

end ZetaTheory.Filter.UniformProfileFilter
