/- Reading edition
Builds a projective filtration from profile pairs over a finite set of projective points
and lower-bounds its local pairing by mass, log-integral and partition terms.
-/

module
public import P.AuxiliaryBounds.C.ConeFibreInterpolationInequalities
public import P.AuxiliaryBounds.P.ProjectiveFramesAndLayeredDigitSums
public import P.AuxiliaryBounds.C.ConeFamilyGramComparison
public import P.AuxiliaryBounds.B.BlockMinGramLinearity
public import P.AuxiliaryBounds.M.MeasurablePiecewiseProfileRefinement
public import P.AuxiliaryBounds.C.ConePairingLowerBounds
public import P.AuxiliaryBounds.A.AveragedFiltrationEstimates
public import P.AuxiliaryBounds.C.ConeFibreInterpolationTransfer
public import P.AuxiliaryBounds.C.ConeStabilizerFixedness
public import P.AuxiliaryBounds.C.ConstantFibreInterpolation
public import P.AuxiliaryBounds.F.FiltrationScoreInsertion
public import P.AuxiliaryBounds.P.PairedConeSquaredDistance
public import P.AuxiliaryBounds.S.StabilityOfSupportingFiltrations
public import P.AuxiliaryBounds.D.DyadicWindowApproximation
public import P.AuxiliaryBounds.P.PairingLowerBoundAssembly

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels
open ZeroEstimates.Cone.Invariance2 ZeroEstimates.Cone.WindowPartition ZeroEstimates.PairingLowerBounds

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : SampleDomain → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : SampleDomain → ZMod (p ^ n)}

def projectiveFiltrationOfProfiles (S : Scheme2 D) (n : ℕ) (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (y₀ : W.M.F) (E₁ E₂ : SampleDomain → ZMod (p ^ n)) : FrobeniusProjectiveFiltration p W.M :=
  hEval6 N fun w => pairedCone S n (a w) (c w) E₁ E₂ w ⊞₂ y₀

def totalDefectLogIntegral (p n : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, weightMass p (ZeroEstimates.cut2 p (positiveWeightExcess N (a - c) m))

theorem localPairing_lower_bound2 (hW : StandardWindowConventions) (ha : ∀ w, IsDecreasingProfile n (a w)) (hc : ∀ w, IsDecreasingProfile n (c w))
    (hac : ∀ w m, ∀ μ ∈ admissibleInterval p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ) (hDistZero2 : integratedSquareDifference p n N a c = 0)
    (hk : 3 ≤ N.card) (hE : Uniform2 (pair2 E₁ E₂)) (hDataZ : Indep (pair2 E₁ E₂) Z) (hy₀ : InFixedPolar y₀ ∧ Invariant2 Z y₀) (hWitness : v ∉ N) (hF : IsAdaptedProjectiveBasis E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : SampleDomain → Δ'} (hZ' : Indep L Z') :
    t * mass2 p n (lowerProjectiveProfile N a c) +
        ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (positiveWeightExcess N (a - c) m)) (ZeroEstimates.cut2 p fun μ => min t μ.toNNReal) +
        N.card * t * pairing2 (partitionValue W (pair2 L Z')) y₀ - 3 * t * totalDefectLogIntegral p n N a c / (N.card - 2) ≤
      ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) (t • partitionValue W (pair2 L Z')) (projectiveFiltrationOfProfiles S n N a c y₀ E₁ E₂) := by
  classical
  obtain ⟨index, hIndexLeZ⟩ := pairing_lower_bound_assembly S (y₀ := y₀) hW ha hc hac hk hE hWitness hF t hZ'
  obtain ⟨T, hT⟩ : ∃ T, T = t * mass2 p n (lowerProjectiveProfile N a c) +
        ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (positiveWeightExcess N (a - c) m)) (ZeroEstimates.cut2 p fun μ => min t μ.toNNReal) +
        N.card * t * pairing2 (partitionValue W (pair2 L Z')) y₀ - 3 * t * totalDefectLogIntegral p n N a c / (N.card - 2) := ⟨_, rfl⟩
  rw [← hT]
  have H := projective_filtration_supporting N fun w => pairedCone S n (a w) (c w) E₁ E₂ w ⊞₂ y₀
  have hh : projectiveFiltrationOfProfiles S n N a c y₀ E₁ E₂ = hEval6 N fun w => pairedCone S n (a w) (c w) E₁ E₂ w ⊞₂ y₀ := rfl
  rw [hh]
  set h := hEval6 N fun w => pairedCone S n (a w) (c w) E₁ E₂ w ⊞₂ y₀ with hDef2
  set x := t • partitionValue W (pair2 L Z') with hxDef
  have hs : embed2 (K := PrimeFieldClosure p) p v ∉ N.map (embed2 (K := PrimeFieldClosure p) p) := (Finset.mem_map' _).not.mpr hWitness
  have hfh : h.eval2 (embed2 (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p))) =
      pairedCone S n (upperProjectiveProfile N a c) (lowerProjectiveProfile N a c) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) ⊞₂
        fibreInterp p N (fun _ => y₀) ((0 : ZMod p) : OnePoint (ZMod p)) := by
    rw [hDef2, filtration_generic_fiber_eq]
    have hw := dist_interp_cone_sq_le S hW ha hc hac hk hE hDataZ (y := fun _ => y₀) (fun _ _ => hy₀.2)
      ((0 : ZMod p) : OnePoint (ZMod p))
    rw [hDistZero2] at hw
    exact dist_eq_zero.1 (le_antisymm (by nlinarith [dist_nonneg (x := fibreInterp p N (fun v => pairedCone S n (a v) (c v) E₁ E₂ v ⊞₂ y₀) ((0 : ZMod p) : OnePoint (ZMod p))) (y := pairedCone S n (upperProjectiveProfile N a c) (lowerProjectiveProfile N a c) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) ⊞₂ fibreInterp p N (fun _ => y₀) ((0 : ZMod p) : OnePoint (ZMod p)))]) dist_nonneg)
  obtain ⟨R, hRDef⟩ : ∃ R, R = √(2 * n * (logMeasure p).real Set.univ) := ⟨_, rfl⟩
  obtain ⟨cc, hcc⟩ : ∃ cc : ℝ, cc = N.card * R + R * (2 * N.card) := ⟨_, rfl⟩
  have key : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → T - (index * δ + (norm2 h + cc * δ) * (cc * δ) +
      norm2 x * (√(cc * δ * (2 * norm2 h + cc * δ)) + cc * δ)) ≤ ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) x h := by
    intro δ hδ hδ1
    obtain ⟨ι, hι, U, a', c', hMeasSet, hUAux, hUc, hlo, hst, hint, hClosed, -, hconst, -⟩ :=
      exists_piecewise_linear_profile_refinement hW ha hc hac hδ (Fin.elim0 : Fin 0 → ℝ → ℝ) (fun k => k.elim0)
    have ha' : ∀ w, IsDecreasingProfile n (a' w) := fun w => (hst w).1
    have hc' : ∀ w, IsDecreasingProfile n (c' w) := fun w => (hst w).2
    obtain ⟨γ, φ, hγ, hφ, hGapLe, hfin, hFiberSum, hNormBound⟩ := coneFamily_profile_assembly S hW ha' hc' hint hk hE hMeasSet hUAux hUc
      (fun v _ m i => hconst v m i) hDataZ (y := fun _ => y₀) (fun _ _ => hy₀.2)
    have hUI : ∀ i, U i ⊆ admissibleInterval p := fun i => hUc ▸ Set.subset_iUnion U i
    obtain ⟨hsfin, -, -, hSumAux⟩ := cone_family_properties S hW hk hE hMeasSet hUAux hUI γ hγ hφ
    have hMain := hIndexLeZ δ hδ hδ1 ι U a' c' γ φ hMeasSet hUAux hUc hlo hst hint hClosed hγ hφ hGapLe
    have H' := projective_filtration_supporting N fun w => pairedCone S n (a' w) (c' w) E₁ E₂ w ⊞₂ y₀
    beta_reduce at H H' hNormBound
    set h' := hEval6 N fun w => pairedCone S n (a' w) (c' w) E₁ E₂ w ⊞₂ y₀ with hPrimeDef2
    set η := coneFamily S n N U γ φ E₁ E₂ ⊞₂ hEval6 N fun _ => y₀ with hEtaDef
    have hA : norm2 η ^ 2 + (∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) *
            ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) x (averagedProjectiveFiltration S n N (U q.2) q.1 E₁ E₂) +
          pairing2 x (pairedCone S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) + pairing2 x ((N.card : ℝ≥0) • y₀)) ≤
        ProjectiveFiltration.filtrationScore (N.map (embed2 (K := PrimeFieldClosure p) p)) (fun v =>
          pairedCone S n (a' (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) (c' (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) E₁ E₂
            (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v) ⊞₂ y₀) η + ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) x η := by
      have h1 := hNormBound ((0 : ZMod p) : OnePoint (ZMod p))
      have h2 := hSumAux (insert (embed2 (K := PrimeFieldClosure p) p v) (N.map (embed2 (K := PrimeFieldClosure p) p))) (Function.update (fun v =>
        pairedCone S n (a' (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) (c' (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) E₁ E₂
          (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v) ⊞₂ y₀) (embed2 (K := PrimeFieldClosure p) p v) x)
      have h3 := ProjectiveFiltration.finiteDegree_box_and_score_le (insert (embed2 (K := PrimeFieldClosure p) p v) (N.map (embed2 (K := PrimeFieldClosure p) p))) (Function.update (fun v =>
        pairedCone S n (a' (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) (c' (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) E₁ E₂
          (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v) ⊞₂ y₀) (embed2 (K := PrimeFieldClosure p) p v) x) hsfin (projective_filtration_supporting N fun _ => y₀).fin
      simp only [filtration_score_insert hs, mul_add, Finset.sum_add_distrib] at h2 h3
      rw [projectiveFiltration_const, ProjectiveFiltration.extension_basic] at h3
      rw [ProjectiveFiltration.extension_basic] at h2
      rw [projectiveFiltration_const] at h1
      rw [← ProjectiveFiltration.normFromZero_genericFiber η (embed2 (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p))), hEtaDef,
        hFiberSum ((0 : ZMod p) : OnePoint (ZMod p))]
      rw [projectiveFiltration_const]
      linarith
    have hD : norm2 η ^ 2 ≤ ProjectiveFiltration.filtrationScore (N.map (embed2 (K := PrimeFieldClosure p) p)) (fun v =>
        pairedCone S n (a' (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) (c' (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) E₁ E₂
          (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v) ⊞₂ y₀) η := by
      have h1 := hNormBound ((0 : ZMod p) : OnePoint (ZMod p))
      have h2 := hSumAux (N.map (embed2 (K := PrimeFieldClosure p) p)) (fun v =>
        pairedCone S n (a' (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) (c' (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) E₁ E₂
          (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v) ⊞₂ y₀)
      have h3 := ProjectiveFiltration.finiteDegree_box_and_score_le (N.map (embed2 (K := PrimeFieldClosure p) p)) (fun v =>
        pairedCone S n (a' (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) (c' (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) E₁ E₂
          (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v) ⊞₂ y₀) hsfin (projective_filtration_supporting N fun _ => y₀).fin
      rw [← ProjectiveFiltration.normFromZero_genericFiber η (embed2 (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p))), hEtaDef,
        hFiberSum ((0 : ZMod p) : OnePoint (ZMod p))]
      linarith
    have hσ : ∑ v ∈ N.map (embed2 (K := PrimeFieldClosure p) p),
        dist (pairedCone S n (a (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) (c (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) E₁ E₂
          (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v) ⊞₂ y₀)
          (pairedCone S n (a' (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) (c' (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) E₁ E₂
          (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v) ⊞₂ y₀) ≤ N.card * (R * δ) := by
      rw [Finset.sum_map]
      simp only [ImportedGap.invFun_projective_embedding]
      have := sum_dist_pairedCone_le S (N := N) ha hc ha' hc' hE hδ.le hClosed y₀
      rw [hRDef]
      exact this
    have hρ : dist (h.eval2 (embed2 (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p))))
        (η.eval2 (embed2 (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p)))) ≤ R * (2 * N.card * δ) := by
      rw [hfh, hEtaDef, hFiberSum ((0 : ZMod p) : OnePoint (ZMod p))]
      refine (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
      rw [dist_self, add_zero, hRDef]
      exact dist_pairedCone_projective_le S hW ha hc hac ha' hc' hint hE hδ.le hClosed _
    have hcon := localPairing_lower_bound3 (h := h) H' hfin (embed2 (K := PrimeFieldClosure p) p v) x hA
    have hdi := dist_le_of_supporting_filtrations H H' hfin hD
    have hRel := H.dist_le2 H'
    beta_reduce at hdi hRel
    have he : cc * δ = N.card * (R * δ) + R * (2 * N.card * δ) := by rw [hcc]; ring
    have hRNonneg : 0 ≤ R := hRDef ▸ Real.sqrt_nonneg _
    have hCardRNonneg : 0 ≤ (N.card : ℝ) * (R * δ) := by positivity
    have hRCardNonneg : 0 ≤ R * (2 * N.card * δ) := by positivity
    have hCcDeltaNonneg : 0 ≤ cc * δ := by rw [he]; positivity
    have hNormClose : norm2 η ≤ norm2 h + R * (2 * N.card * δ) ∧ norm2 h ≤ norm2 η + R * (2 * N.card * δ) := by
      rw [← ProjectiveFiltration.normFromZero_genericFiber η (embed2 (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p))),
        ← ProjectiveFiltration.normFromZero_genericFiber h (embed2 (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p)))]
      have t1 := dist_triangle (η.eval2 (embed2 (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p))))
        (h.eval2 (embed2 (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p)))) 0
      have t2 := dist_triangle (h.eval2 (embed2 (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p))))
        (η.eval2 (embed2 (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p)))) 0
      have hDistComm := dist_comm (h.eval2 (embed2 (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p))))
        (η.eval2 (embed2 (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p))))
      unfold MetricCone.norm2
      constructor <;> linarith
    have hNormPrimeLe : norm2 h' ≤ norm2 h + N.card * (R * δ) := by
      have t := dist_triangle h' h 0
      have hDistComm := dist_comm h h'
      unfold MetricCone.norm2
      linarith
    have d1 : norm2 h' - norm2 η ≤ cc * δ := by rw [he]; linarith [hNormClose.2]
    have hSqDiffLe : norm2 h' ^ 2 - norm2 η ^ 2 ≤ cc * δ * (2 * norm2 h + cc * δ) := by
      have d2 : 0 ≤ norm2 h' + norm2 η := add_nonneg (normOf_nonneg _) (normOf_nonneg _)
      have d3 : norm2 h' + norm2 η ≤ 2 * norm2 h + cc * δ := by rw [he]; linarith [hNormClose.1]
      nlinarith [mul_le_mul_of_nonneg_right d1 d2, mul_le_mul_of_nonneg_left d3 hCcDeltaNonneg]
    have hSqrtLe := Real.sqrt_le_sqrt hSqDiffLe
    have hDistLe : dist η h ≤ √(cc * δ * (2 * norm2 h + cc * δ)) + cc * δ := by
      have : (N.card : ℝ) * (R * δ) ≤ cc * δ := by rw [he]; linarith
      linarith
    have hMulDistLe := mul_le_mul_of_nonneg_left hDistLe (normOf_nonneg x)
    have hNormMulLe : norm2 η * (norm2 h' - norm2 η) ≤ (norm2 h + cc * δ) * (cc * δ) :=
      (mul_le_mul_of_nonneg_left d1 (normOf_nonneg η)).trans
        (mul_le_mul_of_nonneg_right (by rw [he]; linarith [hNormClose.1]) hCcDeltaNonneg)
    have hgs : windowedProfileGap p n N a c = totalDefectLogIntegral p n N a c := rfl
    rw [hgs] at hMain
    linarith only [hcon, hMain, hMulDistLe, hNormMulLe, hT]
  have hc : Continuous fun δ : ℝ => T - (index * δ + (norm2 h + cc * δ) * (cc * δ) +
      norm2 x * (√(cc * δ * (2 * norm2 h + cc * δ)) + cc * δ)) := by fun_prop
  have hf : Filter.Tendsto (fun δ : ℝ => T - (index * δ + (norm2 h + cc * δ) * (cc * δ) +
      norm2 x * (√(cc * δ * (2 * norm2 h + cc * δ)) + cc * δ))) (nhdsWithin 0 (Set.Ioi 0)) (nhds T) := by
    have := hc.tendsto 0
    simp only [mul_zero, zero_mul, add_zero, Real.sqrt_zero, sub_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  refine le_of_tendsto hf ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ
  exact key δ hδ.1 hδ.2.le

end ZeroEstimates.Cone
