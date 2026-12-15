/- Reading edition
Defines a node family replacing two nodes by graded shells and computes its fibre
interpolation as a scaled shell point plus a constant finite shell.
-/

module
public import P.Zeta.B.BinomialShellPointDefinitions
public import P.CoordinateModels.E.ExtendedFiltrationForCofiniteBlocks
public import P.Zeta.P.PairNodeComputation
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.P.PairReplacedGramLowerBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ}
  {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}

open Classical in
def pairReplacedFamily (U : Set ℝ) (a : ProfileFamily r) (Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)) (v₁ v₂ : OnePoint (ZMod p))
    (ℓ : OnePoint (ZMod p) → IntegralProjectivePoint) (v : OnePoint (ZMod p)) : W.M.F :=
  if v = v₁ ∨ v = v₂ then nodeShellPoint S n (descendingProfileFamily r n (indicatorWeight U)) Z (ℓ v) else nodeShellPoint S n a Z (ℓ v)

open Classical in
theorem fibreInterp_pairReplaced_eq (hW : ZeroEstimates.StandardWindowConventions) (hn : 1 ≤ n) (hDataZ : Uniform2 Z) {U : Set ℝ} (hUo : IsOpen U)
    (hUI : U ⊆ admissibleWindow p) {lam : ℝ≥0} (hLamSpec : withinBounds p (indicatorWeight U) lam) {a : ProfileFamily r} (ha : IsDecreasingTable n a)
    (haI : isInterlaced p a) (hBounded12 : isGapBounded p (fun μ => μ.toNNReal) a) (haU : ∀ i j, ∀ μ ∉ U, a i j μ = 0)
    {v₁ v₂ : OnePoint (ZMod p)} (h₁₂ : v₁ ≠ v₂) {K : Finset (OnePoint (ZMod p))} (h₁ : v₁ ∉ K)
    (h₂ : v₂ ∉ K) (ℓ : OnePoint (ZMod p) → IntegralProjectivePoint) (hℓ : ∀ v, (ℓ v).weightLevelSet p = v) (s : OnePoint (ZMod p)) :
    fibreInterp p (insert v₁ (insert v₂ K)) (pairReplacedFamily S U a Z v₁ v₂ ℓ) s =
      (K.card : ℝ≥0) • nodeShellPoint S n a Z (ℓ s) ⊞₂ finiteShellPoint S n (constantProfileFamily r n (indicatorWeight U)) Z 0 := by
  set A := nodeShellPoint S n a Z (ℓ s) with hA
  set V := finiteShellPoint S n (constantProfileFamily r n (indicatorWeight U)) Z 0 with hV
  set κ : ℝ≥0 := (K.card : ℝ≥0) with hκ
  have hKappaEqCard : (κ : ℝ) = K.card := by simp [hκ]
  have hNodeNormEq : ∀ u : IntegralProjectivePoint, norm2 (nodeShellPoint S n a Z u) = norm2 A := by
    intro u
    have h1 := gram_nodeShellPoint_same S ha ha hDataZ u
    have h2 := gram_nodeShellPoint_same S ha ha hDataZ (ℓ s)
    rw [inner_self] at h1 h2
    exact (pow_left_inj₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).mp (h1.trans h2.symm)
  have hm₁ : v₁ ∉ insert v₂ K := by simp [h₁₂, h₁]
  have hd : dist (fibreInterp p (insert v₁ (insert v₂ K)) (pairReplacedFamily S U a Z v₁ v₂ ℓ) s) V ≤ (κ : ℝ) * norm2 A := by
    have hP := PairNodeComputation.fibreInterp_pairOnly_eq S hW hn hDataZ hUo hUI hLamSpec h₁₂ h₁ h₂ ℓ hℓ s
    rw [← hV] at hP
    rw [← hP]
    refine (AuxiliaryTheory.PrimeCoordinates.ImportedGap.dist_fibre_interp_le_sum_dist _ _).trans ?_
    rw [Finset.sum_insert hm₁, Finset.sum_insert h₂]
    have e1 : dist (pairReplacedFamily S U a Z v₁ v₂ ℓ v₁) (PairNodeComputation.pairOnlyFamily S U Z v₁ v₂ ℓ v₁) = 0 := by
      simp [pairReplacedFamily, PairNodeComputation.pairOnlyFamily]
    have e2 : dist (pairReplacedFamily S U a Z v₁ v₂ ℓ v₂) (PairNodeComputation.pairOnlyFamily S U Z v₁ v₂ ℓ v₂) = 0 := by
      simp [pairReplacedFamily, PairNodeComputation.pairOnlyFamily]
    have hSumDistEq : ∑ v ∈ K, dist (pairReplacedFamily S U a Z v₁ v₂ ℓ v) (PairNodeComputation.pairOnlyFamily S U Z v₁ v₂ ℓ v) =
        ∑ _v ∈ K, norm2 A := by
      refine Finset.sum_congr rfl fun v hVMem => ?_
      have hv1 : v ≠ v₁ := fun e => h₁ (e ▸ hVMem)
      have hVNeSecond : v ≠ v₂ := fun e => h₂ (e ▸ hVMem)
      simp only [pairReplacedFamily, PairNodeComputation.pairOnlyFamily, hv1, hVNeSecond, or_self, if_false]
      exact hNodeNormEq (ℓ v)
    rw [e1, e2, hSumDistEq, Finset.sum_const, nsmul_eq_mul, hKappaEqCard]
    simp
  have hCardNormSqAddGramLe : (K.card : ℝ) * norm2 A ^ 2 + pairing2 V A ≤
      pairing2 (fibreInterp p (insert v₁ (insert v₂ K)) (pairReplacedFamily S U a Z v₁ v₂ ℓ) s) A :=
    PairNodeComputation.gram_fibreInterp_pairReplaced_lower S hW hn hDataZ hUo hUI hLamSpec ha haI hBounded12 haU h₁₂ h₁ h₂ ℓ hℓ s
  set h := fibreInterp p (insert v₁ (insert v₂ K)) (pairReplacedFamily S U a Z v₁ v₂ ℓ) s with hh
  have hGramSmulAddLe : (κ : ℝ) * pairing2 h A + pairing2 h V ≤ pairing2 h (κ • A ⊞₂ V) := by
    have h1 := MetricCone.inner_box_left_of_compatible h (κ • A) V
    have e : pairing2 h (κ • A) = κ * pairing2 h A := by
      have h2 := MetricCone.inner_smul_smul 1 κ h A
      rwa [one_smul, NNReal.coe_one, one_mul] at h2
    linarith
  have hGramSmulLeft : pairing2 (κ • A) V = κ * pairing2 A V := by
    have h2 := MetricCone.inner_smul_smul κ 1 A V
    rwa [one_smul, NNReal.coe_one, mul_one] at h2
  have hDistSqLe2 : dist h V ^ 2 ≤ ((κ : ℝ) * norm2 A) ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
  rw [MetricCone.dist_sq_eq_norm_sq_sub_inner] at hDistSqLe2
  have hc := MetricCone.inner_comm V A
  have hKappaNonneg : (0 : ℝ) ≤ κ := κ.2
  have hmul := mul_le_mul_of_nonneg_left hCardNormSqAddGramLe hKappaNonneg
  have hsq : dist h (κ • A ⊞₂ V) ^ 2 ≤ 0 := by
    rw [MetricCone.dist_sq_eq_norm_sq_sub_inner, MetricCone.normOf_box_sq, MetricCone.normOf_smul, hGramSmulLeft]
    rw [hKappaEqCard] at hGramSmulAddLe hDistSqLe2 hmul ⊢
    nlinarith
  have hle : dist h (κ • A ⊞₂ V) ≤ 0 := by nlinarith [dist_nonneg (x := h) (y := κ • A ⊞₂ V)]
  exact dist_le_zero.mp hle

end ZetaTheory.ProjectiveLineShells
