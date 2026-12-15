/- Reading edition
Combines Lipschitz estimates for place pairings with contractivity and norm preservation
of centered filtration reduction to bound pairings against scaled filtrations by reduced
centered Gram pairings.
-/

module

public import P.ZeroEstimates.L.LocalPlaceAndReductionStructures
public import P.ZeroEstimates.I.IntegerStepPlacePairingBound
public import P.ZeroEstimates.R.ReductionOfFiltrationOperations
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
public import P.Auxiliary.B.BoundedStepProfilesAndIntegrals
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
public import P.Auxiliary.B.BoxSumAndMonotoneReparametrization
public import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.Field.IntegralModelData
open AuxiliaryTheory MetricCone
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}

theorem place_b_le_add_norm_mul_dist {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏) (y : Filtration2 𝔏) {n n' : v.T.toMeasuredLattice.X}
    (hn : v.volume3 n = 0) (hn' : v.volume3 n' = 0) : v.b y n ≤ v.b y n' + norm2 y.center2 * dist n n' := by
  have hBZeroLeft : ∀ m, v.b 0 m = 0 := by
    intro m
    have h := v.abs_busemann_le 0 m
    rw [Filtration2.truncation_zero] at h
    have h0 : norm2 (0 : Filtration2 𝔏) = 0 := by simp [norm2]
    rw [h0, zero_mul] at h
    exact abs_nonpos_iff.mp h
  have h := ((v.center_properties y 0).2.2.2.2) n n' hn hn'
  rw [hBZeroLeft, hBZeroLeft, sub_zero, sub_zero, Filtration2.truncation_zero] at h
  have h' : dist y.center2 0 = norm2 y.center2 := rfl
  rw [h'] at h
  linarith [(abs_le.mp h).2]

theorem dist_reduceFiltration_centered_le (Z : ReductionData6 B ι R) (y y' : M.F) :
    dist (Z.restrictValue y).center2 (Z.restrictValue y').center2 ≤ dist y y' := by
  rw [← Z.reduce_centered, ← Z.reduce_centered]
  exact (Z.reduceFiltration_dist_le _ _).trans (Filtration2.dist_truncation_le B.stageFactor.mass_eq_one y y')

theorem norm_reduceFiltration_centered (Z : ReductionData6 B ι R) (y : M.F) : norm2 (Z.restrictValue y).center2 = norm2 y.center2 := by
  rw [← Z.reduce_centered]
  exact (Z.degree_reduce _).2

theorem stageFactor_b_smul_le_of_finite (Z : ReductionData6 B ι R) (y z : M.F) (hz : (Set.range z.step).Finite) (s : ℝ≥0) :
    B.stageFactor.b y (B.stageFactor.nu2 (s • z)) ≤ s * pairing2 (Z.restrictValue y).center2 (Z.restrictValue z).center2 + 2 * norm2 y.center2 := by
  set v := B.stageFactor with hWitness
  have hm : mass2 (M.Sub Unit) = 1 := v.mass_eq_one
  set w : M.F := s • z with hw
  set z' : M.F := w.discretize 1 0 one_pos with hz'
  have hStepRangeFinite : (Set.range w.step).Finite := Filtration2.finite_range_smul hz s
  have hZPrimeStepRangeFinite : (Set.range z'.step).Finite := by
    refine hStepRangeFinite.subset ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨_, (Filtration2.step_discretize 1 0 one_pos w a).symm⟩
  have hStepEqStepCeil : ∀ a : ℝ, z'.step a = z'.step ((⌈a⌉ : ℤ) : ℝ) := by
    intro a
    simp [hz', Filtration2.step_discretize]
  have hd : dist w z' ≤ 1 := by
    have h1 := Filtration2.dist_discretize_le (θ := 0) one_pos w
    rwa [hm, Real.sqrt_one, one_mul] at h1
  have hCenterDistLe : dist (v.nu2 w) (v.nu2 z') ≤ 1 :=
    ((v.center_properties w z').1).trans ((Filtration2.dist_truncation_le hm w z').trans hd)
  have h1 := place_b_le_add_norm_mul_dist v y (v.center_properties w w).2.1 (v.center_properties z' z').2.1
  have hy0 : 0 ≤ norm2 y.center2 := dist_nonneg
  have hDistConeLe : v.b y (v.nu2 w) ≤ v.b y (v.nu2 z') + norm2 y.center2 := by nlinarith
  have h2 : v.b y (v.nu2 z') ≤ pairing2 (Z.restrictValue y).center2 (Z.restrictValue z').center2 := stageFactor_b_le_gram_centered Z y hZPrimeStepRangeFinite hStepEqStepCeil
  have h3 := inner_sub_le_norm_mul_dist (Z.restrictValue y).center2 (Z.restrictValue z').center2 (Z.restrictValue w).center2
  have hdr : dist (Z.restrictValue z').center2 (Z.restrictValue w).center2 ≤ 1 := by
    refine (dist_reduceFiltration_centered_le Z z' w).trans ?_
    rw [dist_comm]
    exact hd
  have hReducedCenteredSmul : (Z.restrictValue w).center2 = s • (Z.restrictValue z).center2 := by
    rw [hw, Z.reduce_smul, Filtration2.truncation_smul]
  rw [hReducedCenteredSmul, inner_smul_right2, norm_reduceFiltration_centered] at h3
  rw [hReducedCenteredSmul] at hdr
  have h5 := mul_le_of_le_one_right hy0 hdr
  linarith

theorem b_smul_le_gram_add_norm (Z : ReductionData6 B ι R) (y z : M.F) (s : ℝ≥0) :
    B.stageFactor.b y (B.stageFactor.nu2 (s • z)) ≤ s * pairing2 (Z.restrictValue y).center2 (Z.restrictValue z).center2 + 2 * norm2 y.center2 := by
  set v := B.stageFactor with hWitness
  have hm : mass2 (M.Sub Unit) = 1 := v.mass_eq_one
  have hy0 : 0 ≤ norm2 y.center2 := dist_nonneg
  have hs0 : (0 : ℝ) ≤ s := s.2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K : ℝ := 2 * s * norm2 y.center2 + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨z₀, hz₀, hfin⟩ := Metric.dense_iff.mp Filtration2.dense_finite_range z (ε / K) (div_pos hε hK0)
  have hd : dist z z₀ < ε / K := by rw [dist_comm]; exact hz₀
  have hDistNonneg : 0 ≤ dist z z₀ := dist_nonneg
  have h0 := stageFactor_b_smul_le_of_finite Z y z₀ hfin s
  have hCenterDistLe : dist (v.nu2 (s • z)) (v.nu2 (s • z₀)) ≤ s * dist z z₀ :=
    ((v.center_properties _ _).1).trans ((Filtration2.dist_truncation_le hm _ _).trans (le_of_eq (MetricCone.dist_smul_smul2 s z z₀)))
  have h1 := place_b_le_add_norm_mul_dist v y (v.center_properties (s • z) (s • z)).2.1 (v.center_properties (s • z₀) (s • z₀)).2.1
  have hDistConeLe : v.b y (v.nu2 (s • z)) ≤ v.b y (v.nu2 (s • z₀)) + norm2 y.center2 * (s * dist z z₀) :=
    by linarith [mul_le_mul_of_nonneg_left hCenterDistLe hy0]
  have h3 := inner_sub_le_norm_mul_dist (Z.restrictValue y).center2 (Z.restrictValue z₀).center2 (Z.restrictValue z).center2
  have hdr : dist (Z.restrictValue z₀).center2 (Z.restrictValue z).center2 ≤ dist z z₀ := by
    refine (dist_reduceFiltration_centered_le Z z₀ z).trans (le_of_eq (dist_comm _ _))
  rw [norm_reduceFiltration_centered] at h3
  have h5 : pairing2 (Z.restrictValue y).center2 (Z.restrictValue z₀).center2 ≤ pairing2 (Z.restrictValue y).center2 (Z.restrictValue z).center2 + norm2 y.center2 * dist z z₀ := by
    have := mul_le_mul_of_nonneg_left hdr hy0
    linarith
  have hScaledCenteredLe : (s : ℝ) * pairing2 (Z.restrictValue y).center2 (Z.restrictValue z₀).center2 ≤
      s * pairing2 (Z.restrictValue y).center2 (Z.restrictValue z).center2 + s * (norm2 y.center2 * dist z z₀) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h5 hs0
  have h7 : 2 * s * norm2 y.center2 * dist z z₀ ≤ ε := by
    have hScaledDistLeKDist : 2 * s * norm2 y.center2 * dist z z₀ ≤ K * dist z z₀ :=
      mul_le_mul_of_nonneg_right (by rw [hK]; linarith) hDistNonneg
    have hKDistLeEps : K * dist z z₀ ≤ ε := by
      have := mul_le_mul_of_nonneg_left hd.le hK0.le
      rwa [mul_div_cancel₀ _ hK0.ne'] at this
    linarith
  nlinarith [h0, hDistConeLe, hScaledCenteredLe, h7]

end ZeroEstimates.Field.IntegralModelData
