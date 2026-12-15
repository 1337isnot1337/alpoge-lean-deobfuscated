/- Reading edition
Shows that centering commutes with reduction and bounds local pairings using distances
between zero-volume points and Gram products of centered reductions.
-/

module

public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones
public import P.Auxiliary.G.GeneratedSubobjectsAndReduction
public import P.Auxiliary.B.BoundedStepProfilesAndIntegrals
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
public import P.Auxiliary.B.BoxSumAndMonotoneReparametrization
public import P.Auxiliary.C.ConeMetricInnerProductLemmas

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone

theorem centered_reduceFiltration {A : ArithmeticModel} (P : Nat.Primes) (y : A.M.F) : (A.restrictValue P y).center2 = A.restrictValue P y.center2 := by
  simp only [Filtration2.center2, ArithmeticModel.degree_reduce, ArithmeticModel.reduce_translate]

theorem pairing_le_add_centered_norm_mul_dist {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏) (y : Filtration2 𝔏) {n n' : v.T.toMeasuredLattice.X}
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

theorem pairing_smul_le_centered_gram_add {A : ArithmeticModel} (h : PlaceBoundByCenteredReduction A) (P : Nat.Primes) (y z : A.M.F)
    (hz : (Set.range z.step).Finite) (s : ℝ≥0) :
    (A.pl P).b y ((A.pl P).nu2 (s • z)) ≤
      s * pairing2 (A.restrictValue P y).center2 (A.restrictValue P z).center2 + 2 * norm2 y.center2 := by
  set v := A.pl P with hWitness
  have hm : mass2 (A.M.Sub Unit) = 1 := v.mass_eq_one
  set w : A.M.F := s • z with hw
  set z' : A.M.F := w.discretize 1 0 one_pos with hz'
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
  have hDistNuLeOne : dist (v.nu2 w) (v.nu2 z') ≤ 1 :=
    ((v.center_properties w z').1).trans ((Filtration2.dist_truncation_le hm w z').trans hd)
  have h1 := pairing_le_add_centered_norm_mul_dist v y (v.center_properties w w).2.1 (v.center_properties z' z').2.1
  have hy0 : 0 ≤ norm2 y.center2 := dist_nonneg
  have hBLeAddNorm : v.b y (v.nu2 w) ≤ v.b y (v.nu2 z') + norm2 y.center2 := by nlinarith
  have h2 : v.b y (v.nu2 z') ≤ pairing2 (A.restrictValue P y).center2 (A.restrictValue P z').center2 := h P y z' hZPrimeStepRangeFinite hStepEqStepCeil
  have h3 := inner_sub_le_norm_mul_dist (A.restrictValue P y).center2 (A.restrictValue P z').center2 (A.restrictValue P w).center2
  have hdr : dist (A.restrictValue P z').center2 (A.restrictValue P w).center2 ≤ 1 := by
    rw [centered_reduceFiltration, centered_reduceFiltration]
    have h4 := (ArithmeticModel.lipschitz_reduce P).dist_le_mul z'.center2 w.center2
    simp only [NNReal.coe_one, one_mul] at h4
    refine h4.trans ((Filtration2.dist_truncation_le hm z' w).trans ?_)
    rw [dist_comm]
    exact hd
  have hnr : norm2 (A.restrictValue P y).center2 = norm2 y.center2 := by
    rw [centered_reduceFiltration, ArithmeticModel.norm_reduce]
  have hCenteredEqSmul : (A.restrictValue P w).center2 = s • (A.restrictValue P z).center2 := by
    rw [hw, ArithmeticModel.reduce_smul, Filtration2.truncation_smul]
  rw [hCenteredEqSmul, inner_smul_right2, hnr] at h3
  rw [hCenteredEqSmul] at hdr
  have h5 := mul_le_of_le_one_right hy0 hdr
  linarith

end ZeroEstimates
