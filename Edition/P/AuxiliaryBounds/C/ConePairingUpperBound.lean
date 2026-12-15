/- Reading edition
Bounds the pairing of an element with the projection of a scaled element by the scaled
Gram pairing of centered reductions plus twice the centered norm.
-/

module

public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones
public import P.AuxiliaryBounds.C.CenteredReductionPairingUpperBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone

theorem pairing_nu_smul_le {A : ArithmeticModel} (h : PlaceBoundByCenteredReduction A) (P : Nat.Primes) (y z : A.M.F) (s : ℝ≥0) :
    (A.pl P).b y ((A.pl P).nu2 (s • z)) ≤
      s * pairing2 (A.restrictValue P y).center2 (A.restrictValue P z).center2 + 2 * norm2 y.center2 := by
  set v := A.pl P with hWitness
  have hm : mass2 (A.M.Sub Unit) = 1 := v.mass_eq_one
  have hy0 : 0 ≤ norm2 y.center2 := dist_nonneg
  have hs0 : (0 : ℝ) ≤ s := s.2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K : ℝ := 2 * s * norm2 y.center2 + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨z₀, hz₀, hfin⟩ := Metric.dense_iff.mp Filtration2.dense_finite_range z (ε / K) (div_pos hε hK0)
  have hd : dist z z₀ < ε / K := by rw [dist_comm]; exact hz₀
  have hDistNonneg : 0 ≤ dist z z₀ := dist_nonneg
  have h0 := pairing_smul_le_centered_gram_add h P y z₀ hfin s
  have hNuSmulDistLe : dist (v.nu2 (s • z)) (v.nu2 (s • z₀)) ≤ s * dist z z₀ :=
    ((v.center_properties _ _).1).trans ((Filtration2.dist_truncation_le hm _ _).trans (le_of_eq (MetricCone.dist_smul_smul2 s z z₀)))
  have h1 := pairing_le_add_centered_norm_mul_dist v y (v.center_properties (s • z) (s • z)).2.1 (v.center_properties (s • z₀) (s • z₀)).2.1
  have hBVariationLe : v.b y (v.nu2 (s • z)) ≤ v.b y (v.nu2 (s • z₀)) + norm2 y.center2 * (s * dist z z₀) :=
    by linarith [mul_le_mul_of_nonneg_left hNuSmulDistLe hy0]
  have h3 := inner_sub_le_norm_mul_dist (A.restrictValue P y).center2 (A.restrictValue P z₀).center2 (A.restrictValue P z).center2
  have hdr : dist (A.restrictValue P z₀).center2 (A.restrictValue P z).center2 ≤ dist z z₀ := by
    rw [centered_reduceFiltration, centered_reduceFiltration]
    have h4 := (ArithmeticModel.lipschitz_reduce P).dist_le_mul z₀.center2 z.center2
    simp only [NNReal.coe_one, one_mul] at h4
    refine h4.trans ((Filtration2.dist_truncation_le hm z₀ z).trans ?_)
    rw [dist_comm]
  have hnr : norm2 (A.restrictValue P y).center2 = norm2 y.center2 := by
    rw [centered_reduceFiltration, ArithmeticModel.norm_reduce]
  rw [hnr] at h3
  have h5 : pairing2 (A.restrictValue P y).center2 (A.restrictValue P z₀).center2 ≤ pairing2 (A.restrictValue P y).center2 (A.restrictValue P z).center2 + norm2 y.center2 * dist z z₀ := by
    have := mul_le_mul_of_nonneg_left hdr hy0
    linarith
  have hScaledGramLe : (s : ℝ) * pairing2 (A.restrictValue P y).center2 (A.restrictValue P z₀).center2 ≤
      s * pairing2 (A.restrictValue P y).center2 (A.restrictValue P z).center2 + s * (norm2 y.center2 * dist z z₀) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h5 hs0
  have h7 : 2 * s * norm2 y.center2 * dist z z₀ ≤ ε := by
    have hScaledDistLeKDist : 2 * s * norm2 y.center2 * dist z z₀ ≤ K * dist z z₀ :=
      mul_le_mul_of_nonneg_right (by rw [hK]; linarith) hDistNonneg
    have hKDistLeEps : K * dist z z₀ ≤ ε := by
      have := mul_le_mul_of_nonneg_left hd.le hK0.le
      rwa [mul_div_cancel₀ _ hK0.ne'] at this
    linarith
  nlinarith [h0, hBVariationLe, hScaledGramLe, h7]

end ZeroEstimates
