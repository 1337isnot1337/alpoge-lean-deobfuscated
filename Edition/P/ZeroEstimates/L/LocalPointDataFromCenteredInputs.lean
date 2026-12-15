/- Reading edition
Constructs local point data from prime-indexed inputs and studies rational approximants
whose box sum is close to a reference sum of controlled norm.
-/

module

public import P.ZeroEstimates.I.IndependentSectionMassDefect
public import P.ZeroEstimates.R.RationalApproximationOfFiniteBoxSums
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates

variable (w : Setup2)

def localPointDataOfFamily (Ps : Finset Nat.Primes) (x : Nat.Primes → w.A.M.F) : ArithmeticModel.LocalPointData w.A :=
  ⟨Ps, fun P => (w.A.pl P).nu2 (x P), fun P => ((w.A.pl P).center_properties (x P) 0).2.1⟩

theorem local_point_approximation_of_is_rat {N : ℕ} (hN : 1 ≤ N) (Ps : Finset Nat.Primes) (ν : ArithmeticModel.LocalPointData w.A) (hν : ν.supp = Ps)
    {R D ε' ζ δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (γ ϱ : Nat.Primes → ℝ) (hRhoNonneg : ∀ P ∈ Ps, 0 ≤ ϱ P)
    (b y : Fin N → w.A.M.F) (hy : ∀ i, IsRat w.d (y i) R D)
    (hyb : dist (coneSum Finset.univ y) (coneSum Finset.univ b) ≤ √N * ε')
    (hb : norm2 (coneSum Finset.univ b) ≤ √N * ζ)
    (x : Nat.Primes → w.A.M.F) (hx0 : ∀ P, (x P).mean2 = 0)
    (hxb : ∀ P ∈ Ps, ∀ i, γ P - ε' * ϱ P ≤ (w.A.pl P).b (y i) ((w.A.pl P).nu2 (x P)))
    (hxn : ∀ P ∈ Ps, norm2 (x P) ≤ 3 * N * ϱ P)
    (hDistLe31 : ∀ P ∈ Ps, dist ((w.A.pl P).nu2 (x P)) (ν.n P) ≤ ϱ P) :
    let S : ℝ := N * (R + 2)
    let exponent_le_vanishing_bound : ℝ := N * 2000 * S * Real.log (2 * S / δ)
    ∃ v : w.A.M.F, IsRat w.d v (2 * S) (N * D + exponent_le_vanishing_bound) ∧
      dist v (coneSum Finset.univ b) ≤ √N * ε' + 4 * N * δ ∧
      w.d.adjustedD ν v ≤ N * D - ∑ P ∈ Ps, Real.log P *
        (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P) + exponent_le_vanishing_bound := by
  intro S exponent_le_vanishing_bound
  obtain ⟨v, hvAux, hMulAux, hValEq⟩ := exists_rat_approx_finset_box_sum w (s := (Finset.univ : Finset (Fin N))) (N := N) (by simp) y
    (fun i _ => (hy i).mean) (R := R) (δ := δ) (S := S) (E := 4 * N * δ) (fun _ => D) (fun _ => 0)
    (fun i _ => ⟨y i, hy i, by simp⟩) hδ hδ1 hR rfl (by simp)
  have hSumConstEqND : ∑ _i ∈ (Finset.univ : Finset (Fin N)), D = N * D := by simp
  refine ⟨v, ?_, ?_, ?_⟩
  · simpa [hSumConstEqND] using hvAux
  · calc dist v (coneSum Finset.univ b)
        ≤ dist v (coneSum Finset.univ y) + dist (coneSum Finset.univ y) (coneSum Finset.univ b) := dist_triangle _ _ _
      _ ≤ 4 * N * δ + √N * ε' := add_le_add hMulAux hyb
      _ = √N * ε' + 4 * N * δ := by ring
  · have hNormVUpper : norm2 v ≤ √N * ε' + 4 * N * δ + √N * ζ := by
      have h1 : dist v 0 ≤ dist v (coneSum Finset.univ b) + dist (coneSum Finset.univ b) 0 := dist_triangle _ _ _
      have h2 : dist v (coneSum Finset.univ b) ≤ dist v (coneSum Finset.univ y) + dist (coneSum Finset.univ y) (coneSum Finset.univ b) :=
        dist_triangle _ _ _
      show dist v 0 ≤ _
      have hb' : dist (coneSum Finset.univ b) 0 ≤ √N * ζ := hb
      linarith
    have h1 := hValEq (localPointDataOfFamily w Ps x)
    have hFirstMomentZero : v.mean2 = 0 := hvAux.mean
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hDeltaNonneg : 0 ≤ δ := hδ.le
    have hP : ∀ P ∈ Ps,
        Real.log P * (w.A.pl P).b v ((w.A.pl P).nu2 (x P)) - Real.log P * (w.A.pl P).b v (ν.n P)
          - ∑ i, Real.log P * (w.A.pl P).b (y i) ((w.A.pl P).nu2 (x P))
          + 4 * N * δ * (Real.log P * norm2 (x P))
        ≤ -(Real.log P * (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P)) := by
      intro P hPs
      have hl : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast (P.2.one_lt).le)
      have hlip := abs_pairing_sub_le_dist_right (w.A.pl P) hFirstMomentZero ((w.A.pl P).center_properties (x P) 0).2.1 (ν.volume3 P)
      have hPlaceBound := hRhoNonneg P hPs
      have hac : (w.A.pl P).b v ((w.A.pl P).nu2 (x P)) - (w.A.pl P).b v (ν.n P)
          ≤ (√N * ε' + 4 * N * δ + √N * ζ) * ϱ P := by
        have := (abs_le.mp hlip).2
        have h3 : norm2 v * dist ((w.A.pl P).nu2 (x P)) (ν.n P) ≤ (√N * ε' + 4 * N * δ + √N * ζ) * ϱ P :=
          mul_le_mul hNormVUpper (hDistLe31 P hPs) dist_nonneg (le_trans (normOf_nonneg v) hNormVUpper)
        linarith
      have hSumBLower : (N : ℝ) * (γ P - ε' * ϱ P) ≤ ∑ i, (w.A.pl P).b (y i) ((w.A.pl P).nu2 (x P)) := by
        have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ => hxb P hPs i
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
        linarith
      have hxs : 4 * N * δ * norm2 (x P) ≤ 4 * N * δ * (3 * N * ϱ P) :=
        mul_le_mul_of_nonneg_left (hxn P hPs) (by positivity)
      have hsq : √N * (ε' + ζ) = √N * ε' + √N * ζ := by ring
      have hNN : (N : ℝ) * δ * ϱ P ≤ N ^ 2 * δ * ϱ P := by
        have : (N : ℝ) ≤ N ^ 2 := by nlinarith
        have h0 : 0 ≤ δ * ϱ P := mul_nonneg hDeltaNonneg hPlaceBound
        nlinarith
      have hBDifference : (w.A.pl P).b v ((w.A.pl P).nu2 (x P)) - (w.A.pl P).b v (ν.n P)
          - ∑ i, (w.A.pl P).b (y i) ((w.A.pl P).nu2 (x P)) + 4 * N * δ * norm2 (x P)
          + (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P) ≤ 0 := by
        nlinarith
      have := mul_nonpos_of_nonneg_of_nonpos hl hBDifference
      rw [← Finset.mul_sum]
      linarith [this]
    have hsum := Finset.sum_le_sum hP
    simp only [DegreeTheory.adjustedD, weightedSum7, supportWeight, localPointDataOfFamily] at h1
    rw [DegreeTheory.adjustedD, hν]
    have hDistEqNormFromZero : ∀ P, dist ((w.A.pl P).nu2 (x P)) ImportedChain.o = norm2 (x P) := fun P => by
      rw [(w.A.pl P).dist_center_origin (x P), centered_of_first_moment_zero (hx0 P)]
    simp only [hDistEqNormFromZero] at h1
    have hswap : ∑ i : Fin N, (D - ∑ P ∈ Ps, Real.log P * (w.A.pl P).b (y i) ((w.A.pl P).nu2 (x P)))
        = N * D - ∑ P ∈ Ps, ∑ i, Real.log P * (w.A.pl P).b (y i) ((w.A.pl P).nu2 (x P)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_comm]; simp
    rw [hswap] at h1
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_neg_distrib] at hsum
    linarith

end ZeroEstimates
