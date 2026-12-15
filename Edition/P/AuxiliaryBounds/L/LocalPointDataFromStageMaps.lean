/- Reading edition
Packages stage projections into local point data and states an estimate for it combining
rational approximations, norm bounds and pairing lower bounds.
-/

module
public import P.AuxiliaryBounds.A.AdaptedPathMassDefectOverField
public import P.AuxiliaryBounds.N.NumberFieldBoxSumApproximation
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

def localPointDataOfStage (Ps : Finset (Place2 L)) (x : Place2 L → w.W.M.F) : w.LocalPointData :=
  ⟨Ps, fun p => (w.stageFactor p).nu2 (x p), fun p => ((w.stageFactor p).center_properties (x p) 0).2.1⟩

theorem local_point_estimate {N : ℕ} (hN : 1 ≤ N) (Ps : Finset (Place2 L)) (ν : w.LocalPointData) (hν : ν.supp = Ps)
    {R D ε' ζ δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (γ ϱ : Place2 L → ℝ) (hRhoNonneg : ∀ p ∈ Ps, 0 ≤ ϱ p)
    (b y : Fin N → w.W.M.F) (hy : ∀ i, w.IsRat (y i) R D)
    (hyb : dist (coneSum Finset.univ y) (coneSum Finset.univ b) ≤ √N * ε')
    (hb : norm2 (coneSum Finset.univ b) ≤ √N * ζ)
    (x : Place2 L → w.W.M.F) (hx0 : ∀ p, InFixedPolar (x p))
    (hxb : ∀ p ∈ Ps, ∀ i, γ p - ε' * ϱ p ≤ (w.stageFactor p).b (y i) ((w.stageFactor p).nu2 (x p)))
    (hxn : ∀ p ∈ Ps, norm2 (x p) ≤ 3 * N * ϱ p)
    (hDistLe21 : ∀ p ∈ Ps, dist ((w.stageFactor p).nu2 (x p)) (ν.n p) ≤ ϱ p) :
    let S : ℝ := N * (R + 2)
    let exponent_le_vanishing_bound : ℝ := N * w.supportedSet * S * Real.log (2 * S / δ)
    ∃ v : w.W.M.F, w.IsRat v (2 * S) (N * D + exponent_le_vanishing_bound) ∧
      dist v (coneSum Finset.univ b) ≤ √N * ε' + 4 * N * δ ∧
      w.adjustedD ν v ≤ N * D - ∑ p ∈ Ps, w.logPrimeWeight p *
        (N * (γ p - ε' * ϱ p) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ p) + exponent_le_vanishing_bound := by
  intro S exponent_le_vanishing_bound
  obtain ⟨v, hvAux, hMulAux, hValEq⟩ := exists_finset_box_sum_height_approx w (s := (Finset.univ : Finset (Fin N))) (N := N) (by simp) y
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
    have h1 := hValEq (localPointDataOfStage w Ps x)
    have hFirstMomentZero : v.mean2 = 0 := hvAux.mean
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hDeltaNonneg : 0 ≤ δ := hδ.le
    have hP : ∀ P ∈ Ps,
        w.logPrimeWeight P * (w.stageFactor P).b v ((w.stageFactor P).nu2 (x P)) - w.logPrimeWeight P * (w.stageFactor P).b v (ν.n P)
          - ∑ i, w.logPrimeWeight P * (w.stageFactor P).b (y i) ((w.stageFactor P).nu2 (x P))
          + 4 * N * δ * (w.logPrimeWeight P * norm2 (x P))
        ≤ -(w.logPrimeWeight P * (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P)) := by
      intro P hPs
      have hl : 0 ≤ w.logPrimeWeight P := div_nonneg (Real.log_nonneg (by exact_mod_cast (P.1.P.2.one_lt).le)) (Nat.cast_nonneg _)
      have hlip := abs_pairing_sub_le_dist_right (w.stageFactor P) hFirstMomentZero ((w.stageFactor P).center_properties (x P) 0).2.1 (ν.volume3 P)
      have hPSpec := hRhoNonneg P hPs
      have hac : (w.stageFactor P).b v ((w.stageFactor P).nu2 (x P)) - (w.stageFactor P).b v (ν.n P)
          ≤ (√N * ε' + 4 * N * δ + √N * ζ) * ϱ P := by
        have := (abs_le.mp hlip).2
        have h3 : norm2 v * dist ((w.stageFactor P).nu2 (x P)) (ν.n P) ≤ (√N * ε' + 4 * N * δ + √N * ζ) * ϱ P :=
          mul_le_mul hNormVUpper (hDistLe21 P hPs) dist_nonneg (le_trans (normOf_nonneg v) hNormVUpper)
        linarith
      have hScaledGammaLeSum : (N : ℝ) * (γ P - ε' * ϱ P) ≤ ∑ i, (w.stageFactor P).b (y i) ((w.stageFactor P).nu2 (x P)) := by
        have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ => hxb P hPs i
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
        linarith
      have hxs : 4 * N * δ * norm2 (x P) ≤ 4 * N * δ * (3 * N * ϱ P) :=
        mul_le_mul_of_nonneg_left (hxn P hPs) (by positivity)
      have hsq : √N * (ε' + ζ) = √N * ε' + √N * ζ := by ring
      have hNN : (N : ℝ) * δ * ϱ P ≤ N ^ 2 * δ * ϱ P := by
        have : (N : ℝ) ≤ N ^ 2 := by nlinarith
        have h0 : 0 ≤ δ * ϱ P := mul_nonneg hDeltaNonneg hPSpec
        nlinarith
      have hStageFactorDiff : (w.stageFactor P).b v ((w.stageFactor P).nu2 (x P)) - (w.stageFactor P).b v (ν.n P)
          - ∑ i, (w.stageFactor P).b (y i) ((w.stageFactor P).nu2 (x P)) + 4 * N * δ * norm2 (x P)
          + (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P) ≤ 0 := by
        nlinarith
      have := mul_nonpos_of_nonneg_of_nonpos hl hStageFactorDiff
      rw [← Finset.mul_sum]
      linarith [this]
    have hsum := Finset.sum_le_sum hP
    simp only [LocalExpansionData.adjustedD, weightedSum8, LocalExpansionData.supportWeight, localPointDataOfStage] at h1
    rw [LocalExpansionData.adjustedD, hν]
    have hNuDistEqNorm : ∀ P, dist ((w.stageFactor P).nu2 (x P)) ImportedChain.o = norm2 (x P) := fun P => by
      rw [(w.stageFactor P).dist_center_origin (x P), centered_of_first_moment_zero (hx0 P).mean2]
    simp only [hNuDistEqNorm] at h1
    have hswap : ∑ i : Fin N, (D - ∑ P ∈ Ps, w.logPrimeWeight P * (w.stageFactor P).b (y i) ((w.stageFactor P).nu2 (x P)))
        = N * D - ∑ P ∈ Ps, ∑ i, w.logPrimeWeight P * (w.stageFactor P).b (y i) ((w.stageFactor P).nu2 (x P)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_comm]; simp
    rw [hswap] at h1
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_neg_distrib] at hsum
    linarith


end ZeroEstimates.Field.Quantitative2
