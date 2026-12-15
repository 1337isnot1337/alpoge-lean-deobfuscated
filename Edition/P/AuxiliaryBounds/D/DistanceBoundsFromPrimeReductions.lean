/- Reading edition
Constructs approximants with controlled sum height and combines estimates at most weighted
primes with nonexpansive reduction to bound the original distance.
-/

module
public import P.AuxiliaryBounds.G.GaloisTwistedRationalApproximantFamilies
public import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi
import P.PrimeCoordinates.B.BoundedFiltrationsDiscretizationAndIntegrals
import P.AuxiliaryBounds.F.FiniteBasicFlowsAndHeight

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

namespace Setup2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

private theorem basis_card_pos2 : (0 : ℝ) < Fintype.card w.D := by
  have h := Module.finrank_eq_card_basis w.b
  have h0 : 0 < Module.finrank ℚ L := Module.finrank_pos
  rw [h] at h0
  exact_mod_cast h0

private theorem local_map_eq_at_good_prime {P : Nat.Primes} (hP : P ∈ w.SubFamily) (y : w.W.M.F) : w.reduce2 P y = w.restrictValue (w.primePoint P hP) y := by
  unfold Setup2.reduce2
  rw [dif_pos hP]
  rfl

private theorem for_most_primes_lt_of_sum_bound {ω : PrimeWeights2} (hω : w.Support2 ω) (f : Place2 L → ℝ) (hf : ∀ q, 0 ≤ f q) {B K : ℝ}
    (hK : 0 < K) (hB : ∀ T : Finset (Place2 L), ∑ q ∈ T, f q * w.logPrimeWeight q ≤ B) :
    ω.ForMostGoodPrimes ((Fintype.card w.D : ℝ) * B / (K * ω.Λ)) fun P => ∀ hP : P ∈ w.SubFamily, f (w.primePoint P hP) < K := by
  classical
  set g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.SubFamily then f (w.primePoint P hP) else 0 with hg
  have hg0 : ∀ P, 0 ≤ g P := by
    intro P
    simp only [hg]
    split_ifs
    · exact hf _
    · exact le_rfl
  have hd := basis_card_pos2 w
  have hT := hB (ω.S.attach.image fun P => w.primePoint P.1 (hω P.2))
  rw [Finset.sum_image (by
    intro P _ Q _ hPQ
    exact Subtype.ext (congrArg (fun q : Place2 L => q.1.P) hPQ))] at hT
  have key : ∑ P ∈ ω.S.attach, g P * Real.log P =
      (Fintype.card w.D : ℝ) * ∑ P ∈ ω.S.attach, f (w.primePoint P.1 (hω P.2)) * w.logPrimeWeight (w.primePoint P.1 (hω P.2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [hg, dif_pos (hω P.2), ZeroEstimates.Field.Ext.logPrimeWeight, Setup2.primePoint]
    field_simp
  have hsum : ∑ P ∈ ω.S, g P * Real.log P ≤ (Fintype.card w.D : ℝ) * B := by
    calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P * Real.log P :=
          (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
      _ = _ := key
      _ ≤ _ := mul_le_mul_of_nonneg_left hT hd.le
  refine PrimeWeights2.ForMostGoodPrimes.mono ω (PrimeWeights2.forMost_lt_of_weighted_log_sum ω g hg0 hK hsum) le_rfl ?_
  intro P _ h hP
  simpa [hg, dif_pos hP] using h

theorem exists_box_sum_approx {x x' : w.W.M.F} {R R' B B' e e' δ S : ℝ} (hx : w.PathApproximation x R B e)
    (hx' : w.PathApproximation x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) :
    ∃ y z : w.W.M.F, dist y x ≤ e + 2 * δ ∧ dist z x' ≤ e' + 2 * δ ∧ w.isFiniteBasic (y ⊞₂ z) ∧
      IsBoundedBy (y ⊞₂ z) (R + R' + 4 * δ) ∧ w.negativeDegreeIntegral (y ⊞₂ z) ≤ B + B' + w.supportedSet * S * (2 * S / δ) ∧
      ∀ (ω : PrimeWeights2), w.Support2 ω → ∀ (K : ℝ), 0 < K →
        ω.ForMostGoodPrimes ((Fintype.card w.D : ℝ) * (B + B' + w.supportedSet * S * (2 * S / δ)) / (K * ω.Λ)) fun P =>
          dist (w.reduce2 P (y ⊞₂ z)) (w.reduce2 P y ⊞₂ w.reduce2 P z) ^ 2 ≤ 8 * S * K ∧
            dist y z ^ 2 ≤ dist (w.reduce2 P y) (w.reduce2 P z) ^ 2 + 8 * S * K := by
  obtain ⟨y₀, hy₀, hdy⟩ := hx
  obtain ⟨z₀, hz₀, hZRel⟩ := hx'
  obtain ⟨y, z, f, h1, h2, h3, h4, h5, hReductionAux, hReductionRel, hReductionBound⟩ :=
    ZeroEstimates.Field.LocalExpansionData.exists_approximants_reduction_bounds w.toLocalExpansionData w.reduction8.box hy₀ hz₀ hδ hS hS'
  have hSizePos2 : 0 ≤ R := AuxiliaryTheory.PrimeCoordinates.IsBoundedBy.nonneg2 hy₀.range (ZeroEstimates.Field.ExtHeight.mass_eq_one w.toExt)
  have hS0 : 0 < S := by linarith
  have hc : 0 ≤ w.supportedSet * S := mul_nonneg (by linarith [w.reduction8.hundred]) hS0.le
  have hq : 0 < 2 * S / δ := div_pos (by linarith) hδ
  have hLogRatioLeRatio : Real.log (2 * S / δ) ≤ 2 * S / δ := (Real.log_le_sub_one_of_pos hq).trans (by linarith)
  have hH : B + B' + w.supportedSet * S * Real.log (2 * S / δ) ≤ B + B' + w.supportedSet * S * (2 * S / δ) := by
    linarith [mul_le_mul_of_nonneg_left hLogRatioLeRatio hc]
  refine ⟨y, z, (dist_triangle y y₀ x).trans (by linarith), (dist_triangle z z₀ x').trans (by linarith), h3, h4,
    h5.trans hH, ?_⟩
  intro ω hω K hK
  refine PrimeWeights2.ForMostGoodPrimes.mono ω (for_most_primes_lt_of_sum_bound w hω f hReductionAux hK fun T => (hReductionRel T).trans hH) le_rfl ?_
  intro P hPMem hP
  have hSp : P ∈ w.SubFamily := hω hPMem
  have hSK : 8 * S * f (w.primePoint P hSp) ≤ 8 * S * K :=
    mul_le_mul_of_nonneg_left (hP hSp).le (by linarith)
  obtain ⟨hr1, hRadiusBound8⟩ := hReductionBound (w.primePoint P hSp)
  simp only [local_map_eq_at_good_prime w hSp]
  exact ⟨hr1.trans hSK, hRadiusBound8.trans (add_le_add le_rfl hSK)⟩

theorem local_map_dist_le (P : Nat.Primes) (x x' : w.W.M.F) : dist (w.reduce2 P x) (w.reduce2 P x') ≤ dist x x' := by
  unfold Setup2.reduce2
  split_ifs with hP
  · exact ZeroEstimates.Field.LocalExpansionData.lipschitz_reduce w.toLocalExpansionData _ x x'
  · simp

theorem dist_le_of_reductions_close {x x' : w.W.M.F} {R R' B B' e e' δ S K η ε : ℝ} (hx : w.PathApproximation x R B e)
    (hx' : w.PathApproximation x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : PrimeWeights2) (hω : w.Support2 ω) (h : ω.ForMostGoodPrimes ε fun P => dist (w.reduce2 P x) (w.reduce2 P x') ≤ η)
    (hε : ε + (Fintype.card w.D : ℝ) * (B + B' + w.supportedSet * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    dist x x' ≤ η + 2 * (e + e' + 4 * δ) + Real.sqrt (8 * S * K) := by
  have hSizePos2 : 0 ≤ R := by
    obtain ⟨y₀, hy₀, -⟩ := hx
    exact AuxiliaryTheory.PrimeCoordinates.IsBoundedBy.nonneg2 hy₀.range (ZeroEstimates.Field.ExtHeight.mass_eq_one w.toExt)
  have hS0 : 0 ≤ S := by linarith
  obtain ⟨y, z, hyx, hzx, -, -, -, hYZBound⟩ := w.exists_box_sum_approx hx hx' hδ hS hS'
  obtain ⟨P, -, hP1, -, hP2⟩ := PrimeWeights2.ForMostGoodPrimes.exists ω (PrimeWeights2.ForMostGoodPrimes.conj2 ω h (hYZBound ω hω K hK)) hε
  have hr1 := w.local_map_dist_le P y x
  have hRadiusBound8 := w.local_map_dist_le P x' z
  have hImageDistLe : dist (w.reduce2 P y) (w.reduce2 P z) ≤ e + 2 * δ + η + (e' + 2 * δ) := by
    have := dist_triangle4 (w.reduce2 P y) (w.reduce2 P x) (w.reduce2 P x') (w.reduce2 P z)
    rw [dist_comm x' z] at hRadiusBound8
    linarith
  set s := Real.sqrt (8 * S * K) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hSSq : s ^ 2 = 8 * S * K := Real.sq_sqrt (by positivity)
  have ha0 : 0 ≤ dist (w.reduce2 P y) (w.reduce2 P z) := dist_nonneg
  have hDistNonneg : 0 ≤ dist y z := dist_nonneg
  have hyz : dist y z ≤ dist (w.reduce2 P y) (w.reduce2 P z) + s := by
    nlinarith [mul_nonneg ha0 hs0]
  have := dist_triangle4 x y z x'
  rw [dist_comm x y] at this
  linarith

theorem PathApproximation.mono {x : w.W.M.F} {R R' B B' e e' : ℝ} (h : w.PathApproximation x R B e) (hR : R ≤ R') (hB : B ≤ B')
    (he : e ≤ e') : w.PathApproximation x R' B' e' := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hR, hy.ht.trans hB⟩, hd.trans he⟩

theorem PathApproximation.of_dist_le3 {x x' : w.W.M.F} {R B e r : ℝ} (h : w.PathApproximation x R B e) (hx : dist x x' ≤ r) :
    w.PathApproximation x' R B (e + r) := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨y, hy, (dist_triangle y x x').trans (by linarith)⟩

end Setup2

end ZeroEstimates.Field.Quantitative2
