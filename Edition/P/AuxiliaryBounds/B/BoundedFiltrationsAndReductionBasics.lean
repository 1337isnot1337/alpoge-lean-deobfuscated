/- Reading edition
Bounds filtrations by constants, gives elementary radius and logarithm inequalities, and
records unit mass, distance decomposition under reduction, and reduction defect estimates
for finite basic points.
-/

module
public import P.AuxiliaryBounds.G.GaloisTwistedRationalApproximantFamilies
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2.BoundedFiltrationBasics
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem le_const_of_boundedBy {L : Type} [CompleteValuedLattice L] {x : Filtration2 L} {R : ℝ} (h : IsBoundedBy x R) : x ≤ Filtration2.const R := by
  intro a
  rw [Filtration2.step_const]
  split_ifs with ha
  · exact le_top
  · exact le_of_eq (h.2 a (not_le.mp ha))

theorem const_neg_le_of_boundedBy {L : Type} [CompleteValuedLattice L] {x : Filtration2 L} {R : ℝ} (h : IsBoundedBy x R) : Filtration2.const (-R) ≤ x := by
  intro a
  rw [Filtration2.step_const]
  split_ifs with ha
  · calc (⊤ : L) = x.step (-R) := h.1.symm
      _ ≤ x.step a := x.anti ha
  · exact bot_le

theorem radius_log_arith_bounds {S δ R R' : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) (hSizePos2 : 0 ≤ R) (hRPrimeNonneg : 0 ≤ R')
    (hR : R ≤ S) (hR' : R' ≤ S) :
    max R R' + 2 * (δ / 40) ≤ R + R' + 1 ∧ max R R' + 2 * (δ / 40) ≤ 2 * S ∧
      Real.log (2 * (max R R' + 2 * (δ / 40)) / (δ / 40)) ≤ 3 * Real.log S := by
  have hS0 : 0 < S := by linarith
  have hDeltaPos : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hmax : max R R' ≤ R + R' := max_le (by linarith) (by linarith)
  have hMaxLeS : max R R' ≤ S := max_le hR hR'
  have hm0 : 0 ≤ max R R' := le_trans hSizePos2 (le_max_left R R')
  refine ⟨by linarith, by linarith, ?_⟩
  have hSd : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have h2 : 2 * (max R R' + 2 * (δ / 40)) / (δ / 40) ≤ S ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : 80 * S * 1 ≤ 80 * S * (S * δ) := mul_le_mul_of_nonneg_left hSd (by positivity)
    have h4 : S ^ 3 * (δ / 40) = S * (S * δ) * (S / 40) := by ring
    nlinarith [mul_le_mul_of_nonneg_left hSd (by positivity : (0 : ℝ) ≤ S * (S / 40))]
  calc Real.log (2 * (max R R' + 2 * (δ / 40)) / (δ / 40)) ≤ Real.log (S ^ 3) :=
        Real.log_le_log (by positivity) h2
    _ = 3 * Real.log S := by rw [Real.log_pow]; norm_num

theorem unit_mass_eq_one (w : Setup2 L) : AuxiliaryTheory.mass2 (w.W.M.Sub Unit) = 1 := FiniteRankModel.lattice_unitDim_eq.trans w.W.mass

theorem mass_res_unit_eq_one (w : Setup2 L) (q : Place2 L) : AuxiliaryTheory.mass2 ((w.A.res q.1.P).M.Sub Unit) = 1 :=
  FiniteRankModel.lattice_unitDim_eq.trans (w.A.res q.1.P).mass

theorem dist_sq_reduce_eval_le (w : Setup2 L) (q : Place2 L) (y z : w.W.M.F) :
    dist y z ^ 2 = dist (w.restrictValue q y) (w.restrictValue q z) ^ 2 +
      2 * (pairing2 (w.restrictValue q y).center2 (w.restrictValue q z).center2 - pairing2 y.center2 z.center2) := by
  obtain ⟨m1, n1⟩ := LocalExpansionData.degree_reduce (h := w.toLocalExpansionData) q y
  obtain ⟨hExpansionLeft, hExpansionRight⟩ := LocalExpansionData.degree_reduce (h := w.toLocalExpansionData) q z
  rw [Filtration2.inner_truncation (mass_res_unit_eq_one w q), Filtration2.inner_truncation (unit_mass_eq_one w), m1, hExpansionLeft]
  unfold pairing2
  rw [n1, hExpansionRight]
  ring

theorem reduction_defect_bounds (w : Setup2 L) (p : Place2 L) {y z : w.W.M.F} (hy : w.isFiniteBasic y) (hz : w.isFiniteBasic z) {R : ℝ}
    (hR : 0 < R) :
    0 ≤ w.reductionDefectTerm p y z R ∧
      dist (w.restrictValue p (y ⊞₂ z)) (w.restrictValue p y ⊞₂ w.restrictValue p z) ^ 2 ≤ 8 * R * w.reductionDefectTerm p y z R ∧
        dist y z ^ 2 ≤ dist (w.restrictValue p y) (w.restrictValue p z) ^ 2 + 8 * R * w.reductionDefectTerm p y z R := by
  have e := LocalExpansionData.reduce_add_defect_identity (h := w.toLocalExpansionData) (p := p) hy hz hR
  have i := LocalExpansionData.gram_centered_le_reduce (h := w.toLocalExpansionData) p y z
  have d := dist_sq_reduce_eval_le w p y z
  have s := sq_nonneg (dist (w.restrictValue p (y ⊞₂ z)) (w.restrictValue p y ⊞₂ w.restrictValue p z))
  have hScaledExpansionNonneg : 0 ≤ 8 * R * w.reductionDefectTerm p y z R := by linarith
  exact ⟨(mul_nonneg_iff_of_pos_left (by positivity)).1 hScaledExpansionNonneg, by linarith, by linarith⟩

def emptyPointData (w : Setup2 L) : w.LocalPointData := ⟨∅, fun _ => ImportedChain.o, fun q => (w.stageFactor q).height_origin⟩

theorem adjustedD_empty_eq_height2 (w : Setup2 L) (x : w.W.M.F) : w.adjustedD (emptyPointData w) x = w.negativeDegreeIntegral x := by
  simp [LocalExpansionData.adjustedD, emptyPointData]

theorem isFiniteBasic_translate (w : Setup2 L) {y : w.W.M.F} (hy : w.isFiniteBasic y) (c : ℝ) : w.isFiniteBasic (y.translate2 c) := by
  refine ⟨hy.1.subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨a - c, by simp only [Filtration2.step_translate]⟩
  · simp only [Filtration2.step_translate]
    exact hy.2 (a - c)

theorem prime_reduction_eq_reduce_filtration (w : Setup2 L) {P : Nat.Primes} (hP : P ∈ w.SubFamily) (y : w.W.M.F) :
    w.reduce2 P y = w.restrictValue (w.primePoint P hP) y := by
  unfold Setup2.reduce2 Setup2.primePoint
  rw [dif_pos hP]

end ZeroEstimates.Field.Quantitative2.BoundedFiltrationBasics
