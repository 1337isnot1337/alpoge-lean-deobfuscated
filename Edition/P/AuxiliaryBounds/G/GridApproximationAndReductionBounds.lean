/- Reading edition
Establishes grid bounds for zero and larger radii, constructs finite grid approximations,
and controls box sum costs and reduction errors at primes.
-/

module
public import P.AuxiliaryBounds.P.PathApproximationReductionBounds
public import P.Auxiliary.A.AdjustedDegreeDefectEstimates
public import P.Auxiliary.C.ConvolutionDefectGridSums

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

theorem gridBounded_mono_radius {L : Type} [CompleteValuedLattice L] {y : Filtration2 L} {δ R S : ℝ} (h : GridBounded y δ R) (hRS : R ≤ S) :
    GridBounded y δ S := by
  unfold GridBounded at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, top_unique ?_, fun a ha => h3 a (lt_of_le_of_lt hRS ha)⟩
  rw [← h2]
  exact y.anti (neg_le_neg hRS)

theorem gridBounded_zero {L : Type} [CompleteValuedLattice L] {δ : ℝ} (hδ : 0 < δ) : GridBounded (0 : Filtration2 L) δ 0 := by
  unfold GridBounded
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · have key : a ≤ 0 ↔ δ * ⌈a / δ⌉ ≤ 0 := by
      constructor
      · intro ha
        have : ⌈a / δ⌉ ≤ 0 := Int.ceil_le.2 (by simpa using div_nonpos_of_nonpos_of_nonneg ha hδ.le)
        exact mul_nonpos_of_nonneg_of_nonpos hδ.le (by exact_mod_cast this)
      · intro h
        have h' : (⌈a / δ⌉ : ℝ) ≤ 0 := by
          by_contra hc
          push_neg at hc
          linarith [mul_pos hδ hc]
        have : a / δ ≤ 0 := le_trans (Int.le_ceil _) h'
        by_contra ha
        push_neg at ha
        linarith [div_pos ha hδ]
    rw [Filtration2.zero_step, Filtration2.zero_step]
    by_cases ha : a ≤ 0
    · rw [if_pos ha, if_pos (key.1 ha)]
    · rw [if_neg ha, if_neg (fun h => ha (key.2 h))]
  · rw [Filtration2.zero_step, if_pos (by norm_num)]
  · rw [Filtration2.zero_step, if_neg (not_le.2 ha)]

variable (w : Setup2)

theorem Setup2.exists_grid_approx_of_path {x : w.A.M.F} {R B e δ : ℝ} (hx : w.PathApproximation x R B e) (hδ : 0 < δ) :
    ∃ y : w.A.M.F, w.A.isFiniteBasic y ∧ GridBounded y δ (R + 2 * δ) ∧ w.d.D y ≤ B ∧ dist y x ≤ e + 2 * δ ∧
      |y.mean2| ≤ 2 * δ := by
  obtain ⟨y₀, hy₀, hd⟩ := hx
  obtain ⟨y, hf, hm, hD, hdy, hYSpec⟩ := hy₀.discretize w.additionLawsExistIff hδ le_rfl
  refine ⟨y, hf, ?_, hD, ?_, hYSpec⟩
  · obtain ⟨h1, h2, h3⟩ := hm
    unfold GridBounded
    exact ⟨h1, h2, h3⟩
  · calc dist y x ≤ dist y y₀ + dist y₀ x := dist_triangle _ _ _
      _ ≤ 2 * δ + e := add_le_add hdy hd
      _ = e + 2 * δ := by ring

theorem Setup2.box_height_and_reduction_bounds {y z : w.A.M.F} {δ S : ℝ} (hδ : 0 < δ) (hS : δ ≤ S) (compatibility_of_successive_data : w.A.isFiniteBasic y)
    (hFixedPair : w.A.isFiniteBasic z) (hy : GridBounded y δ S) (hz : GridBounded z δ S) :
    w.d.D (y ⊞₂ z) ≤ w.d.D y + w.d.D z + 2000 * S * Real.log (2 * S / δ) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, w.A.mapVector P y z * Real.log P ≤
        w.d.D y + w.d.D z + 2000 * S * Real.log (2 * S / δ)) ∧
      ∀ P, dist (w.A.restrictValue P (y ⊞₂ z)) (w.A.restrictValue P y ⊞₂ w.A.restrictValue P z) ^ 2 ≤ 8 * S * w.A.mapVector P y z := by
  refine ⟨?_, ?_, fun P => (DegreeTheory.reduce_dist_sq_and_inner_le w.d hδ compatibility_of_successive_data hFixedPair hy hz P).1⟩
  · have h := DegreeTheory.adjustedD_boxplus_le w.d (ArithmeticModel.LocalPointData.triv w.A) w.additionLawsExistIff.box hδ hS compatibility_of_successive_data hFixedPair hy hz
    simpa only [DegreeTheory.adjustedD_triv] using h
  · intro s
    have hBox := w.additionLawsExistIff.box y z δ S hδ hS compatibility_of_successive_data hFixedPair hy hz
    have hsum := DegreeTheory.summable_log_mul_map_vector w.d hδ compatibility_of_successive_data hFixedPair hy hz
    have hD := DegreeTheory.D_nonneg w.d (compatibility_of_successive_data.box hFixedPair)
    have hLogPrimeNonneg : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
      Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have h1 : ∑ P ∈ s, Real.log P * w.A.mapVector P y z ≤ ∑' P : Nat.Primes, Real.log P * w.A.mapVector P y z :=
      hsum.sum_le_tsum s (fun P _ => mul_nonneg (hLogPrimeNonneg P) (ArithmeticModel.map_vector_nonneg P y z))
    have h2 : ∑ P ∈ s, w.A.mapVector P y z * Real.log P = ∑ P ∈ s, Real.log P * w.A.mapVector P y z :=
      Finset.sum_congr rfl fun P _ => mul_comm _ _
    unfold DegreeTheory.boxDegreeDefect at hBox
    linarith

end ZeroEstimates
