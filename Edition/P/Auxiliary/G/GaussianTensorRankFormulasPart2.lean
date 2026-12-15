/- Reading edition
Defines Gaussian expected exponential maxima and tail probabilities, and computes cut
subspace lengths, pairwise quadrant intersections, and row and column pairing values for
Gaussian rank relations on Euclidean vectors.
-/

module

public import P.Auxiliary.D.DirectionalCutsAndFiniteApproximationPart2
public import P.Auxiliary.P.PartitionPathsAndAdmissibleFunctionals
import P.Auxiliary.O.OrderedRankRealizationExistsPart2
import P.Auxiliary.G.GaussianLawOfProjectiveFiltration

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open ProbabilityTheory MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def gaussianExpMax (σ β β' : ℝ) : ℝ := ∫ z, Real.exp (max (σ * z + β) β') ∂gaussianReal 0 1

def gaussianTail (σ b : ℝ) : ℝ := (gaussianReal 0 1).real {z | b ≤ σ * z}

namespace IsGaussianRank
variable {r : TaggedMatrixRank E E} (h : IsGaussianRank r) (ρ : RankRealization r)
include h

theorem coordinate_rel_eq_gaussian_tail (e : E) (b : ℝ) :
    ρ.M.rel (ρ.coordinateSubmodule e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = ENNReal.ofReal (gaussianTail ‖e‖ b) := by
  obtain ⟨W⟩ := IntervalModel2.nonempty_unit_interval_model h ρ
  rw [← IntervalModel2.ofReal_coordinate_tail h ρ, ← IntervalModel2.measure_real_Ici_eq_tail h W,
    IntervalModel2.measure_eq_scaled_gaussian h W, gaussianTail, measureReal_def, measureReal_def,
    Measure.map_apply (by fun_prop) measurableSet_Ici]
  rfl

theorem inf_rel_eq_gaussian_quadrant (ξ η : E) {p q s : ℝ} (hp : p ^ 2 = ‖ξ‖ ^ 2) (hq : p * q = inner ℝ ξ η)
    (hs : q ^ 2 + s ^ 2 = ‖η‖ ^ 2) (a b : ℝ) :
    ρ.M.rel (ρ.coordinateSubmodule ξ a ⟨0, 0⟩ ⊓ ρ.coordinateSubmodule η b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) =
      ENNReal.ofReal (gaussianQuadrant p q s a b) := by
  obtain ⟨W⟩ := IntervalModel2.nonempty_unit_interval_model h ρ
  have hξ := IntervalModel2.base_le_coordinate ρ ξ a ⟨0, 0⟩
  have hη := IntervalModel2.base_le_coordinate ρ η b ⟨0, 0⟩
  have hfin := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨IntervalModel2.rel_coordinate_submodule_ne_top h ρ ξ a 0,
    IntervalModel2.rel_coordinate_submodule_ne_top h ρ η b 0⟩) (IntervalModel2.rel_sup_add_rel_inf hξ hη ▸ le_add_self)
  rw [← ENNReal.ofReal_toReal hfin, ← IntervalModel2.val_read_eq_rel W (le_inf hξ hη)
    (inf_le_left.trans (IntervalModel2.coordinate_le_const_sup_base ρ ξ a 0)),
    ← IntervalModel2.step_inf_eq_read_inf h W, ← Filtration2.jointMeasure_Ici_prod_Ici,
    IntervalModel2.joint_measure_eq_gaussian_pair h W ξ η hp hq hs,
    gaussianPair, gaussianQuadrant, measureReal_def, measureReal_def,
    Measure.map_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  rfl

theorem pairEval_col (ξ : E) (β β' : ℝ) :
    r.onesRank (fun _ : Unit => ⟨0, 0⟩) (fun o : Bool => if o then ⟨ξ, β⟩ else ⟨0, β'⟩) =
      gaussianExpMax ‖ξ‖ β β' := by
  obtain ⟨ρ'⟩ := OrderedMatrixRank.nonempty_associated_structure r
  obtain ⟨W⟩ := IntervalModel2.nonempty_unit_interval_model h ρ'
  have key := ρ'.rel_high_low_eq_ofReal (fun o : Bool => if o then (⟨ξ, β⟩ : Tag E) else ⟨0, β'⟩)
    (fun _ : Unit => (⟨0, 0⟩ : Tag E))
  simp only [RankRealization.high, RankRealization.low, Fintype.univ_bool, univ_unique, sup_insert, sup_singleton,
    inf_singleton, Function.comp_apply, ite_true, Bool.false_eq_true, ite_false,
    IntervalModel2.rel_sup_eq_lintegral_exp_max h W, IntervalModel2.measure_eq_scaled_gaussian h W] at key
  rw [lintegral_map (by fun_prop) (by fun_prop)] at key
  rw [gaussianExpMax, integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (Real.exp_pos _).le)
    (by fun_prop), key, ENNReal.toReal_ofReal (by unfold OrderedMatrixRank.onesRank; positivity)]

theorem pairEval_row (ζ : E) (β β' : ℝ) :
    r.onesRank (fun o : Bool => if o then ⟨ζ, -β⟩ else ⟨0, -β'⟩) (fun _ : Unit => ⟨0, 0⟩) =
      gaussianExpMax ‖ζ‖ β β' := by
  rw [← h.reflect2.pairEval_col ζ β β', OrderedMatrixRank.onesRank, OrderedMatrixRank.onesRank]
  erw [OrderedMatrixRank.dual_rank_apply]
  congr 2 <;> funext o <;> first | rfl | (cases o <;> simp [Tag.neg2])

end IsGaussianRank
end AuxiliaryTheory.PlanarValuation
