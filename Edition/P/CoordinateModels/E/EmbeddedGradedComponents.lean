/- Reading edition
Relates graded components of a scaled embedding to those of the ambient family, bounding
lifted graded pieces in both directions and controlling how evaluated coefficient
operators move degrees.
-/

module

public import P.CoordinateModels.G.GradedWittRepresentationLift

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.ExistsMeasure
open FiniteRankModel SubmoduleModel

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {M : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {c : ℕ}
  {w : IntervalDimensionModel M j c} {s : B → ℕ} {C : GradedTranslationSpace w s} {r : ℝ} {Z : ScaledEmbedding C.𝕄 r} {a : GradedWittRepresentation Z.N j}

namespace IsCompatibleLift
variable (ha : IsCompatibleLift C Z a)
include ha

theorem map_coeff_mem_of_eval_mem {d : B → ℕ} {y : Z.N.toSubmoduleModel.W} (hy : (fun _ : Unit => y) ∈ (a.G.sub2 {d}).1) (I) :
    (fun _ : Unit => Z.rep y I) ∈ (w.G.sub2 {h | shiftedDegree I h = d}).1 := by
  rw [← (mem_sub_iff a.G).1 hy, respectsWeights.setProj_singleton, ha.intervalGrading, degree_matrix_apply_fiber]
  exact set_proj_mem_graded w.G _ _

theorem graded_piece_le_lift {t : ℕ} (ht : ∀ β, s β + c * p ^ j β ≤ t) (d : B → ℕ) :
    a.G.sub2 {d} ≤ Z.lift (w.G.sub2 {h | ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + t}) := by
  intro y hy
  refine (Z.mem_lift _ y).2 fun I =>
    w.G.sub_mono_on_support (fun h (hh : shiftedDegree I h = d) _ => ?_) (ha.map_coeff_mem_of_eval_mem (y := y ()) hy I)
  subst hh
  exact fun β => ⟨(shifted_degree_bounds I h β).1, (shifted_degree_bounds I h β).2.trans (Nat.add_le_add_left (ht β) _)⟩

theorem lift_graded_le {t : ℕ} (ht : ∀ β, s β + c * p ^ j β ≤ t) (H : Set (B → ℕ)) : Z.lift (w.G.sub2 H) ≤
    a.G.sub2 {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + t} := by
  intro y hy
  refine mem_graded_of_proj_vanish a.G (v := y ()) fun d hd => Z.inj ?_
  rw [ha.intervalGrading, map_zero]
  funext I
  have hI := (mem_sub_iff w.G).1 ((Z.mem_lift _ y).1 hy I)
  have e : {h | shiftedDegree I h = d} ∩ H = ∅ := Set.subset_empty_iff.1 fun h ⟨(hh : shiftedDegree I h = d), hH⟩ =>
    hd ⟨h, hH, fun β => hh ▸ ⟨(shifted_degree_bounds I h β).1,
      (shifted_degree_bounds I h β).2.trans (Nat.add_le_add_left (ht β) _)⟩⟩
  rw [degree_matrix_apply_fiber, ← hI, set_proj_apply_set_proj, e, set_proj_empty]
  rfl

theorem move (ε : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) (d : B → ℕ) : (a.G.sub2 {d}).mapEnd (evaluate2 a.T ε) ≤
    Z.lift ((w.G.sub2 {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).mapEnd (w.U ε).1) := by
  rintro _ ⟨y, hy, rfl⟩
  refine (Z.mem_lift _ _).2 fun k => ⟨_, mem_graded_of_combine_mem w.G
    (x := fun I => (w.U ε)⁻¹.1.1 (Z.rep ((evaluate2 a.T ε).1 (y ())) I)) (fun ξ => ?_) k,
    funext fun _ => LinearMap.congr_fun (congrArg Subtype.val (w.U ε).mul_inv) _⟩
  rw [combine_apply_endo, ha.val]
  refine apply_mem_graded_of_blocks w.G (f := ((w.U ε)⁻¹ * (w.U ξ)⁻¹ * w.U (ξ + ε)).1) (fun h hh h' hh' => ?_)
    (combine_mem2 (fun I => w.G.sub_mono_on_support (s' := {h | ∀ β, h β * p ^ j β ≤ d β})
      (fun h (hh : shiftedDegree I h = d) _ β => hh ▸ (shifted_degree_bounds I h β).1)
      (ha.map_coeff_mem_of_eval_mem (y := y ()) hy I)) _)
  obtain ⟨β, hβ⟩ := not_forall.1 hh'
  refine w.valBound2 ξ ε h h' β (Nat.lt_of_mul_lt_mul_right (?_ : (h β + c) * p ^ j β < _))
  have := hh β
  rw [add_mul]; omega
end IsCompatibleLift

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.ExistsMeasure
