/- Reading edition
For a compatible lift and t ≥ s + c p^j, each fine piece d lies in the lift of the sum over h
with h p^j ≤ d ≤ h p^j + t coordinatewise. Conversely a lifted piece h lies in the corresponding
sum over d. After evaluation the allowed coarse indices satisfy h p^j ≤ d + c p^j.
-/

module

public import P.CoordinateModels.T.TransportingGradingsToRealizations

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.EmbeddedRealization
open FiniteRankModel SubmoduleModel

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : FiniteRankModel.{0}
    (PrimeFieldClosure2 p)} {c : ℕ}
  {w : IntervalDimensionModel M j c} {s : B → ℕ} {C : GradedTranslationSpace w s} {r : ℝ} {Z : ScaledEmbedding C.𝕄 r}
      {a : GradedWittRepresentation Z.N j}

namespace IsCompatibleLift
variable (ha : IsCompatibleLift C Z a)
include ha

theorem rep_mem_shiftedDegree_of_mem_graded {d : B → ℕ} {y : Z.N.toSubmoduleModel.W} (hy : (fun _ : Unit => y) ∈ (a.G.sub2 {d}).1) (I) :
    (fun _ : Unit => Z.rep y I) ∈ (w.G.sub2 {h | shiftedDegree I h = d}).1 := by
  have fixed : (a.G.π d).1 y = y := by rwa [mem_sub_iff, a.G.setProj_singleton] at hy
  rw [← fixed, ha.repEquivariant, degree_matrix_apply_fiber]
  exact set_proj_mem_graded _ _ _

theorem graded_piece_le_lift {t : ℕ} (ht : ∀ β, s β + c * p ^ j β ≤ t) (d : B → ℕ) :
    a.G.sub2 {d} ≤ Z.lift (w.G.sub2 {h | ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + t}) := fun y hy => by
  refine (Z.mem_lift _ y).2 fun I => w.G.sub_mono_on_support ?_ (ha.rep_mem_shiftedDegree_of_mem_graded hy I)
  rintro h rfl - β
  exact ⟨(shifted_degree_bounds I h β).1, (shifted_degree_bounds I h β).2.trans (Nat.add_le_add_left (ht β) _)⟩

theorem lift_graded_le {t : ℕ} (ht : ∀ β, s β + c * p ^ j β ≤ t) (H : Set (B → ℕ)) : Z.lift (w.G.sub2 H) ≤
    a.G.sub2 {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + t} := fun y hy => by
  refine mem_graded_of_proj_vanish a.G (v := y ()) fun d hd => Z.inj (funext fun I => ?_)
  have empty : {h | shiftedDegree I h = d} ∩ H = ∅ := Set.eq_empty_of_forall_notMem fun h ⟨e, hh⟩ =>
    hd ⟨h, hh, fun β => e ▸ ⟨(shifted_degree_bounds I h β).1, (shifted_degree_bounds I h β).2.trans (Nat.add_le_add_left (ht β) _)⟩⟩
  rw [ha.repEquivariant, degree_matrix_apply_fiber, ← (mem_sub_iff w.G).1 ((Z.mem_lift _ y).1 hy I),
      set_proj_apply_set_proj, empty, set_proj_empty, map_zero]
  rfl

theorem move (ε : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) (d : B → ℕ) : (a.G.sub2 {d}).mapEnd (evaluate2 a.T ε) ≤
    Z.lift ((w.G.sub2 {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).mapEnd (w.U ε).1) := by
  rintro _ ⟨y, hy, rfl⟩
  have low : ∀ I, (fun _ : Unit => Z.rep (y ()) I) ∈ (w.G.sub2 {h | ∀ β, h β * p ^ j β ≤ d β}).1 := fun I => by
    refine w.G.sub_mono_on_support ?_ (ha.rep_mem_shiftedDegree_of_mem_graded hy I)
    rintro h rfl - β
    exact (shifted_degree_bounds I h β).1
  have values : ∀ ξ : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p),
      (fun _ : Unit => evalBounded ξ fun I => (w.U ε)⁻¹.1.1 (Z.rep ((evaluate2 a.T ε).1 (y ())) I)) ∈
        (w.G.sub2 {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).1 := fun ξ => by
    rw [combine_apply_endo, ha.val]
    refine apply_mem_graded_of_blocks w.G (f := ((w.U ε)⁻¹ * (w.U ξ)⁻¹ * w.U (ξ + ε)).1) (fun h hh h' hh' => ?_)
      (combine_mem2 low (ξ + ε))
    obtain ⟨β, hβ⟩ := not_forall.1 hh'
    refine w.add_defect_block_zero ξ ε h h' β (Nat.lt_of_mul_lt_mul_right (a := p ^ j β) ?_)
    have := hh β
    rw [add_mul]
    omega
  refine (Z.mem_lift _ _).2 fun I => ⟨_, mem_graded_of_combine_mem w.G values I, funext fun _ => ?_⟩
  exact LinearMap.congr_fun (congrArg Subtype.val (w.U ε).mul_inv) _
end IsCompatibleLift

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.EmbeddedRealization
