/- Reading edition
Use slow growth of the slot degrees to choose one cutoff. Scaling the embedding by the
reciprocal of the Witt index count gives approximate lifts respecting the grading.
-/

import P.PrimeSelection.U.UniformLengthBoundAssembly
import P.CoordinateModels.U.UniformIntervalModelApproximation
import P.CoordinateModels.W.WeightedSimplexAndWittCounts
import P.CoordinateModels.G.GradingCompatibilityUnderLift

open scoped NNReal
noncomputable section
namespace ArithmeticCore.PrimeBounds
open AuxiliaryTheory AuxiliaryTheory.FiniteRankModel AuxiliaryTheory.SubmoduleModel
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime]

private theorem card_eq_ncard_bounded_multi_indices (j s : B → ℕ) : Fintype.card (BoundedWittIndex p j s) =
    {I : CoordinateModels.WittPolynomials.WittMultiIndex (slotLengths j) |
      ∀ β, CoordinateModels.WittPolynomials.slotDegree p I β ≤ s β}.ncard :=
  Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq _)

private theorem card_bounded_witt_index_pos (j s : B → ℕ) : 0 < Fintype.card (BoundedWittIndex p j s) :=
  Fintype.card_pos_iff.2 ⟨⟨0, fun β => by simp [CoordinateModels.WittPolynomials.slotDegree]⟩⟩

private theorem mapEnd_prob_le {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ι : Type}
    (G : ProjectorGrading M ι) {S : M.Sub Unit} (hS : G.respectsSubmodule S) (H : Set ι) : S.mapEnd (G.setProj H) ≤ S := by
  classical
  unfold ProjectorGrading.setProj Finsupp.sum
  refine Finset.sum_induction _ (fun f => S.mapEnd f ≤ S)
    (fun f g hf hg => (Sub.mapEnd_add_le f g S).trans (sup_le hf hg))
    ((Sub.mapEnd_zero S).trans_le bot_le) fun i _ => ?_
  dsimp only
  split_ifs
  · exact hS i
  · exact (Sub.mapEnd_zero S).trans_le bot_le

theorem approx_lift_exists : approxLiftExists := by
  intro p _ B _ _ j c η hη
  obtain ⟨s, hSpec⟩ := exists_small_slotDegree_growth p (Fact.out : p.Prime).pos j (fun β => c * p ^ j β) hη
  rw [← card_eq_ncard_bounded_multi_indices j s, ← card_eq_ncard_bounded_multi_indices j fun β => s β + c * p ^ j β] at hSpec
  refine ⟨Finset.univ.sup fun β => s β + c * p ^ j β, fun M w => ?_⟩
  have bound : ∀ β, s β + c * p ^ j β ≤ Finset.univ.sup fun β => s β + c * p ^ j β := fun β =>
    Finset.le_sup (f := fun β => s β + c * p ^ j β) (Finset.mem_univ β)
  have pos : (0 : ℝ) < Fintype.card (BoundedWittIndex p j s) := Nat.cast_pos.2 (card_bounded_witt_index_pos j s)
  obtain ⟨C⟩ := exists_gradedTranslationSpace w s
  obtain ⟨Z⟩ : Nonempty (EmbeddedRealization.ScaledEmbedding C.𝕄 (Fintype.card (BoundedWittIndex p j s) : ℝ)⁻¹) :=
    EmbeddedRealization.scaled_embedding_nonempty C.𝕄 (Fintype.card (BoundedWittIndex p j s) : ℝ≥0)⁻¹
      (inv_ne_zero (Nat.cast_ne_zero.2 (card_bounded_witt_index_pos j s).ne'))
  obtain ⟨a, ha⟩ := EmbeddedRealization.exists_compatible_lift C Z
  have mono : Monotone Z.lift := fun S S' h => by
    have meet := Z.lift_inf3 S S'
    rw [inf_eq_left.2 h] at meet
    rw [meet]
    exact inf_le_right
  refine ⟨{ N := Z.N
            a := a
            lift := Z.lift
            lift_inf := Z.lift_inf3
            lift_top := Z.lift_top3
            length := fun S => ⟨?_, ?_⟩
            lift_respects_grading := fun S hS => ?_
            le_lift := fun d => ?_
            lift_le := fun H => ?_
            move := fun ε d => ?_ }⟩
  ·
    let incl : BoundedWittIndex p j s → BoundedWittIndex p j fun β => s β + c * p ^ j β :=
      fun I => ⟨I.1, fun β => (I.2 β).trans le_self_add⟩
    have inj : Function.Injective incl := fun _ _ e => Subtype.ext (Subtype.mk.inj e)
    have low := Z.card_mul_le_dim_lift (inv_pos.2 pos).le inj
      (fun x hx => C.base x fun I hI => hx I fun ⟨I', e⟩ => hI (e ▸ I'.2)) S
    rwa [inv_mul_cancel_left₀ pos.ne'] at low
  ·
    have nonneg : 0 ≤ relativeDimension S := ENNReal.toReal_nonneg
    refine (Z.dim_lift_le_card_mul (inv_pos.2 pos).le S).trans ?_
    rw [← mul_assoc, inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 hSpec) nonneg
  ·
    intro d
    rintro _ ⟨y, hy, rfl⟩
    refine (Z.mem_lift _ _).2 fun I => ?_
    have coeff := (Z.mem_lift S y).1 hy I
    change (fun _ : Unit => Z.rep ((a.G.π d).1 (y ())) I) ∈ S.1
    rw [ha.repEquivariant, EmbeddedRealization.degree_matrix_apply_fiber]
    exact mapEnd_prob_le w.G hS _ ⟨_, coeff, rfl⟩
  · exact (ha.graded_piece_le_lift bound d).trans
      (mono (w.G.sub_mono_on_support fun h hh _ β => ⟨(hh β).1.trans (Nat.le_add_right _ _), (hh β).2⟩))
  · exact (ha.lift_graded_le bound H).trans (a.G.sub_mono_on_support fun d ⟨h, hH, hh⟩ _ =>
      ⟨h, hH, fun β => ⟨(hh β).1.trans (Nat.le_add_right _ _), (hh β).2⟩⟩)
  · refine (ha.move ε d).trans
      (mono ((Sub.gc_mapEnd_comapEnd _).monotone_l (w.G.sub_mono_on_support fun h hh _ β => ?_)))
    have := bound β
    have := hh β
    omega

end ArithmeticCore.PrimeBounds
