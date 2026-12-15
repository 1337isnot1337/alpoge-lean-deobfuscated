/- Reading edition
Counts multi-indices whose slot degrees stay below given caps, shows this count is
positive, and proves a uniform interval-model bound yielding graded representation lifts
for every dimension theory model.
-/

module

public import P.CoordinateModels.G.GradedTranslationSpaceExistence
import P.CoordinateModels.E.EmbeddedGradedComponents

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime]

private theorem card_boundedIndex_eq_ncard (j s : B → ℕ) :
    Fintype.card (BoundedWittIndex p j s) =
      {I : WittPolynomials.WittMultiIndex (slotLengths j) | ∀ β, WittPolynomials.slotDegree p I β ≤ s β}.ncard := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  rfl

private theorem card_boundedIndex_pos (j s : B → ℕ) : 0 < Fintype.card (BoundedWittIndex p j s) :=
  Fintype.card_pos_iff.2 ⟨⟨0, fun β => by simp [WittPolynomials.slotDegree]⟩⟩

theorem exists_uniform_interval_model_bound (j : B → ℕ) (c : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ s : ℕ, ∀ (M : FiniteRankModel.{0} (PrimeFieldClosure2 p)) (w : IntervalDimensionModel M j c), Nonempty (GradedRepresentationLift w s η) := by
  obtain ⟨s₀, hSZeroSpec⟩ := exists_small_slotDegree_growth p (Fact.out : p.Prime).pos j (fun β => c * p ^ j β) hη
  refine ⟨Finset.univ.sup fun β => s₀ β + c * p ^ j β, fun M w => ?_⟩
  have ht : ∀ β, s₀ β + c * p ^ j β ≤ Finset.univ.sup fun β => s₀ β + c * p ^ j β :=
    fun β => Finset.le_sup (f := fun β => s₀ β + c * p ^ j β) (Finset.mem_univ β)
  have pos : (0 : ℝ) < Fintype.card (BoundedWittIndex p j s₀) := by exact_mod_cast card_boundedIndex_pos j s₀
  obtain ⟨C⟩ := exists_renaming_of_fiberCount_eq w s₀
  obtain ⟨Z⟩ := ExistsMeasure.scaled_embedding_nonempty C.𝕄 (Fintype.card (BoundedWittIndex p j s₀) : ℝ≥0)⁻¹
    (inv_ne_zero (Nat.cast_ne_zero.2 (card_boundedIndex_pos j s₀).ne'))
  obtain ⟨a, ha⟩ := ExistsMeasure.exists_compatible_lift C Z
  have hr : (((Fintype.card (BoundedWittIndex p j s₀) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) =
      (Fintype.card (BoundedWittIndex p j s₀) : ℝ)⁻¹ := by simp
  refine ⟨{
    N := Z.N
    a := a
    lift := Z.lift
    lift_inf := Z.lift_inf3
    lift_top := Z.lift_top3
    lowerBound5 := fun S => ?_
    upperBound5 := fun S => ?_
    graded_piece_le_lift := ha.graded_piece_le_lift ht
    lift_graded_le := ha.lift_graded_le ht
    move := ha.move }⟩
  · have := Z.measure_le_dim_lift (ι := BoundedWittIndex p j s₀) (NNReal.coe_nonneg _)
      (f := fun I => ⟨I.1, fun β => (I.2 β).trans (Nat.le_add_right _ _)⟩)
      (fun _ _ e => Subtype.ext (Subtype.mk.inj e))
      (fun x hx => C.base x fun I hI => hx I fun ⟨I', e⟩ => hI (by rw [← e]; exact I'.2)) S
    refine le_of_eq_of_le ?_ this
    rw [hr, ← mul_assoc, inv_mul_cancel₀ pos.ne', one_mul]
  · have := Z.dim_lift_le_measure_add (NNReal.coe_nonneg _) S
    refine this.trans ?_
    rw [hr, ← mul_assoc, ← div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
    rw [div_le_iff₀ pos, card_boundedIndex_eq_ncard, card_boundedIndex_eq_ncard]
    exact hSZeroSpec

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
