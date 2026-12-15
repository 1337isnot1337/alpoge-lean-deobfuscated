import RationalAbc.LocalEstimate.WeightTails

/-!
# Reading stability from the three flags

Applied to T, the difference u(1)πⱼ − πⱼ has image in Y, and
u(1)πⱼ has image in X. If πⱼ preserves T and T splits along the
complementary pair X,Y, then (T + Y) ∩ X lies in T. Thus T is
stable under the whole column. Projecting to individual rows
recovers stability under the coefficient operators.

This proves the background implication at P.M74278 lines 21–23
for an existing action. Its construction is separate.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel Coordinates.GaussianGrid ValuedSpace Matrix
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

open GapFrame
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}
  {P : IntegerResolution M} {T : M.Sub Unit}

private theorem split_intersection {X Y : M.Sub Unit} (compl : IsCompl X Y)
    (split : T = T ⊓ X ⊔ T ⊓ Y) : (T ⊔ Y) ⊓ X ≤ T := by
  have eq : T ⊔ Y = T ⊓ X ⊔ Y := by
    calc
      T ⊔ Y = (T ⊓ X ⊔ T ⊓ Y) ⊔ Y := congrArg (· ⊔ Y) split
      _ = _ := by rw [sup_assoc, sup_eq_right.2 (show T ⊓ Y ≤ Y from inf_le_right)]
  rw [eq, sup_inf_assoc_of_le _ inf_le_right, compl.symm.inf_eq_bot, sup_bot_eq]
  exact inf_le_left

/-- Y must contain the weight images below j for the positive sign,
or above j for the negative sign. The intersection argument uses disjointness. -/
theorem SignedShear.stable_from_flag {d : ℤ}
    {U : ℕ → M.toSubmoduleModel.endomorphismAlgebra}
    {u : K → M.toSubmoduleModel.endomorphismAlgebra} (H : SignedShear P d U u)
    (proj : ∀ i, Stabilizes (P.π i) T)
    (flags : ∀ j, ∃ X Y : M.Sub Unit, IsCompl X Y ∧ T = T ⊓ X ⊔ T ⊓ Y ∧
      operatorImage (u 1 * P.π j) ≤ X ∧
      ∀ i, 0 < d * (j - i) → operatorImage (P.π i) ≤ Y) :
    ∀ l, Stabilizes (U l) T := by
  have column (j : ℤ) : Stabilizes (u 1 * P.π j) T := by
    obtain ⟨X, Y, compl, split, into, tail⟩ := flags j
    have rest : T.mapEnd (u 1 * P.π j - P.π j) ≤ Y := by
      refine P.projection_test fun i => ?_
      rcases lt_trichotomy 0 (d * (j - i)) with pos | eq | neg
      · exact (Sub.mapEnd_mono _ le_top).trans (tail i pos)
      · obtain rfl : i = j := by rcases H.sign with rfl | rfl <;> omega
        rw [← Sub.mapEnd_mul, mul_sub, ← mul_assoc, H.diagonal_block, P.idem, sub_self, Sub.mapEnd_zero]
        exact bot_le
      rw [← Sub.mapEnd_mul, mul_sub, ← mul_assoc, H.off _ _ _ neg,
        P.orthogonal i j (by rintro rfl; simp at neg), sub_self, Sub.mapEnd_zero]
      exact bot_le
    refine le_trans (le_inf ?_ ((Sub.mapEnd_mono _ le_top).trans into)) (split_intersection compl split)
    have add := (Sub.mapEnd_add_le (P.π j) (u 1 * P.π j - P.π j) T).trans (sup_le_sup (proj j) rest)
    rwa [add_comm (P.π j), sub_add_cancel] at add
  intro l
  refine P.stable_of_blocks fun i j => ?_
  rw [mul_assoc]
  refine (proj i).mul ?_
  have block := H.block 1 (j - d * l) l
  simp only [sub_add_cancel, one_pow, one_smul] at block
  rw [← block, mul_assoc]
  exact (proj _).mul (column j)

namespace WeightAction
variable [Infinite K] {ρ : SpecialLinearGroup (Fin 2) K →* M.toSubmoduleModel.endomorphismAlgebraˣ}
  (A : WeightAction P ρ)

-- Project 11 · P.M74278 · lines 17–22 and P.M93192 · lines 61–68
theorem admissible_from_flags (F : ℤ → M.Sub Unit)
    (third : ∀ i, (P.atLeast i).mapEnd (ρ (lower 1)).1 = F i)
    (proj : ∀ i, Stabilizes (P.π i) T)
    (left : ∀ i, IsCompl (F i) (P.below i) ∧ T = T ⊓ F i ⊔ T ⊓ P.below i)
    (right : ∀ i, IsCompl (F i) (P.atLeast (-i)) ∧ T = T ⊓ F i ⊔ T ⊓ P.atLeast (-i)) :
    A.Admissible T := by
  refine ⟨proj, fun l => ⟨A.downShear.stable_from_flag proj ?_ l, A.upShear.stable_from_flag proj ?_ l⟩⟩
  · intro j
    refine ⟨F j, P.below j, (left j).1, (left j).2, ?_, fun i hi => P.image_le_below (by omega)⟩
    rw [operatorImage_mul, ← third j]
    exact Sub.mapEnd_mono _ (P.image_le_atLeast le_rfl)
  intro j
  refine ⟨F (-(j + 1)), P.atLeast (- -(j + 1)), (right _).1, (right _).2, ?_,
    fun i hi => P.image_le_atLeast (by omega)⟩
  rw [operatorImage_mul, ← third, A.join_at_one]
  exact Sub.mapEnd_mono _ (P.image_le_below (by omega))

end WeightAction
end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
