import RationalAbc.LocalEstimate.WeightFlags

/-!
# A triangular operator detected by the opposite flag

Here unipotence means identity on the diagonal and no blocks
that decrease the weight. These operators are closed
under multiplication. Preserving every strict lower cut forces the
identity. Neither invertibility nor nilpotence of f − 1 is assumed.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel ValuedSpace
noncomputable section

namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid.IntegerResolution
variable {K : Type} [Field K] {M : ValuedSpace.{0} K} (P : IntegerResolution M)
  {f g : M.toSubmoduleModel.endomorphismAlgebra}

-- Project 11 · P.M70407 · lines 111–117, testing upper cuts then lower cuts
theorem map_atLeast_iff {i j : ℤ} :
    (P.atLeast i).mapEnd f ≤ P.atLeast j ↔
      ∀ a, a < j → ∀ b, i ≤ b → P.π a * f * P.π b = 0 := by
  rw [P.mapEnd_atLeast]
  constructor
  · intro h a ha b hb
    rw [mul_assoc]
    exact P.proj_mul_eq_zero_of_image_le_atLeast ((le_iSup₂ (f := fun l (_ : i ≤ l) => operatorImage (f * P.π l)) b hb).trans h) ha
  intro h
  refine iSup₂_le fun b hb => P.projection_test fun a => ?_
  rcases lt_or_ge a j with ha | ha
  · rw [← operatorImage_mul, ← mul_assoc, h a ha b hb, operatorImage, Sub.mapEnd_zero]
    exact bot_le
  exact (Sub.mapEnd_mono _ le_top).trans (P.image_le_atLeast ha)

theorem stabilizes_below_of_blocks (h : ∀ a b, b < a → P.π a * f * P.π b = 0) (i : ℤ) :
    Stabilizes f (P.below i) := by
  refine (P.mapEnd_below _ i).trans_le (iSup₂_le fun b hb => P.projection_test fun a => ?_)
  rcases lt_or_ge a i with ha | ha
  · exact (Sub.mapEnd_mono _ le_top).trans (P.image_le_below ha)
  rw [← operatorImage_mul, ← mul_assoc, h a b (hb.trans_le ha), operatorImage, Sub.mapEnd_zero]
  exact bot_le

-- Project 11 · P.M70407 · lines 123–146
def RaisesUnipotently (g : M.toSubmoduleModel.endomorphismAlgebra) : Prop :=
  ∀ a b, a ≤ b → P.π a * g * P.π b = P.π a * P.π b

variable {P}

theorem raises_iff :
    P.RaisesUnipotently g ↔ ∀ i, (P.atLeast i).mapEnd (g - 1) ≤ P.atLeast (i + 1) := by
  simp only [P.map_atLeast_iff, mul_sub, sub_mul, mul_one, sub_eq_zero]
  exact ⟨fun h i a ha b hb => h a b (by omega), fun h a b hab => h b a (by omega) b le_rfl⟩

theorem RaisesUnipotently.stable (h : P.RaisesUnipotently g) (i : ℤ) :
    Stabilizes g (P.atLeast i) :=
  P.map_atLeast_iff.2 fun a ha b hb => by rw [h a b (by omega), P.orthogonal a b (by omega)]

theorem RaisesUnipotently.mul (hf : P.RaisesUnipotently f) (hg : P.RaisesUnipotently g) :
    P.RaisesUnipotently (f * g) := by
  refine raises_iff.2 fun i => ?_
  rw [show f * g - 1 = (f - 1) * g + (g - 1) by rw [sub_mul, one_mul, ← add_sub_assoc, sub_add_cancel]]
  refine (Sub.mapEnd_add_le _ _ _).trans (sup_le ?_ (raises_iff.1 hg i))
  rw [Sub.mapEnd_mul]
  exact (Sub.mapEnd_mono _ (hg.stable i)).trans (raises_iff.1 hf i)

theorem RaisesUnipotently.eq_one (h : P.RaisesUnipotently g)
    (h' : ∀ i, Stabilizes g (P.below i)) : g = 1 := by
  refine P.ext_blocks fun a b => ?_
  rw [mul_one]
  rcases le_or_gt a b with hab | hab
  · exact h a b hab
  rw [P.orthogonal a b hab.ne', mul_assoc]
  refine P.proj_mul_eq_zero_of_image_le_below ?_ (le_refl a)
  rw [operatorImage_mul]
  exact (Sub.mapEnd_mono _ (P.image_le_below hab)).trans (h' a)

end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid.IntegerResolution
