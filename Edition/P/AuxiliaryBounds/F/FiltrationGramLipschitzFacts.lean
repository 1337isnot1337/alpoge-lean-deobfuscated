/- Reading edition
Proves the Gram pairing is Lipschitz in its second argument with constant the norm, bounds
saturated families between constants, and shows finite range steps are top far left and
bottom far right.
-/

module

public import P.AuxiliaryBounds.R.ReducedSaturatedFamilies
public import P.Filtrations.G.GramPairingLayerCakeFormula
public import P.Auxiliary.B.BoundedStepProfilesAndIntegrals
public import P.Auxiliary.J.JointMeasureTranslationAndIndicators

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone LocalModels

theorem gram_lipschitz_left {L : Type} [CompleteValuedLattice L] (x : Filtration2 L) :
    LipschitzWith (Real.toNNReal (norm2 x)) fun y : Filtration2 L => pairing2 x y := by
  refine LipschitzWith.of_dist_le_mul fun y y' => ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (normOf_nonneg x)]
  exact abs_inner_sub_le_norm_mul_dist x y y'


theorem le_const_top {K : Type} [Field K] {M : FiniteRankModel.{0} K} (𝔟 : SaturatedFamily M) : 𝔟 ≤ SaturatedFamily.const (⊤ : M.Sub Unit) :=
  SaturatedFamily.le_iff_pointwise.2 fun e => by rw [SaturatedFamily.const_top_apply e]; exact le_top

theorem const_bot_le {K : Type} [Field K] {M : FiniteRankModel.{0} K} (𝔟 : SaturatedFamily M) : SaturatedFamily.const (⊥ : M.Sub Unit) ≤ 𝔟 :=
  SaturatedFamily.le_iff_pointwise.2 fun e => by rw [SaturatedFamily.const_bot_apply e]; exact bot_le

theorem pointToModel_ne_zero {K : Type} [Field K] (s : OnePoint K) : LocalModels.point2 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => intro h; exact one_ne_zero (congrArg Prod.fst h : (1 : K) = 0)
  | coe a => intro h; exact one_ne_zero (congrArg Prod.snd h : (1 : K) = 0)

theorem exists_step_thresholds_of_finite_range {L : Type} [CompleteValuedLattice L] {y : Filtration2 L} (hy : (Set.range y.step).Finite) :
    ∃ b₀ b₁ : ℝ, (∀ b ≤ b₀, y.step b = ⊤) ∧ ∀ b, b₁ ≤ b → y.step b = ⊥ := by
  have hex : ∀ U ∈ Set.range y.step, ∃ a, y.step a = U := fun U hU => hU
  choose! f hf using hex
  set S := ∑ U ∈ hy.toFinset, |f U|
  have hle : ∀ a, |f (y.step a)| ≤ S := fun a =>
    Finset.single_le_sum (f := fun U => |f U|) (fun _ _ => abs_nonneg _) (by simp)
  refine ⟨-S, S, fun b hb => ?_, fun b hb => ?_⟩
  · refine le_antisymm le_top ?_
    rw [← y.top]
    refine iSup_le fun a => ?_
    have h1 : b ≤ f (y.step a) := by linarith [neg_abs_le (f (y.step a)), hle a]
    calc y.step a = y.step (f (y.step a)) := (hf _ ⟨a, rfl⟩).symm
      _ ≤ y.step b := y.anti h1
  · refine le_antisymm ?_ bot_le
    rw [← y.bot]
    refine le_iInf fun a => ?_
    have h1 : f (y.step a) ≤ b := by linarith [le_abs_self (f (y.step a)), hle a]
    calc y.step b ≤ y.step (f (y.step a)) := y.anti h1
      _ = y.step a := hf _ ⟨a, rfl⟩

end ZeroEstimates
