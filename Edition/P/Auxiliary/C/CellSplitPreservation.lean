/- Reading edition
Shows cancellation relations are symmetric for opposite pairs, sums of values are
subadditive across joins, and level maps preserve cell splitting and decomposition of
approximable families.
-/

module
public import P.Auxiliary.L.LevelExtensionUniquenessAndComparison
public import P.Auxiliary.F.FiltrationAdditionAndFirstMoments

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace SubmoduleModel SubmoduleModel.Sub
namespace LocalModels.LevelMap

section Lattice
variable {L : Type*} [CompleteValuedLattice L]

theorem compatible_pairs_swap {n n' z z' : Filtration2 L} (hn : Filtration2.IsOpposite n n') (hz : Filtration2.IsOpposite z z') (k : Filtration2.CancelsOnSteps n n' z)
    (k' : Filtration2.CancelsOnSteps n n' z') : Filtration2.CancelsOnSteps z z' n ∧ Filtration2.CancelsOnSteps z z' n' := by
  rw [Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero hn] at k k'
  rw [Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero hz, Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero hz]
  constructor <;> linarith [Filtration2.IsOpposite.inner_add_inner_nonpos hz n, Filtration2.IsOpposite.inner_add_inner_nonpos hz n', inner_comm n z, inner_comm n z', inner_comm n' z, inner_comm n' z']

theorem val_le_add_of_eq_sup {S A B : L} (h : S = A ⊔ B) : val S ≤ val A + val B := by
  subst h
  linarith [ValuedLattice.val_sup_add_val_inf2 A B, CompleteValuedLattice.val_nonneg (A ⊓ B)]
end Lattice

variable {K : Type} [Field K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

variable [Infinite K]

theorem val_inf_const_le_add (x : ApproximableFamily Λ M) {S A B : M.Sub Unit}
    (h : ∀ t, val (x.1 t ⊓ S) ≤ val (x.1 t ⊓ A) + val (x.1 t ⊓ B)) :
    val (x ⊓ ApproximableFamily.constantLift Λ S) ≤ val (x ⊓ ApproximableFamily.constantLift Λ A) + val (x ⊓ ApproximableFamily.constantLift Λ B) := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  exact le_of_tendsto_of_tendsto' (ApproximableFamily.tendsto_val_inf_apply x _) ((ApproximableFamily.tendsto_val_inf_apply x _).add (ApproximableFamily.tendsto_val_inf_apply x _)) h

namespace IsLevelExtension
variable {j : ℕ} {s : OnePoint K} {c : CellDecomposition M} {F F' : ApproximableFamily Λ M →o M.Sub Unit} (hF : IsLevelExtension j s c F)
include hF

theorem functional_inf_const_sup (x : ApproximableFamily Λ M) {S A B : M.Sub Unit} (hA : A ≤ S) (hB : B ≤ S) (hAB : Disjoint A B)
    (requiredDegree : Filtration2.IsCellSplit c.z c.z' A) (hB10 : Filtration2.IsCellSplit c.z c.z' B) (h : ∀ t, x.1 t ⊓ S = x.1 t ⊓ A ⊔ x.1 t ⊓ B) :
    F (x ⊓ ApproximableFamily.constantLift Λ S) = F (x ⊓ ApproximableFamily.constantLift Λ A) ⊔ F (x ⊓ ApproximableFamily.constantLift Λ B) := by
  have up : ∀ {T : M.Sub Unit}, T ≤ S → F (x ⊓ ApproximableFamily.constantLift Λ T) ≤ F (x ⊓ ApproximableFamily.constantLift Λ S) := fun {T} hT => by
    have hc : ApproximableFamily.constantLift Λ T ≤ ApproximableFamily.constantLift Λ S := by rw [← inf_eq_left.2 hT, ApproximableFamily.const_inf]; exact inf_le_right
    exact F.monotone (inf_le_inf_left _ hc)
  have hP := hF.map_le_of_le_const requiredDegree (x := x ⊓ ApproximableFamily.constantLift Λ A) inf_le_right
  have hQ := hF.map_le_of_le_const hB10 (x := x ⊓ ApproximableFamily.constantLift Λ B) inf_le_right
  have bot := (hAB.mono hP hQ).eq_bot
  refine (ValuedLattice.eq_of_le_of_val_le (sup_le (up hA) (up hB)) ?_).symm
  have mod := ValuedLattice.val_sup_add_val_inf2 (F (x ⊓ ApproximableFamily.constantLift Λ A)) (F (x ⊓ ApproximableFamily.constantLift Λ B))
  rw [bot, CompleteValuedLattice.val_bot, hF.val, hF.val] at mod
  linarith [hF.val (x ⊓ ApproximableFamily.constantLift Λ S), val_inf_const_le_add x fun t => val_le_add_of_eq_sup (h t)]

theorem cellSplit_of_pointwise {n n' : M.F} (hn : Filtration2.IsOpposite n n') (hz : Filtration2.CancelsOnSteps n n' c.z) (hz' : Filtration2.CancelsOnSteps n n' c.z')
    {x : ApproximableFamily Λ M} (hx : ∀ t, Filtration2.IsCellSplit n n' (x.1 t)) : Filtration2.IsCellSplit n n' (F x) := by
  have hk := compatible_pairs_swap hn c.of_equiv2 hz hz'
  refine (Filtration2.IsOpposite.isCellSplit_iff hn (F x)).2 fun a ha => ?_
  have e := hF.functional_inf_const_sup x le_top le_top (Filtration2.IsOpposite.isCompl_step_of_no_atom hn ha).disjoint (hk.1 a) (hk.2 (-a)) fun t => by
    rw [inf_top_eq]; exact (Filtration2.IsOpposite.isCellSplit_iff hn _).1 (hx t) a ha
  rw [ApproximableFamily.const_top, inf_top_eq] at e
  have part : ∀ {T : M.Sub Unit}, Filtration2.IsCellSplit c.z c.z' T → F (x ⊓ ApproximableFamily.constantLift Λ T) ≤ F x ⊓ T := fun hT =>
    le_inf (F.monotone inf_le_left) (hF.map_le_of_le_const hT inf_le_right)
  exact le_antisymm (e.le.trans (sup_le_sup (part (hk.1 a)) (part (hk.2 (-a))))) (sup_le inf_le_left inf_le_left)

end IsLevelExtension

end LocalModels.LevelMap
end AuxiliaryTheory
