/- Reading edition
Shows that a Frobenius point reduction persists under field extension by transporting
relative dimensions and compatible group actions through base change.
-/

module
public import P.Auxiliary.F.FrobeniusPointReductionDataPart2
import P.Auxiliary.F.FiltrationStepTransportAndModels

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

private theorem intMatrix_map_algebraMap {ι κ : Type} (t : Matrix κ ι ℤ) : (intMatrixCast K t).map (algebraMap K K') = intMatrixCast K' t :=
  Matrix.ext fun i j => map_intCast (algebraMap K K') (t i j)

namespace FiniteRankModel.BaseChange
variable {M : FiniteRankModel.{0} K} {N : FiniteRankModel.{0} K'} (B : FiniteRankModel.BaseChange M N) {ι : Type} [Fintype ι]

private theorem rel_baseChange (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  refine (ENNReal.toReal_eq_toReal_iff' (FiniteRankModel.rel_ne_top _ _) (FiniteRankModel.rel_ne_top _ _)).1 ?_
  rw [FiniteRankModel.rel_toReal, FiniteRankModel.rel_toReal]
  show val (B.app ι S) - val (B.app ι S ⊓ B.app ι S') = val S - val (S ⊓ S')
  rw [← InfHomClass.map_inf]
  exact congrArg₂ (· - ·) (B.hDimPreserved ι S) (B.hDimPreserved ι _)

end FiniteRankModel.BaseChange

variable [Algebra.IsAlgebraic K K']

private theorem equivariant_model_of_base_change (A : EquivariantModel K) {N : FiniteRankModel.{0} K'} (B : FiniteRankModel.BaseChange A.M N)
    {b : FiniteRankModel.GroupAction2 (finiteRenamingGroup CoordSlot) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.ModelTransportData N ⟨B.app Unit, OrderHomClass.mono _⟩ b where
  size2 := B.hDimPreserved Unit
  top := TopHomClass.map_top (B.app Unit)
  act := hb
  pair := fun _ _ _ _ _ _ =>
    (congrArg val (InfHomClass.map_inf (B.app Unit) _ _)).symm.trans (B.hDimPreserved Unit _)
  power := by
    intro m c ρ κ _ _ v x a hx
    exact B.congr (fun i => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (PartitionPath.listSum2 (List.ofFn (x i)))).step (a i))
      (fun t a' => A.power c t (fun j => x (a' j)) (fun j => a (a' j)) fun j => hx (a' j)) v id

theorem FrobeniusPointReduction.reduction_baseChange {A : EquivariantModel ℚ} {T : Closed2} {b : PlaceEmbedding A.M T} (r : FrobeniusPointReduction A b K) :
    Nonempty (FrobeniusPointReduction A b K') := by
  obtain ⟨N, ⟨B⟩⟩ := FiniteRankModel.exists_algebraic_base_change (K' := K') r.res.M
  obtain ⟨b', hb'⟩ := B.exists_lifted_group_action ⟨r.res.act, r.res.hActDim⟩
  have h := equivariant_model_of_base_change r.res B (b := b') fun g S => hb' g Unit S
  have e : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : r.res.M.Sub ι),
      (B.app ι X).map (intMatrixCast K' t) = B.app κ (X.map (intMatrixCast K t)) := fun t X => by
    rw [B.mapComm, intMatrix_map_algebraMap]
  exact ⟨{ res := h.transportModel
           red := fun {ι} _ => ⟨fun S => B.app ι (r.red S), fun _ _ hS => OrderHomClass.mono _ (r.red.monotone hS)⟩
           dim_red := fun S => (B.hDimPreserved _ _).trans (r.dim_red S)
           redStep := fun x a hx => (congrArg (B.app Unit) (r.redStep x a hx)).trans (Filtration2.step_map
             (⟨B.app Unit, OrderHomClass.mono _⟩ : _ →o _) h.size2 h.top (r.res.F x) a).symm
           map_renaming_eq_action := fun g ι _ S => (congrArg (B.app ι) (r.map_renaming_eq_action g ι S)).trans (hb' g ι _).symm
           red_add := fun S S' => (congrArg (B.app _) (r.red_add S S')).trans (B.app_prod _ _)
           red_shift_bounds := fun t S =>
             ⟨(e t (r.red S)).trans_le (OrderHomClass.mono _ (r.red_shift_bounds t S).1),
              ((congrArg (N.rel (B.app _ (r.red (S.map (intMatrixCast ℚ t))))) (e t (r.red S))).trans
                (B.rel_baseChange _ _)).trans_le (r.red_shift_bounds t S).2⟩ }⟩

end AuxiliaryTheory
