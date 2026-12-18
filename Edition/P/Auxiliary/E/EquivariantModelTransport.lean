/- Reading edition
Order maps preserving valuation and top preserve filtration distances and box sums for pairs
whose step-intersection values are preserved. Compatible data transport equivariant models.
-/

module

public import P.Auxiliary.E.EquivariantFiltrationModelErgodicity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

namespace Filtration2
variable {L L' : Type*} [CompleteValuedLattice L] [CompleteValuedLattice L'] (f : L →o L') (hVal : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

def PreservesStepIntersections (x y : Filtration2 L) : Prop := ∀ a b, val (f (x.step a) ⊓ f (y.step b)) = val (x.step a ⊓ y.step b)

variable {f}
theorem PreservesStepIntersections.dist_eq2 {x y : Filtration2 L} (h : PreservesStepIntersections f x y) :
    dist (map2 f hVal ht x) (map2 f hVal ht y) = dist x y := by
  have h' : ∀ a b, val (f (y.step a) ⊓ f (x.step b)) = val (y.step a ⊓ x.step b) := fun a b => by
    rw [inf_comm, h b a, inf_comm]
  simp only [dist_eq_sqrt_shiftOverlap, shiftOverlap, ValuedLattice.rel, step_map, hVal, h _ _, h']

theorem PreservesStepIntersections.map_box {x y : Filtration2 L} (h : PreservesStepIntersections f x y) :
    map2 f hVal ht (x ⊞₂ y) = map2 f hVal ht x ⊞₂ map2 f hVal ht y :=
  map_box_of_dist_eq2 f hVal ht (h.dist_eq2 hVal ht)

include hVal ht in
theorem PreservesStepIntersections.smul_left2 {x y : Filtration2 L} (h : PreservesStepIntersections f x y) (t : ℝ≥0) : PreservesStepIntersections f (t • x) y := fun a b => by
  rcases eq_or_ne t 0 with rfl | ne
  · rw [smul_eq_scaleFiltration, scale_zero, step_const]
    split_ifs
    · rw [ht, top_inf_eq, top_inf_eq, hVal]
    · rw [map_bot_of_val_eq f hVal, bot_inf_eq, bot_inf_eq, CompleteValuedLattice.val_bot, CompleteValuedLattice.val_bot]
  · rw [smul_step_of_ne_zero ne, h]
end Filtration2

namespace EquivariantModel
variable {K K' : Type} [Field K] [Field K'] (A : EquivariantModel K)

structure ModelTransportData (N : FiniteRankModel.{0} K') (f : A.M.Sub Unit →o N.Sub Unit) (b : FiniteRankModel.GroupAction2 (finiteRenamingGroup CoordSlot) N) : Prop where
  size2 : ∀ S, FiniteRankModel.relativeDimension (f S) = FiniteRankModel.relativeDimension S
  top : f ⊤ = ⊤
  act : ∀ g S, (b.hom g).app Unit (f S) = f ((A.act.hom g).app Unit S)
  pair : ∀ x x' : PartitionPath CoordSlot, x.IsFinitelyAdapted → x'.IsFinitelyAdapted → Filtration2.PreservesStepIntersections f (A.F x) (A.F x')
  power : ∀ {m} (c : DisjointCopySystem m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K')
    (x : κ → Fin m → PartitionPath CoordSlot) (a : κ → ℝ), (∀ i j, (x i j).AdaptedTo (c.I j)) →
    FiniteRankModel.relativeDimension (M := N) (⨆ i, SubmoduleModel.Sub.mapVector (fun r => v r i) (f ((A.F (c.pow (x i))).step (a i)))) =
      FiniteRankModel.relativeDimension (M := N) (⨆ i, SubmoduleModel.Sub.mapVector (fun r => v r i)
        (f ((A.F (PartitionPath.listSum2 (List.ofFn (x i)))).step (a i))))

variable {A} {N : FiniteRankModel.{0} K'} {f : A.M.Sub Unit →o N.Sub Unit} {b : FiniteRankModel.GroupAction2 (finiteRenamingGroup CoordSlot) N} (h : A.ModelTransportData N f b)

def ModelTransportData.transportModel : EquivariantModel K' where
  M := N
  mass := by rw [FiniteRankModel.mass2, ← h.top, h.size2, ← A.mass, FiniteRankModel.mass2]
  F x := Filtration2.map2 f h.size2 h.top (A.F x)
  act := b.toGroupAction2
  hActDim := b.preservesDimension
  act_filtration_step g x a hx := (h.act g _).trans (congrArg f (A.act_filtration_step g x a hx))
  chain I x x' hx hx' hc p q r hp hq hr a a' :=
    (h.pair x x' hx hx' a a').trans (A.chain I x x' hx hx' hc p q r hp hq hr a a')
  normal x x' hx hx' :=
    let ⟨p, q, r, e⟩ := A.normal x x' hx hx'
    ⟨p, q, r, fun a a' => (h.pair x x' hx hx' a a').trans (e a a')⟩
  scale ξ x hξ hx := by rw [A.scale ξ x hξ hx, Filtration2.map_smul2]
  add I I' x x' hx hx' hd := by rw [A.add I I' x x' hx hx' hd, (h.pair x x' ⟨I, hx⟩ ⟨I', hx'⟩).map_box]
  lift ϱ I x hx := by
    rw [A.lift ϱ I x hx, ((h.pair _ x ⟨I, PartitionPath.supported_F le_rfl⟩ ⟨I, hx⟩).smul_left2 h.size2 h.top ϱ).map_box,
      Filtration2.map_smul2]
  dist_lift ϱ I x x' hx hx' := by
    rw [(h.pair _ _ ⟨I, hx.lift ϱ.coe_nonneg⟩ ⟨I, hx'.lift ϱ.coe_nonneg⟩).dist_eq2 h.size2 h.top,
      (h.pair x x' ⟨I, hx⟩ ⟨I, hx'⟩).dist_eq2 h.size2 h.top,
      A.dist_lift ϱ I x x' hx hx']
  power := h.power

end EquivariantModel

end AuxiliaryTheory
