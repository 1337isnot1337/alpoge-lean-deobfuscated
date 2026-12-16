/- Reading edition
Defines step-intersection preservation for filtration maps, proves it preserves distances,
convolutions, and scaling, and packages transport data to transfer an equivariant model to
another dimension theory.
-/

module
public import P.Auxiliary.E.EquivariantModelPermutationAction

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

namespace Filtration2
variable {L L' : Type*} [CompleteValuedLattice L] [CompleteValuedLattice L'] (f : L →o L') (hWitness : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

def PreservesStepIntersections (x y : Filtration2 L) : Prop := ∀ a b, val (f (x.step a) ⊓ f (y.step b)) = val (x.step a ⊓ y.step b)

variable {f}
theorem PreservesStepIntersections.dist_eq2 {x y : Filtration2 L} (h : PreservesStepIntersections f x y) :
    dist (map2 f hWitness ht x) (map2 f hWitness ht y) = dist x y := by
  have e : jointMeasure (map2 f hWitness ht x) (map2 f hWitness ht y) = jointMeasure x y :=
    jointMeasure_unique _ _ fun a b => by
      rw [jointMeasure_Ici_prod_Ici]
      exact (h a b).symm
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [Filtration2.dist_sq_eq_integral_shiftOverlap, Filtration2.dist_sq_eq_integral_shiftOverlap, e])

theorem PreservesStepIntersections.map_box_of_inner_eq {x y : Filtration2 L} (h : PreservesStepIntersections f x y) :
    map2 f hWitness ht (x ⊞₂ y) = map2 f hWitness ht x ⊞₂ map2 f hWitness ht y :=
  map_box_of_dist_eq2 f hWitness ht (h.dist_eq2 hWitness ht)

include hWitness ht in
theorem PreservesStepIntersections.smul_left2 {x y : Filtration2 L} (h : PreservesStepIntersections f x y) (t : ℝ≥0) : PreservesStepIntersections f (t • x) y := by
  intro a b
  rcases eq_or_ne t 0 with rfl | t0
  · simp only [smul_eq_actOn, transformed_filtration_eq, ↓reduceIte, step_const]
    split_ifs
    · rw [ht, top_inf_eq, top_inf_eq, hWitness]
    · rw [map_bot_of_val_eq f hWitness, bot_inf_eq, bot_inf_eq, CompleteValuedLattice.val_bot, CompleteValuedLattice.val_bot]
  · rw [smul_step_of_ne_zero t0]
    exact h _ b
end Filtration2

namespace EquivariantModel
variable {K K' : Type} [Field K] [Field K'] (A : EquivariantModel K)

structure ModelTransportData (N : FiniteRankModel.{0} K') (f : A.M.Sub Unit →o N.Sub Unit) (b : FiniteRankModel.GroupAction2 (finiteRenamingGroup CoordSlot) N) : Prop where
  size2 : ∀ S, FiniteRankModel.size2 (f S) = FiniteRankModel.size2 S
  top : f ⊤ = ⊤
  act : ∀ g S, (b.hom g).app Unit (f S) = f ((A.act.hom g).app Unit S)
  pair : ∀ x x' : PartitionPath CoordSlot, x.IsFinitelyAdapted → x'.IsFinitelyAdapted → Filtration2.PreservesStepIntersections f (A.F x) (A.F x')
  power : ∀ {m} (c : DisjointCopySystem m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K')
    (x : κ → Fin m → PartitionPath CoordSlot) (a : κ → ℝ), (∀ i j, (x i j).AdaptedTo (c.I j)) →
    FiniteRankModel.size2 (M := N) (⨆ i, SubmoduleModel.Sub.mapVector (fun r => v r i) (f ((A.F (c.pow (x i))).step (a i)))) =
      FiniteRankModel.size2 (M := N) (⨆ i, SubmoduleModel.Sub.mapVector (fun r => v r i)
        (f ((A.F (PartitionPath.listSum2 (List.ofFn (x i)))).step (a i))))

variable {A} {N : FiniteRankModel.{0} K'} {f : A.M.Sub Unit →o N.Sub Unit} {b : FiniteRankModel.GroupAction2 (finiteRenamingGroup CoordSlot) N} (h : A.ModelTransportData N f b)

def ModelTransportData.transportModel : EquivariantModel K' where
  M := N
  mass := by
    show FiniteRankModel.size2 (⊤ : N.Sub Unit) = 1
    rw [← h.top, h.size2]
    exact A.mass
  F x := Filtration2.map2 f h.size2 h.top (A.F x)
  act := b.toGroupAction2
  hActDim := b.size2
  act_filtration_step g x a hx := (h.act g _).trans (congrArg f (A.act_filtration_step g x a hx))
  chain I x x' hx hx' hc p q r hp hq hr a a' :=
    (h.pair x x' hx hx' a a').trans (A.chain I x x' hx hx' hc p q r hp hq hr a a')
  normal x x' hx hx' :=
    let ⟨p, q, r, e⟩ := A.normal x x' hx hx'
    ⟨p, q, r, fun a b => (h.pair x x' hx hx' a b).trans (e a b)⟩
  scale ξ x hξ hx := by rw [A.scale ξ x hξ hx, Filtration2.map_smul2]
  add I I' x x' hx hx' hd := by
    rw [A.add I I' x x' hx hx' hd]
    exact (h.pair x x' ⟨I, hx⟩ ⟨I', hx'⟩).map_box_of_inner_eq h.size2 h.top
  lift ϱ I x hx := by
    have k := (h.pair _ x ⟨I, PartitionPath.supported_F le_rfl⟩ ⟨I, hx⟩).smul_left2 h.size2 h.top ϱ
    rw [A.lift ϱ I x hx, k.map_box_of_inner_eq h.size2 h.top, Filtration2.map_smul2]
  dist_lift ϱ I x x' hx hx' :=
    ((h.pair _ _ ⟨I, hx.lift ϱ.2⟩ ⟨I, hx'.lift ϱ.2⟩).dist_eq2 h.size2 h.top).trans
      ((A.dist_lift ϱ I x x' hx hx').trans ((h.pair x x' ⟨I, hx⟩ ⟨I, hx'⟩).dist_eq2 h.size2 h.top).symm)
  power := h.power

end EquivariantModel

end AuxiliaryTheory
