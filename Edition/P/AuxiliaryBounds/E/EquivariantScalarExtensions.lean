/- Reading edition
Defines an equivariant scalar extension structure embedding subobjects over a number field
into rational ones with scaled dimension, its reduction at primes, and a hypothesis that
such extensions exist compatibly.
-/

module
public import P.AuxiliaryBounds.R.RationalApproximationAndExpansionData

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory

structure ScalarExtensionData2 (L : Type) [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) (A : ArithmeticModel) where
  W : EquivariantModel L
  e : ∀ (κ : Type) [Fintype κ], BoundedLatticeHom (W.M.Sub κ) (A.M.Sub (κ × D))
  e_inj : ∀ (κ : Type) [Fintype κ], Function.Injective (e κ)
  eqMap : ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), FiniteRankModel.size2 (e κ S) = Fintype.card D * FiniteRankModel.size2 S
  e_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : W.M.Sub κ),
    e κ' (S.map t) = (e κ S).map (reg2 b t)
  baseCompat2 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : W.M.Sub κ'),
    e κ (S.comap2 t) = (e κ' S).comap2 (reg2 b t)
  hAdmissible34 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ), BoundedTensorSublattice b A (e κ S)
  compatMap : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)), BoundedTensorSublattice b A S → ∃ S', e κ S' = S
  naturality2 : ∀ (g : finiteRenamingGroup CoordSlot) {κ : Type} [Fintype κ] (S : W.M.Sub κ),
    e κ ((W.act.hom g).app κ S) = (A.act.hom g).app (κ × D) (e κ S)
  ext : ∀ (κ : Type) [Fintype κ], A.M.Sub κ →o W.M.Sub κ
  cellMap : ∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), e κ (ext κ U) = SubmoduleModel.Sub.stack fun _ : D => U
  filtrationStep : ∀ (x : PartitionPath CoordSlot) (a : ℝ), x.IsFinitelyAdapted → (W.F x).step a = ext Unit ((A.F x).step a)

def ScalarExtensionData2.reduceSub2 {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    {b : Module.Basis D ℚ L} {A : ArithmeticModel} (DimensionMeasure : ScalarExtensionData2 L b A) (ω : Module.Basis D ℤ (𝓞 L)) {P : Nat.Primes}
    (ι : 𝓞 L →+* algClosureZMod P) {κ : Type} [Fintype κ] [DecidableEq κ] (S : DimensionMeasure.W.M.Sub κ) : (A.res P).M.Sub κ :=
  (A.red P (DimensionMeasure.e κ S)).map (blockDiagonalMatrix ω ι κ)

def scalarExtensionExists : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (A : ArithmeticModel)
    (ω : Module.Basis (Fin (Module.finrank ℚ L)) ℤ (𝓞 L)),
    ∃ b : Module.Basis (Fin (Module.finrank ℚ L)) ℚ L, (∀ j, b j = (ω j : L)) ∧ ∃ DimensionMeasure : ScalarExtensionData2 L b A,
      (∀ {κ : Type} [Fintype κ] (S : DimensionMeasure.W.M.Sub κ), DimensionMeasure.W.Generated S → A.Generated (DimensionMeasure.e κ S)) ∧
      (∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), A.Generated U → DimensionMeasure.W.Generated (DimensionMeasure.ext κ U)) ∧
      (∀ {κ : Type} [Fintype κ] (S : DimensionMeasure.W.M.Sub κ), ∀ ε > 0, ∃ S', DimensionMeasure.W.Generated S' ∧ ValuedLattice.dist2 S S' < ε) ∧
      (∀ (ℓ : Nat.Primes) {κ : Type} [Fintype κ] [DecidableEq κ] (S : DimensionMeasure.W.M.Sub κ) (a : 𝓞 L), a ≠ 0 →
        A.localMapDefect ℓ (reg2 ω (a • (1 : Matrix κ κ (𝓞 L)))) (DimensionMeasure.e κ S) =
          (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (FiniteRankModel.size2 S)) ∧
      ∀ (P : Nat.Primes), Good L P → ∀ ι : 𝓞 L →+* algClosureZMod P,
        (∀ (g : finiteRenamingGroup CoordSlot) {κ : Type} [Fintype κ] [DecidableEq κ] (S : DimensionMeasure.W.M.Sub κ),
          DimensionMeasure.reduceSub2 ω ι ((DimensionMeasure.W.act.hom g).app κ S) = ((A.res P).act.hom g).app κ (DimensionMeasure.reduceSub2 ω ι S)) ∧
        (∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (S : DimensionMeasure.W.M.Sub κ)
          (S' : DimensionMeasure.W.M.Sub κ'), DimensionMeasure.reduceSub2 ω ι (S.blockSum S') = (DimensionMeasure.reduceSub2 ω ι S).blockSum (DimensionMeasure.reduceSub2 ω ι S')) ∧
        (∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L))
          (S : DimensionMeasure.W.M.Sub κ), (DimensionMeasure.reduceSub2 ω ι S).map (t.map ι) ≤ DimensionMeasure.reduceSub2 ω ι (S.map (toF t))) ∧
        ∀ U : A.M.Sub Unit, DimensionMeasure.reduceSub2 ω ι (DimensionMeasure.ext Unit U) = A.red P U

end ZeroEstimates.Field
