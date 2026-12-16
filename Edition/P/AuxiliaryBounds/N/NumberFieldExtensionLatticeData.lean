/- Reading edition
Packages lattice data for a Galois number field with integral bases, degree estimates,
bounded lattice embeddings and local reductions at prime pairs, and defines normalized
height scores and logarithmic prime weights.
-/

module
public import P.ZeroEstimates.L.LocalPlaceAndReductionStructures
public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField Kronecker ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory

def BoundedTensorSublattice {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] (b : Module.Basis D ℚ L) (A : ArithmeticModel)
    {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)) : Prop :=
  ∀ a : L, S.map (reg2 b (a • (1 : Matrix κ κ L))) ≤ S

abbrev Place2 (L : Type) [Field L] [NumberField L] : Type := {p : Pair (𝓞 L) // Good L p.P}

structure Ext (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] where
  D : Type
  [fintypeD : Fintype D]
  [decEq2 : DecidableEq D]
  ω : Module.Basis D ℤ (𝓞 L)
  b : Module.Basis D ℚ L
  b_eq : ∀ j, b j = (ω j : L)
  A : ArithmeticModel
  deg : DegreeTheory A
  additionLawsExistIff : deg.DegreeEstimates 2000
  exact : FiltrationPreservesJoins A
  frob : FrobeniusInvariantReductionDim A
  W : EquivariantModel L
  dense : ∀ (κ : Type) [Fintype κ] (S : W.M.Sub κ), ∀ ε > 0, ∃ S', W.Generated S' ∧ ValuedLattice.dist2 S S' < ε
  e : ∀ (κ : Type) [Fintype κ], BoundedLatticeHom (W.M.Sub κ) (A.M.Sub (κ × D))
  e_inj : ∀ (κ : Type) [Fintype κ], Function.Injective (e κ)
  eqMap : ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), FiniteRankModel.size2 (e κ S) = Fintype.card D * FiniteRankModel.size2 S
  e_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : W.M.Sub κ),
    e κ' (S.map t) = (e κ S).map (reg2 b t)
  baseCompat2 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : W.M.Sub κ'),
    e κ (S.comap2 t) = (e κ' S).comap2 (reg2 b t)
  compatMap : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)), BoundedTensorSublattice b A S → ∃ S', e κ S' = S
  naturality2 : ∀ (g : finiteRenamingGroup CoordSlot) {κ : Type} [Fintype κ] (S : W.M.Sub κ),
    e κ ((W.act.hom g).app κ S) = (A.act.hom g).app (κ × D) (e κ S)
  ext : ∀ (κ : Type) [Fintype κ], A.M.Sub κ →o W.M.Sub κ
  cellMap : ∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), e κ (ext κ U) = SubmoduleModel.Sub.stack fun _ : D => U
  filtrationStep : ∀ (x : PartitionPath CoordSlot) (a : ℝ), x.IsFinitelyAdapted → (W.F x).step a = ext Unit ((A.F x).step a)
  generated_e : ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), W.Generated S → A.Generated (e κ S)
  generated_ext : ∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), A.Generated U → W.Generated (ext κ U)
  galoisAct3 : (L ≃ₐ[ℚ] L) → ∀ (κ : Type) [Fintype κ], W.M.Sub κ → W.M.Sub κ
  galoisActSpec : ∀ (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ),
    e κ (galoisAct3 σ κ S) = (e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ automorphismMatrix b σ)
  scalar : ∀ (ℓ : Nat.Primes) {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ) (a : 𝓞 L), a ≠ 0 →
    A.localMapDefect ℓ (reg2 ω (a • (1 : Matrix κ κ (𝓞 L)))) (e κ S) =
      (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (FiniteRankModel.size2 S)
  map_renaming_eq_action : ∀ (P : Nat.Primes), Good L P → ∀ (ι : 𝓞 L →+* algClosureZMod P) (g : finiteRenamingGroup CoordSlot) {κ : Type} [Fintype κ]
    [DecidableEq κ] (S : W.M.Sub κ), (A.red P (e κ ((W.act.hom g).app κ S))).map (blockDiagonalMatrix ω ι κ) =
      ((A.res P).act.hom g).app κ ((A.red P (e κ S)).map (blockDiagonalMatrix ω ι κ))
  red_add : ∀ (P : Nat.Primes), Good L P → ∀ (ι : 𝓞 L →+* algClosureZMod P) {κ κ' : Type} [Fintype κ] [Fintype κ']
    [DecidableEq κ] [DecidableEq κ'] (S : W.M.Sub κ) (S' : W.M.Sub κ'),
    (A.red P (e (κ ⊕ κ') (S.blockSum S'))).map (blockDiagonalMatrix ω ι (κ ⊕ κ')) =
      ((A.red P (e κ S)).map (blockDiagonalMatrix ω ι κ)).blockSum ((A.red P (e κ' S')).map (blockDiagonalMatrix ω ι κ'))
  red_shift_bounds : ∀ (P : Nat.Primes), Good L P → ∀ (ι : 𝓞 L →+* algClosureZMod P) {κ κ' : Type} [Fintype κ] [Fintype κ']
    [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : W.M.Sub κ),
    ((A.red P (e κ S)).map (blockDiagonalMatrix ω ι κ)).map (t.map ι) ≤ (A.red P (e κ' (S.map (toF t)))).map (blockDiagonalMatrix ω ι κ')
  primeEmbedSpec : ∀ (P : Nat.Primes), Good L P → ∀ (ι : 𝓞 L →+* algClosureZMod P) (U : A.M.Sub Unit),
    (A.red P (e Unit (ext Unit U))).map (blockDiagonalMatrix ω ι Unit) = A.red P U

attribute [instance] Ext.fintypeD Ext.decEq2

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

def normalizedDegreeScore {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) : ℝ := h.deg.deg (h.e κ S) / Fintype.card h.D

def isFiniteBasic (y : h.W.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, h.W.Generated (y.step a)

def logPrimeWeight (p : Place2 L) : ℝ := Real.log (p.1.P : ℕ) / Fintype.card h.D

end Ext

structure LocalExpansionData (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] extends Ext L where
  matrixBlock : ∀ p : Place2 L, IntegralModelData L (𝓞 L) W.M p.1.P p.1.kernelIdeal2
  res : ∀ p : Place2 L, ReductionData6 (matrixBlock p) p.1.ι (A.res p.1.P).M
  approx9 : ∀ (p : Place2 L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ),
    (res p).red S = (A.red p.1.P (e κ S)).map (blockDiagonalMatrix ω p.1.ι κ)
  localAction : ∀ p : Place2 L, (matrixBlock p).T.GroupAction2 (finiteRenamingGroup CoordSlot)
  action_frobenius_lift_comm : ∀ (p : Place2 L) (g : finiteRenamingGroup CoordSlot) {κ : Type} [Fintype κ] (S : W.M.Sub κ),
    (localAction p).app g ((matrixBlock p).placeImage S) = (matrixBlock p).placeImage ((W.act.hom g).app κ S)
  act_iso_map_comm : ∀ (p : Place2 L) (g : finiteRenamingGroup CoordSlot) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)),
    ∀ S ∈ (matrixBlock p).T.C κ, (localAction p).app g ((matrixBlock p).map25 t S) = (matrixBlock p).map25 t ((localAction p).app g S)
  frobenius_sup : ∀ (p : Place2 L), ∀ U ∈ W.basicSubs, ∀ U' ∈ W.basicSubs, (matrixBlock p).placeImage (U ⊔ U') = (matrixBlock p).placeImage U ⊔ (matrixBlock p).placeImage U'
  base_change3 : ∀ (P : Nat.Primes) (s : Finset (Place2 L)), (∀ p ∈ s, p.1.P = P) →
    ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : W.M.Sub κ),
      ∑ p ∈ s, (matrixBlock p).tau2 t S ≤ A.localMapDefect P (reg2 ω t) (e κ S)

namespace LocalExpansionData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

def stageFactor (p : Place2 L) : IndexSet (h.W.M.Sub Unit) := (h.matrixBlock p).stageFactor

def restrictValue (p : Place2 L) (y : h.W.M.F) : (h.A.res p.1.P).M.F := (h.res p).restrictValue y

end LocalExpansionData

end ZeroEstimates.Field
