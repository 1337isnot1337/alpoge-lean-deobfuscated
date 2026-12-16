/- Reading edition
Defines symmetric coordinate maps, local transfer sites with residue and index actions,
small zero-mean vectors and independence conditions, and states existence of sites with
controlled length satisfying the independence estimates.
-/

module

public import P.ZeroEstimates.B.BoxEstimateHypotheses
public import P.ZeroEstimates.L.LocalExpansionHeightDefinitions
public import P.Auxiliary.D.DenseEquivariantModelPredicates
public import P.Auxiliary.G.GroupActionsOnClosedTheories
public import P.Auxiliary.G.GroupActionsOnFiltrationSpaces

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure PermutingSymmetry (h : Ext L) where
  φ : h.W.M.F → h.W.M.F
  spec : ∀ I : Finset CoordSlot, ∃ g : finiteRenamingGroup CoordSlot, ∀ y : h.W.M.F, SupportedOn I y → φ y = g • y

structure ImportedHeightTransferSite (h : LocalExpansionData L) (c : PermutingSymmetry h.toExt) (p : Place2 L) where
  matrixBlock : IntegralModelData L (𝓞 L) h.W.M p.1.P p.1.kernelIdeal2
  R : FiniteRankModel.{0} (algClosureZMod p.1.P)
  res : ReductionData6 matrixBlock p.1.ι R
  localAction : matrixBlock.T.GroupAction2 (finiteRenamingGroup CoordSlot)
  action_frobenius_lift_comm : ∀ (g : finiteRenamingGroup CoordSlot) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ),
    localAction.app g (matrixBlock.placeImage S) = matrixBlock.placeImage ((h.W.act.hom g).app κ S)
  act_iso_map_comm : ∀ (g : finiteRenamingGroup CoordSlot) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)),
    ∀ S ∈ matrixBlock.T.C κ, localAction.app g (matrixBlock.map25 t S) = matrixBlock.map25 t (localAction.app g S)
  renamingAction : FiniteRankModel.GroupAction2 (finiteRenamingGroup CoordSlot) R
  map_renaming_eq_action : ∀ (g : finiteRenamingGroup CoordSlot) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ),
    res.red ((h.W.act.hom g).app κ S) = (renamingAction.hom g).app κ (res.red S)
  line : ∀ x x' : PartitionPath CoordSlot, x.IsFinitelyAdapted → x'.IsFinitelyAdapted → Filtration2.IsOpposite (h.W.F x) (h.W.F x') →
    ∀ n : matrixBlock.stageFactor.T.toMeasuredLattice.X, matrixBlock.stageFactor.volume3 n = 0 →
      matrixBlock.stageFactor.b (h.W.F x) n + matrixBlock.stageFactor.b (h.W.F x') n ≤ 0
  len : ℝ
  residue_count_nonneg : 0 ≤ len
  off : h.W.M.F → ℝ
  off_smul : ∀ (g : finiteRenamingGroup CoordSlot) (y : h.W.M.F), off (g • y) = off y
  abs_off_sub_le : ∀ y y' : h.W.M.F, y.mean2 = 0 → y'.mean2 = 0 → |off y - off y'| ≤ dist y y' * len
  offset_zero : off 0 = 0
  neg_norm_fixed_proj_mul_count_le_offset : ∀ y : h.W.M.F, y.mean2 = 0 → -(norm2 (fixedProj y) * len) ≤ off y
  off_eq_off_centered : ∀ y : h.W.M.F, off y = off y.center2
  link : ∀ n' : matrixBlock.stageFactor.T.toMeasuredLattice.X, matrixBlock.stageFactor.volume3 n' = 0 →
    ∃ n : (h.stageFactor p).T.toMeasuredLattice.X, (h.stageFactor p).volume3 n = 0 ∧
      ∀ y : h.W.M.F, (h.stageFactor p).b (c.φ y) n = off y + matrixBlock.stageFactor.b y n'

namespace ImportedHeightTransferSite
variable {h : LocalExpansionData L} {c : PermutingSymmetry h.toExt} {p : Place2 L} (S : ImportedHeightTransferSite h c p)

abbrev stageFactor : IndexSet (h.W.M.Sub Unit) := S.matrixBlock.stageFactor

abbrev X : Type := S.matrixBlock.T.X

abbrev volume3 (n : S.X) : ℝ := S.stageFactor.volume3 n

abbrev b (y : h.W.M.F) (n : S.X) : ℝ := S.stageFactor.b y n

abbrev nu2 (y : h.W.M.F) : S.X := S.stageFactor.nu2 y

abbrev reduce2 (y : h.W.M.F) : S.R.F := S.res.restrictValue y

abbrev stepFiber {Γ : Type} (Z : SampleDomain → Γ) : S.R.F := S.reduce2 (partitionValue h.W Z)

instance residueMulAction : MulAction (finiteRenamingGroup CoordSlot) S.R.F := S.renamingAction.toMulAction2

instance residueIsometricSMul : IsIsometricSMul (finiteRenamingGroup CoordSlot) S.R.F :=
  ⟨fun g => FiniteRankModel.isometry_isoTransfer (S.renamingAction.hom g) (S.renamingAction.size2 g Unit)⟩

instance residueSmulComm : SMulCommClass (finiteRenamingGroup CoordSlot) ℝ≥0 S.R.F :=
  ⟨fun g t x => FiniteRankModel.isoTransfer_smul (S.renamingAction.hom g) (S.renamingAction.size2 g Unit) t x⟩

instance indexMulAction : MulAction (finiteRenamingGroup CoordSlot) S.X := S.localAction.toMulAction2

end ImportedHeightTransferSite

def IsSeparatedSupport (h : Ext L) (A B : Set h.W.M.F) : Prop :=
  ∃ (g : finiteRenamingGroup CoordSlot) (I I' : Finset CoordSlot), Disjoint I I' ∧ (∀ y ∈ A, SupportedOn I (g • y)) ∧
    ∀ z ∈ B, SupportedOn I' (g • z)

def NearBoundedPoint (h : Ext L) (ρ o : ℝ) (z : h.W.M.F) : Prop := ∃ z' : h.W.M.F, IsBoundedBy z' ρ ∧ dist z z' ≤ o

def Small2 (h : Ext L) (ρ : ℝ) (z : h.W.M.F) : Prop := z.mean2 = 0 ∧ norm2 z ≤ ρ

structure Indep {h : LocalExpansionData L} {c : PermutingSymmetry h.toExt} {p : Place2 L} (S : ImportedHeightTransferSite h c p) (𝒢 : Set (h.W.M.F × h.W.M.F))
    (A : ℝ≥0) (ρ γ : ℝ) : Prop where
  size : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → Small2 h.toExt ρ y ∧ Small2 h.toExt ρ u
  sup : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z : h.W.M.F, Small2 h.toExt ρ z → IsSeparatedSupport h.toExt {y} {z} →
    ∀ m : S.X, S.volume3 m = 0 → dist m ImportedChain.o ≤ A * ρ → S.b y m + S.b z m - A * γ ≤ S.b (y ⊞₂ z) m
  trace_zero_on_real_span : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z : h.W.M.F, Small2 h.toExt ρ z → IsSeparatedSupport h.toExt {y} {z} →
    ∀ o : ℝ, 0 ≤ o → NearBoundedPoint h.toExt ρ o z → pairing2 (S.reduce2 y) (S.reduce2 z) ≤ γ + ρ * o
  abs_sub_le_of_box_perturbation : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z w : h.W.M.F, Small2 h.toExt ρ z → Small2 h.toExt ρ w →
    IsSeparatedSupport h.toExt {y, u} {z, w} → |S.b y (S.nu2 (A • (u ⊞₂ w))) - S.b y (S.nu2 (A • u))| ≤ A * γ
  drop : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z w : h.W.M.F, Small2 h.toExt ρ z → Small2 h.toExt ρ w →
    IsSeparatedSupport h.toExt {u} {z, w} → |S.b z (S.nu2 (A • (u ⊞₂ w))) - S.b z (S.nu2 (A • w))| ≤ A * γ
  sub : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z w : h.W.M.F, Small2 h.toExt ρ z → Small2 h.toExt ρ w →
    IsSeparatedSupport h.toExt {y, u} {z, w} →
      S.b (y ⊞₂ z) (S.nu2 (A • (u ⊞₂ w))) ≤ S.b y (S.nu2 (A • u)) + S.b z (S.nu2 (A • (u ⊞₂ w))) + A * γ
  strip : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z w : h.W.M.F, Small2 h.toExt ρ z → Small2 h.toExt ρ w →
    IsSeparatedSupport h.toExt {y} {z, w} → ∀ o : ℝ, 0 ≤ o → NearBoundedPoint h.toExt ρ o w →
      pairing2 (S.reduce2 (y ⊞₂ z)) (S.reduce2 w) ≤ pairing2 (S.reduce2 z) (S.reduce2 w) + γ + 3 * ρ * o

def centeredPairOrbitNeighborhood (h : Ext L) {ι : Type} (ℓ : ι → h.W.M.F × h.W.M.F) (o : ℝ) : Set (h.W.M.F × h.W.M.F) :=
  {q | q.1.mean2 = 0 ∧ q.2.mean2 = 0 ∧ ∃ (i : ι) (g : finiteRenamingGroup CoordSlot), dist q.1 (g • (ℓ i).1) ≤ o ∧ dist q.2 (g • (ℓ i).2) ≤ o}

def ExistsIndependentSites (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ (h : LocalExpansionData L) (supportedSet : ℝ) (m0 : ℕ), BoxEstimates h supportedSet m0 → ∃ cp : PermutingSymmetry h.toExt,
    ∀ (p : Place2 L) (ι : Type) [Fintype ι] (ℓ : ι → h.W.M.F × h.W.M.F) (A : ℝ≥0) (R B ρ o E : ℝ),
      1 ≤ A → 2 ≤ ρ → 0 < o → o ≤ ρ⁻¹ →
      (∀ i, h.IsRat (ℓ i).1 R B ∧ h.IsRat (ℓ i).2 R B) →
      (∀ i, norm2 (fixedProj (ℓ i).1) ≤ o ∧ norm2 (fixedProj (ℓ i).2) ≤ o) →
      (∀ i, norm2 (ℓ i).1 ≤ ρ / 2 ∧ norm2 (ℓ i).2 ≤ ρ / 2) →
      2 ≤ E → (Fintype.card ι : ℝ) ≤ Real.exp E → R ≤ Real.exp E → B ≤ Real.exp E →
      (A : ℝ) ≤ Real.exp E → ρ ≤ Real.exp E → o⁻¹ ≤ Real.exp E → supportedSet ≤ Real.exp E →
      ∃ S : ImportedHeightTransferSite h cp p, S.len ≤ Real.exp (E ^ c * c) ∧ Indep S (centeredPairOrbitNeighborhood h.toExt ℓ o) A ρ (c * supportedSet * ρ ^ 2 * o)

structure ZeroMassChoice {h : LocalExpansionData L} {c : PermutingSymmetry h.toExt} (S : ∀ p : Place2 L, ImportedHeightTransferSite h c p) where
  supp : Finset (Place2 L)
  n : ∀ p : Place2 L, (S p).X
  volume3 : ∀ p : Place2 L, (S p).volume3 (n p) = 0

namespace ZeroMassChoice
variable {h : LocalExpansionData L} {c : PermutingSymmetry h.toExt} {S : ∀ p : Place2 L, ImportedHeightTransferSite h c p}

def weightedLocalRemainder (ν : ZeroMassChoice S) (y : h.W.M.F) : ℝ :=
  h.integratedScore y - ∑ p ∈ ν.supp, h.logPrimeWeight p * ((S p).off y + (S p).b y (ν.n p))

end ZeroMassChoice

def heightMinusLocalOffsets {h : LocalExpansionData L} {c : PermutingSymmetry h.toExt} (S : ∀ p : Place2 L, ImportedHeightTransferSite h c p) (s : Finset (Place2 L)) (y : h.W.M.F) : ℝ :=
  h.integratedScore y - ∑ p ∈ s, h.logPrimeWeight p * (S p).off y

def doubleLowerThreshold {h : LocalExpansionData L} {c : PermutingSymmetry h.toExt} (S : ∀ p : Place2 L, ImportedHeightTransferSite h c p) (s : Finset (Place2 L)) : ℝ :=
  ∑ p ∈ s, h.logPrimeWeight p * (S p).len

end ZetaTheory
