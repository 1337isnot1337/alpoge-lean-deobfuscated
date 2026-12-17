/- Reading edition
Proves that finite support is preserved by box addition, and that grid boundedness
and basic finiteness are preserved by finite renamings. Deduces an almost-subadditive
upper bound for the weighted local remainder of a zero-mass choice functional on box
sums. The `ZeroMassSubadditivity` namespace contains only the preservation lemmas,
not the subadditivity theorem. The name `isFiniteBasic_smul_translate` describes a
finite renaming, not a translation.
-/

module

public import P.Zeta.I.ImportedHeightTransferSites
import P.ZeroEstimates.L.LocalExpansionHeightLemmas
import P.ZeroEstimates.F.FiniteBasicImpliesFinitelySupported

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ImportedHeightTransferSite
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {c : PermutingSymmetry h.toExt}

namespace ZeroMassSubadditivity

theorem supported_on_box_add {I : Finset CoordSlot} {y z : h.W.M.F} (hy : SupportedOn I y) (hz : SupportedOn I z) :
    SupportedOn I (y ⊞₂ z) := by
  intro g I' hg hd
  have e := hy g I' hg hd
  have e' := hz g I' hg hd
  rw [EquivariantModel.smul_eq_actOn] at e e' ⊢
  rw [EquivariantModel.actOn_add, e, e']

theorem grid_bounded_smul_renaming (g : finiteRenamingGroup CoordSlot) {y : h.W.M.F} {δ R : ℝ} (hy : GridBounded y δ R) : GridBounded (g • y) δ R := by
  obtain ⟨h1, h2, h3⟩ := hy
  rw [EquivariantModel.smul_eq_actOn]
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [EquivariantModel.actOn_step, EquivariantModel.actOn_step, h1 a]
  · rw [EquivariantModel.actOn_step, h2, map_top]
  · rw [EquivariantModel.actOn_step, h3 a ha, map_bot]

theorem isFiniteBasic_smul_translate (g : finiteRenamingGroup CoordSlot) {y : h.W.M.F} (hy : h.isFiniteBasic y) : h.isFiniteBasic (g • y) := by
  rw [EquivariantModel.smul_eq_actOn]
  exact Ext.isFiniteBasic_modularAction h.toExt g hy

end ZeroMassSubadditivity

theorem zeroMassChoice_boxAdd_le {S : ∀ p : Place2 L, ImportedHeightTransferSite h c p} (ν : ZeroMassChoice S) {boxDefectCoeff : ℝ} (hB : h.BoxDefectLowerBound boxDefectCoeff) {y z : h.W.M.F}
    {δ R : ℝ} (hδ : 0 < δ) (hDeltaLeR2 : δ ≤ R) (hy : h.isFiniteBasic y) (hz : h.isFiniteBasic z) (hGridY : GridBounded y δ R)
    (hGridZ : GridBounded z δ R) : ν.weightedLocalRemainder (y ⊞₂ z) ≤ ν.weightedLocalRemainder y + ν.weightedLocalRemainder z + boxDefectCoeff * R * Real.log (2 * R / δ) := by
  obtain ⟨I, hI⟩ := Ext.isFiniteBasic.finitely_supported hy
  obtain ⟨J, hJSpec⟩ := Ext.isFiniteBasic.finitely_supported hz
  obtain ⟨g, hg⟩ := c.spec (I ∪ J)
  have hyI : SupportedOn (I ∪ J) y := hI.mono Finset.subset_union_left
  have hzI : SupportedOn (I ∪ J) z := hJSpec.mono Finset.subset_union_right
  choose n hnNonneg hnb using fun p => (S p).link (ν.n p) (ν.volume3 p)
  let τ : h.LocalPointData := ⟨ν.supp, n, hnNonneg⟩
  have key : ∀ w : h.W.M.F, h.isFiniteBasic w → SupportedOn (I ∪ J) w → h.adjustedD τ (g • w) = ν.weightedLocalRemainder w := by
    intro w hw hwI
    have hh : h.integratedScore (g • w) = h.integratedScore w := by
      rw [EquivariantModel.smul_eq_actOn]; exact Ext.height_modularAction h.toExt g hw
    have hφ : c.φ w = g • w := hg w hwI
    unfold ZeroEstimates.Field.LocalExpansionData.adjustedD ZeroMassChoice.weightedLocalRemainder
    rw [hh]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    show h.logPrimeWeight p * (h.stageFactor p).b (g • w) (n p) = _
    rw [← hφ]
    exact congrArg (h.logPrimeWeight p * ·) (hnb p w)
  have hB' := hB (g • y) (g • z) δ R hδ hDeltaLeR2 (ZeroMassSubadditivity.isFiniteBasic_smul_translate g hy) (ZeroMassSubadditivity.isFiniteBasic_smul_translate g hz)
    (ZeroMassSubadditivity.grid_bounded_smul_renaming g hGridY) (ZeroMassSubadditivity.grid_bounded_smul_renaming g hGridZ) τ ∅ (by simp)
  rw [Finset.sum_empty, add_zero] at hB'
  have hSmulBoxAdd : g • y ⊞₂ g • z = g • (y ⊞₂ z) := by
    simp only [EquivariantModel.smul_eq_actOn, EquivariantModel.actOn_add]
  rw [hSmulBoxAdd, key _ (Ext.is_finite_basic_box h.toExt hy hz) (ZeroMassSubadditivity.supported_on_box_add hyI hzI), key y hy hyI,
    key z hz hzI] at hB'
  exact hB'

end ZetaTheory.ImportedHeightTransferSite
