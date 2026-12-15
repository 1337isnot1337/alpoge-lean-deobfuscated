/- Reading edition
Constructs the origin zero-mass choice realizing the diagonal equalizer and proves a
single doubling step that scales grid radius while controlling the equalizer,
fixed-projection norm, and squared norm.
-/

module

public import P.Zeta.Z.ZeroMassChoiceSubadditivity
import P.ZeroEstimates.L.LocalExpansionHeightLemmas
import P.ZeroEstimates.D.DisjointSupportDecompositionAndGram
import P.ZeroEstimates.F.FixedPolarOrthogonalDecomposition
import P.Auxiliary.C.ConvolutionDefectGridSums
import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
import P.PrimeCoordinates.R.RenamingGroupConjugationLemmas
import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ImportedHeightTransferSite.EqualizerDoubling
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace DoublingStep2

theorem bounds_modular_action (h : Ext L) (g : finiteRenamingGroup CoordSlot) {y : h.W.M.F} {δ R : ℝ} (hy : GridBounded y δ R) :
    GridBounded (h.W.modularAction g y) δ R := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [EquivariantModel.actOn_step, EquivariantModel.actOn_step, ← h1 a]
  · rw [EquivariantModel.actOn_step, h2]; simp
  · rw [EquivariantModel.actOn_step, h3 a ha]; simp

theorem supported_on_box_add {h : Ext L} {I : Finset CoordSlot} {y z : h.W.M.F} (hy : SupportedOn I y) (hz : SupportedOn I z) :
    SupportedOn I (y ⊞₂ z) := by
  intro g I' hg hd
  have e := hy g I' hg hd
  have e' := hz g I' hg hd
  rw [EquivariantModel.smul_eq_actOn] at e e' ⊢
  rw [EquivariantModel.actOn_add, e, e']

def originZeroMassChoice {h : LocalExpansionData L} {c : PermutingSymmetry h.toExt} (S : ∀ p : Place2 L, ImportedHeightTransferSite h c p) (s : Finset (Place2 L)) : ZeroMassChoice S :=
  ⟨s, fun _ => ImportedChain.o, fun p => (S p).stageFactor.height_origin⟩

theorem originZeroMassChoice_eq_equalizer {h : LocalExpansionData L} {c : PermutingSymmetry h.toExt} (S : ∀ p : Place2 L, ImportedHeightTransferSite h c p) (s : Finset (Place2 L))
    (y : h.W.M.F) : (originZeroMassChoice S s).weightedLocalRemainder y = heightMinusLocalOffsets S s y := by
  simp only [ZeroMassChoice.weightedLocalRemainder, heightMinusLocalOffsets, originZeroMassChoice]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have e : (S p).b y ImportedChain.o = 0 := (S p).stageFactor.busemann_origin y
  rw [e, add_zero]

end DoublingStep2

theorem exists_grid_approx_with_norm_bounds {h : LocalExpansionData L} {supportedSet : ℝ} (hB : h.BoxDefectLowerBound supportedSet) {c : PermutingSymmetry h.toExt} (S : ∀ p : Place2 L, ImportedHeightTransferSite h c p)
    (s : Finset (Place2 L)) {w : h.W.M.F} {I : Finset CoordSlot} {δ r : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r)
    (hw : h.isFiniteBasic w) (hI : SupportedOn I w) (hM : GridBounded w δ r) :
    ∃ (w' : h.W.M.F) (I' : Finset CoordSlot), h.isFiniteBasic w' ∧ SupportedOn I' w' ∧ GridBounded w' δ (2 * r) ∧
      heightMinusLocalOffsets S s w' ≤ 2 * heightMinusLocalOffsets S s w + supportedSet * r * Real.log (2 * r / δ) ∧
      norm2 (fixedProj w') ≤ 2 * norm2 (fixedProj w) ∧ norm2 w' ^ 2 ≤ 2 * norm2 w ^ 2 + 2 * norm2 (fixedProj w) ^ 2 := by
  classical
  obtain ⟨g, I₂, hI₂, hex⟩ := exists_involutive_swap_disjoint I I
  have hud : g • w = h.W.modularAction g w := EquivariantModel.smul_eq_actOn h.W g w
  have huF : h.isFiniteBasic (g • w) := hud ▸ h.toExt.isFiniteBasic_modularAction g hw
  have hSmulCondition : GridBounded (g • w) δ r := hud ▸ DoublingStep2.bounds_modular_action h.toExt g hM
  have hSmulSupported : SupportedOn I₂ (g • w) := by
    have e := SupportedOn.swap_action (I := ∅) (by simpa using hI) hex (by simp)
    simpa using e
  have hDisjoint : Disjoint I I₂ := (hI₂.mono_right Finset.subset_union_left).symm
  have hpu : fixedProj (g • w) = fixedProj w := (h.toExt.fixed_proj_properties w w 0 g).2.2.2
  refine ⟨w ⊞₂ g • w, I ∪ I₂, h.toExt.is_finite_basic_box hw huF, ?_, ?_, ?_, ?_, ?_⟩
  · exact DoublingStep2.supported_on_box_add (hI.mono Finset.subset_union_left) (hSmulSupported.mono Finset.subset_union_right)
  · rw [two_mul]
    exact GridBounded.box hδ hM hSmulCondition
  · have hTransferEstimate := ImportedHeightTransferSite.zeroMassChoice_boxAdd_le (DoublingStep2.originZeroMassChoice S s) hB hδ hδr hw huF hM hSmulCondition
    rw [DoublingStep2.originZeroMassChoice_eq_equalizer, DoublingStep2.originZeroMassChoice_eq_equalizer, DoublingStep2.originZeroMassChoice_eq_equalizer] at hTransferEstimate
    have hh : h.integratedScore (g • w) = h.integratedScore w := by rw [hud]; exact h.toExt.height_modularAction g hw
    have hu : heightMinusLocalOffsets S s (g • w) = heightMinusLocalOffsets S s w := by
      simp only [heightMinusLocalOffsets, hh, (S _).off_smul]
    linarith
  · rw [(h.toExt.fixed_proj_properties w (g • w) 1 g).2.1, hpu]
    have e := normOf_box_sq (fixedProj w) (fixedProj w)
    rw [inner_self] at e
    nlinarith [normOf_nonneg (fixedProj w ⊞₂ fixedProj w), normOf_nonneg (fixedProj w)]
  · have hDisjointEstimate := h.toExt.box_interchange_and_gram_of_disjoint I I₂ hDisjoint w w (g • w) (g • w) hI hI hSmulSupported hSmulSupported
    have hSmulNormSqEq : norm2 (g • w) ^ 2 = norm2 w ^ 2 := by
      rw [← inner_self, ← inner_self, hud, EquivariantModel.inner_actOn]
    have hip : pairing2 w (g • w) = norm2 (fixedProj w) ^ 2 := by rw [hDisjointEstimate.2.1, hpu, inner_self]
    rw [normOf_box_sq, hSmulNormSqEq, hip]
    linarith

end ZetaTheory.ImportedHeightTransferSite.EqualizerDoubling
