/- Reading edition
Shows that opposite filtrations from adapted partition paths have nonpositive total
Busemann value at zero-volume points by bounding every positive multiple of the sum.
-/

module

public import P.Zeta.I.ImportedHeightTransferSites
public import P.Zeta.Z.ZeroVolumeRayGeometry
public import P.Zeta.E.EquivarianceOfShiftedLatticeRays
public import P.Zeta.E.EquivariantReductionFromLowerLifts
public import P.Zeta.C.CanonicalEmbeddingConstruction
public import P.Zeta.C.CopyZeroPermutationEmbedding
import P.ZeroEstimates.L.LocalExpansionHeightLemmas

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv.OppositePathEstimates

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.ScalarExtensionEquiv ZetaTheory.ScalarExtensionEquiv.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem centered_of_adapted (h : LocalExpansionData L) {x : PartitionPath CoordSlot} (hx : x.IsFinitelyAdapted) : (h.W.F x).center2 = h.W.F x := by
  rw [Filtration2.center2, (h.W.degree_norm_embed hx).1, neg_zero, Filtration2.translate_zero]

private theorem smul_busemann_sum_le_dist_sq (h : LocalExpansionData L) (p : Place2 L) {x x' : PartitionPath CoordSlot} (hx : x.IsFinitelyAdapted) (hx' : x'.IsFinitelyAdapted)
    (hTopNegCompatible : Filtration2.IsOpposite (h.W.F x) (h.W.F x')) (n : (h.stageFactor p).T.toMeasuredLattice.X) (hn : (h.stageFactor p).volume3 n = 0)
    (ξ : ℝ≥0) (hξ : ξ ≠ 0) :
    (ξ : ℝ) * ((h.stageFactor p).b (h.W.F x) n + (h.stageFactor p).b (h.W.F x') n) ≤ dist n ImportedChain.o ^ 2 := by
  set y := h.W.F x with hy
  set y' := h.W.F x' with hy'
  have hXiPos : (0 : ℝ) < ξ := lt_of_le_of_ne ξ.2 (fun e => hξ (NNReal.coe_eq_zero.mp e.symm))
  obtain ⟨hr, -, hd⟩ := norm_inner_dist_of_box_eq_zero (show y ⊞₂ y' = 0 from hTopNegCompatible)
  have hxs : (x.rescaleTime ξ).IsFinitelyAdapted := chainClosure_reachable.scale hx hXiPos
  have hxs' : (x'.rescaleTime ξ).IsFinitelyAdapted := chainClosure_reachable.scale hx' hXiPos
  have hs : h.W.F (x.rescaleTime ξ) = ξ • y := h.W.scale ξ x hξ hx
  have hs' : h.W.F (x'.rescaleTime ξ) = ξ • y' := h.W.scale ξ x' hξ hx'
  have iso := h.dist_nu_eq_dist_centered p hxs hxs'
  rw [centered_of_adapted h hxs, centered_of_adapted h hxs', hs, hs', MetricCone.dist_smul_smul, hd] at iso
  have hc : (ξ • y).center2 = ξ • y := by rw [← hs]; exact centered_of_adapted h hxs
  have hc' : (ξ • y').center2 = ξ • y' := by rw [← hs']; exact centered_of_adapted h hxs'
  have B := ((h.stageFactor p).inner_le_busemann (ξ • y) (ξ • y)).2 n hn
  have B' := ((h.stageFactor p).inner_le_busemann (ξ • y') (ξ • y')).2 n hn
  rw [hc, normOf_smul] at B
  rw [hc', normOf_smul, hr] at B'
  have e := (h.stageFactor p).busemann_smul_shift ξ 0 y n
  have e' := (h.stageFactor p).busemann_smul_shift ξ 0 y' n
  rw [Filtration2.translate_zero] at e e'
  rw [e] at B
  rw [e'] at B'
  have hNuDistTriangle := dist_triangle_left ((h.stageFactor p).nu2 (ξ • y)) ((h.stageFactor p).nu2 (ξ • y')) n
  rw [iso] at hNuDistTriangle
  have hr0 : 0 ≤ norm2 y := normOf_nonneg y
  have ha := dist_nonneg (x := n) (y := (h.stageFactor p).nu2 (ξ • y))
  have hb := dist_nonneg (x := n) (y := (h.stageFactor p).nu2 (ξ • y'))
  nlinarith [sq_nonneg (dist n ((h.stageFactor p).nu2 (ξ • y)) - dist n ((h.stageFactor p).nu2 (ξ • y'))),
    mul_nonneg hXiPos.le hr0, mul_le_mul hNuDistTriangle hNuDistTriangle (by positivity) (by positivity)]

theorem busemann_sum_nonpos_of_opposite (h : LocalExpansionData L) (p : Place2 L) {x x' : PartitionPath CoordSlot} (hx : x.IsFinitelyAdapted) (hx' : x'.IsFinitelyAdapted)
    (hTopNegCompatible : Filtration2.IsOpposite (h.W.F x) (h.W.F x')) (n : (h.stageFactor p).T.toMeasuredLattice.X) (hn : (h.stageFactor p).volume3 n = 0) :
    (h.stageFactor p).b (h.W.F x) n + (h.stageFactor p).b (h.W.F x') n ≤ 0 := by
  by_contra hc
  rw [not_le] at hc
  set s := (h.stageFactor p).b (h.W.F x) n + (h.stageFactor p).b (h.W.F x') n with hsDef
  set N := dist n ImportedChain.o ^ 2 with hN
  have hNNonneg : 0 ≤ N := sq_nonneg _
  set ξ : ℝ≥0 := ⟨(N + 1) / s, by positivity⟩ with hXiDef
  have hξ : ξ ≠ 0 := by
    intro e
    have : ((N + 1) / s : ℝ) = 0 := congrArg NNReal.toReal e
    rw [div_eq_zero_iff] at this
    rcases this with h1 | h1 <;> linarith
  have key := smul_busemann_sum_le_dist_sq h p hx hx' hTopNegCompatible n hn ξ hξ
  have : (ξ : ℝ) * s = N + 1 := by
    show (N + 1) / s * s = N + 1
    field_simp
  linarith

end ZetaTheory.ScalarExtensionEquiv.OppositePathEstimates
