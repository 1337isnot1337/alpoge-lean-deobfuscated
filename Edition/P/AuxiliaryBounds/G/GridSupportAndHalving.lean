/- Reading edition
Shows grid boundedness and support conditions behave well under refinement, scaling, sums
and actions, plus halving identities and a degree-controlled halving construction.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.AuxiliaryBounds.E.EventualBoxDefectLowerBound
public import P.AuxiliaryBounds.G.GeneratedApproximantsAndPolarCorrections
public import P.AuxiliaryBounds.S.SupportedLocalFixedDecomposition
import P.Auxiliary.C.ConvolutionDefectGridSums
import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
import P.PrimeCoordinates.R.RenamingGroupConjugationLemmas
import P.Auxiliary.C.ConeMetricInnerProductLemmas

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal

namespace ZeroEstimates.Field.GridSupport
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def emptyPointData (h : LocalExpansionData L) : h.LocalPointData := ⟨∅, fun _ => ImportedChain.o, fun p => (h.stageFactor p).height_origin⟩

theorem adjusted_d_empty_eq_height (h : LocalExpansionData L) (y : h.W.M.F) : h.adjustedD (emptyPointData h) y = h.negativeDegreeIntegral y := by
  simp [LocalExpansionData.adjustedD, emptyPointData]

theorem gridBounded_of_mul {M : Type} [CompleteValuedLattice M] {y : Filtration2 M} {δ R : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n)
    (h : GridBounded y (n * δ) R) : GridBounded y δ R := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a => ?_, h2, h3⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnd : 0 < (n : ℝ) * δ := mul_pos hn' hδ
  have hLeCeilMul : a ≤ δ * ⌈a / δ⌉ := by
    have := Int.le_ceil (a / δ)
    rwa [div_le_iff₀ hδ, mul_comm] at this
  have hCeilMulMono : δ * ⌈a / δ⌉ ≤ (n * δ) * ⌈a / (n * δ)⌉ := by
    have hc : a / (n * δ) ≤ ⌈a / (n * δ)⌉ := Int.le_ceil _
    have hc' : a / δ ≤ ((n * ⌈a / (n * δ)⌉ : ℤ) : ℝ) := by
      push_cast
      rw [div_le_iff₀ hnd] at hc
      rw [div_le_iff₀ hδ]
      nlinarith
    have := Int.ceil_le.2 hc'
    have h' : ((⌈a / δ⌉ : ℤ) : ℝ) ≤ ((n * ⌈a / (n * δ)⌉ : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    nlinarith
  apply le_antisymm
  · rw [h1 a]
    exact y.anti hCeilMulMono
  · exact y.anti hLeCeilMul

theorem gridBounded_smul {M : Type} [CompleteValuedLattice M] {y : Filtration2 M} {δ R : ℝ} (h : GridBounded y δ R) {t : ℝ≥0} (ht : 0 < t) :
    GridBounded (t • y) (t * δ) (t * R) := by
  obtain ⟨h1, h2, h3⟩ := h
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have htNe : t ≠ 0 := ht.ne'
  have htp : (0 : ℝ) < t := by exact_mod_cast ht
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [Filtration2.smul_step_of_ne_zero htNe, Filtration2.smul_step_of_ne_zero htNe, h1 (a / t), div_div, mul_assoc, mul_div_cancel_left₀ _ ht']
  · rw [Filtration2.smul_step_of_ne_zero htNe, neg_div, mul_div_cancel_left₀ _ ht', h2]
  · rw [Filtration2.smul_step_of_ne_zero htNe]
    apply h3
    rw [gt_iff_lt, lt_div_iff₀ htp, mul_comm]
    exact ha

theorem bounds_modular_action (h : Ext L) (g : finiteRenamingGroup CoordSlot) {y : h.W.M.F} {δ R : ℝ} (hy : GridBounded y δ R) :
    GridBounded (h.W.modularAction g y) δ R := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [EquivariantModel.actOn_step, EquivariantModel.actOn_step, ← h1 a]
  · rw [EquivariantModel.actOn_step, h2]; simp
  · rw [EquivariantModel.actOn_step, h3 a ha]; simp

theorem supportedOn_add2 {h : Ext L} {K K' : Finset CoordSlot} {x x' : h.W.M.F} (hx : SupportedOn K x)
    (hx' : SupportedOn K' x') : SupportedOn (K ∪ K') (x ⊞₂ x') := by
  intro g I' hg hd
  have e := hx.mono Finset.subset_union_left g I' hg hd
  have e' := hx'.mono Finset.subset_union_right g I' hg hd
  rw [EquivariantModel.smul_eq_actOn] at e e' ⊢
  rw [EquivariantModel.actOn_add, e, e']

theorem supportedOn_smul {h : Ext L} {K : Finset CoordSlot} {x : h.W.M.F} (hx : SupportedOn K x) (c : ℝ≥0) :
    SupportedOn K (c • x) := by
  intro g I' hg hd
  have e := hx g I' hg hd
  rw [EquivariantModel.smul_eq_actOn] at e ⊢
  rw [EquivariantModel.actOn_smul, e]

theorem half_smul_box_self {h : Ext L} (x : h.W.M.F) : (1 / 2 : ℝ≥0) • (x ⊞₂ x) = x := by
  rw [smul_box, smul_box_smul_same]
  norm_num

theorem two_smul_half_smul {h : Ext L} (x : h.W.M.F) : (2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • x) = x := by
  rw [smul_smul]
  norm_num

theorem box_smul_same {h : Ext L} (x : h.W.M.F) : x ⊞₂ x = (2 : ℝ≥0) • x := by
  have e := smul_box_smul_same (1 : ℝ≥0) 1 x
  rw [one_smul] at e
  rw [e]
  norm_num

end ZeroEstimates.Field.GridSupport

namespace ZeroEstimates.Field.TruncationLemmas
open AuxiliaryTheory MetricCone CompleteCATZeroSpace

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem exists_box_norm_and_height_bound : ∃ C : ℝ, ∀ (basePoint6 v : h.W.M.F) (R₁ R₂ δ δ' : ℝ) (m : ℕ) (J' K I' : Finset CoordSlot),
    h.isFiniteBasic basePoint6 → GridBounded basePoint6 δ R₁ → PrimeCoordinates.SupportedOn J' basePoint6 → h.isFiniteBasic v → GridBounded v δ' R₂ →
    PrimeCoordinates.SupportedOn K v → Disjoint K (J' ∪ I') → 1 ≤ m → δ = m * δ' → 0 < δ' → δ ≤ 1 → 1 ≤ R₁ → 1 ≤ R₂ →
    ∃ (v' : h.W.M.F) (K' : Finset CoordSlot), h.isFiniteBasic v' ∧ GridBounded v' (δ' / 2) R₂ ∧ PrimeCoordinates.SupportedOn K' v' ∧
      Disjoint K' (J' ∪ I') ∧ PrimeCoordinates.fixedProj v' = PrimeCoordinates.fixedProj v ∧
      norm2 v' ^ 2 = (norm2 v ^ 2 + norm2 (PrimeCoordinates.fixedProj v) ^ 2) / 2 ∧
      h.negativeDegreeIntegral (basePoint6 ⊞₂ v') ≤ h.negativeDegreeIntegral (basePoint6 ⊞₂ v) + C * (R₁ + R₂) * Real.log (2 * (R₁ + R₂) / δ') := by
  classical
  obtain ⟨degreeBound, hBoundAt⟩ := h.box_estimate_of_components
  set clippedBound := max degreeBound 0 with hPosPartDef
  have hB0 : h.BoxDefectLowerBound clippedBound := hBoundAt clippedBound (le_max_left _ _)
  refine ⟨clippedBound / 2, ?_⟩
  intro basePoint6 v R₁ R₂ δ δ' m J' K I' hCellSpec hCellBounded hInvariant hFamily hvBounded hvSupp hdisj hm hδ hDeltaPos hδ1 hR₁ hR₂
  obtain ⟨g, K₂, hK₂, hex⟩ := PrimeCoordinates.exists_involutive_swap_disjoint K (J' ∪ I')
  have hRename := (PrimeCoordinates.isInvolutiveSwap.renaming hex).1
  set w := g • v with hwDef
  have hActEq : w = h.W.modularAction g v := EquivariantModel.smul_eq_actOn h.W g v
  have hWBasic : h.isFiniteBasic w := hActEq ▸ h.isFiniteBasic_modularAction g hFamily
  have hWBounded : GridBounded w δ' R₂ := hActEq ▸ GridSupport.bounds_modular_action h.toExt g hvBounded
  have hwK : PrimeCoordinates.SupportedOn K₂ w := by
    have e := PrimeCoordinates.SupportedOn.swap_action (I := ∅) (by simpa using hvSupp) hex (by simp)
    simpa using e
  have hKDisjK : Disjoint K K₂ := (hK₂.mono_right Finset.subset_union_left).symm
  have hJDisjUnion : Disjoint J' (K ∪ K₂) := by
    refine Finset.disjoint_union_right.2 ⟨?_, ?_⟩
    · exact (hdisj.mono_right Finset.subset_union_left).symm
    · exact (hK₂.mono_right (fun x hx => Finset.mem_union_right _ (Finset.mem_union_left _ hx))).symm
  set v' := (1 / 2 : ℝ≥0) • (v ⊞₂ w) with hVPrimeDef
  have hvw : v ⊞₂ w = (2 : ℝ≥0) • v' := (GridSupport.two_smul_half_smul (v ⊞₂ w)).symm
  have hVPrimeBasic : h.isFiniteBasic v' := by
    have e := h.isFiniteBasic_smul_translate (1 / 2 : ℝ≥0) 0 (h.is_finite_basic_box hFamily hWBasic)
    simp only [Filtration2.translate_zero] at e
    exact e
  have hVPrimeSupp : PrimeCoordinates.SupportedOn (K ∪ K₂) v' := GridSupport.supportedOn_smul (GridSupport.supportedOn_add2 hvSupp hwK) _
  have hp := h.toExt.fixed_proj_properties v w (1 / 2) g
  have hFixedProjEq : PrimeCoordinates.fixedProj w = PrimeCoordinates.fixedProj v := (h.toExt.fixed_proj_properties v v 0 g).2.2.2
  have hFixedProjVPrime : PrimeCoordinates.fixedProj v' = PrimeCoordinates.fixedProj v := by
    rw [hVPrimeDef, (h.toExt.fixed_proj_properties (v ⊞₂ w) v (1 / 2) g).2.2.1, (h.toExt.fixed_proj_properties v w 0 g).2.1, hFixedProjEq,
      GridSupport.half_smul_box_self]
  have hPairAux := h.toExt.box_interchange_and_gram_of_disjoint K K₂ hKDisjK v v w w hvSupp hvSupp hwK hwK
  have hNormSqEq : norm2 w ^ 2 = norm2 v ^ 2 := by
    rw [← inner_self, ← inner_self, hActEq, EquivariantModel.inner_actOn]
  have hip : pairing2 v w = norm2 (PrimeCoordinates.fixedProj v) ^ 2 := by
    rw [hPairAux.2.1, hFixedProjEq, inner_self]
  refine ⟨v', K ∪ K₂, hVPrimeBasic, ?_, hVPrimeSupp, ?_, hFixedProjVPrime, ?_, ?_⟩
  ·
    have e := GridSupport.gridBounded_smul (GridBounded.box hDeltaPos hvBounded hWBounded) (t := (1 / 2 : ℝ≥0)) (by norm_num)
    convert e using 2
    · push_cast; ring
    · push_cast; ring
  · exact Finset.disjoint_union_left.2 ⟨hdisj, hK₂.mono_right Finset.subset_union_right⟩
  ·
    rw [hVPrimeDef, normOf_smul, mul_pow, normOf_box_sq, hNormSqEq, hip]
    push_cast
    ring
  ·
    have hCellFixed : g • basePoint6 = basePoint6 := hInvariant g (K ∪ K₂) hRename hJDisjUnion
    set a := basePoint6 ⊞₂ v with hAEq7
    have haF : h.isFiniteBasic a := h.is_finite_basic_box hCellSpec hFamily
    have hga : g • a = basePoint6 ⊞₂ w := by
      rw [hAEq7, EquivariantModel.smul_eq_actOn, EquivariantModel.actOn_add, ← EquivariantModel.smul_eq_actOn, ← EquivariantModel.smul_eq_actOn, hCellFixed]
    have hGaBasic : h.isFiniteBasic (g • a) := by rw [EquivariantModel.smul_eq_actOn]; exact h.isFiniteBasic_modularAction g haF
    have hDeltaLe : δ' ≤ δ := by
      rw [hδ]; have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    have hCellBoundedPrime : GridBounded basePoint6 δ' R₁ := GridSupport.gridBounded_of_mul hDeltaPos hm (hδ ▸ hCellBounded)
    have haM : GridBounded a δ' (R₁ + R₂) := GridBounded.box hDeltaPos hCellBoundedPrime hvBounded
    have hGaBounded : GridBounded (g • a) δ' (R₁ + R₂) := by
      rw [EquivariantModel.smul_eq_actOn]; exact GridSupport.bounds_modular_action h.toExt g haM
    have hPairBound := hB0 a (g • a) δ' (R₁ + R₂) hDeltaPos (by linarith) haF hGaBasic haM hGaBounded (GridSupport.emptyPointData h) ∅
      (by simp)
    simp only [Finset.sum_empty, add_zero, GridSupport.adjusted_d_empty_eq_height] at hPairBound
    have hHeightEq : h.negativeDegreeIntegral (g • a) = h.negativeDegreeIntegral a := by rw [EquivariantModel.smul_eq_actOn]; exact h.height_modularAction g haF
    have hvw' : PrimeCoordinates.SupportedOn (K ∪ K₂) v := hvSupp.mono Finset.subset_union_left
    have hww' : PrimeCoordinates.SupportedOn (K ∪ K₂) w := hwK.mono Finset.subset_union_right
    have hSumEq : a ⊞₂ g • a = (2 : ℝ≥0) • (basePoint6 ⊞₂ v') := by
      rw [hga, hAEq7, (h.toExt.box_interchange_and_gram_of_disjoint J' (K ∪ K₂) hJDisjUnion basePoint6 basePoint6 v w hInvariant hInvariant hvw' hww').1, hvw,
        GridSupport.box_smul_same, ← smul_box]
    have h2 : h.negativeDegreeIntegral (a ⊞₂ g • a) = 2 * h.negativeDegreeIntegral (basePoint6 ⊞₂ v') := by
      rw [hSumEq]
      have e := h.height_smul_translate (2 : ℝ≥0) 0 (basePoint6 ⊞₂ v')
      simp only [Filtration2.translate_zero] at e
      exact_mod_cast e
    rw [h2, hHeightEq] at hPairBound
    have e : clippedBound / 2 * (R₁ + R₂) * Real.log (2 * (R₁ + R₂) / δ') =
        clippedBound * (R₁ + R₂) * Real.log (2 * (R₁ + R₂) / δ') / 2 := by ring
    rw [e]
    linarith

end ZeroEstimates.Field.TruncationLemmas
