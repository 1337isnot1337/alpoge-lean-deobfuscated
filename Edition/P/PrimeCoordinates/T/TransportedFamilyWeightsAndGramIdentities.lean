/- Reading edition
Builds weighted families F and H from admissible weights, proving closure of
admissibility, scaling and additivity, Gram identities as weight integrals, fibre-closed
cone propagation, and that line norms determine the measure.
-/

module

public import P.PrimeCoordinates.E.EquivariantProfileRealization
public import P.PrimeCoordinates.A.AsymptoticDistanceUnderShifts
public import P.PrimeCoordinates.P.PAdicDigitsAndFinitaryLinearActions
import P.PrimeCoordinates.P.PairConeClosureUnderFiniteLinearGroup
import P.PrimeCoordinates.L.LogPeriodicDefectMeasureRigidity
import P.Auxiliary.F.FlatSubconesOfCompatibleOppositePairs

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable (p : ℕ) [Fact p.Prime]

abbrev PrimeFieldClosure : Type := AlgebraicClosure (ZMod p)

def isAdmissibleWeight (γ : ℝ → ℝ≥0) : Prop := Measurable γ ∧ BddAbove (γ '' Set.Ico 1 p)

def logMeasure : Measure ℝ := (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity fun μ =>
    ENNReal.ofReal μ⁻¹

def fibreInterp {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F)
    (s : OnePoint (ZMod p)) : M.F :=
  supportFiberLimit p (N.map (embed2 p)) (fun v => z (Function.invFun (embed2 p) v)) (embed2 p s)

def supportBelow (i : ℕ) (d : CoordSpace p) : Prop := d.support ⊆ Finset.range i

def vanishesBelow (i : ℕ) (φ : CoordDual p) : Prop := ∀ l < i, φ (Finsupp.single l 1) = 0

def pencilLine (d d' : CoordSpace p) : OnePoint (ZMod p) → CoordSpace p
  | OnePoint.infty => d'
  | (s : ZMod p) => d + s • d'

structure TransportedFamily (M : FiniteRankModel.{0} (PrimeFieldClosure p)) where
  M₀ : FiniteRankModel.{0} (PrimeFieldClosure p)
  mass : M₀.mass2 = 1
  a : GroupAction2 (finitaryGL p) M₀
  X : EquivariantFiltrationPair a
  B : ProfileRealization X
  φ : M₀.toSubmoduleModel.Hom M.toSubmoduleModel
  size2 : ∀ (ι : Type) [Fintype ι] (S : M₀.Sub ι), FiniteRankModel.size2 (M := M) (φ.app ι S) = FiniteRankModel.size2 S

variable {p} {M M' : FiniteRankModel.{0} (PrimeFieldClosure p)}

structure IsFibreClosedCone (𝒦 : Set M.F) : Prop where
  cone : IsBoxCone 𝒦
  closed : IsClosed 𝒦
  fib : ∀ N z s, (∀ v ∈ N, z v ∈ 𝒦) → fibreInterp p N z s ∈ 𝒦

structure IsPairedFibreCone (𝒦 : Set (M.F × M'.F)) : Prop where
  zero : (0, 0) ∈ 𝒦
  smul : ∀ (c : ℝ≥0) x x', (x, x') ∈ 𝒦 → (c • x, c • x') ∈ 𝒦
  box : ∀ x x' y y', (x, x') ∈ 𝒦 → (y, y') ∈ 𝒦 → (x ⊞₂ y, x' ⊞₂ y') ∈ 𝒦
  closed : IsClosed 𝒦
  fib : ∀ N z z' s, (∀ v ∈ N, (z v, z' v) ∈ 𝒦) → (fibreInterp p N z s, fibreInterp p N z' s) ∈ 𝒦

set_option linter.unusedVariables false in
theorem is_fibre_closed_cone_gram_nonneg (hM : M.mass2 = 1) (u : M.F) : IsFibreClosedCone {x | 0 ≤ pairing2 u x} := by
  refine ⟨(inner_nonneg_closed_subcone u).1, (inner_nonneg_closed_subcone u).2, fun N z s hz => ?_⟩
  show 0 ≤ pairing2 u (supportFiberLimit p _ _ _)
  rw [inner_comm]
  refine le_trans (Finset.sum_nonneg fun v hWitness => ?_) (sum_gram_le_supportFiberLimit p _ _ _ u)
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hWitness
  rw [Function.leftInverse_invFun (embed2 p).injective w, inner_comm]
  exact hz w hw

set_option linter.unusedVariables false in
theorem is_fibre_closed_cone_cancels_on_steps (hM : M.mass2 = 1) {n n' : M.F} (h : Filtration2.IsOpposite n n') :
    IsFibreClosedCone {x | Filtration2.CancelsOnSteps n n' x} := by
  refine ⟨⟨h.compatible_iff_params_ok.2 (compatible_zero n n'),
    fun c _ hx => h.compatible_iff_params_ok.2 ((h.compatible_iff_params_ok.1 hx).smul c),
    fun _ hx _ hy => h.compatible_iff_params_ok.2 (Orthogonal2.box h (h.compatible_iff_params_ok.1 hx) (h.compatible_iff_params_ok.1 hy))⟩,
    h.compatible_set_closed.closed, fun N z s hz => support_fiber_cancels_on_steps p _ _ _ h fun v hWitness => ?_⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hWitness
  simpa only [Function.leftInverse_invFun (embed2 p).injective w, Set.mem_setOf_eq] using hz w hw

private theorem isAdmissibleWeight_of_le {γ δ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (hδ : Measurable δ)
    (hle : ∀ x, δ x ≤ γ x) :
    isAdmissibleWeight p δ := by
  obtain ⟨b, hb⟩ := hγ.2
  exact ⟨hδ, b, by rintro _ ⟨x, hx, rfl⟩; exact (hle x).trans (hb ⟨x, hx, rfl⟩)⟩

private theorem exists_bound_of_admissible_weight {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) :
    ∃ b, ∀ x ∈ Set.Ico (1 : ℝ) p, γ x ≤ b :=
  hγ.2.imp fun _ hb x hx => hb ⟨x, hx, rfl⟩

section NumericalBounds2

set_option linter.unusedSectionVars false

theorem isAdmissibleWeight.const (c : ℝ≥0) : isAdmissibleWeight p fun _ => c :=
  ⟨measurable_const, c, by rintro _ ⟨x, -, rfl⟩; exact le_rfl⟩

theorem isAdmissibleWeight.add {γ γ' : ℝ → ℝ≥0} (h : isAdmissibleWeight p γ) (h' : isAdmissibleWeight p γ') : isAdmissibleWeight p (γ + γ') := by
  obtain ⟨⟨b, hb⟩, ⟨b', hb'⟩⟩ := And.intro (exists_bound_of_admissible_weight h) (exists_bound_of_admissible_weight h')
  exact ⟨h.1.add h'.1, b + b', by rintro _ ⟨x, hx, rfl⟩; exact add_le_add (hb x hx) (hb' x hx)⟩

theorem isAdmissibleWeight.mul {γ γ' : ℝ → ℝ≥0} (h : isAdmissibleWeight p γ) (h' : isAdmissibleWeight p γ') : isAdmissibleWeight p (γ * γ') := by
  obtain ⟨⟨b, hb⟩, ⟨b', hb'⟩⟩ := And.intro (exists_bound_of_admissible_weight h) (exists_bound_of_admissible_weight h')
  exact ⟨h.1.mul h'.1, b * b', by rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul' (hb x hx) (hb' x hx)⟩

theorem isAdmissibleWeight.smul {γ : ℝ → ℝ≥0} (h : isAdmissibleWeight p γ) (c : ℝ≥0) : isAdmissibleWeight p (c • γ) := by
  obtain ⟨b, hb⟩ := exists_bound_of_admissible_weight h
  exact ⟨h.1.const_smul c, c * b, by
    rintro _ ⟨x, hx, rfl⟩; simpa using mul_le_mul_of_nonneg_left (hb x hx) (zero_le (a := c))⟩

theorem isAdmissibleWeight.sub2 {γ γ' : ℝ → ℝ≥0} (h : isAdmissibleWeight p γ) (h' : Measurable γ') : isAdmissibleWeight p (γ - γ') :=
  isAdmissibleWeight_of_le h (h.1.sub h') fun _ => tsub_le_self

theorem isAdmissibleWeight.min {γ γ' : ℝ → ℝ≥0} (h : isAdmissibleWeight p γ) (h' : Measurable γ') : isAdmissibleWeight p (γ ⊓ γ') :=
  isAdmissibleWeight_of_le h (h.1.inf h') fun _ => inf_le_left

theorem isAdmissibleWeight.indicator3 {γ : ℝ → ℝ≥0} (h : isAdmissibleWeight p γ) {I : Set ℝ} (hI : MeasurableSet I) :
    isAdmissibleWeight p (I.indicator γ) :=
  isAdmissibleWeight_of_le h (h.1.indicator hI) fun x => Set.indicator_le_self _ _ x

theorem isAdmissibleWeight.id2 : isAdmissibleWeight p Real.toNNReal := by
  refine ⟨measurable_real_toNNReal, Real.toNNReal p, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact Real.toNNReal_le_toNNReal hx.2.le

private def isAdmissibleWeight.toWeight2 {γ : ℝ → ℝ≥0} (h : isAdmissibleWeight p γ) : GaloisWeightFamily (p := p) := ⟨γ, h⟩

end NumericalBounds2

namespace TransportedFamily

variable (B : TransportedFamily p M)

open Classical in
def F (γ : ℝ → ℝ≥0) (d : CoordSpace p) : M.F :=
  if h : isAdmissibleWeight p γ then FiniteRankModel.mapFiltration B.φ (B.size2 Unit) ((B.B.weight3 ⟨γ, h⟩).F d) else 0

open Classical in
def H (γ : ℝ → ℝ≥0) (φ : CoordDual p) : M.F :=
  if h : isAdmissibleWeight p γ then FiniteRankModel.mapFiltration B.φ (B.size2 Unit) ((B.B.weight3 ⟨γ, h⟩).H φ) else 0

def m : Measure ℝ := B.B.m

instance : IsFiniteMeasure B.m := B.B.fin

private theorem F_eq_of_admissible2 (B : TransportedFamily p M) {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (d : CoordSpace p) :
    B.F γ d = FiniteRankModel.mapFiltration B.φ (B.size2 Unit) ((B.B.weight3 hγ.toWeight2).F d) :=
  dif_pos hγ

private theorem H_eq_of_admissible2 (B : TransportedFamily p M) {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (φ : CoordDual p) :
    B.H γ φ = FiniteRankModel.mapFiltration B.φ (B.size2 Unit) ((B.B.weight3 hγ.toWeight2).H φ) :=
  dif_pos hγ

private theorem is_admissible_weight_one2 : isAdmissibleWeight p (1 : ℝ → ℝ≥0) := (GaloisWeightFamily.const (p := p) 1).2

private theorem realization_add_compatible (B : TransportedFamily p M) {γ γ' : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ') :
    EquivariantFiltrationPair.IsCompatibleSum (B.B.weight3 hγ.toWeight2) (B.B.weight3 hγ'.toWeight2) (B.B.weight3 (hγ.add hγ').toWeight2) :=
  B.B.add _ _ _ fun _ => rfl

private theorem weight_smul_eqv (B : TransportedFamily p M) {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (c : ℝ≥0) :
    EquivariantFiltrationPair.Eqv (B.B.weight3 (hγ.smul c).toWeight2) (c • B.B.weight3 ⟨γ, hγ⟩) :=
  B.B.smul c _ _ fun _ => rfl

private theorem span_add_pair_eq (d d' : CoordSpace p) :
    Submodule.span (ZMod p) {d + d', d'} = Submodule.span (ZMod p) {d, d'} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;>
    rintro x (rfl | rfl | _)
  · exact add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  · exact Submodule.subset_span (by simp)
  · simpa using sub_mem (Submodule.subset_span (by simp) : x + d' ∈ Submodule.span
      (ZMod p) {x + d', d'})
      (Submodule.subset_span (by simp) : d' ∈ Submodule.span (ZMod p) {x + d', d'})
  · exact Submodule.subset_span (by simp)

private theorem linearIndependent_add_pair {d d' : CoordSpace p}
    (h : LinearIndependent (ZMod p) ![d, d']) : LinearIndependent (ZMod p) ![d + d', d'] :=
  LinearIndependent.pair_iff.2 fun s t hst => by
    have := LinearIndependent.pair_iff.1 h s (s + t) (by rw [← hst]; module)
    exact ⟨this.1, by simpa [this.1] using this.2⟩

private theorem isPairCone_of_pairedFibreCone {M M' : FiniteRankModel.{0} (PrimeFieldClosure p)} {𝒦 : Set (M.F × M'.F)}
    (h : IsPairedFibreCone 𝒦) : IsPairCone p 𝒦 where
  closed := h.closed
  smul c x hx := h.smul c x.1 x.2 hx
  box x hx y hy := h.box x.1 x.2 y.1 y.2 hx hy
  fib z z' s hz := h.fib Finset.univ z z' s fun v _ => hz v

private theorem isPairCone_of_fibreClosedCone {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {𝒦 : Set M.F} (h : IsFibreClosedCone 𝒦) :
    IsPairCone p {x : M.F × M.F | x.1 ∈ 𝒦} where
  closed := h.closed.preimage continuous_fst
  smul c x hx := h.cone.smul c x.1 hx
  box x hx y hy := h.cone.box x.1 hx y.1 hy
  fib z _ s hz := h.fib Finset.univ z s fun v _ => hz v

private abbrev constOneRealization {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {a : GroupAction2 (finitaryGL p) M} {X : EquivariantFiltrationPair a}
    (B : ProfileRealization X) : ProfileRealization (B.weight3 (GaloisWeightFamily.const 1)) :=
  { B with one := ⟨rfl, rfl⟩ }

private theorem cancelsOnSteps_F_H_on_F (B : TransportedFamily p M) {γ γ' : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ')
    {d v : CoordSpace p} {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) (hd : φ d ≠ 0) (hWitness : v ≠ 0)
    (hf : φ v = 0 ∨ ∃ c : ZMod p, v = c • d) :
    Filtration2.CancelsOnSteps (B.F γ d) (B.H γ φ) (B.F γ' v) := by
  simp only [TransportedFamily.F, TransportedFamily.H, hγ, hγ', dite_true]
  exact (mapFiltration_cancelsOnSteps_iff B.φ (B.size2 Unit)).2 ((B.B.realizations_compatible hγ'.toWeight2 hγ.toWeight2).cancelsOnSteps_F hφ hd hWitness hf)

private theorem cancelsOnSteps_F_H_on_H (B : TransportedFamily p M) {γ γ' : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ')
    {d : CoordSpace p} {φ ψ : CoordDual p} (hφ : IsAdmissibleForm p φ) (hd : φ d ≠ 0) (hψ : IsAdmissibleForm p ψ)
    (hf : ψ d = 0 ∨ ∃ c : ZMod p, ψ = c • φ) :
    Filtration2.CancelsOnSteps (B.F γ d) (B.H γ φ) (B.H γ' ψ) := by
  simp only [TransportedFamily.F, TransportedFamily.H, hγ, hγ', dite_true]
  exact (mapFiltration_cancelsOnSteps_iff B.φ (B.size2 Unit)).2 ((B.B.realizations_compatible hγ'.toWeight2 hγ.toWeight2).cancelsOnSteps_H hφ hd hψ hf)

theorem measure_compl_support_eq_zero : B.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := B.B.supp

include B in
theorem lattice_unitDim_eq : M.mass2 = 1 := by
  have h := B.size2 Unit ⊤
  rw [SubmoduleModel.Hom.app_top] at h
  exact h.trans B.mass

theorem F_one_of_ne_zero {d} (hd : d ≠ 0) : B.F 1 d = FiniteRankModel.mapFiltration B.φ (B.size2 Unit) (B.X.F d) := by
  rw [TransportedFamily.F, dite_eq_left_of_eq_true (eq_true is_admissible_weight_one2)]
  exact congrArg _ (B.B.one.F hd)

theorem H_one_eq {φ} (hφ : IsAdmissibleForm p φ) : B.H 1 φ = FiniteRankModel.mapFiltration B.φ (B.size2 Unit) (B.X.H φ) := by
  rw [TransportedFamily.H, dite_eq_left_of_eq_true (eq_true is_admissible_weight_one2)]
  exact congrArg _ (B.B.one.H hφ)

variable {γ γ' : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ')

include hγ

theorem F_smul_digit {c : ZMod p} (hc : c ≠ 0) (d) : B.F γ (c • d) = B.F γ d := by
  rw [F_eq_of_admissible2 B hγ, F_eq_of_admissible2 B hγ, (B.B.weight3 _).F_smul_weight c d hc]

theorem F_smul_weight (c : ℝ≥0) {d} (hd : d ≠ 0) : B.F (c • γ) d = c • B.F γ d := by
  rw [F_eq_of_admissible2 B (hγ.smul c), F_eq_of_admissible2 B hγ, (weight_smul_eqv B hγ c).F hd, ← isoTransfer_smul]
  rfl

theorem H_smul_weight (c : ℝ≥0) {φ} (hφ : IsAdmissibleForm p φ) : B.H (c • γ) φ = c • B.H γ φ := by
  rw [H_eq_of_admissible2 B (hγ.smul c), H_eq_of_admissible2 B hγ, (weight_smul_eqv B hγ c).H hφ, ← isoTransfer_smul]
  rfl

theorem of_equiv2 {d φ} (hφ : IsAdmissibleForm p φ) (h : φ d ≠ 0) : Filtration2.IsOpposite (B.F γ d) (B.H γ φ) := by
  rw [F_eq_of_admissible2 B hγ, H_eq_of_admissible2 B hγ, isoTransfer_equiv]
  exact (B.B.weight3 _).filtration_compatible hφ h

theorem F_add_box_eq {d d'} (h : LinearIndependent (ZMod p) ![d, d']) :
    B.F γ (d + d') ⊞₂ B.F γ d' = B.F γ d ⊞₂ B.F γ d' := by
  rw [F_eq_of_admissible2 B hγ, F_eq_of_admissible2 B hγ, F_eq_of_admissible2 B hγ, ← isoTransfer_add, ← isoTransfer_add,
    (B.B.weight3 _).box_F_eq_of_span_eq (linearIndependent_add_pair h) (span_add_pair_eq d d')]

include hγ'

theorem F_add_weight {d} (hd : d ≠ 0) : B.F (γ + γ') d = B.F γ d ⊞₂ B.F γ' d := by
  rw [F_eq_of_admissible2 B (hγ.add hγ'), F_eq_of_admissible2 B hγ, F_eq_of_admissible2 B hγ', (realization_add_compatible B hγ hγ').F hd, isoTransfer_add]

theorem H_add_weight {φ} (hφ : IsAdmissibleForm p φ) : B.H (γ + γ') φ = B.H γ φ ⊞₂ B.H γ' φ := by
  rw [H_eq_of_admissible2 B (hγ.add hγ'), H_eq_of_admissible2 B hγ, H_eq_of_admissible2 B hγ', (realization_add_compatible B hγ hγ').H hφ, isoTransfer_add]

theorem gram_F_F_same {d} (hd : d ≠ 0) : pairing2 (B.F γ d) (B.F γ' d) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  rw [F_eq_of_admissible2 B hγ, F_eq_of_admissible2 B hγ', gram_mapFiltration, (B.B.realizations_compatible _ _).gram_F_F_same hd, B.B.inner_eq_integral_mul]; rfl

theorem gram_F_F_indep {d d'} (h : LinearIndependent (ZMod p) ![d, d']) : pairing2 (B.F γ d) (B.F γ' d') = 0 := by
  rw [F_eq_of_admissible2 B hγ, F_eq_of_admissible2 B hγ', gram_mapFiltration, (B.B.realizations_compatible _ _).gram_F_F_of_linearIndependent h]

theorem gram_F_H_of_ne_zero {d φ} (hφ : IsAdmissibleForm p φ) (h : φ d ≠ 0) :
    pairing2 (B.F γ d) (B.H γ' φ) = -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  have hd : d ≠ 0 := by rintro rfl; exact h (map_zero φ)
  rw [F_eq_of_admissible2 B hγ, H_eq_of_admissible2 B hγ', gram_mapFiltration, (B.B.realizations_compatible _ _).gram_F_H_of_ne_zero hφ hd, ite_eq_right h, B.B.inner_eq_integral_mul]; rfl

theorem gram_F_H_of_eq_zero {d φ} (hφ : IsAdmissibleForm p φ) (hd : d ≠ 0) (h : φ d = 0) :
    pairing2 (B.F γ d) (B.H γ' φ) = 0 := by
  rw [F_eq_of_admissible2 B hγ, H_eq_of_admissible2 B hγ', gram_mapFiltration, (B.B.realizations_compatible _ _).gram_F_H_of_ne_zero hφ hd, ite_eq_left h]

theorem gram_H_H_same {φ} (hφ : IsAdmissibleForm p φ) : pairing2 (B.H γ φ) (B.H γ' φ) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  rw [H_eq_of_admissible2 B hγ, H_eq_of_admissible2 B hγ', gram_mapFiltration, (B.B.realizations_compatible _ _).gram_H_H_same hφ, B.B.inner_eq_integral_mul]; rfl

theorem gram_H_H_indep {φ φ'} (hφ : IsAdmissibleForm p φ) (hφ' : IsAdmissibleForm p φ')
    (h : LinearIndependent (ZMod p) ![φ, φ']) :
    pairing2 (B.H γ φ) (B.H γ' φ') = 0 := by
  rw [H_eq_of_admissible2 B hγ, H_eq_of_admissible2 B hγ', gram_mapFiltration, (B.B.realizations_compatible _ _).gram_H_H_of_linearIndependent hφ hφ' h]

theorem F_congr_ae (h : γ =ᵐ[B.m] γ') {d} (hd : d ≠ 0) : B.F γ d = B.F γ' d := by
  rw [F_eq_of_admissible2 B hγ, F_eq_of_admissible2 B hγ', (B.B.realize_eqv_of_ae_eq (γ := isAdmissibleWeight.toWeight2 hγ)
      (γ' := isAdmissibleWeight.toWeight2 hγ') h).F hd]

omit hγ hγ'

theorem exists_common_cancellation_set {σ : Type} [Fintype σ] [DecidableEq σ] (d : σ → CoordSpace p) (φ : σ → CoordDual p)
    (hφ : ∀ α, IsAdmissibleForm p (φ α)) (h : ∀ α β, φ α (d β) = if α = β then 1 else 0) :
    ∃ 𝒦 : Set M.F, FlatSubcone 𝒦 ∧
      (∀ γ α, isAdmissibleWeight p γ → B.F γ (d α) ∈ 𝒦 ∧ B.H γ (φ α) ∈ 𝒦) ∧
      ∀ γ α, isAdmissibleWeight p γ → ∀ x ∈ 𝒦, Filtration2.CancelsOnSteps (B.F γ (d α)) (B.H γ (φ α)) x := by
  have one : ∀ α, φ α (d α) ≠ 0 := fun α => by simp [h]
  have comm : Filtration2.CompatibleOppositePairs (J := {γ : ℝ → ℝ≥0 // isAdmissibleWeight p γ} × σ) (fun j => B.F j.1.1 (d j.2))
      (fun j => B.H j.1.1 (φ j.2)) := by
    refine ⟨fun j => B.of_equiv2 j.1.2 (hφ j.2) (one j.2), fun i j => ?_⟩
    have hWitness : d j.2 ≠ 0 := fun h0 => one j.2 (by simp [h0])
    rcases eq_or_ne i.2 j.2 with hij | hij
    · rw [hij]
      exact ⟨cancelsOnSteps_F_H_on_F B i.1.2 j.1.2 (hφ _) (one _) hWitness (.inr ⟨1, (one_smul _ _).symm⟩),
        cancelsOnSteps_F_H_on_H B i.1.2 j.1.2 (hφ _) (one _) (hφ _) (.inr ⟨1, (one_smul _ _).symm⟩)⟩
    exact ⟨cancelsOnSteps_F_H_on_F B i.1.2 j.1.2 (hφ i.2) (one i.2) hWitness (.inl (by simp [h, hij])),
      cancelsOnSteps_F_H_on_H B i.1.2 j.1.2 (hφ i.2) (one i.2) (hφ j.2) (.inl (by simp [h, Ne.symm hij]))⟩
  obtain ⟨𝒦, h₁, h₂, h₃⟩ := comm.exists_flatSubcone_cancelsOnSteps
  exact ⟨𝒦, h₁, fun γ α hγ => h₂ (⟨γ, hγ⟩, α), fun γ α hγ => h₃ (⟨γ, hγ⟩, α)⟩

theorem cone2 {𝒦 : Set M.F} (hCone5 : IsFibreClosedCone 𝒦) (i : ℕ) (hF : ∀ d, ¬ supportBelow p i d → B.F 1 d ∈ 𝒦)
    (hH : ∀ φ, IsAdmissibleForm p φ → vanishesBelow p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : isAdmissibleWeight p γ) :
    (∀ d, d ≠ 0 → B.F γ d ∈ 𝒦) ∧ ∀ φ, IsAdmissibleForm p φ → vanishesBelow p i φ → B.H γ φ ∈ 𝒦 := by
  have hS := IsPairCone.comap2 (isPairCone_of_fibreClosedCone hCone5) B.φ (B.size2 Unit) B.φ
    (B.size2 Unit)
  have key := IsPairCone.all hS B.mass B.mass (constOneRealization B.B) (constOneRealization B.B) (i := i)
    (fun φ hφ hPhiInj2 => by have := hH φ hφ hPhiInj2; rwa [H_eq_of_admissible2 B is_admissible_weight_one2] at this)
    (fun d hd => by have := hF d hd; rwa [F_eq_of_admissible2 B is_admissible_weight_one2] at this) hγ.toWeight2
  exact ⟨fun d hd => F_eq_of_admissible2 B hγ d ▸ key.1 d hd, fun φ hφ hPhiInj2 => H_eq_of_admissible2 B hγ φ ▸ key.2 φ hφ hPhiInj2⟩

theorem F_mem_cone_of_tail {𝒦 : Set M.F} (hCone5 : IsFibreClosedCone 𝒦) (i : ℕ) (d₀ : CoordSpace p) (h₀ : d₀ ≠ 0)
    (hi : supportBelow p i d₀)
    (hF : ∀ (c : ZMod p) (d : CoordSpace p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) → B.F 1 (c • d₀ + d) ∈ 𝒦)
    (hH : ∀ φ, IsAdmissibleForm p φ → vanishesBelow p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : isAdmissibleWeight p γ) : B.F γ d₀ ∈ 𝒦 := by
  have hS := IsPairCone.comap2 (isPairCone_of_fibreClosedCone hCone5) B.φ (B.size2 Unit) B.φ
    (B.size2 Unit)
  rw [F_eq_of_admissible2 B hγ]
  exact IsPairCone.joinedRays hS B.mass B.mass (constOneRealization B.B) (constOneRealization B.B) (i := i)
    (fun φ hφ hPhiInj2 => by have := hH φ hφ hPhiInj2; rwa [H_eq_of_admissible2 B is_admissible_weight_one2] at this) h₀ hi
    (fun c d hd hdi => by have := hF c d hd hdi; rwa [F_eq_of_admissible2 B is_admissible_weight_one2] at this) hγ.toWeight2

theorem pair_cone_extend (B' : TransportedFamily p M') {𝒦 : Set (M.F × M'.F)} (hCone5 : IsPairedFibreCone 𝒦) (g : finitaryGL p) (i : ℕ)
    (hF : ∀ d, ¬ supportBelow p i d → (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦)
    (hH : ∀ φ, IsAdmissibleForm p φ → vanishesBelow p i φ → (B.H 1 φ, B'.H 1 (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦) {γ}
        (hγ : isAdmissibleWeight p γ) :
    (∀ d, d ≠ 0 → (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦) ∧
      ∀ φ, IsAdmissibleForm p φ → vanishesBelow p i φ → (B.H γ φ, B'.H γ (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦 := by
  have hS := IsPairCone.act2 (a := B.a) (b := B'.a)
    (IsPairCone.comap2 (isPairCone_of_pairedFibreCone hCone5) B.φ (B.size2 Unit) B'.φ
      (B'.size2 Unit)) 1 g
  have key := IsPairCone.all hS B.mass B'.mass (constOneRealization B.B) (constOneRealization B'.B)
    (i := i) (fun φ hφ hPhiInj2 => by
      have := hH φ hφ hPhiInj2
      rw [H_eq_of_admissible2 B is_admissible_weight_one2, H_eq_of_admissible2 B' is_admissible_weight_one2] at this
      show (_, _) ∈ 𝒦
      rwa [GroupAction2.act_one, EquivariantFiltrationPair.H_equivariant _ g φ hφ])
    (fun d hd => by
      have hDNeZero : d ≠ 0 := by rintro rfl; exact hd (by simp)
      have := hF d hd
      rw [F_eq_of_admissible2 B is_admissible_weight_one2, F_eq_of_admissible2 B' is_admissible_weight_one2] at this
      show (_, _) ∈ 𝒦
      rwa [GroupAction2.act_one, EquivariantFiltrationPair.F_equivariant2 _ g d hDNeZero]) hγ.toWeight2
  exact ⟨fun d hd => by
      rw [F_eq_of_admissible2 B hγ, F_eq_of_admissible2 B' hγ]; simpa only [Set.mem_setOf_eq, GroupAction2.act_one, EquivariantFiltrationPair.F_equivariant2 _ g d hd] using key.1 d hd,
    fun φ hφ hPhiInj2 => by
      rw [H_eq_of_admissible2 B hγ, H_eq_of_admissible2 B' hγ]; simpa only [Set.mem_setOf_eq, GroupAction2.act_one, EquivariantFiltrationPair.H_equivariant _ g φ hφ] using key.2 φ hφ hPhiInj2⟩

def isCancelledAll (y : M.F) : Prop := ∀ d φ, IsAdmissibleForm p φ → φ d ≠ 0 → Filtration2.CancelsOnSteps (B.F 1 d) (B.H 1 φ) y

private theorem isAdmissibleForm_coord_zero_add {n : ℕ} (hn : n ≠ 0) : IsAdmissibleForm p (coordForm2 p 0 + coordForm2 p n) := by
  refine ⟨fun h => ?_, Filter.eventually_atTop.2 ⟨n + 1, fun m hm => ?_⟩⟩
  · have := LinearMap.congr_fun h (e p 0)
    simp [coordForm_e, hn] at this
  · simp [coordForm_e, show (0 : ℕ) ≠ m by omega, show n ≠ m by omega]

private theorem nonpos_of_orthogonal_bounded_seq {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {x z : ℕ → X}
    {y : X} {t c : ℝ} (ht : ∀ i, pairing2 y (x i) = t) (hc : ∀ k, norm2 (x k) ^ 2 ≤ c)
    (hab2 : ∀ k w, pairing2 w (x k) + pairing2 w (z k) ≤ 0) (ho : ∀ i k, i < k → pairing2 (x i) (z k) = 0) :
    t ≤ 0 := by
  have hx : ∀ k, pairing2 (MetricCone.boxSum x k) (x k) ≤ 0 := fun k => by
    have := MetricCone.sum_inner_le_inner_sum (z k) x k
    rw [Finset.sum_eq_zero fun i hi => by rw [inner_comm, ho i k (Finset.mem_range.1 hi)], inner_comm] at this
    linarith [hab2 k (MetricCone.boxSum x k)]
  replace hc : ∀ n : ℕ, norm2 (MetricCone.boxSum x n) ^ 2 ≤ n * c := fun n => by
    induction n with
    | zero => simp [MetricCone.boxSum]
    | succ n ih => rw [MetricCone.boxSum, normOf_box_sq]; push_cast; linarith [hc n, hx n]
  exact inner_lower_bound_nonpos_of_growth (C := c) (ξ := y) (fun n => by rw [partial_box_sum_eq_box_sum, mul_comm]; exact hc n)
    fun i => (ht i).ge.trans_eq (inner_comm _ _)

private theorem gram_eq_zero_of_isCancelledAll (B : TransportedFamily p M) {y : M.F} (hy : B.isCancelledAll y) :
    (∀ d : CoordSpace p, d ≠ 0 → pairing2 y (B.F 1 d) = 0) ∧
      (∀ φ : CoordDual p, IsAdmissibleForm p φ → pairing2 y (B.H 1 φ) = 0) := by
  have hsum : ∀ (d : CoordSpace p) (φ : CoordDual p), IsAdmissibleForm p φ → φ d ≠ 0 →
      pairing2 y (B.F 1 d) + pairing2 y (B.H 1 φ) = 0 := fun d φ hφ hd =>
    ((TransportedFamily.of_equiv2 B is_admissible_weight_one2 hφ hd).compatible_iff_inner_add_eq_zero y).1 (hy d φ hφ hd)
  set t := pairing2 y (B.F 1 (e p 0))
  have hF : ∀ n, pairing2 y (B.F 1 (e p n)) = t := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    linarith [hsum (e p 0) _ (isAdmissibleForm_coord_zero_add hn.ne') (by simp [coordForm_e, hn.ne']),
      hsum (e p n) _ (isAdmissibleForm_coord_zero_add hn.ne') (by simp [coordForm_e, hn.ne])]
  have hH : ∀ n, pairing2 y (B.H 1 (coordForm2 p n)) = -t := fun n => by
    linarith [hsum (e p n) _ (admissible_coordForm n) (by simp [coordForm_e]), hF n]
  have hFH : ∀ i k, i ≠ k → pairing2 (B.F 1 (e p i)) (B.H 1 (coordForm2 p k)) = 0 := fun i k hik =>
    TransportedFamily.gram_F_H_of_eq_zero B is_admissible_weight_one2 is_admissible_weight_one2 (admissible_coordForm k) (e_ne_zero2 i)
      (by simp [coordForm_e, hik.symm])
  have hFNormSqConst : ∀ k, norm2 (B.F 1 (e p k)) ^ 2 = norm2 (B.F 1 (e p 0)) ^ 2 := fun k => by
    simp only [← inner_self, B.gram_F_F_same is_admissible_weight_one2 is_admissible_weight_one2 (e_ne_zero2 _)]
  have hHNormSqConst : ∀ k, norm2 (B.H 1 (coordForm2 p k)) ^ 2 = norm2 (B.H 1 (coordForm2 p 0)) ^ 2 := fun k => by
    simp only [← inner_self, B.gram_H_H_same is_admissible_weight_one2 is_admissible_weight_one2 (admissible_coordForm _)]
  have hFHRelation : ∀ k, Filtration2.IsOpposite (B.F 1 (e p k)) (B.H 1 (coordForm2 p k)) := fun k =>
    TransportedFamily.of_equiv2 B is_admissible_weight_one2 (admissible_coordForm k) (by simp [coordForm_e])
  have htF := nonpos_of_orthogonal_bounded_seq hF (fun k => (hFNormSqConst k).le) (fun k => (hFHRelation k).inner_add_inner_nonpos)
    fun i k h => hFH i k h.ne
  have hFNormBound := nonpos_of_orthogonal_bounded_seq (z := fun k => B.F 1 (e p k)) hH (fun k => (hHNormSqConst k).le)
    (fun k w => by linarith [(hFHRelation k).inner_add_inner_nonpos w])
    fun i k h => by rw [inner_comm]; exact hFH k i h.ne'
  have ht : t = 0 := le_antisymm htF (by linarith)
  refine ⟨fun d hd => ?_, fun φ hφ => ?_⟩
  · obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hd
    have := hsum d _ (admissible_coordForm l) (by simpa [coordForm2] using hl)
    linarith [hH l]
  · obtain ⟨l, hl⟩ := IsAdmissibleForm.exists_witness2 hφ
    linarith [hsum (e p l) φ hφ hl, hF l]

private theorem gram_eq_zero_of_opposite_nonneg {n n' y : M.F} (h : Filtration2.IsOpposite n n') (hn : 0 ≤ pairing2 y n)
    (hn' : 0 ≤ pairing2 y n') : pairing2 y n = 0 ∧ pairing2 y n' = 0 ∧ Filtration2.CancelsOnSteps n n' y := by
  have := h.inner_add_inner_nonpos y
  exact ⟨by linarith, by linarith, (h.compatible_iff_inner_add_eq_zero y).2 (by linarith)⟩

theorem isCancelledAll.weight3 {B : TransportedFamily p M} {y : M.F} (h : B.isCancelledAll y) {γ} (hγ : isAdmissibleWeight p γ) :
    (∀ d, d ≠ 0 → pairing2 y (B.F γ d) = 0) ∧ (∀ φ, IsAdmissibleForm p φ → pairing2 y (B.H γ φ) = 0) ∧
      ∀ d φ, IsAdmissibleForm p φ → φ d ≠ 0 → Filtration2.CancelsOnSteps (B.F γ d) (B.H γ φ) y := by
  obtain ⟨hFCondition, hHCondition⟩ := gram_eq_zero_of_isCancelledAll B h
  obtain ⟨hF, hH⟩ := TransportedFamily.cone2 B (is_fibre_closed_cone_gram_nonneg (TransportedFamily.lattice_unitDim_eq B) y) 0
    (fun d hd => (hFCondition d fun h0 => hd (by simp [h0, supportBelow])).ge) (fun φ hφ _ => (hHCondition φ hφ).ge) hγ
  have hNonzeroEvalProperty : ∀ (d : CoordSpace p) (φ : CoordDual p), IsAdmissibleForm p φ → φ d ≠ 0 →
      pairing2 y (B.F γ d) = 0 ∧ pairing2 y (B.H γ φ) = 0 ∧ Filtration2.CancelsOnSteps (B.F γ d) (B.H γ φ) y :=
    fun d φ hφ hd => gram_eq_zero_of_opposite_nonneg (TransportedFamily.of_equiv2 B hγ hφ hd)
      (hF d fun h0 => hd (by simp [h0])) (hH φ hφ fun l hl => absurd hl (Nat.not_lt_zero l))
  refine ⟨fun d hd => ?_, fun φ hφ => ?_, fun d φ hφ hd => (hNonzeroEvalProperty d φ hφ hd).2.2⟩
  · obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hd
    exact (hNonzeroEvalProperty d _ (admissible_coordForm l) (by simpa [coordForm2] using hl)).1
  · obtain ⟨l, hl⟩ := IsAdmissibleForm.exists_witness2 hφ
    exact (hNonzeroEvalProperty _ φ hφ hl).2.1

theorem cancelled_of_gram_nonneg {y : M.F} (hF : ∀ d, d ≠ 0 → 0 ≤ pairing2 y (B.F 1 d))
    (hH : ∀ φ, IsAdmissibleForm p φ → 0 ≤ pairing2 y (B.H 1 φ)) :
    B.isCancelledAll y :=
  fun d φ hφ hd => (gram_eq_zero_of_opposite_nonneg (TransportedFamily.of_equiv2 B is_admissible_weight_one2 hφ hd)
    (hF d fun h => hd (by simp [h])) (hH φ hφ)).2.2

theorem isFibreClosedCone_cancelled : IsFibreClosedCone {y | B.isCancelledAll y} := by
  have hK : ∀ (d : CoordSpace p) (φ : CoordDual p) (hφ : IsAdmissibleForm p φ) (hd : φ d ≠ 0),
      IsFibreClosedCone {x | Filtration2.CancelsOnSteps (B.F 1 d) (B.H 1 φ) x} := fun d φ hφ hd =>
    is_fibre_closed_cone_cancels_on_steps (TransportedFamily.lattice_unitDim_eq B) (TransportedFamily.of_equiv2 B is_admissible_weight_one2 hφ hd)
  refine ⟨⟨fun d φ hφ hd => (hK d φ hφ hd).cone.zero,
    fun c x hx d φ hφ hd => (hK d φ hφ hd).cone.smul c x (hx d φ hφ hd),
    fun x hx x' hx' d φ hφ hd => (hK d φ hφ hd).cone.box x (hx d φ hφ hd) x' (hx' d φ hφ hd)⟩,
    ?_, fun N z s hz d φ hφ hd => (hK d φ hφ hd).fib N z s fun v hWitness => hz v hWitness d φ hφ hd⟩
  simp only [TransportedFamily.isCancelledAll, Set.ofPred_forall]
  exact isClosed_iInter fun d => isClosed_iInter fun φ => isClosed_iInter fun hφ =>
    isClosed_iInter fun hd => (hK d φ hφ hd).closed

def lineNormSq (l : ℝ≥0) : ℝ :=
  norm2 (fibreInterp p Finset.univ (fun v => l • B.F 1 (pencilLine p (Finsupp.single 0 1) (Finsupp.single 1 1) v))
          OnePoint.infty) ^ 2

private theorem pencilLine_eq_projectiveVector (v : OnePoint (ZMod p)) :
    pencilLine p (Finsupp.single 0 1) (Finsupp.single 1 1) v = projectiveVector v := by
  cases v <;> rfl

private theorem eq_double_lower_threshold_smul (B : TransportedFamily p M) (l : ℝ≥0) : B.lineNormSq l = (l • B.X).doubleLowerThreshold := by
  have h1 : ∀ v, l • B.F 1 (pencilLine p (Finsupp.single 0 1) (Finsupp.single 1 1) v) =
      FiniteRankModel.mapFiltration B.φ (B.size2 Unit) ((l • B.X).F (projectiveVector v)) := by
    intro v
    rw [pencilLine_eq_projectiveVector, B.F_one_of_ne_zero (projective_vector_ne_zero v)]
    exact (Filtration2.map_scale _ _ _ l _).symm
  rw [TransportedFamily.lineNormSq, funext h1, EquivariantFiltrationPair.doubleLowerThreshold, EquivariantFiltrationPair.vectorStarAtInfinity, projectiveStar, fibreInterp, supportFiberLimit_map, FiniteRankModel.mapFiltration,
    (Filtration2.inner_le_map_and_norm_map _ _ _ _ 0).2]
  rfl

private theorem normFromZero_sq_eq_mass (B : TransportedFamily p M) : MetricCone.norm2 (B.X.f 0) ^ 2 = B.m.real Set.univ := by
  have h := B.B.inner_eq_integral_mul (GaloisWeightFamily.const 1) (GaloisWeightFamily.const 1)
  rw [EquivariantFiltrationPair.pairing4, B.B.one.1, MetricCone.inner_self] at h
  rw [h]
  simp [GaloisWeightFamily.const, TransportedFamily.m]

theorem lineNormSq_formula {l : ℝ≥0} (hl : 0 < l) : B.lineNormSq l =
    (p + 1) ^ 2 * l ^ 2 / 2 * B.m.real Set.univ +
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  rw [eq_double_lower_threshold_smul, EquivariantFiltrationPair.vectorStarNorm_sq_eq B.mass, ← EquivariantFiltrationPair.norm_star_eq_S_smul B.mass B.X l OnePoint.infty,
    B.B.star_infty_norm_sq_eq_log_integral B.mass l hl]
  have hf : (l • B.X).f 0 = l • B.X.f 0 := rfl
  rw [hf, MetricCone.normOf_smul, mul_pow, normFromZero_sq_eq_mass]
  simp only [TransportedFamily.m]; ring

theorem measure_eq_of_lineNormSq_le (B' : TransportedFamily p M') (hm : B.m Set.univ = B'.m Set.univ)
    (h : ∀ l, B.lineNormSq l ≤ B'.lineNormSq l) :
    B.m = B'.m := by
  refine measure_eq_of_defect_le B.B.supp B'.B.supp hm fun l hl => ?_
  have hRealMassEq : B.m.real Set.univ = B'.m.real Set.univ := by
    simp only [measureReal_def, hm]
  have := h l
  rw [lineNormSq_formula B hl, lineNormSq_formula B' hl, hRealMassEq] at this
  exact (add_le_add_iff_left _).1 this

end TransportedFamily

end AuxiliaryTheory.PrimeCoordinates
