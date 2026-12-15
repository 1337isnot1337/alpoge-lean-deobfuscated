import RationalAbc.LocalEstimate.SpectralTransport
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Functional calculus of an opposite pair

Archive P.M39365. A function f with countable range and measurable
fibers gives an operator acting by k on the cell of f⁻¹{k}. The sum
over k converges in rank, since the rank of each summand is bounded
by the measure of the corresponding fiber. We define the operator
to be zero outside this class. This default matters in the transport
and commutation lemmas, which quantify over all functions.

The two halves of an opposite pair supply the cells of the closed
rays. JointCells constructs the full model, and the induction in
SpectralCells makes its values on measurable sets unique. Consequently,
maps preserving length carry these spectral operators to the ones
constructed on the target.

On the bins of a ↦ ⌊a p^D⌋, the indicators give an integer resolution
when p ≠ 0. Its diagonal functions include the characters giving the
torus action. A separate construction at the end recovers an opposite
pair from a measurable square-integrable coordinate.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates
open RationalAbcReading.LocalGeometry.LinearSystems RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
variable {K : Type} [Field K] {M M' : ValuedSpace.{0} K} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

structure CountableFibers {β : Type} (f : X → β) : Prop where
  measurable : ∀ k, MeasurableSet (f ⁻¹' {k})
  countable_range : (Set.range f).Countable
namespace CountableFibers
variable {β γ δ : Type} {f : X → β} {g : X → γ}
private theorem measurableSet_preimage (hf : CountableFibers f) (T : Set β) : MeasurableSet (f ⁻¹' T) :=
  FiberCells.measurableSet_preimage hf.measurable hf.countable_range T
theorem const (k : β) : CountableFibers fun _ : X => k :=
  ⟨fun j => MeasurableSet.const (k ∈ ({j} : Set β)), (Set.countable_singleton k).mono Set.range_const_subset⟩
theorem comp (hf : CountableFibers f) {h : Y → X} (hh : Measurable h) : CountableFibers (f ∘ h) :=
  ⟨fun k => hh (hf.measurable k), hf.countable_range.mono (Set.range_comp_subset_range h f)⟩
theorem map (hf : CountableFibers f) (φ : β → γ) : CountableFibers fun x => φ (f x) :=
  ⟨fun k => hf.measurableSet_preimage (φ ⁻¹' {k}), (hf.countable_range.image φ).mono (Set.range_comp φ f).le⟩
private theorem pair (hf : CountableFibers f) (hg : CountableFibers g) : CountableFibers fun x => (f x, g x) :=
  ⟨fun k => (Set.mk_preimage_prod f g ▸ (hf.measurable k.1).inter (hg.measurable k.2) :
      MeasurableSet ((fun x => (f x, g x)) ⁻¹' {k.1} ×ˢ {k.2})).congr (by rw [Set.singleton_prod_singleton]),
    (hf.countable_range.prod hg.countable_range).mono (Set.range_subset_iff.2 fun x =>
      Set.mk_mem_prod (Set.mem_range_self x) (Set.mem_range_self x))⟩
theorem map₂ (hf : CountableFibers f) (hg : CountableFibers g) (φ : β → γ → δ) : CountableFibers fun x => φ (f x) (g x) :=
  (hf.pair hg).map fun k => φ k.1 k.2
theorem of_int {h : X → ℤ} (hh : Measurable h) : CountableFibers h :=
  ⟨fun k => hh (measurableSet_singleton k), Set.to_countable _⟩
theorem indicator_one {E : Set X} (hE : MeasurableSet E) : CountableFibers (E.indicator (1 : X → K)) := by
  classical
  have prop : CountableFibers fun x => x ∈ E :=
    ⟨fun k => measurable_mem.2 hE (measurableSet_singleton k), Set.to_countable _⟩
  exact prop.map fun q => if q then (1 : K) else 0
end CountableFibers

section Cell
variable (C : MeasureLattice X (M.Sub Unit))

-- Multiply the sum by a projector on which f is constant. Only one summand survives.
private theorem exists_scalar_on_fibers {e : Set X → SpectralOperator M}
    (inter : ∀ E F, MeasurableSet E → MeasurableSet F → e (E ∩ F) = e E * e F)
    (image : ∀ E, MeasurableSet E → operatorImage (e E) = C.cell E) {f : X → K} (hf : CountableFibers f) :
    ∃ u : SpectralOperator M, ∀ k E, MeasurableSet E → (∀ x ∈ E, f x = k) → u * e E = k • e E := by
  obtain ⟨u, hu⟩ := ValuedSpace.exists_sum_in_rank (fun k => k • e (f ⁻¹' {k}))
    ((FiberCells.summable_fiber_masses C.ν hf.measurable).of_nonneg_of_le (fun _ => ValuedSpace.operatorRank_nonneg _) fun k =>
      (ValuedSpace.length_mono ((SubmoduleModel.Sub.mapEnd_smul_le k _ ⊤).trans (image _ (hf.measurable k)).le)).trans
        (C.valCell _ (hf.measurable k)).le)
  refine ⟨u, fun k E hE h => (sub_eq_zero.1 (eq_zero_of_rank_bound hu
    ((eventually_ge_atTop {k}).mono fun s hk => ?_))).symm⟩
  have empty : e ∅ = 0 := operatorImage_eq_bot.1 ((image _ .empty).trans C.cell_empty)
  have sum : (∑ j ∈ s, j • e (f ⁻¹' {j})) * e E = k • e E := by
    rw [Finset.sum_mul, Finset.sum_eq_single_of_mem k (Finset.singleton_subset_iff.1 hk) fun j _ hj => ?_,
      smul_mul_assoc, ← inter _ _ (hf.measurable k) hE, Set.inter_eq_right.2 (show E ⊆ f ⁻¹' {k} from h)]
    rw [smul_mul_assoc, ← inter _ _ (hf.measurable j) hE,
      Set.eq_empty_of_forall_notMem (s := _ ∩ E) fun x hx => hj (hx.1.symm.trans (h x hx.2)), empty,
      _root_.smul_zero]
  rw [← sum, ← sub_mul]
  exact (ValuedSpace.operatorRank_mul_le _ _).1

-- Test products and sums on common fibers of f and g.
theorem exists_cell_eval : ∃ F : (X → K) → SpectralOperator M, F 1 = 1 ∧
    (∀ f g, CountableFibers f → CountableFibers g → F (f * g) = F f * F g ∧ F (f + g) = F f + F g) ∧
    (∀ (a : K) f, CountableFibers f → F (a • f) = a • F f) ∧
    (∀ f, CountableFibers f → operatorImage (F f) = C.cell {x | f x ≠ 0}) ∧ ∀ f, ¬ CountableFibers f → F f = 0 := by
  classical
  obtain ⟨e, univ, inter, -, image, -⟩ := ValuedSpace.exists_cell_action C
  choose u hu using fun f (hf : CountableFibers f) => exists_scalar_on_fibers C inter image hf
  let F : (X → K) → SpectralOperator M := fun f => if hf : CountableFibers f then u f hf else 0
  have spec : ∀ {f}, CountableFibers f → ∀ k E, MeasurableSet E → (∀ x ∈ E, f x = k) → F f * e E = k • e E :=
    fun {f} hf => by simpa only [F, dite_eq_left hf] using hu f hf
  have top : ∀ {β : Type} {q : X → β}, CountableFibers q → ⨆ k, operatorImage (e (q ⁻¹' {k})) = ⊤ := fun hq =>
    (iSup_congr fun k => image _ (hq.measurable k)).trans (FiberCells.iSup_fiber_cells_eq_top C hq.measurable hq.countable_range)
  refine ⟨F, ?_, fun f g hf hg => ?_, fun a f hf => FiberCells.eq_of_mul_eq_on_cover (top hf) fun k => ?_, fun f hf => ?_,
    fun f hf => dite_eq_right hf⟩
  · simpa [univ] using spec (f := 1) (.const 1) 1 _ .univ fun _ _ => rfl
  · have measurable := (hf.pair hg).measurable
    have fst := fun k => spec hf k.1 _ (measurable k) fun _ hx => congrArg Prod.fst hx
    have snd := fun k => spec hg k.2 _ (measurable k) fun _ hx => congrArg Prod.snd hx
    refine ⟨FiberCells.eq_of_mul_eq_on_cover (top (hf.pair hg)) fun k => ?_, FiberCells.eq_of_mul_eq_on_cover (top (hf.pair hg)) fun k => ?_⟩
    · rw [mul_assoc, snd, mul_smul_comm, fst, smul_smul, mul_comm k.2]
      exact spec (hf.map₂ hg (· * ·)) _ _ (measurable k) fun _ hx => congrArg (fun k : K × K => k.1 * k.2) hx
    · rw [add_mul, fst, snd, ← add_smul]
      exact spec (hf.map₂ hg (· + ·)) _ _ (measurable k) fun _ hx => congrArg (fun k : K × K => k.1 + k.2) hx
  · rw [smul_mul_assoc, spec hf k _ (hf.measurable k) fun _ hx => hx, smul_smul]
    exact spec (hf.map (a * ·)) _ _ (hf.measurable k) fun _ hx => congrArg (a * ·) hx
  · have cells := FiberCells.cell_preimage_eq_iSup_fibers C hf.measurable hf.countable_range {0}ᶜ
    rw [operatorImage, ← top hf, ValuedSpace.mapEnd_iSup]
    refine (iSup_congr fun k => ?_).trans cells.symm
    rw [← operatorImage_mul, spec hf k _ (hf.measurable k) fun _ hx => hx]
    by_cases hk : k = 0
    · simp [hk, operatorImage_eq_bot]
    · rw [FiberCells.operatorImage_smul_of_ne_zero hk, iSup_pos (Set.mem_compl_singleton_iff.2 hk), operatorImage, image _ (hf.measurable k)]
def cellEval (f : X → K) : SpectralOperator M := (exists_cell_eval C).choose f
variable {C} {f g : X → K}
theorem cellEval_one : cellEval C 1 = 1 := (exists_cell_eval C).choose_spec.1
theorem cellEval_mul (hf : CountableFibers f) (hg : CountableFibers g) : cellEval C (f * g) = cellEval C f * cellEval C g :=
  ((exists_cell_eval C).choose_spec.2.1 f g hf hg).1
theorem cellEval_add (hf : CountableFibers f) (hg : CountableFibers g) : cellEval C (f + g) = cellEval C f + cellEval C g :=
  ((exists_cell_eval C).choose_spec.2.1 f g hf hg).2
theorem cellEval_smul (a : K) (hf : CountableFibers f) : cellEval C (a • f) = a • cellEval C f := (exists_cell_eval C).choose_spec.2.2.1 a f hf
theorem operatorImage_cellEval (hf : CountableFibers f) : operatorImage (cellEval C f) = C.cell {x | f x ≠ 0} := (exists_cell_eval C).choose_spec.2.2.2.1 f hf
private theorem cellEval_default (hf : ¬ CountableFibers f) : cellEval C f = 0 := (exists_cell_eval C).choose_spec.2.2.2.2 f hf

-- The distance in rank is precisely the measure of the disagreement set.
theorem operatorRank_cellEval_sub (hf : CountableFibers f) (hg : CountableFibers g) : ValuedSpace.operatorRank (cellEval C f - cellEval C g) = C.ν.real {x | f x ≠ g x} := by
  have simp : CountableFibers (f - g) := hf.map₂ hg (· - ·)
  have sub : cellEval C f - cellEval C g = cellEval C (f - g) := by rw [sub_eq_iff_eq_add, ← cellEval_add simp hg, sub_add_cancel]
  rw [sub, ← length_operatorImage, operatorImage_cellEval simp, ← ValuedSpace.val_eq_dim, C.valCell {x | (f - g) x ≠ 0} (simp.measurableSet_preimage {0}ᶜ)]
  exact congrArg _ (Set.ext fun x => sub_ne_zero)

section Indicators
variable {E E' : Set X}
private theorem indicator_mul_indicator (hE : MeasurableSet E) (hE' : MeasurableSet E') :
    cellEval C (E.indicator (1 : X → K)) * cellEval C (E'.indicator 1) = cellEval C ((E ∩ E').indicator 1) := by
  rw [← cellEval_mul (.indicator_one hE) (.indicator_one hE'), Set.inter_indicator_one]
private theorem indicator_idempotent (hE : MeasurableSet E) :
    cellEval C (E.indicator (1 : X → K)) * cellEval C (E.indicator 1) = cellEval C (E.indicator 1) := by
  rw [indicator_mul_indicator hE hE, Set.inter_self]
private theorem one_sub_indicator (hE : MeasurableSet E) :
    1 - cellEval C (E.indicator (1 : X → K)) = cellEval C (Eᶜ.indicator 1) := by
  rw [sub_eq_iff_eq_add, ← cellEval_add (.indicator_one hE.compl) (.indicator_one hE), Set.indicator_compl_add_self, cellEval_one]
private theorem operatorImage_indicator (hE : MeasurableSet E) : operatorImage (cellEval C (E.indicator (1 : X → K))) = C.cell E := by
  rw [operatorImage_cellEval (.indicator_one hE)]
  exact congrArg _ (Set.support_indicator.trans (by rw [Function.support_one, Set.inter_univ]))
private theorem cellEval_on_constant_set (hf : CountableFibers f) (hE : MeasurableSet E) {k : K} (h : ∀ x ∈ E, f x = k) :
    cellEval C f * cellEval C (E.indicator 1) = k • cellEval C (E.indicator 1) := by
  rw [← cellEval_mul hf (.indicator_one hE), ← cellEval_smul k (.indicator_one hE)]
  refine congrArg _ (funext fun x => ?_)
  by_cases hx : x ∈ E
  · simp [hx, h x hx]
  · simp [hx]
private theorem ext_on_fiber_projectors {β : Type} {q : X → β} (hq : CountableFibers q) {u v : SpectralOperator M}
    (h : ∀ k, u * cellEval C ((q ⁻¹' {k}).indicator 1) = v * cellEval C ((q ⁻¹' {k}).indicator 1)) : u = v :=
  FiberCells.eq_of_mul_eq_on_cover ((iSup_congr fun k => operatorImage_indicator (hq.measurable k)).trans (FiberCells.iSup_fiber_cells_eq_top C hq.measurable hq.countable_range)) h
end Indicators


-- The remainder is the product of the operator and the projector onto the remaining cells.
private theorem tendsto_fiber_expansion (hf : CountableFibers f) : Tendsto (fun s : Finset K =>
    ValuedSpace.operatorRank (cellEval C f - ∑ k ∈ s, k • cellEval C ((f ⁻¹' {k}).indicator 1))) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => ValuedSpace.operatorRank_nonneg _) (fun s => ?_) (FiberCells.tendsto_val_remaining_cells C hf.measurable hf.countable_range)
  have measurable := (hf.measurableSet_preimage (s : Set K)).compl
  have remainder : cellEval C f - ∑ k ∈ s, k • cellEval C ((f ⁻¹' {k}).indicator 1) =
      cellEval C f * cellEval C ((f ⁻¹' (s : Set K))ᶜ.indicator 1) := ext_on_fiber_projectors hf fun j => by
    have zero : cellEval C ((∅ : Set X).indicator (1 : X → K)) = 0 := operatorImage_eq_bot.1 ((operatorImage_indicator .empty).trans C.cell_empty)
    have orthogonal : ∀ k ≠ j, k • cellEval C ((f ⁻¹' {k}).indicator 1) * cellEval C ((f ⁻¹' {j}).indicator 1) = 0 := fun k hk => by
      rw [smul_mul_assoc, indicator_mul_indicator (hf.measurable k) (hf.measurable j), ← Set.preimage_inter,
        (Set.disjoint_singleton.2 hk).inter_eq, Set.preimage_empty, zero, _root_.smul_zero]
    rw [sub_mul, Finset.sum_mul, mul_assoc, indicator_mul_indicator measurable (hf.measurable j), ← Set.preimage_compl, ← Set.preimage_inter]
    by_cases hj : j ∈ s
    · rw [Finset.sum_eq_single_of_mem j hj fun k _ => orthogonal k, smul_mul_assoc, indicator_idempotent (hf.measurable j),
        cellEval_on_constant_set hf (hf.measurable j) fun _ hx => hx, sub_self, Set.inter_singleton_of_notMem (not_not.2 hj),
        Set.preimage_empty, zero, mul_zero]
    · rw [Finset.sum_eq_zero fun k hk => orthogonal k (ne_of_mem_of_not_mem hk hj), sub_zero,
        Set.inter_singleton_of_mem hj]
  rw [remainder, ← operatorImage_indicator (K := K) measurable]
  exact (ValuedSpace.operatorRank_mul_le _ _).2
private theorem mapEnd_cellEval_le (hf : CountableFibers f) {S T : M.Sub Unit}
    (h : ∀ k, S.mapEnd (cellEval C ((f ⁻¹' {k}).indicator 1)) ≤ T) : S.mapEnd (cellEval C f) ≤ T :=
  FiberCells.mapEnd_le_of_tendsto_in_rank (tendsto_fiber_expansion hf) fun _ =>
    SubmoduleModel.Sub.mapEnd_sum_le fun k _ => (SubmoduleModel.Sub.mapEnd_smul_le k _ S).trans (h k)
private theorem respectsCells_iff_stable_indicators {S : M.Sub Unit} :
    C.RespectsCells S ↔ ∀ E, MeasurableSet E → Stabilizes (cellEval C (E.indicator 1)) S :=
  forall₂_congr fun E hE => by
    rw [← operatorImage_indicator (K := K) hE, ← operatorImage_indicator (K := K) hE.compl, ← one_sub_indicator hE]
    exact (SubmoduleModel.mapEnd_le_iff_split (indicator_idempotent hE) S).symm
theorem cellEval_stable {S : M.Sub Unit} (hS : C.RespectsCells S) (f : X → K) : Stabilizes (cellEval C f) S := by
  by_cases hf : CountableFibers f
  · exact mapEnd_cellEval_le hf fun k => respectsCells_iff_stable_indicators.1 hS _ (hf.measurable k)
  · exact cellEval_default (C := C) hf ▸ Stabilizes.zero S
theorem respectsCells_of_stable_indicators {S : M.Sub Unit} (h : ∀ E, MeasurableSet E → Stabilizes (cellEval C (E.indicator 1)) S) : C.RespectsCells S :=
  respectsCells_iff_stable_indicators.2 h
private theorem cellEval_commute {φ : SpectralOperator M} (h : ∀ E, MeasurableSet E → Stabilizes φ (C.cell E)) (f : X → K) :
    Commute (cellEval C f) φ := by
  by_cases hf : CountableFibers f
  · refine ext_on_fiber_projectors (C := C) hf fun k => ?_
    have comm : Commute (cellEval C ((f ⁻¹' {k}).indicator 1)) φ := FiberCells.commute_of_stable_range_and_kernel (indicator_idempotent (hf.measurable k))
      (by rw [operatorImage_indicator (hf.measurable k)]; exact h _ (hf.measurable k))
      (by rw [one_sub_indicator (hf.measurable k), operatorImage_indicator (hf.measurable k).compl]; exact h _ (hf.measurable k).compl)
    have const := cellEval_on_constant_set (C := C) hf (hf.measurable k) fun _ hx => hx
    rw [mul_assoc, ← comm.eq, ← mul_assoc, const, mul_assoc, const, smul_mul_assoc, mul_smul_comm, comm.eq]
  · exact cellEval_default (C := C) hf ▸ Commute.zero_left _
private theorem map_cellEval (ψ : SpectralOperator M →ₐ[K] SpectralOperator M') {C' : MeasureLattice Y (M'.Sub Unit)} {h : Y → X} (hh : Measurable h)
    (cell : ∀ E, MeasurableSet E → operatorImage (ψ (cellEval C (E.indicator 1))) = C'.cell (h ⁻¹' E)) (hf : CountableFibers f) :
    ψ (cellEval C f) = cellEval C' (f ∘ h) := by
  have idem : ∀ E, MeasurableSet E → ψ (cellEval C (E.indicator 1)) = cellEval C' ((h ⁻¹' E).indicator 1) := fun E hE =>
    SubmoduleModel.projector_eq_of_ranges_eq (by rw [← map_mul, indicator_idempotent hE]) (indicator_idempotent (hh hE)) ((cell E hE).trans (operatorImage_indicator (hh hE)).symm)
      (by
        rw [← map_one ψ, ← map_sub, one_sub_indicator hE, map_one, one_sub_indicator (hh hE)]
        exact (cell _ hE.compl).trans (operatorImage_indicator (hh hE).compl).symm)
  refine ext_on_fiber_projectors (C := C') (hf.comp hh) fun k => ?_
  rw [cellEval_on_constant_set (hf.comp hh) ((hf.comp hh).measurable k) fun _ hx => hx, Set.preimage_comp, ← idem _ (hf.measurable k),
    ← map_mul, cellEval_on_constant_set hf (hf.measurable k) fun _ hx => hx, _root_.map_smul]
private theorem cellEval_comp {C' : MeasureLattice Y (M.Sub Unit)} {h : Y → X} (hh : Measurable h)
    (cell : ∀ E, MeasurableSet E → C.cell E = C'.cell (h ⁻¹' E)) (hf : CountableFibers f) : cellEval C f = cellEval C' (f ∘ h) :=
  map_cellEval (AlgHom.id K _) hh (fun E hE => (operatorImage_indicator hE).trans (cell E hE)) hf

-- Approximate the indicators in measure and then pass the step inequality to the limit in rank.
theorem mapsSteps_of_generating_ring {𝒜 : Set (Set X)} (ring : IsSetRing 𝒜) (univ : Set.univ ∈ 𝒜)
    (measurable : ∀ E ∈ 𝒜, MeasurableSet E) {x y : M.UnitFiltration} {c : ℝ}
    (h : ∀ E ∈ 𝒜, MapsSteps (cellEval C (E.indicator 1)) x y c) (hf : (Set.range f).Countable)
    (hf' : ∀ k, MeasurableSet[.generateFrom 𝒜] (f ⁻¹' {k})) : MapsSteps (cellEval C f) x y c := by
  have le : MeasurableSpace.generateFrom 𝒜 ≤ ‹MeasurableSpace X› := MeasurableSpace.generateFrom_le measurable
  refine fun a => mapEnd_cellEval_le ⟨fun k => le _ (hf' k), hf⟩ fun k => ?_
  obtain ⟨ε, lim, pos⟩ : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n, 0 < ε n :=
    ⟨_, tendsto_one_div_add_atTop_nhds_zero_nat, fun _ => Nat.one_div_pos_of_nat⟩
  choose A mem small using fun n => exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (mα := .generateFrom 𝒜) (μ := C.ν.trim le) ring
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.2 univ, by simp⟩ rfl (hf' k)
    (ENNReal.ofReal_pos.2 (pos n))
  refine FiberCells.mapEnd_le_of_tendsto_in_rank (squeeze_zero (fun _ => ValuedSpace.operatorRank_nonneg _) (fun n => ?_) lim) fun n => h _ (mem n) a
  rw [operatorRank_cellEval_sub (.indicator_one (le _ (hf' k))) (.indicator_one (measurable _ (mem n)))]
  refine ENNReal.toReal_le_of_le_ofReal (pos n).le
    (((measure_mono fun x hx => ?_).trans (le_trim le)).trans (small n).le)
  by_cases h₁ : x ∈ f ⁻¹' {k} <;> by_cases h₂ : x ∈ A n <;> simp_all [Set.mem_symmDiff]
end Cell


-- Recover the real spectral model of the pair from the one-coordinate joint model.
namespace OppositePair
variable (n m : OppositePair M)
def swap : OppositePair M := ⟨n.down, n.up, n.opposite.symm⟩
abbrev CancelsAt (S : M.Sub Unit) : Prop := LatticeFiltration.CancelsOnIndicator n.up n.down S
abbrev CancelsOnSteps (x : M.UnitFiltration) : Prop := LatticeFiltration.CancelsOnSteps n.up n.down x
theorem exists_real_cells : ∃ C : MeasureLattice ℝ (M.Sub Unit), C.ν = n.up.distribution ∧
    (∀ a, C.cell (Set.Ici a) = n.up.step a ∧ C.cell (Set.Iic (-a)) = n.down.step a) ∧
    ∀ S, C.RespectsCells S ↔ n.CancelsAt S := by
  have comm : LatticeFiltration.OrthogonalPairs (fun _ : Unit => n.up) fun _ => n.down :=
    ⟨fun _ => n.opposite, fun _ _ => ⟨n.opposite.cancels_left, n.opposite.cancels_right⟩⟩
  obtain ⟨C₀, coord, hSplit⟩ := comm.exists_joint_cells
  let C := C₀.pushforward (fun q => q ()) (measurable_pi_apply ())
  have up : ∀ a, C.cell (Set.Ici a) = n.up.step a := fun a => (coord () a).1
  have down : ∀ a, C.cell (Set.Iic (-a)) = n.down.step a := fun a =>
    (congrArg C₀.cell (show {q : Unit → ℝ | q () ≤ -a} = {q | a ≤ -q ()} from Set.ext fun q => (show q () ≤ -a ↔ a ≤ -q () from le_neg))).trans (coord () a).2
  refine ⟨C, (LatticeFiltration.distribution_eq_of_tail _ fun a => ?_).symm, fun a => ⟨up a, down a⟩, fun S => ⟨fun h => ?_, fun h E hE => ?_⟩⟩
  · rw [← up, C.valCell _ measurableSet_Ici]
  · refine (n.opposite.cancelsOnIndicator_iff_split S).2 fun a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    rw [← up, ← down, neg_neg]
    refine (h _ (measurableSet_Ici (a := a))).le.trans (sup_le_sup_left (inf_le_inf_left S ?_) _)
    exact FiberCells.cell_mono C measurableSet_Ici.compl measurableSet_Iic (Set.compl_Ici.le.trans Set.Iio_subset_Iic_self)
  · exact hSplit S (fun _ => h) _ (measurable_pi_apply () hE)
def spectralCells : MeasureLattice ℝ (M.Sub Unit) := n.exists_real_cells.choose
private theorem cell_Ici (a : ℝ) : n.spectralCells.cell (Set.Ici a) = n.up.step a := (n.exists_real_cells.choose_spec.2.1 a).1
private theorem cell_Iic_neg (a : ℝ) : n.spectralCells.cell (Set.Iic (-a)) = n.down.step a :=
  (n.exists_real_cells.choose_spec.2.1 a).2
private theorem cell_Iic (a : ℝ) : n.spectralCells.cell (Set.Iic a) = n.down.step (-a) := by rw [← cell_Iic_neg, neg_neg]
private theorem respectsCells_iff_cancelsAt {S : M.Sub Unit} : n.spectralCells.RespectsCells S ↔ n.CancelsAt S := n.exists_real_cells.choose_spec.2.2 S
private theorem cell_unique {C : MeasureLattice ℝ (M.Sub Unit)} (up : ∀ a, C.cell (Set.Ici a) = n.up.step a)
    (down : ∀ a, C.cell (Set.Iic a) = n.down.step (-a)) {E : Set ℝ} (hE : MeasurableSet E) : n.spectralCells.cell E = C.cell E :=
  FiberCells.cell_eq_of_rays (fun a => (n.cell_Ici a).trans (up a).symm) (fun a => (n.cell_Iic a).trans (down a).symm) hE
def spectralEval (f : ℝ → K) : SpectralOperator M := cellEval n.spectralCells f
def CommutesWith (φ : SpectralOperator M) : Prop := ∀ f, Commute (n.spectralEval f) φ
def map {Φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel} (h : ValuedSpace.PreservesLength Φ) (n : OppositePair M) : OppositePair M' :=
  ⟨mapHalf h n.up, mapHalf h n.down, ValuedSpace.mapUnitFiltration_isOpposite _ _ n.opposite⟩
theorem map_spectralEval {Φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel} (h : ValuedSpace.PreservesLength Φ) (f : ℝ → K) :
    SlotTransport.operators Φ (n.spectralEval f) = (n.map h).spectralEval f := by
  by_cases hf : CountableFibers f
  · refine map_cellEval (SlotTransport.operators Φ) measurable_id (fun E hE => ?_) hf
    rw [operatorImage, ← Φ.app_top, ← app_mapEnd, ← operatorImage, operatorImage_indicator hE]
    exact ((n.map h).cell_unique (C := n.spectralCells.mapLattice (Φ.app Unit) (h Unit))
      (fun a => congrArg (Φ.app Unit) (n.cell_Ici a)) (fun a => congrArg (Φ.app Unit) (n.cell_Iic a)) hE).symm
  · rw [spectralEval, spectralEval, cellEval_default hf, cellEval_default hf, map_zero]
theorem swap_spectralEval (f : ℝ → K) : n.swap.spectralEval f = n.spectralEval fun a => f (-a) := by
  by_cases hf : CountableFibers f
  · refine cellEval_comp measurable_neg (fun E hE => n.swap.cell_unique (C := n.spectralCells.pushforward _ measurable_neg)
      (fun a => ?_) (fun a => ?_) hE) hf
    · exact (congrArg n.spectralCells.cell (show {b : ℝ | a ≤ -b} = Set.Iic (-a) from Set.ext fun b => (show a ≤ -b ↔ b ≤ -a from le_neg))).trans (n.cell_Iic_neg a)
    · exact (congrArg n.spectralCells.cell (show {b : ℝ | -b ≤ a} = Set.Ici (-a) from Set.ext fun b => (show -b ≤ a ↔ -a ≤ b from neg_le))).trans (n.cell_Ici (-a))
  · have hf' : ¬ CountableFibers fun a => f (-a) := fun h => hf (by simpa [Function.comp_def] using h.comp measurable_neg)
    rw [spectralEval, spectralEval, cellEval_default hf, cellEval_default hf']
theorem operatorImage_Ici (a : ℝ) : operatorImage (n.spectralEval ((Set.Ici a).indicator 1)) = n.up.step a :=
  (operatorImage_indicator measurableSet_Ici).trans (n.cell_Ici a)
theorem operatorImage_Iic_neg (a : ℝ) : operatorImage (n.spectralEval ((Set.Iic (-a)).indicator 1)) = n.down.step a :=
  (operatorImage_indicator measurableSet_Iic).trans (n.cell_Iic_neg a)
variable {n m}
theorem spectralEval_stable {S : M.Sub Unit} (h : n.CancelsAt S) (f : ℝ → K) : Stabilizes (n.spectralEval f) S :=
  cellEval_stable (n.respectsCells_iff_cancelsAt.2 h) f

-- An operator commutes with this calculus precisely when it preserves both sets of steps.
theorem commutesWith_iff_stable_steps {φ : SpectralOperator M} : n.CommutesWith φ ↔ (∀ a, Stabilizes φ (n.up.step a)) ∧ ∀ a, Stabilizes φ (n.down.step a) :=
  ⟨fun h => ⟨fun a => n.operatorImage_Ici a ▸ FiberCells.stable_operatorImage_of_commute (h _),
      fun a => n.operatorImage_Iic_neg a ▸ FiberCells.stable_operatorImage_of_commute (h _)⟩,
    fun h => cellEval_commute fun _ => FiberCells.stable_cells_of_stable_rays n.spectralCells (fun a => (n.cell_Ici a).symm ▸ h.1 a)
      fun a => (n.cell_Iic a).symm ▸ h.2 (-a)⟩
theorem commutesWith_spectralEval (h : n.CancelsOnSteps m.up) (h' : n.CancelsOnSteps m.down) (f : ℝ → K) : n.CommutesWith (m.spectralEval f) := by
  obtain ⟨up, down⟩ := m.opposite.reverse_cancellation n.opposite h h'
  exact commutesWith_iff_stable_steps.2 ⟨fun a => spectralEval_stable (up a) f, fun a => spectralEval_stable (down a) f⟩
theorem CommutesWith.mul {φ ψ : SpectralOperator M} (h : n.CommutesWith φ) (h' : n.CommutesWith ψ) : n.CommutesWith (φ * ψ) := fun f => (h f).mul_right (h' f)
theorem CommutesWith.units_inv {u : (SpectralOperator M)ˣ} (h : n.CommutesWith u.1) : n.CommutesWith u⁻¹.1 := fun f => (h f).units_inv_right
theorem CommutesWith.cancelsAt_mapEnd {φ : SpectralOperator M} (h : n.CommutesWith φ) {S : M.Sub Unit} (hS : n.CancelsAt S) : n.CancelsAt (S.mapEnd φ) := by
  refine n.respectsCells_iff_cancelsAt.1 (respectsCells_of_stable_indicators fun E _ => ?_)
  rw [Stabilizes, ← SubmoduleModel.Sub.mapEnd_mul, ← spectralEval, (h _).eq, SubmoduleModel.Sub.mapEnd_mul]
  exact SubmoduleModel.Sub.mapEnd_mono φ (spectralEval_stable hS _)
theorem CommutesWith.cancelsOnSteps_unitAction {u : (SpectralOperator M)ˣ} (h : n.CommutesWith u.1) {x : M.UnitFiltration} (hx : n.CancelsOnSteps x) : n.CancelsOnSteps (unitAction u • x) :=
  fun a => h.cancelsAt_mapEnd (hx a)
theorem _root_.RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.unitAction_eq_of_stable {u : (SpectralOperator M)ˣ} {x : M.UnitFiltration} (h : ∀ a, Stabilizes u.1 (x.step a)) : unitAction u • x = x :=
  LatticeFiltration.ext (funext fun a => ValuedSpace.eq_of_le_of_length_ge (h a) (length_mapEnd_unit u _).ge)

variable (n)
def _root_.RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.floorIndex (p D : ℕ) (a : ℝ) : ℤ := ⌊a * (p : ℝ) ^ D⌋
private theorem countableFibers_floorIndex (p D : ℕ) : CountableFibers (floorIndex p D) := .of_int (measurable_id.mul_const _).floor
theorem spectralEval_character_mul (p D : ℕ) (s t : Kˣ) : (n.spectralEval fun a => ((s * t : Kˣ) : K) ^ floorIndex p D a) =
    (n.spectralEval fun a => (s : K) ^ floorIndex p D a) * n.spectralEval fun a => (t : K) ^ floorIndex p D a := by
  rw [spectralEval, spectralEval, spectralEval, ← cellEval_mul ((countableFibers_floorIndex p D).map ((s : K) ^ ·)) ((countableFibers_floorIndex p D).map ((t : K) ^ ·))]
  exact congrArg _ (funext fun a => mul_zpow _ _ _)
theorem spectralEval_character_one (p D : ℕ) : (n.spectralEval fun a => ((1 : Kˣ) : K) ^ floorIndex p D a) = 1 :=
  (congrArg n.spectralEval (funext fun _ => one_zpow _)).trans cellEval_one
def torus (p D : ℕ) : Kˣ →* (SpectralOperator M)ˣ := MonoidHom.toHomUnits
  { toFun := fun t => n.spectralEval fun a => (t : K) ^ floorIndex p D a
    map_one' := n.spectralEval_character_one p D
    map_mul' := n.spectralEval_character_mul p D }
theorem torus_val (p D : ℕ) (t : Kˣ) : (n.torus p D t).1 = n.spectralEval fun a => (t : K) ^ floorIndex p D a := rfl
def floorProjector (p D : ℕ) (i : ℤ) : SpectralOperator M := n.spectralEval ({a | floorIndex p D a = i}.indicator 1)
private theorem preimage_floorIndex_Ici {p : ℕ} (hp : p ≠ 0) (D : ℕ) (i : ℤ) :
    floorIndex p D ⁻¹' Set.Ici i = Set.Ici (i / (p : ℝ) ^ D) := Set.ext fun a => by
  rw [Set.mem_preimage, Set.mem_Ici, Set.mem_Ici, floorIndex, Int.le_floor, div_le_iff₀ (by positivity)]
private theorem operatorImage_floorProjector (p D : ℕ) (i : ℤ) : operatorImage (n.floorProjector p D i) = n.spectralCells.cell (floorIndex p D ⁻¹' {i}) :=
  operatorImage_indicator ((countableFibers_floorIndex p D).measurable i)
private theorem summable_floorProjector_moment {p : ℕ} (hp : p ≠ 0) (D : ℕ) :
    Summable fun i : ℤ => (i : ℝ) ^ 2 * ValuedSpace.subspaceLength (operatorImage (n.floorProjector p D i)) := by
  refine (n.up.summable_sq_floor_masses (δ := ((p : ℝ) ^ D)⁻¹) (by positivity)).congr fun i => congrArg _ ?_
  have cell : floorIndex p D ⁻¹' {i} = floorIndex p D ⁻¹' Set.Ici i \ floorIndex p D ⁻¹' Set.Ici (i + 1) := Set.ext fun a => by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_Ici]
    omega
  have measurable := (countableFibers_floorIndex p D).measurableSet_preimage
  rw [operatorImage_floorProjector, ← ValuedSpace.val_eq_dim, n.spectralCells.valCell _ (measurable _), cell,
    measureReal_sdiff (Set.preimage_mono (Set.Ici_subset_Ici.2 (by omega))) (measurable _),
    ← n.spectralCells.valCell _ (measurable _), ← n.spectralCells.valCell _ (measurable _), preimage_floorIndex_Ici hp, preimage_floorIndex_Ici hp,
    cell_Ici, cell_Ici, div_eq_mul_inv, div_eq_mul_inv]

-- The upper cut includes i. The complementary lower cut uses all indices strictly below i.
theorem exists_floor_resolution {p : ℕ} (hp : p ≠ 0) (D : ℕ) : ∃ G : IntegerResolution M, (∀ i, G.π i = n.floorProjector p D i) ∧
    (∀ φ : ℤ → K, G.diagonal φ = n.spectralEval fun a => φ (floorIndex p D a)) ∧ (∀ i : ℤ, G.atLeast i = n.up.step (i / (p : ℝ) ^ D)) ∧
    ∀ i : ℤ, G.below i = ⨆ b > -(i / (p : ℝ) ^ D), n.down.step b := by
  have simp := countableFibers_floorIndex p D
  have join : ∀ T : Set ℤ, ⨆ l ∈ T, operatorImage (n.floorProjector p D l) = n.spectralCells.cell (floorIndex p D ⁻¹' T) := fun T => by
    simp only [operatorImage_floorProjector]
    exact (FiberCells.cell_preimage_eq_iSup_fibers n.spectralCells simp.measurable simp.countable_range T).symm
  let G : IntegerResolution M :=
    { π := n.floorProjector p D
      idem i := indicator_idempotent (simp.measurable i)
      orthogonal i j hij := operatorImage_eq_bot.1 <| (congrArg operatorImage (indicator_mul_indicator (simp.measurable i) (simp.measurable j))).trans <| by
        rw [operatorImage_indicator ((simp.measurable i).inter (simp.measurable j)),
          ((Set.disjoint_singleton.2 hij).preimage _).inter_eq, n.spectralCells.cell_empty]
      total := (iSup_congr (n.operatorImage_floorProjector p D)).trans (FiberCells.iSup_fiber_cells_eq_top n.spectralCells simp.measurable simp.countable_range)
      sq := n.summable_floorProjector_moment hp D }
  refine ⟨G, fun _ => rfl, fun φ => G.ext_columns fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [G.diagonal_mul]
    exact (cellEval_on_constant_set (simp.map φ) (simp.measurable i) fun _ ha => congrArg φ ha).symm
  · exact (join (Set.Ici i)).trans (by rw [preimage_floorIndex_Ici hp, cell_Ici])
  · refine (join (Set.Iio i)).trans ?_
    rw [← Set.compl_Ici, Set.preimage_compl, preimage_floorIndex_Ici hp, Set.compl_Ici, FiberCells.cell_Iio_eq_iSup]
    simp only [cell_Iic_neg]
theorem map_torus {Φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel} (h : ValuedSpace.PreservesLength Φ) (p D : ℕ) (t : Kˣ) :
    Units.map (SlotTransport.operators Φ).toMonoidHom (n.torus p D t) = (n.map h).torus p D t := Units.ext (n.map_spectralEval h _)
end OppositePair


-- Specialize the construction to the two level filtrations of h and −h.
structure SquareIntegrableCoordinate (C : MeasureLattice X (M.Sub Unit)) (h : X → ℝ) : Prop where
  measurable : Measurable h
  mem : MemLp h 2 C.ν
def coordinatePair {C : MeasureLattice X (M.Sub Unit)} {h : X → ℝ} (hh : SquareIntegrableCoordinate C h) : OppositePair M :=
  ⟨C.levelFiltration (hh.mem.toLp h), C.levelFiltration (-hh.mem.toLp h), C.opposite_levelFiltration _⟩
section
variable {C : MeasureLattice X (M.Sub Unit)} {h : X → ℝ} (hh : SquareIntegrableCoordinate C h)
private theorem coordinatePair_up (a : ℝ) : (coordinatePair hh).up.step a = C.cell {x | a ≤ h x} :=
  C.step_levelFiltration _ hh.measurable hh.mem.coeFn_toLp a
private theorem coordinatePair_down (a : ℝ) : (coordinatePair hh).down.step a = C.cell {x | a ≤ -h x} :=
  C.step_levelFiltration _ hh.measurable.neg ((Lp.coeFn_neg _).trans hh.mem.coeFn_toLp.neg) a
theorem spectralEval_coordinatePair {f : ℝ → K} (hf : CountableFibers f) : (coordinatePair hh).spectralEval f = cellEval C (f ∘ h) :=
  cellEval_comp hh.measurable (fun _ => (coordinatePair hh).cell_unique (C := C.pushforward h hh.measurable) (fun a => (coordinatePair_up hh a).symm)
    fun a => (congrArg C.cell (show {x | h x ≤ a} = {x | -a ≤ -h x} from Set.ext fun x => (show h x ≤ a ↔ -a ≤ -h x from neg_le_neg_iff.symm))).trans (coordinatePair_down hh (-a)).symm) hf
theorem coordinatePair_eq {n : OppositePair M} (h₁ : ∀ a, C.cell {x | a ≤ h x} = n.up.step a)
    (h₂ : ∀ a, C.cell {x | a ≤ -h x} = n.down.step a) : coordinatePair hh = n :=
  OppositePair.ext (LatticeFiltration.ext (funext fun a => (coordinatePair_up hh a).trans (h₁ a)))
    (LatticeFiltration.ext (funext fun a => (coordinatePair_down hh a).trans (h₂ a)))
end


end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates
end
