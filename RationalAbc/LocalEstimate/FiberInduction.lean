import RationalAbc.LocalEstimate.SpectralEvaluation
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# From indicators to functions with countable image

Archive P.M11033. To establish a property of field-valued functions with
countable image and measurable fibers, start with indicators of a generating
family. The closure laws below extend this to all measurable indicators.
The last step enumerates the values of a given function and sets all but
the first n values to zero. At every point the resulting sequence eventually
equals the function. On the real line, rays starting in a dense set suffice.

The last theorem gives a way to use this limit in spectral evaluation.
The operator rank of the error is the measure of the disagreement set.
Pointwise eventual equality makes these measures tend to zero on a finite
measure space. No topology on the field or uniform cutoff is required.
-/
noncomputable section
namespace RationalAbcReading.LocalGeometry
open RationalAbcReading.LocalGeometry RationalAbcReading.LocalGeometry.LinearSystems RationalAbcReading.LocalGeometry.LinearSystems.Coordinates
open MeasureTheory Filter Topology
namespace LinearSystems.Coordinates.GaussianGrid
variable {K : Type} [Field K] {X : Type} [instMeas : MeasurableSpace X]

structure FiberInduction (P : (X → K) → Prop) : Prop where
  one : P 1
  add : ∀ f g, CountableFibers f → CountableFibers g → P f → P g → P (f + g)
  mul : ∀ f g, CountableFibers f → CountableFibers g → P f → P g → P (f * g)
  smul : ∀ (c : K) f, CountableFibers f → P f → P (c • f)
  lim : ∀ f (g : ℕ → X → K), CountableFibers f → (∀ n, CountableFibers (g n)) → (∀ n, P (g n)) → (∀ x, ∀ᶠ n in atTop, g n x = f x) → P f

namespace FiberInduction
variable {P : (X → K) → Prop} (h : FiberInduction P) {E F : Set X}
include h

theorem zero : P 0 := by simpa using h.smul 0 1 (CountableFibers.const 1) h.one

theorem indicator_compl (hE : MeasurableSet E) (pE : P (E.indicator 1)) : P (Eᶜ.indicator 1) := by
  have simp := CountableFibers.indicator_one (K := K) hE
  have := h.add _ _ (CountableFibers.const 1) (simp.map ((-1 : K) • ·)) h.one (h.smul (-1) _ simp pE)
  rwa [Set.indicator_compl, sub_eq_add_neg, ← neg_one_smul K]

theorem indicator_inter (hE : MeasurableSet E) (hF : MeasurableSet F) (pE : P (E.indicator 1)) (pF : P (F.indicator 1)) :
    P ((E ∩ F).indicator 1) := by
  rw [Set.inter_indicator_one]
  exact h.mul _ _ (.indicator_one hE) (.indicator_one hF) pE pF

theorem indicator_union (hE : MeasurableSet E) (hF : MeasurableSet F) (pE : P (E.indicator 1)) (pF : P (F.indicator 1)) :
    P ((E ∪ F).indicator 1) := by
  rw [← compl_compl (E ∪ F), Set.compl_union]
  exact h.indicator_compl (hE.compl.inter hF.compl) (h.indicator_inter hE.compl hF.compl (h.indicator_compl hE pE) (h.indicator_compl hF pF))

theorem indicator_iUnion {E : ℕ → Set X} (hE : ∀ n, MeasurableSet (E n)) (pE : ∀ n, P ((E n).indicator 1)) :
    P ((⋃ n, E n).indicator 1) := by
  have meas : ∀ n, MeasurableSet (Set.accumulate E n) := fun n => .biUnion (Set.to_countable _) fun k _ => hE k
  refine h.lim _ (fun n => (Set.accumulate E n).indicator 1) (.indicator_one (.iUnion hE)) (fun n => .indicator_one (meas n))
    (fun n => ?_) fun x => ?_
  · induction n with
    | zero => simpa using pE 0
    | succ n ih => rw [Set.accumulate_succ]; exact h.indicator_union (meas n) (hE _) ih (pE _)
  · by_cases hx : x ∈ ⋃ n, E n
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
      filter_upwards [eventually_ge_atTop k] with n hn
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_accumulate.2 ⟨k, hn, hk⟩)]
    · refine .of_forall fun n => ?_
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun hn => hx (Set.accumulate_subset_iUnion n hn)]

theorem indicator_one {𝒢 : Set (Set X)} (gen : instMeas = .generateFrom 𝒢) (basic : ∀ E ∈ 𝒢, P (E.indicator 1))
    (hE : MeasurableSet E) : P (E.indicator 1) := by
  have meas : ∀ {E}, MeasurableSet[.generateFrom 𝒢] E → MeasurableSet E := fun hE => gen.ge _ hE
  replace hE : MeasurableSet[.generateFrom 𝒢] E := gen.le _ hE
  induction E, hE using MeasurableSpace.generateFrom_induction with
  | hC E hE _ => exact basic E hE
  | empty => simpa [Pi.zero_def] using h.zero
  | compl E hE ih => exact h.indicator_compl (meas hE) ih
  | iUnion E hE ih => exact h.indicator_iUnion (fun n => meas (hE n)) ih

theorem restrict_to_finset (ind : ∀ E, MeasurableSet E → P (E.indicator 1)) {f : X → K} (hf : CountableFibers f) (s : Finset K) :
    P fun x => (s : Set K).indicator id (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [Pi.zero_def] using h.zero
  | insert c s hc ih =>
    have simp := CountableFibers.indicator_one (K := K) (hf.measurable c)
    convert h.add _ _ (simp.map (c • ·)) (hf.map _) (h.smul c _ simp (ind _ (hf.measurable c))) ih using 1
    ext x
    by_cases hx : f x = c <;> simp [Set.indicator_apply, hx, hc]

theorem all {𝒢 : Set (Set X)} (gen : instMeas = .generateFrom 𝒢) (basic : ∀ E ∈ 𝒢, P (E.indicator 1)) {f : X → K}
    (hf : CountableFibers f) : P f := by
  classical
  obtain ⟨c, hc⟩ := (hf.countable_range.insert 0).exists_eq_range (Set.insert_nonempty _ _)
  refine h.lim f (fun n x => (((Finset.range n).image c : Finset K) : Set K).indicator id (f x)) hf
    (fun n => hf.map _) (fun n => h.restrict_to_finset (fun _ => h.indicator_one gen basic) hf _) fun x => ?_
  obtain ⟨k, hk⟩ : f x ∈ Set.range c := hc ▸ Set.mem_insert_of_mem _ ⟨x, rfl⟩
  filter_upwards [eventually_gt_atTop k] with n hn
  exact Set.indicator_of_mem (by simpa using ⟨k, hn, hk⟩) _
end FiberInduction

theorem FiberInduction.of_dense_rays {P : (ℝ → K) → Prop} (h : FiberInduction P) {D : Set ℝ} (hD : Dense D)
    (basic : ∀ a ∈ D, P ((Set.Ici a).indicator 1)) {f : ℝ → K} (hf : CountableFibers f) : P f := by
  refine h.all (BorelSpace.measurable_eq.trans hD.borel_eq_generateFrom_Ico_mem) ?_ hf
  rintro _ ⟨a, ha, b, hb, -, rfl⟩
  rw [← Set.Ici_inter_Iio, ← Set.compl_Ici]
  exact h.indicator_inter measurableSet_Ici measurableSet_Ici.compl (basic a ha) (h.indicator_compl measurableSet_Ici (basic b hb))

theorem tendsto_operatorRank_cellEval_sub {M : ValuedSpace.{0} K} (C : MeasureLattice X (M.Sub Unit)) {f : X → K} {g : ℕ → X → K} (hf : CountableFibers f)
    (hg : ∀ n, CountableFibers (g n)) (lim : ∀ x, ∀ᶠ n in atTop, g n x = f x) :
    Tendsto (fun n => ValuedSpace.operatorRank (cellEval C (g n) - cellEval C f)) atTop (𝓝 0) := by
  have := C.fin
  have meas : ∀ n, MeasurableSet {x | g n x ≠ f x} := fun n => by
    simpa [Set.preimage] using ((hg n).map₂ hf (· ≠ ·)).measurable True
  have zero := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure (A := ∅) atTop C.ν meas
    fun x => (lim x).mono fun n hn => by simp [hn]
  rw [measure_empty] at zero
  simp only [operatorRank_cellEval_sub (hg _) hf]
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp zero

end LinearSystems.Coordinates.GaussianGrid
end RationalAbcReading.LocalGeometry
end
