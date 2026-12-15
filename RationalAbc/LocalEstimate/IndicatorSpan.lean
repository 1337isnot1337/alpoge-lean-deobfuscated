import RationalAbc.LocalEstimate.SpectralEvaluation
import RationalAbc.LocalEstimate.StepErrors
import Mathlib.Algebra.Algebra.Operations
/-!
# Extending a step estimate from multiplicative tests

Archive P.M98863. Take a family S of functions closed under multiplication.
The sets whose indicators lie in the linear span of S form a ring of sets.
If S includes 1 and every test in S has measurable fibers and countable
range (the two CountableFibers conditions), the step estimate extends to
g ∘ r for r measurable in the generated σ-algebra and g with CountableFibers.

The application will use r(a) = a − ⌊a p^D⌋ / p^D. Every function with
period 1/p^D factors through this remainder.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open MeasureTheory Filter Topology
namespace LinearSystems.Coordinates.PeriodTests
open GaussianGrid
variable {K : Type} [Field K] {M : ValuedSpace.{0} K} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

def indicatorSets {X : Type} (S : Set (X → K)) : Set (Set X) := {E | E.indicator 1 ∈ Submodule.span K S}

theorem span_mul_closed {X : Type} {S : Set (X → K)} (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S) {f g : X → K}
    (hf : f ∈ Submodule.span K S) (hg : g ∈ Submodule.span K S) : f * g ∈ Submodule.span K S := by
  have h := Submodule.mul_mem_mul hf hg
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact mul a ha b hb

theorem indicatorSets_ring {X : Type} {S : Set (X → K)} (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S) :
    IsSetRing (indicatorSets S) where
  empty_mem := by
    show _ ∈ Submodule.span K S
    rw [Set.indicator_empty]
    exact Submodule.zero_mem _
  union_mem := by
    intro E F hE hF
    have e : (E ∪ F).indicator (1 : X → K) = E.indicator 1 + F.indicator 1 - E.indicator 1 * F.indicator 1 := by
      funext x
      by_cases h₁ : x ∈ E <;> by_cases h₂ : x ∈ F <;> simp [h₁, h₂]
    show _ ∈ Submodule.span K S
    rw [e]
    exact Submodule.sub_mem _ (Submodule.add_mem _ hE hF) (span_mul_closed mul hE hF)
  sdiff_mem := by
    intro E F hE hF
    have e : (E \ F).indicator (1 : X → K) = E.indicator 1 - E.indicator 1 * F.indicator 1 := by
      funext x
      by_cases h₁ : x ∈ E <;> by_cases h₂ : x ∈ F <;> simp [h₁, h₂]
    show _ ∈ Submodule.span K S
    rw [e]
    exact Submodule.sub_mem _ hE (span_mul_closed mul hE hF)

variable {C : MeasureLattice X (M.Sub Unit)} {x y : M.UnitFiltration} {c : ℝ}

theorem mapsSteps_of_span {S : Set (X → K)} (simp : ∀ f ∈ S, CountableFibers f) (sh : ∀ f ∈ S, MapsSteps (cellEval C f) x y c)
    {f : X → K} (hf : f ∈ Submodule.span K S) : CountableFibers f ∧ MapsSteps (cellEval C f) x y c := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact ⟨simp f hf, sh f hf⟩
  | zero =>
    have h0 : CountableFibers (0 : X → K) := CountableFibers.const 0
    refine ⟨h0, ?_⟩
    have : cellEval C (0 : X → K) = 0 := by simpa using cellEval_smul (C := C) (0 : K) h0
    rw [this]
    exact MapsSteps.zero
  | add f g _ _ hf hg =>
    refine ⟨hf.1.map₂ hg.1 (· + ·), ?_⟩
    rw [cellEval_add hf.1 hg.1]
    exact hf.2.add hg.2
  | smul a f _ hf =>
    refine ⟨hf.1.map (a • ·), ?_⟩
    rw [cellEval_smul a hf.1]
    exact hf.2.smul a

theorem mapsSteps_comp_measurable {S : Set (X → K)} (one : 1 ∈ S) (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S)
    (simp : ∀ f ∈ S, CountableFibers f) (sh : ∀ f ∈ S, MapsSteps (cellEval C f) x y c)
    {r : X → Y} (hr : Measurable[.generateFrom (indicatorSets S)] r) {g : Y → K} (hg : CountableFibers g) :
    MapsSteps (cellEval C (g ∘ r)) x y c := by
  refine mapsSteps_of_generating_ring (indicatorSets_ring mul) ?_ ?_ ?_ ?_ fun k => hr (hg.measurable k)
  · show _ ∈ Submodule.span K S
    rw [Set.indicator_univ]
    exact Submodule.subset_span one
  · intro E hE
    have h := (mapsSteps_of_span simp sh hE).1.measurable 1
    convert h using 1
    ext a
    by_cases ha : a ∈ E <;> simp [ha]
  · exact fun E hE => (mapsSteps_of_span simp sh hE).2
  · exact hg.countable_range.mono (Set.range_comp_subset_range r g)

theorem measurable_of_indicator_mem {X : Type} {S : Set (X → K)} {r : X → Y}
    (h : ∀ T, MeasurableSet T → (r ⁻¹' T).indicator 1 ∈ S) : Measurable[.generateFrom (indicatorSets S)] r :=
  fun T hT => MeasurableSpace.measurableSet_generateFrom (Submodule.subset_span (h T hT))

theorem inverse_cellEval_units {f : X → Kˣ} (hf : CountableFibers f) {u : (SpectralOperator M)ˣ} (hu : u.1 = cellEval C fun a => f a) :
    u⁻¹.1 = cellEval C fun a => ((f a)⁻¹ : Kˣ) := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [hu, ← cellEval_mul (hf.map Units.val) (hf.map fun t => ((t⁻¹ : Kˣ) : K)), ← cellEval_one (C := C)]
  congr 1
  funext a
  simp

theorem measurable_floorIndex (p D : ℕ) : Measurable (floorIndex p D) := (measurable_id.mul_const _).floor

theorem countable_floorIndex (p D : ℕ) : CountableFibers (floorIndex p D) := CountableFibers.of_int (measurable_floorIndex p D)

theorem floorIndex_add_period {p : ℕ} {D : ℕ} (hp : (p : ℝ) ^ D ≠ 0) (a : ℝ) :
    floorIndex p D (a + 1 / (p : ℝ) ^ D) = floorIndex p D a + 1 := by
  rw [floorIndex, floorIndex, add_mul, one_div_mul_cancel hp, Int.floor_add_one]

def periodRemainder (p D : ℕ) (a : ℝ) : ℝ := a - floorIndex p D a * (1 / (p : ℝ) ^ D)

theorem measurable_periodRemainder (p D : ℕ) : Measurable (periodRemainder p D) :=
  measurable_id.sub (((measurable_of_countable (fun n : ℤ => (n : ℝ))).comp (measurable_floorIndex p D)).mul_const _)

theorem periodic_periodRemainder (p D : ℕ) : Function.Periodic (periodRemainder p D) (1 / (p : ℝ) ^ D) := by
  intro a
  by_cases hp : (p : ℝ) ^ D = 0
  · simp [hp]
  · rw [periodRemainder, periodRemainder, floorIndex_add_period hp]
    push_cast
    ring

theorem periodic_apply_remainder {β : Type} {p D : ℕ} {f : ℝ → β} (hf : Function.Periodic f (1 / (p : ℝ) ^ D)) (a : ℝ) :
    f (periodRemainder p D a) = f a := hf.sub_int_mul_eq _

end LinearSystems.Coordinates.PeriodTests
end RationalAbcReading.LocalGeometry
end
