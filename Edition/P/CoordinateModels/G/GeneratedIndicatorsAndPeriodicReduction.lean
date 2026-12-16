/- Reading edition
Extends EndoShift for funCalc from a multiplicatively closed countably valued set S
containing 1 to g ∘ r (g countably valued, r indicatorSpanSets-measurable), inverts
funCalc units, and proves measurability and 1/p^D-periodicity of periodicReduction.
-/

module

public import P.CoordinateModels.F.FunctionalCalculusForGradings

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.PeriodicFunctionalCalculus
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

def indicatorSpanSets {X : Type} (S : Set (X → K)) : Set (Set X) := {E | E.indicator 1 ∈ Submodule.span K S}

theorem mul_mem_span_of_mul_closed {X : Type} {S : Set (X → K)} (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S) {f g : X → K}
    (hf : f ∈ Submodule.span K S) (hg : g ∈ Submodule.span K S) : f * g ∈ Submodule.span K S := by
  have h := Submodule.mul_mem_mul hf hg
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact mul a ha b hb

theorem isSetRing_indicatorSpanSets {X : Type} {S : Set (X → K)} (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S) :
    IsSetRing (indicatorSpanSets S) where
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
    exact Submodule.sub_mem _ (Submodule.add_mem _ hE hF) (mul_mem_span_of_mul_closed mul hE hF)
  sdiff_mem := by
    intro E F hE hF
    have e : (E \ F).indicator (1 : X → K) = E.indicator 1 - E.indicator 1 * F.indicator 1 := by
      funext x
      by_cases h₁ : x ∈ E <;> by_cases h₂ : x ∈ F <;> simp [h₁, h₂]
    show _ ∈ Submodule.span K S
    rw [e]
    exact Submodule.sub_mem _ hE (mul_mem_span_of_mul_closed mul hE hF)

variable {C : MeasureLattice X (M.Sub Unit)} {x y : M.F} {c : ℝ}

theorem countablyValued_and_endoShift_of_mem_span {S : Set (X → K)} (simp : ∀ f ∈ S, CountablyValued f) (sh : ∀ f ∈ S, EndoShift (funCalc C f) x y c)
    {f : X → K} (hf : f ∈ Submodule.span K S) : CountablyValued f ∧ EndoShift (funCalc C f) x y c := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact ⟨simp f hf, sh f hf⟩
  | zero =>
    have h0 : CountablyValued (0 : X → K) := CountablyValued.const 0
    refine ⟨h0, ?_⟩
    have : funCalc C (0 : X → K) = 0 := by simpa using funCalc_smul (C := C) (0 : K) h0
    rw [this]
    exact EndoShift.zero_endomorphism
  | add f g _ _ hf hg =>
    refine ⟨hf.1.map₂ hg.1 (· + ·), ?_⟩
    rw [funCalc_add hf.1 hg.1]
    exact hf.2.add hg.2
  | smul a f _ hf =>
    refine ⟨hf.1.map (a • ·), ?_⟩
    rw [funCalc_smul a hf.1]
    exact hf.2.smul a

theorem endoShift_comp_of_measurable_generated {S : Set (X → K)} (one : 1 ∈ S) (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S)
    (simp : ∀ f ∈ S, CountablyValued f) (sh : ∀ f ∈ S, EndoShift (funCalc C f) x y c)
    {r : X → Y} (hr : Measurable[.generateFrom (indicatorSpanSets S)] r) {g : Y → K} (hg : CountablyValued g) :
    EndoShift (funCalc C (g ∘ r)) x y c := by
  refine endoShift_funCalc_of_generated (isSetRing_indicatorSpanSets mul) ?_ ?_ ?_ ?_ fun k => hr (hg.measurableSet_fiber k)
  · show _ ∈ Submodule.span K S
    rw [Set.indicator_univ]
    exact Submodule.subset_span one
  · intro E hE
    have h := (countablyValued_and_endoShift_of_mem_span simp sh hE).1.measurableSet_fiber 1
    convert h using 1
    ext a
    by_cases ha : a ∈ E <;> simp [ha]
  · exact fun E hE => (countablyValued_and_endoShift_of_mem_span simp sh hE).2
  · exact hg.countable_range.mono (Set.range_comp_subset_range r g)

theorem measurable_of_preimage_indicators {X : Type} {S : Set (X → K)} {r : X → Y}
    (h : ∀ T, MeasurableSet T → (r ⁻¹' T).indicator 1 ∈ S) : Measurable[.generateFrom (indicatorSpanSets S)] r :=
  fun T hT => MeasurableSpace.measurableSet_generateFrom (Submodule.subset_span (h T hT))

theorem inv_eq_calculus_inv {f : X → Kˣ} (hf : CountablyValued f) {u : (EndomorphismAlgebra M)ˣ} (hu : u.1 = funCalc C fun a => f a) :
    u⁻¹.1 = funCalc C fun a => ((f a)⁻¹ : Kˣ) := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [hu, ← funCalc_mul (hf.map Units.val) (hf.map fun t => ((t⁻¹ : Kˣ) : K)), ← funCalc_one (C := C)]
  congr 1
  funext a
  simp

theorem measurable_scaledFloor (p D : ℕ) : Measurable (scaledFloor p D) := (measurable_id.mul_const _).floor

theorem countablyValued_scaledFloor (p D : ℕ) : CountablyValued (scaledFloor p D) := CountablyValued.of_measurable_int (measurable_scaledFloor p D)

theorem scaledFloor_add_step {p : ℕ} {D : ℕ} (hp : (p : ℝ) ^ D ≠ 0) (a : ℝ) :
    scaledFloor p D (a + 1 / (p : ℝ) ^ D) = scaledFloor p D a + 1 := by
  rw [scaledFloor, scaledFloor, add_mul, one_div_mul_cancel hp, Int.floor_add_one]

def periodicReduction (p D : ℕ) (a : ℝ) : ℝ := a - scaledFloor p D a * (1 / (p : ℝ) ^ D)

theorem measurable_periodicReduction (p D : ℕ) : Measurable (periodicReduction p D) :=
  measurable_id.sub (((measurable_of_countable (fun n : ℤ => (n : ℝ))).comp (measurable_scaledFloor p D)).mul_const _)

theorem periodic_periodicReduction (p D : ℕ) : Function.Periodic (periodicReduction p D) (1 / (p : ℝ) ^ D) := by
  intro a
  by_cases hp : (p : ℝ) ^ D = 0
  · simp [hp]
  · rw [periodicReduction, periodicReduction, scaledFloor_add_step hp]
    push_cast
    ring

theorem periodic_apply_reduction {β : Type} {p D : ℕ} {f : ℝ → β} (hf : Function.Periodic f (1 / (p : ℝ) ^ D)) (a : ℝ) :
    f (periodicReduction p D a) = f a := hf.sub_int_mul_eq _

end AuxiliaryTheory.CoordinateModels.PeriodicFunctionalCalculus
