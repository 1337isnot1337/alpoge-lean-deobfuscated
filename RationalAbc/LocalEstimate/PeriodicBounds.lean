import RationalAbc.LocalEstimate.PeriodicSteps
import RationalAbc.LocalEstimate.StepErrors

/-!
# Uniform control of periodic spectral tests

Archive P.M44548. At resolution D, each test f with CountableFibers and
period 1/p^D must move the steps of y by at most c/p^D under spectral
evaluation at N. For p = 0 and D > 0 both quotients are zero in Lean.

For square-integrable coordinates the generating-ring argument extends
the estimate from products of tests to separately periodic tests with
CountableFibers. With p ≠ 0 the floor addition calculation compares the
torus of a sum with the product of the two tori. In the refinement proof
SquareIntegrableCoordinate.mul scales one coordinate by a real constant.

In prime characteristic p, i < p^k gives i/p^(D+k) ≤ 1/p^D and hence c = 1.
Uniform control uses one constant and starting resolution for all indices.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
namespace LinearSystems.Coordinates
open scoped RationalAbcReading.Lifts.MetricCone
open GaussianGrid PeriodTests OppositePair RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
variable {K : Type} [Field K] {M M' : ValuedSpace.{0} K} {X : Type} [MeasurableSpace X]

def HasGridPeriod {β : Type} (p D : ℕ) (f : ℝ → β) : Prop := ∀ a, f (a + 1 / (p : ℝ) ^ D) = f a

private theorem HasGridPeriod.apply_remainder {β : Type} {p D : ℕ} {f : ℝ → β} (hf : HasGridPeriod p D f) (a : ℝ) : f (periodRemainder p D a) = f a :=
  periodic_apply_remainder hf a

def OppositePair.PeriodicBound (N : OppositePair M) (p D : ℕ) (c : ℝ) (y : M.UnitFiltration) : Prop :=
  ∀ f : ℝ → K, CountableFibers f → HasGridPeriod p D f → MapsSteps (N.spectralEval f) y y (c / (p : ℝ) ^ D)

namespace OppositePair.PeriodicBound
variable {N N' : OppositePair M} {p D : ℕ} {c c' : ℝ} {y y' : M.UnitFiltration}
theorem of_cancels (h : N.CancelsOnSteps y) : N.PeriodicBound p D 0 y := fun f _ _ => by
  rw [zero_div]
  exact MapsSteps.of_stable fun a => spectralEval_stable (h a) f
theorem mono (h : N.PeriodicBound p D c y) (hc : c ≤ c') : N.PeriodicBound p D c' y :=
  fun f hf hp => (h f hf hp).mono (div_le_div_of_nonneg_right hc (by positivity))
theorem swap (h : N.PeriodicBound p D c y) : N.swap.PeriodicBound p D c y := fun f hf hp => by
  rw [swap_spectralEval]
  refine h _ (hf.comp measurable_neg) fun a => ?_
  rw [← hp (-(a + _)), neg_add, neg_add_cancel_right]
theorem box (h : N.PeriodicBound p D c y) (h' : N.PeriodicBound p D c' y') : N.PeriodicBound p D (c + c') (y ⊞₂ y') := fun f hf hp => by
  rw [add_div]
  exact (h f hf hp).box (h' f hf hp)
theorem of_stepError (h : N.PeriodicBound p D c y) (h' : StepError y y' (c' / (p : ℝ) ^ D)) : N.PeriodicBound p D (c + 2 * c') y' := fun f hf hp =>
  (((h f hf hp).of_source_stepError h'.symm).of_target_stepError h').mono (le_of_eq (by ring))
theorem unitAction (h : N.PeriodicBound p D c y) {u : (SpectralOperator M)ˣ} (hu : N.CommutesWith u.1) : N.PeriodicBound p D c (unitAction u • y) :=
  fun f hf hp => (h f hf hp).conj (hu f)
theorem map_iff {Φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel} (h : ValuedSpace.PreservesLength Φ) : (N.map h).PeriodicBound p D c (mapHalf h y) ↔ N.PeriodicBound p D c y := by
  simp only [OppositePair.PeriodicBound, ← map_spectralEval, SlotTransport.map_steps]
theorem remove_shift (hy : N'.CancelsOnSteps y) (h₁ : N'.CancelsOnSteps N.up) (h₂ : N'.CancelsOnSteps N.down) (h : N.PeriodicBound p D c (y ⊞₂ N'.up)) :
    N.PeriodicBound p D c y :=
  fun f hf hp => (h f hf hp).remove_shift N'.opposite hy hy (commutesWith_iff_stable_steps.1 (commutesWith_spectralEval h₁ h₂ f)).2
end OppositePair.PeriodicBound

section Cell
variable {C : MeasureLattice X (M.Sub Unit)} {h₁ h₂ : X → ℝ} (H₁ : SquareIntegrableCoordinate C h₁) (H₂ : SquareIntegrableCoordinate C h₂) {p D : ℕ} {c c' : ℝ} {y : M.UnitFiltration}
include H₁ H₂ in
theorem SquareIntegrableCoordinate.add : SquareIntegrableCoordinate C (h₁ + h₂) := ⟨H₁.measurable.add H₂.measurable, H₁.mem.add H₂.mem⟩
include H₁ in
theorem SquareIntegrableCoordinate.mul (a : ℝ) : SquareIntegrableCoordinate C fun x => a * h₁ x := ⟨H₁.measurable.const_mul a, H₁.mem.const_mul a⟩
theorem mapsSteps_of_separately_periodic (F₁ : (coordinatePair H₁).PeriodicBound p D c y) (F₂ : (coordinatePair H₂).PeriodicBound p D c' y) {φ : ℝ × ℝ → K} (hφ : CountableFibers φ)
    (p₁ : ∀ b, HasGridPeriod p D fun a => φ (a, b)) (p₂ : ∀ a, HasGridPeriod p D fun b => φ (a, b)) :
    MapsSteps (cellEval C fun x => φ (h₁ x, h₂ x)) y y ((c + c') / (p : ℝ) ^ D) := by
  let S : Set (X → K) := {u | ∃ f g : ℝ → K, (CountableFibers f ∧ HasGridPeriod p D f) ∧ (CountableFibers g ∧ HasGridPeriod p D g) ∧ u = f ∘ h₁ * g ∘ h₂}
  have one : CountableFibers (1 : ℝ → K) ∧ HasGridPeriod p D (1 : ℝ → K) := ⟨.const 1, fun _ => rfl⟩
  have mul : ∀ {f g : ℝ → K}, CountableFibers f ∧ HasGridPeriod p D f → CountableFibers g ∧ HasGridPeriod p D g → CountableFibers (f * g) ∧ HasGridPeriod p D (f * g) :=
    fun hf hg => ⟨hf.1.map₂ hg.1 (· * ·), fun a => congrArg₂ (· * ·) (hf.2 a) (hg.2 a)⟩
  have ind : ∀ T : Set ℝ, MeasurableSet T →
      CountableFibers (T.indicator (1 : ℝ → K) ∘ periodRemainder p D) ∧ HasGridPeriod p D (T.indicator (1 : ℝ → K) ∘ periodRemainder p D) :=
    fun T hT => ⟨(CountableFibers.indicator_one hT).comp (measurable_periodRemainder p D),
      fun a => congrArg (T.indicator 1) (periodic_periodRemainder p D a)⟩
  have e : (fun x => φ (h₁ x, h₂ x)) = φ ∘ fun x => (periodRemainder p D (h₁ x), periodRemainder p D (h₂ x)) :=
    funext fun x => (((p₁ _).apply_remainder _).trans ((p₂ _).apply_remainder _)).symm
  rw [e]
  refine mapsSteps_comp_measurable (S := S) ⟨1, 1, one, one, (mul_one _).symm⟩ ?_ ?_ ?_ ?_ hφ
  · rintro _ ⟨f, g, hf, hg, rfl⟩ _ ⟨f', g', hf', hg', rfl⟩
    exact ⟨f * f', g * g', mul hf hf', mul hg hg', mul_mul_mul_comm _ _ _ _⟩
  · rintro _ ⟨f, g, hf, hg, rfl⟩
    exact (hf.1.comp H₁.measurable).map₂ (hg.1.comp H₂.measurable) (· * ·)
  · rintro _ ⟨f, g, hf, hg, rfl⟩
    rw [cellEval_mul (hf.1.comp H₁.measurable) (hg.1.comp H₂.measurable), ← spectralEval_coordinatePair H₁ hf.1, ← spectralEval_coordinatePair H₂ hg.1, add_div]
    exact (F₁ f hf.1 hf.2).mul (F₂ g hg.1 hg.2)
  · refine Measurable.prodMk (m := .generateFrom (indicatorSets S)) (measurable_of_indicator_mem fun T hT => ?_)
      (measurable_of_indicator_mem fun T hT => ?_)
    · exact ⟨_, 1, ind T hT, one, (mul_one _).symm⟩
    · exact ⟨1, _, one, ind T hT, (one_mul _).symm⟩
theorem periodicBound_add (F₁ : (coordinatePair H₁).PeriodicBound p D c y) (F₂ : (coordinatePair H₂).PeriodicBound p D c' y) : (coordinatePair (H₁.add H₂)).PeriodicBound p D (c + c') y := by
  intro f hf hp
  rw [spectralEval_coordinatePair _ hf]
  have hφ : CountableFibers fun q : ℝ × ℝ => f (q.1 + q.2) := hf.comp (measurable_fst.add measurable_snd)
  have p₁ : ∀ b, HasGridPeriod p D fun a => f (a + b) := fun b a => by
    simp only
    rw [add_right_comm, hp]
  have p₂ : ∀ a, HasGridPeriod p D fun b => f (a + b) := fun a b => by
    simp only
    rw [← add_assoc, hp]
  have h := mapsSteps_of_separately_periodic H₁ H₂ F₁ F₂ hφ p₁ p₂
  exact h
theorem torus_add_stepError (hp : p ≠ 0) (F₁ : (coordinatePair H₁).PeriodicBound p D c y) (F₂ : (coordinatePair H₂).PeriodicBound p D c' y) (t : Kˣ) :
    StepError (unitAction ((coordinatePair (H₁.add H₂)).torus p D t) • y) (unitAction ((coordinatePair H₁).torus p D t * (coordinatePair H₂).torus p D t) • y)
      ((c + c') / (p : ℝ) ^ D) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero D (by exact_mod_cast hp)
  let ψ : ℝ × ℝ → Kˣ := fun q => t ^ (floorIndex p D (q.1 + q.2) - floorIndex p D q.1 - floorIndex p D q.2)
  have hψ : CountableFibers ψ := (CountableFibers.of_int ((((measurable_floorIndex p D).comp measurable_add).sub
    ((measurable_floorIndex p D).comp measurable_fst)).sub ((measurable_floorIndex p D).comp measurable_snd))).map (t ^ ·)
  have p₁ : ∀ b, HasGridPeriod p D fun a => ψ (a, b) := fun b a => by
    simp only [ψ]
    rw [add_right_comm, floorIndex_add_period hq, floorIndex_add_period hq, add_sub_add_right_eq_sub]
  have p₂ : ∀ a, HasGridPeriod p D fun b => ψ (a, b) := fun a b => by
    simp only [ψ]
    rw [← add_assoc, floorIndex_add_period hq, floorIndex_add_period hq, sub_right_comm, add_sub_add_right_eq_sub, sub_right_comm]
  have sh := fun g : Kˣ → K => mapsSteps_of_separately_periodic H₁ H₂ F₁ F₂ (hψ.map g) (fun b a => congrArg g (p₁ b a))
    fun a b => congrArg g (p₂ a b)
  have hψ' : CountableFibers fun x => ψ (h₁ x, h₂ x) := hψ.comp (H₁.measurable.prodMk H₂.measurable)
  have tor : CountableFibers fun a => (t : K) ^ floorIndex p D a := (countable_floorIndex p D).map ((t : K) ^ ·)
  set T := (coordinatePair H₁).torus p D t * (coordinatePair H₂).torus p D t with hT
  obtain ⟨u, hu⟩ : ∃ u, (coordinatePair (H₁.add H₂)).torus p D t = T * u := ⟨_, (mul_inv_cancel_left T _).symm⟩
  have hu' : u.1 = cellEval C fun x => ψ (h₁ x, h₂ x) := by
    rw [← T.mul_right_inj, ← Units.val_mul, ← hu, hT, Units.val_mul]
    simp only [OppositePair.torus_val]
    rw [spectralEval_coordinatePair _ tor, spectralEval_coordinatePair _ tor, spectralEval_coordinatePair _ tor, ← cellEval_mul (tor.comp H₁.measurable) (tor.comp H₂.measurable),
      ← cellEval_mul (by exact (tor.comp H₁.measurable).map₂ (tor.comp H₂.measurable) (· * ·)) (hψ'.map Units.val)]
    congr 1
    funext x
    simp only [ψ, Pi.mul_apply, Pi.add_apply, Function.comp_apply, Units.val_zpow_eq_zpow_val,
      ← zpow_add₀ t.ne_zero]
    congr 1
    ring
  rw [hu, map_mul, mul_smul]
  refine StepError.smul _ (stepError_unitAction_iff.2 ?_)
  rw [inverse_cellEval_units hψ' hu', hu']
  exact ⟨sh Units.val, sh fun s => ((s⁻¹ : Kˣ) : K)⟩
theorem periodicBound_refine (hp : p ≠ 0) (e : ℕ) (F : (coordinatePair (H₁.mul ((p : ℝ) ^ e))).PeriodicBound p D c y) :
    (coordinatePair H₁).PeriodicBound p (D + e) (c * (p : ℝ) ^ e) y := by
  intro f hf hper
  have hq : (p : ℝ) ^ e ≠ 0 := pow_ne_zero e (by exact_mod_cast hp)
  have hg : CountableFibers (f ∘ fun b => b / (p : ℝ) ^ e) := hf.comp (measurable_id.div_const _)
  have h := F _ hg fun b => by
    rw [Function.comp_apply, add_div, div_div, ← pow_add]
    exact hper _
  have e₁ : (f ∘ fun b => b / (p : ℝ) ^ e) ∘ (fun x => (p : ℝ) ^ e * h₁ x) = f ∘ h₁ :=
    funext fun x => congrArg f (mul_div_cancel_left₀ _ hq)
  rw [spectralEval_coordinatePair _ hg, e₁] at h
  rw [spectralEval_coordinatePair _ hf, pow_add, mul_div_mul_right _ _ hq]
  exact h
end Cell

theorem periodicBound_of_binomial (p : ℕ) [Fact p.Prime] [CharP K p] {N : OppositePair M} {y : M.UnitFiltration}
    (h : ∀ j i : ℕ, MapsSteps (N.spectralEval fun a => chooseWeight K (-1) (-1) i (floorIndex p j a)) y y (i / (p : ℝ) ^ j)) (D : ℕ) :
    N.PeriodicBound p D 1 y := by
  intro f hf hper
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have simp : ∀ (j : ℕ) (g : ℤ → K), CountableFibers (g ∘ floorIndex p j) := fun j g => (countable_floorIndex p j).map g
  rw [show f = f ∘ periodRemainder p D from funext fun a => (hper.apply_remainder a).symm]
  refine mapsSteps_comp_measurable (S := periodicSteps K p D) ⟨0, 1, fun _ => rfl, rfl⟩ (periodicSteps_mul (by omega) D) ?_ ?_
    (measurable_remainder_of_steps hp D) hf
  · rintro _ ⟨k, g, -, rfl⟩
    exact simp _ g
  rintro _ ⟨k, g, hg, rfl⟩
  let S : Set (ℝ → K) := {u | ∃ i < p ^ k, u = chooseWeight K (-1) (-1) i ∘ floorIndex p (D + k)}
  refine (mapsSteps_of_span (S := S) ?_ ?_ ?_).2
  · rintro _ ⟨i, -, rfl⟩
    exact simp _ _
  · rintro _ ⟨i, hi, rfl⟩
    refine (h (D + k) i).mono ?_
    have hi' : (i : ℝ) ≤ (p : ℝ) ^ k := by exact_mod_cast hi.le
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add, mul_comm]
    gcongr
  · obtain ⟨co, hexpand⟩ := expand_periodic_binomial p k hg
    have e : g ∘ floorIndex p (D + k) = ∑ i ∈ Finset.range (p ^ k), co i • chooseWeight K (-1) (-1) i ∘ floorIndex p (D + k) :=
      funext fun a => by simp [hexpand]
    rw [e]
    exact Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_range.1 hi, rfl⟩)

def UniformPeriodicBound (N : OppositePair M) (p : ℕ) {ι : Type} (y : ℕ → ι → M.UnitFiltration) : Prop := ∃ c : ℝ, ∀ᶠ D in atTop, ∀ i, N.PeriodicBound p D c (y D i)
namespace UniformPeriodicBound
variable {N N' : OppositePair M} {p : ℕ} {ι ι' : Type} {y y' : ℕ → ι → M.UnitFiltration}
theorem of_cancels (h : ∀ D i, N.CancelsOnSteps (y D i)) : UniformPeriodicBound N p y :=
  ⟨0, .of_forall fun D i => .of_cancels (h D i)⟩
theorem swap (h : UniformPeriodicBound N p y) : UniformPeriodicBound N.swap p y := h.imp fun _ hc => hc.mono fun _ hD i => (hD i).swap
theorem box (h : UniformPeriodicBound N p y) (h' : UniformPeriodicBound N p y') : UniformPeriodicBound N p fun D i => y D i ⊞₂ y' D i := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', (hc.and hc').mono fun _ hD i => (hD.1 i).box (hD.2 i)⟩
theorem of_uniformStepError (h : UniformPeriodicBound N p y) (h' : UniformStepError p y y') : UniformPeriodicBound N p y' := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + 2 * c', (hc.and hc').mono fun _ hD i => (hD.1 i).of_stepError (hD.2 i)⟩
theorem unitAction (h : UniformPeriodicBound N p y) {u : ℕ → ι → (SpectralOperator M)ˣ} (hu : ∀ D i, N.CommutesWith (u D i).1) :
    UniformPeriodicBound N p fun D i => unitAction (u D i) • y D i :=
  h.imp fun _ hc => hc.mono fun D hD i => (hD i).unitAction (hu D i)
theorem comp (h : UniformPeriodicBound N p y) (f : ℕ → ι' → ι) : UniformPeriodicBound N p fun D i => y D (f D i) :=
  h.imp fun _ hc => hc.mono fun D hD i => hD (f D i)
theorem of_finite_partition {J : Type} [Finite J] (f : ι → J) (h : ∀ j, UniformPeriodicBound N p fun D (i : {i // f i = j}) => y D i) :
    UniformPeriodicBound N p y := by
  choose c hc using h
  obtain ⟨b, hb⟩ := (Set.finite_range c).bddAbove
  exact ⟨b, (eventually_all.2 hc).mono fun D hD i => (hD (f i) ⟨i, rfl⟩).mono (hb ⟨_, rfl⟩)⟩
end UniformPeriodicBound

end LinearSystems.Coordinates
end RationalAbcReading.LocalGeometry
end
