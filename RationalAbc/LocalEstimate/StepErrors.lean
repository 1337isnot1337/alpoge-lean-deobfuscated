import RationalAbc.LocalEstimate.SpectralTransport
import RationalAbc.LocalEstimate.ValuedActions

/-!
# Comparing filtrations by moving the threshold

Archive P.M94311. The two inclusions in `StepError x y c` compare
every upper step of one filtration to the other at a threshold
lowered by c. Consecutive comparisons add their shifts. The same
rule holds for two factors of a box sum. Adding the opposite of a
common summand lets us remove it when the two cancellation laws hold.

`UniformStepError` requires one real constant C and a starting
resolution beyond which the shifts C / p^D suffice for all indices.
This definition accepts any natural p. For p ≥ 2 the shifts tend to
zero. To combine finitely many families, bound their constants and
take the largest starting resolution.

For an invertible operator, stepError_unitAction_iff yields the two
MapsSteps inequalities bundled by MovesSteps, one for the operator and
one for its inverse. In MapsSteps.remove_shift we also need the operator
to preserve every step of the opposite of the summand being removed.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open RationalAbcReading.Lifts
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
namespace LinearSystems.Coordinates.GaussianGrid
open MetricCone

section Lattice
variable {L : Type*} [CompleteValuedLattice L]

def StepError (x y : LatticeFiltration L) (c : ℝ) : Prop := (∀ a, x.step a ≤ y.step (a - c)) ∧ ∀ a, y.step a ≤ x.step (a - c)

@[simp] theorem valuePreservingAutos.step_smul (e : valuePreservingAutos L) (x : LatticeFiltration L) (a : ℝ) : (e • x).step a = e.1 (x.step a) := rfl
theorem valuePreservingAutos.smul_box (e : valuePreservingAutos L) (x y : LatticeFiltration L) : e • (x ⊞₂ y) = e • x ⊞₂ e • y :=
  LatticeFiltration.mapPreserving_box ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top e.1.map_inf x y
theorem valuePreservingAutos.coneInner_smul_pair (e : valuePreservingAutos L) (x y : LatticeFiltration L) : coneInner (e • x) (e • y) = coneInner x y :=
  LatticeFiltration.coneInner_mapPreserving ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top e.1.map_inf x y
theorem valuePreservingAutos.smul_indicator (e : valuePreservingAutos L) (S : L) : e • LatticeFiltration.indicatorFiltration S = LatticeFiltration.indicatorFiltration (e.1 S) :=
  LatticeFiltration.map_indicator ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top S
theorem valuePreservingAutos.cancelsOnSteps_smul (e : valuePreservingAutos L) {x x' y : LatticeFiltration L} (h : LatticeFiltration.CancelsOnSteps x x' y) :
    LatticeFiltration.CancelsOnSteps (e • x) (e • x') (e • y) := fun a => by
  have cancel := h a
  rwa [LatticeFiltration.CancelsOnIndicator, ← coneInner_smul_pair e, ← coneInner_smul_pair e (LatticeFiltration.indicatorFiltration _) x', smul_indicator] at cancel

namespace StepError
variable {x y z x' y' : LatticeFiltration L} {c c' : ℝ}
theorem refl (x : LatticeFiltration L) (hc : 0 ≤ c) : StepError x x c :=
  ⟨fun _ => x.anti (sub_le_self _ hc), fun _ => x.anti (sub_le_self _ hc)⟩
theorem symm (h : StepError x y c) : StepError y x c := ⟨h.2, h.1⟩
theorem trans (h : StepError x y c) (h' : StepError y z c') : StepError x z (c + c') :=
  ⟨fun a => (h.1 a).trans ((h'.1 _).trans_eq (by rw [sub_sub])),
    fun a => (h'.2 a).trans ((h.2 _).trans_eq (by rw [sub_sub, add_comm]))⟩
theorem mono (h : StepError x y c) (hc : c ≤ c') : StepError x y c' :=
  ⟨fun a => (h.1 a).trans (y.anti (sub_le_sub_left hc a)), fun a => (h.2 a).trans (x.anti (sub_le_sub_left hc a))⟩
theorem smul (e : valuePreservingAutos L) (h : StepError x y c) : StepError (e • x) (e • y) c :=
  ⟨fun a => e.1.monotone (h.1 a), fun a => e.1.monotone (h.2 a)⟩
theorem box (h : StepError x y c) (h' : StepError x' y' c') : StepError (x ⊞₂ x') (y ⊞₂ y') (c + c') :=
  ⟨map_box_step_le monotone_id (fun _ => rfl) h.1 h'.1, map_box_step_le monotone_id (fun _ => rfl) h.2 h'.2⟩
theorem remove_shift {z' : LatticeFiltration L} (hz : LatticeFiltration.IsOpposite z z') (hx : LatticeFiltration.CancelsOnSteps z z' x) (hy : LatticeFiltration.CancelsOnSteps z z' y)
    (h : StepError (x ⊞₂ z) (y ⊞₂ z) c) : StepError x y c := by
  have sum := h.box (refl z' le_rfl)
  rwa [hz.undo_shift hx, hz.undo_shift hy, add_zero] at sum
end StepError

def UniformStepError (p : ℕ) {ι : Type} (x y : ℕ → ι → LatticeFiltration L) : Prop :=
  ∃ c : ℝ, ∀ᶠ D in atTop, ∀ i, StepError (x D i) (y D i) (c / (p : ℝ) ^ D)

namespace UniformStepError
variable {p : ℕ} {ι ι' : Type} {x y z x' y' : ℕ → ι → LatticeFiltration L}
theorem refl (x : ℕ → ι → LatticeFiltration L) : UniformStepError p x x :=
  ⟨0, .of_forall fun D i => StepError.refl (x D i) (zero_div _).ge⟩
theorem of_eq (h : ∀ D i, x D i = y D i) : UniformStepError p x y := by
  obtain rfl : x = y := funext₂ h
  exact refl x
theorem symm (h : UniformStepError p x y) : UniformStepError p y x := h.imp fun _ hc => hc.mono fun _ hD i => (hD i).symm
theorem trans (h : UniformStepError p x y) (h' : UniformStepError p y z) : UniformStepError p x z := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD' i
  exact add_div c c' _ ▸ (hD i).trans (hD' i)
theorem smul (e : ℕ → ι → valuePreservingAutos L) (h : UniformStepError p x y) : UniformStepError p (fun D i => e D i • x D i) fun D i => e D i • y D i :=
  h.imp fun _ hc => hc.mono fun D hD i => (hD i).smul (e D i)
theorem box (h : UniformStepError p x y) (h' : UniformStepError p x' y') :
    UniformStepError p (fun D i => x D i ⊞₂ x' D i) fun D i => y D i ⊞₂ y' D i := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD' i
  exact add_div c c' _ ▸ (hD i).box (hD' i)
theorem comp (h : UniformStepError p x y) (f : ℕ → ι' → ι) : UniformStepError p (fun D i => x D (f D i)) fun D i => y D (f D i) :=
  h.imp fun _ hc => hc.mono fun D hD i => hD (f D i)
/-- The indexing set can be infinite. Only the set of labels has to be finite. -/
theorem of_finite_partition {J : Type} [Finite J] (f : ι → J)
    (h : ∀ j, UniformStepError p (fun D (i : {i // f i = j}) => x D i) fun D i => y D i) : UniformStepError p x y := by
  choose c hc using h
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨C, (eventually_all.2 hc).mono fun D hD i => (hD (f i) ⟨i, rfl⟩).mono ?_⟩
  exact div_le_div_of_nonneg_right (hC (Set.mem_range_self _)) (by positivity)
theorem remove_shift {z z' : LatticeFiltration L} (hz : LatticeFiltration.IsOpposite z z') (hx : ∀ D i, LatticeFiltration.CancelsOnSteps z z' (x D i))
    (hy : ∀ D i, LatticeFiltration.CancelsOnSteps z z' (y D i)) (h : UniformStepError p (fun D i => x D i ⊞₂ z) fun D i => y D i ⊞₂ z) : UniformStepError p x y :=
  h.imp fun _ hc => hc.mono fun D hD i => (hD i).remove_shift hz (hx D i) (hy D i)
end UniformStepError
end Lattice

variable {K : Type} [Field K] {M M' : ValuedSpace.{0} K}

theorem step_unitAction (u : (SpectralOperator M)ˣ) (x : M.UnitFiltration) (a : ℝ) : (unitAction u • x).step a = (x.step a).mapEnd u.1 := rfl

section LengthAction
variable {G : Type} [Group G] (b : ValuedSpace.LengthAction G M)
theorem inverse_app_unit (g : G) (S : M.Sub Unit) : (b.hom g⁻¹).app Unit ((b.hom g).app Unit S) = S := by
  rw [← b.mul, inv_mul_cancel, b.one]
def lengthActionHom : G →* valuePreservingAutos (M.Sub Unit) where
  toFun g := ⟨{ toFun := (b.hom g).app Unit, invFun := (b.hom g⁻¹).app Unit
                left_inv := inverse_app_unit b g, right_inv := fun S => by rw [← b.mul, mul_inv_cancel, b.one]
                map_rel_iff' := (b.preservesLength g).app_le_iff }, b.length g Unit⟩
  map_one' := Subtype.ext (OrderIso.ext (funext (b.one Unit)))
  map_mul' g h := Subtype.ext (OrderIso.ext (funext (b.mul g h Unit)))
end LengthAction

theorem step_mapHalf {Φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel} (h : ValuedSpace.PreservesLength Φ) (x : M.UnitFiltration) (a : ℝ) :
    (mapHalf h x).step a = Φ.app Unit (x.step a) := rfl
theorem mapHalf_unitAction {Φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel} (h : ValuedSpace.PreservesLength Φ) (u : (SpectralOperator M)ˣ) (x : M.UnitFiltration) :
    mapHalf h (unitAction u • x) = unitAction (Units.map (SlotTransport.operators Φ).toMonoidHom u) • mapHalf h x :=
  LatticeFiltration.ext (funext fun a => app_mapEnd Φ u.1 (x.step a))
theorem stepError_mapHalf_iff {Φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel} (h : ValuedSpace.PreservesLength Φ) {x y : M.UnitFiltration} {c : ℝ} :
    StepError (mapHalf h x) (mapHalf h y) c ↔ StepError x y c :=
  and_congr (forall_congr' fun _ => h.app_le_iff) (forall_congr' fun _ => h.app_le_iff)
theorem lengthActionHom_mul_unitAction {G : Type} [Group G] (b : ValuedSpace.LengthAction G M) (g : G) (u : (SpectralOperator M)ˣ) :
    lengthActionHom b g * unitAction u = unitAction (Units.map (SlotTransport.operators (b.hom g)).toMonoidHom u) * lengthActionHom b g :=
  Subtype.ext (OrderIso.ext (funext (app_mapEnd (b.hom g) u.1)))

namespace MapsSteps
variable {φ ψ : SpectralOperator M} {x y z x' y' : M.UnitFiltration} {c c' : ℝ}
theorem zero : MapsSteps 0 x y c := fun _ => (SubmoduleModel.Sub.mapEnd_zero _).trans_le bot_le
theorem add (h : MapsSteps φ x y c) (h' : MapsSteps ψ x y c) : MapsSteps (φ + ψ) x y c :=
  fun a => (SubmoduleModel.Sub.mapEnd_add_le φ ψ _).trans (sup_le (h a) (h' a))
theorem smul (a : K) (h : MapsSteps φ x y c) : MapsSteps (a • φ) x y c :=
  fun t => (SubmoduleModel.Sub.mapEnd_smul_le a φ _).trans (h t)
theorem of_source_stepError (h : MapsSteps φ y z c) (h' : StepError x y c') : MapsSteps φ x z (c + c') := fun a => by
  rw [add_comm, ← sub_sub]
  exact (SubmoduleModel.Sub.mapEnd_mono φ (h'.1 a)).trans (h _)
theorem of_target_stepError (h : MapsSteps φ x y c) (h' : StepError y z c') : MapsSteps φ x z (c + c') := fun a => by
  rw [← sub_sub]
  exact (h a).trans (h'.1 _)
theorem unitAction_source (u : (SpectralOperator M)ˣ) : MapsSteps φ (unitAction u • x) y c ↔ MapsSteps (φ * u.1) x y c :=
  forall_congr' fun a => by rw [step_unitAction, SubmoduleModel.Sub.mapEnd_mul]
theorem unitAction_target (u : (SpectralOperator M)ˣ) : MapsSteps φ x (unitAction u • y) c ↔ MapsSteps (u⁻¹.1 * φ) x y c :=
  forall_congr' fun a => by
    rw [SubmoduleModel.Sub.mapEnd_mul]
    exact (unitAction u).1.symm_apply_le.symm
theorem conj (h : MapsSteps φ x y c) {u : (SpectralOperator M)ˣ} (hu : Commute φ u.1) :
    MapsSteps φ (unitAction u • x) (unitAction u • y) c := by
  rwa [unitAction_source, unitAction_target, hu.eq, Units.inv_mul_cancel_left]
theorem remove_shift {z' : M.UnitFiltration} (hz : LatticeFiltration.IsOpposite z z') (hx : LatticeFiltration.CancelsOnSteps z z' x) (hy : LatticeFiltration.CancelsOnSteps z z' y)
    (hφ : ∀ a, Stabilizes φ (z'.step a)) (h : MapsSteps φ (x ⊞₂ z) (y ⊞₂ z) c) : MapsSteps φ x y c := by
  have sum := h.box (of_stable hφ)
  rwa [hz.undo_shift hx, hz.undo_shift hy, add_zero] at sum
end MapsSteps
/-- Split the two directions using the inverse order isomorphism. -/
theorem stepError_unitAction_iff {u : (SpectralOperator M)ˣ} {x y : M.UnitFiltration} {c : ℝ} :
    StepError (unitAction u • x) y c ↔ MapsSteps u.1 x y c ∧ MapsSteps u⁻¹.1 y x c :=
  and_congr Iff.rfl (forall_congr' fun _ => (unitAction u).1.symm_apply_le.symm)

end LinearSystems.Coordinates.GaussianGrid
end RationalAbcReading.LocalGeometry
end
