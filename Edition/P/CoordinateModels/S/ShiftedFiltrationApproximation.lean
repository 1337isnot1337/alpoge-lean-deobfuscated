/- Reading edition
A bound EndoShift φ x y c sends step a of x into step a − c of y. Show how these
bounds compose and transport across dimension-preserving maps. Cancel a common
box summand in ControlledApprox and EndoShift using its opposite and
CancelsOnSteps. For EndoShift the map must also stabilize the opposite steps.
-/

module

public import P.PrimeCoordinates.I.IntegerGradingsAndOppositeFiltrations
public import P.Auxiliary.O.OppositeFiltrationComplements
public import P.Filtrations.O.OppositeFiltrationSumCompatibility

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates

section Lattice
variable {L : Type*} [CompleteValuedLattice L]

def ControlledApprox (x y : Filtration2 L) (c : ℝ) : Prop := (∀ a, x.step a ≤ y.step (a - c)) ∧ ∀ a, y.step a ≤ x.step (a - c)

def ValPreservingAut (L : Type*) [CompleteValuedLattice L] : Subgroup (L ≃o L) where
  carrier := {e | ∀ a, val (e a) = val a}
  mul_mem' {e f} he hf a := (he _).trans (hf a)
  one_mem' _ := rfl
  inv_mem' {e} he a := by rw [← he (e⁻¹ a)]; exact congrArg val (e.apply_symm_apply a)

instance : MulAction (ValPreservingAut L) (Filtration2 L) where
  smul e x := Filtration2.map2 ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem ValPreservingAut.smul_step (e : ValPreservingAut L) (x : Filtration2 L) (a : ℝ) : (e • x).step a = e.1 (x.step a) := rfl
theorem ValPreservingAut.smul_box (e : ValPreservingAut L) (x y : Filtration2 L) : e • (x ⊞₂ y) = e • x ⊞₂ e • y :=
  Filtration2.map_box ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top e.1.map_inf x y
theorem ValPreservingAut.inner_smul_smul (e : ValPreservingAut L) (x y : Filtration2 L) : pairing2 (e • x) (e • y) = pairing2 x y :=
  Filtration2.inner_map ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top e.1.map_inf x y
theorem ValPreservingAut.smul_indicator (e : ValPreservingAut L) (S : L) : e • Filtration2.indicator2 S = Filtration2.indicator2 (e.1 S) :=
  Filtration2.map_indicator ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top S
theorem ValPreservingAut.smul_cancelsOnSteps (e : ValPreservingAut L) {x x' y : Filtration2 L} (h : Filtration2.CancelsOnSteps x x' y) :
    Filtration2.CancelsOnSteps (e • x) (e • x') (e • y) := fun a => by
  have hAtA := h a
  rwa [Filtration2.IsCellSplit, ← inner_smul_smul e, ← inner_smul_smul e (Filtration2.indicator2 _) x', smul_indicator] at hAtA

theorem box_step_le {f : L → L} (mono : Monotone f) (sup : ∀ A : ℝ → L, f (⨆ a, A a) = ⨆ a, f (A a))
    {x y x' y' : Filtration2 L} {c c' : ℝ} (h : ∀ a, f (x.step a) ≤ y.step (a - c))
    (h' : ∀ a, f (x'.step a) ≤ y'.step (a - c')) (a : ℝ) :
    f ((x ⊞₂ x').step a) ≤ (y ⊞₂ y').step (a - (c + c')) := by
  rw [Filtration2.box_step_eq_iInf_iSup_inf, Filtration2.box_step_eq_iInf_iSup_inf]
  refine le_iInf₂ fun b hb => ?_
  have lt : b + (c + c') ∈ Set.Iio a := lt_sub_iff_add_lt.1 hb
  refine (mono (iInf₂_le (b + (c + c')) lt)).trans ?_
  rw [sup]
  refine iSup_le fun t => le_iSup_of_le (t - c) ((mono.map_inf_le _ _).trans (inf_le_inf (h t) ?_))
  exact (h' _).trans_eq (congrArg y'.step (by ring))

namespace ControlledApprox
variable {x y z x' y' : Filtration2 L} {c c' : ℝ}
theorem refl2 (x : Filtration2 L) (hc : 0 ≤ c) : ControlledApprox x x c :=
  ⟨fun _ => x.anti (sub_le_self _ hc), fun _ => x.anti (sub_le_self _ hc)⟩
theorem symm (h : ControlledApprox x y c) : ControlledApprox y x c := ⟨h.2, h.1⟩
theorem trans (h : ControlledApprox x y c) (h' : ControlledApprox y z c') : ControlledApprox x z (c + c') :=
  ⟨fun a => (h.1 a).trans ((h'.1 _).trans_eq (by rw [sub_sub])),
    fun a => (h'.2 a).trans ((h.2 _).trans_eq (by rw [sub_sub, add_comm]))⟩
theorem mono (h : ControlledApprox x y c) (hc : c ≤ c') : ControlledApprox x y c' :=
  ⟨fun a => (h.1 a).trans (y.anti (sub_le_sub_left hc a)), fun a => (h.2 a).trans (x.anti (sub_le_sub_left hc a))⟩
theorem smul (e : ValPreservingAut L) (h : ControlledApprox x y c) : ControlledApprox (e • x) (e • y) c :=
  ⟨fun a => e.1.monotone (h.1 a), fun a => e.1.monotone (h.2 a)⟩
theorem box (h : ControlledApprox x y c) (h' : ControlledApprox x' y' c') : ControlledApprox (x ⊞₂ x') (y ⊞₂ y') (c + c') :=
  ⟨box_step_le monotone_id (fun _ => rfl) h.1 h'.1, box_step_le monotone_id (fun _ => rfl) h.2 h'.2⟩
theorem cancel_box_right {z' : Filtration2 L} (hz : Filtration2.IsOpposite z z') (hx : Filtration2.CancelsOnSteps z z' x) (hy : Filtration2.CancelsOnSteps z z' y)
    (h : ControlledApprox (x ⊞₂ z) (y ⊞₂ z) c) : ControlledApprox x y c := by
  have sum := h.box (refl2 z' le_rfl)
  rwa [hz.box_opposite_cancel hx, hz.box_opposite_cancel hy, add_zero] at sum
end ControlledApprox

def UniformGeometricApprox (p : ℕ) {ι : Type} (x y : ℕ → ι → Filtration2 L) : Prop :=
  ∃ c : ℝ, ∀ᶠ D in atTop, ∀ i, ControlledApprox (x D i) (y D i) (c / (p : ℝ) ^ D)

namespace UniformGeometricApprox
variable {p : ℕ} {ι ι' : Type} {x y z x' y' : ℕ → ι → Filtration2 L}
theorem refl2 (x : ℕ → ι → Filtration2 L) : UniformGeometricApprox p x x :=
  ⟨0, .of_forall fun D i => ControlledApprox.refl2 (x D i) (zero_div _).ge⟩
theorem of_eq2 (h : ∀ D i, x D i = y D i) : UniformGeometricApprox p x y := by
  obtain rfl : x = y := funext₂ h
  exact refl2 x
theorem symm (h : UniformGeometricApprox p x y) : UniformGeometricApprox p y x := h.imp fun _ hc => hc.mono fun _ hD i => (hD i).symm
theorem trans (h : UniformGeometricApprox p x y) (h' : UniformGeometricApprox p y z) : UniformGeometricApprox p x z := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD' i
  exact add_div c c' _ ▸ (hD i).trans (hD' i)
theorem smul (e : ℕ → ι → ValPreservingAut L) (h : UniformGeometricApprox p x y) : UniformGeometricApprox p (fun D i => e D i • x D i) fun D i => e D i • y D i :=
  h.imp fun _ hc => hc.mono fun D hD i => (hD i).smul (e D i)
theorem box (h : UniformGeometricApprox p x y) (h' : UniformGeometricApprox p x' y') :
    UniformGeometricApprox p (fun D i => x D i ⊞₂ x' D i) fun D i => y D i ⊞₂ y' D i := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD' i
  exact add_div c c' _ ▸ (hD i).box (hD' i)
theorem comp (h : UniformGeometricApprox p x y) (f : ℕ → ι' → ι) : UniformGeometricApprox p (fun D i => x D (f D i)) fun D i => y D (f D i) :=
  h.imp fun _ hc => hc.mono fun D hD i => hD (f D i)
theorem of_finite_fibers2 {J : Type} [Finite J] (f : ι → J)
    (h : ∀ j, UniformGeometricApprox p (fun D (i : {i // f i = j}) => x D i) fun D i => y D i) : UniformGeometricApprox p x y := by
  choose c hc using h
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨C, (eventually_all.2 hc).mono fun D hD i => (hD (f i) ⟨i, rfl⟩).mono ?_⟩
  exact div_le_div_of_nonneg_right (hC (Set.mem_range_self _)) (by positivity)
theorem cancel_box_right {z z' : Filtration2 L} (hz : Filtration2.IsOpposite z z') (hx : ∀ D i, Filtration2.CancelsOnSteps z z' (x D i))
    (hy : ∀ D i, Filtration2.CancelsOnSteps z z' (y D i)) (h : UniformGeometricApprox p (fun D i => x D i ⊞₂ z) fun D i => y D i ⊞₂ z) : UniformGeometricApprox p x y :=
  h.imp fun _ hc => hc.mono fun D hD i => (hD i).cancel_box_right hz (hx D i) (hy D i)
end UniformGeometricApprox
end Lattice

variable {K : Type} [Field K] {M M' : FiniteRankModel.{0} K}

abbrev EndomorphismAlgebra (M : FiniteRankModel.{0} K) := M.toSubmoduleModel.endomorphismAlgebra

def EndoShift (φ : EndomorphismAlgebra M) (x y : M.F) (c : ℝ) : Prop := ∀ a, (x.step a).mapEnd φ ≤ y.step (a - c)

def unitAction2 : (EndomorphismAlgebra M)ˣ →* ValPreservingAut (M.Sub Unit) where
  toFun u := ⟨{ toFun := SubmoduleModel.Sub.mapEnd u.1, invFun := SubmoduleModel.Sub.mapEnd u⁻¹.1
                left_inv := SubmoduleModel.Sub.endoMap_unit_then_inv u, right_inv := SubmoduleModel.Sub.endoMap_inv_then_unit u
                map_rel_iff' := fun {a b} => ⟨fun h => (SubmoduleModel.Sub.endoMap_unit_then_inv u a).ge.trans
                  ((SubmoduleModel.Sub.map_end_mono u⁻¹.1 h).trans (SubmoduleModel.Sub.endoMap_unit_then_inv u b).le), SubmoduleModel.Sub.map_end_mono _⟩ },
    dim_endoMap_unit u⟩
  map_one' := Subtype.ext (OrderIso.ext (funext SubmoduleModel.Sub.mapEnd_one))
  map_mul' u v := Subtype.ext (OrderIso.ext (funext (SubmoduleModel.Sub.mapEnd_mul u.1 v.1)))
theorem unitAction_step2 (u : (EndomorphismAlgebra M)ˣ) (x : M.F) (a : ℝ) : (unitAction2 u • x).step a = (x.step a).mapEnd u.1 := rfl

section GroupAction2
variable {G : Type} [Group G] (b : FiniteRankModel.GroupAction2 G M)
theorem hom_inv_app_cancel (g : G) (S : M.Sub Unit) : (b.hom g⁻¹).app Unit ((b.hom g).app Unit S) = S := by
  rw [← b.mul, inv_mul_cancel, b.one]
def groupAut : G →* ValPreservingAut (M.Sub Unit) where
  toFun g := ⟨{ toFun := (b.hom g).app Unit, invFun := (b.hom g⁻¹).app Unit
                left_inv := hom_inv_app_cancel b g, right_inv := fun S => by rw [← b.mul, mul_inv_cancel, b.one]
                map_rel_iff' := (b.hom_preserves_rank g).app_le_app_iff }, b.preservesDimension g Unit⟩
  map_one' := Subtype.ext (OrderIso.ext (funext (b.one Unit)))
  map_mul' g h := Subtype.ext (OrderIso.ext (funext (b.mul g h Unit)))
end GroupAction2

def liftEndo (Φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel) : EndomorphismAlgebra M →ₐ[K] EndomorphismAlgebra M' := Φ.exists_endomorphismAlgebraHom.choose
theorem app_endoMap (Φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel) (φ : EndomorphismAlgebra M) (S : M.Sub Unit) :
    Φ.app Unit (S.mapEnd φ) = (Φ.app Unit S).mapEnd (liftEndo Φ φ) := Φ.exists_endomorphismAlgebraHom.choose_spec.2.1 φ Unit S
abbrev mapFilt {Φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel} (h : FiniteRankModel.PreservesDim Φ) (x : M.F) : M'.F := FiniteRankModel.mapFiltration Φ (h Unit) x
theorem mapFilt_step {Φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel} (h : FiniteRankModel.PreservesDim Φ) (x : M.F) (a : ℝ) :
    (mapFilt h x).step a = Φ.app Unit (x.step a) := rfl
theorem mapFilt_unitAction {Φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel} (h : FiniteRankModel.PreservesDim Φ) (u : (EndomorphismAlgebra M)ˣ) (x : M.F) :
    mapFilt h (unitAction2 u • x) = unitAction2 (Units.map (liftEndo Φ).toMonoidHom u) • mapFilt h x :=
  Filtration2.ext (funext fun a => app_endoMap Φ u.1 (x.step a))
theorem approx_mapFilt_iff {Φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel} (h : FiniteRankModel.PreservesDim Φ) {x y : M.F} {c : ℝ} :
    ControlledApprox (mapFilt h x) (mapFilt h y) c ↔ ControlledApprox x y c :=
  and_congr (forall_congr' fun _ => h.app_le_app_iff) (forall_congr' fun _ => h.app_le_app_iff)
theorem endoShift_mapFilt_iff {Φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel} (h : FiniteRankModel.PreservesDim Φ) {φ : EndomorphismAlgebra M} {x y : M.F} {c : ℝ} :
    EndoShift (liftEndo Φ φ) (mapFilt h x) (mapFilt h y) c ↔ EndoShift φ x y c :=
  forall_congr' fun a => by rw [mapFilt_step, mapFilt_step, ← app_endoMap, h.app_le_app_iff]
theorem groupAut_mul_unitAction {G : Type} [Group G] (b : FiniteRankModel.GroupAction2 G M) (g : G) (u : (EndomorphismAlgebra M)ˣ) :
    groupAut b g * unitAction2 u = unitAction2 (Units.map (liftEndo (b.hom g)).toMonoidHom u) * groupAut b g :=
  Subtype.ext (OrderIso.ext (funext (app_endoMap (b.hom g) u.1)))

namespace EndoShift
variable {φ ψ : EndomorphismAlgebra M} {x y z x' y' : M.F} {c c' : ℝ}
theorem mono (h : EndoShift φ x y c) (hc : c ≤ c') : EndoShift φ x y c' := fun a => (h a).trans (y.anti (sub_le_sub_left hc a))
theorem of_stab (h : ∀ a, Stab φ (x.step a)) : EndoShift φ x x 0 := fun a => by
  rw [sub_zero]
  exact h a
theorem mul (h : EndoShift φ y z c) (h' : EndoShift ψ x y c') : EndoShift (φ * ψ) x z (c + c') := fun a => by
  rw [SubmoduleModel.Sub.mapEnd_mul, add_comm, ← sub_sub]
  exact (SubmoduleModel.Sub.map_end_mono φ (h' a)).trans (h _)
theorem zero_endomorphism : EndoShift 0 x y c := fun _ => (SubmoduleModel.Sub.mapEnd_zero _).trans_le bot_le
theorem add (h : EndoShift φ x y c) (h' : EndoShift ψ x y c) : EndoShift (φ + ψ) x y c :=
  fun a => (SubmoduleModel.Sub.mapEnd_add_le φ ψ _).trans (sup_le (h a) (h' a))
theorem smul (a : K) (h : EndoShift φ x y c) : EndoShift (a • φ) x y c :=
  fun t => (SubmoduleModel.Sub.endoMap_smul_le a φ _).trans (h t)
theorem box (h : EndoShift φ x y c) (h' : EndoShift φ x' y' c') : EndoShift φ (x ⊞₂ x') (y ⊞₂ y') (c + c') :=
  box_step_le (L := M.Sub Unit) (fun _ _ => SubmoduleModel.Sub.map_end_mono φ) (FiniteRankModel.endoMap_iSup φ) h h'
theorem trans_approx_left (h : EndoShift φ y z c) (h' : ControlledApprox x y c') : EndoShift φ x z (c + c') := fun a => by
  rw [add_comm, ← sub_sub]
  exact (SubmoduleModel.Sub.map_end_mono φ (h'.1 a)).trans (h _)
theorem trans_approx_right (h : EndoShift φ x y c) (h' : ControlledApprox y z c') : EndoShift φ x z (c + c') := fun a => by
  rw [← sub_sub]
  exact (h a).trans (h'.1 _)
theorem unitAction_left_iff (u : (EndomorphismAlgebra M)ˣ) : EndoShift φ (unitAction2 u • x) y c ↔ EndoShift (φ * u.1) x y c :=
  forall_congr' fun a => by rw [unitAction_step2, SubmoduleModel.Sub.mapEnd_mul]
theorem unitAction_right_iff (u : (EndomorphismAlgebra M)ˣ) : EndoShift φ x (unitAction2 u • y) c ↔ EndoShift (u⁻¹.1 * φ) x y c :=
  forall_congr' fun a => by
    rw [SubmoduleModel.Sub.mapEnd_mul]
    exact (unitAction2 u).1.symm_apply_le.symm
theorem conj (h : EndoShift φ x y c) {u : (EndomorphismAlgebra M)ˣ} (hu : Commute φ u.1) :
    EndoShift φ (unitAction2 u • x) (unitAction2 u • y) c := by
  rwa [unitAction_left_iff, unitAction_right_iff, hu.eq, Units.inv_mul_cancel_left]
theorem cancel_box_right {z' : M.F} (hz : Filtration2.IsOpposite z z') (hx : Filtration2.CancelsOnSteps z z' x) (hy : Filtration2.CancelsOnSteps z z' y)
    (hφ : ∀ a, Stab φ (z'.step a)) (h : EndoShift φ (x ⊞₂ z) (y ⊞₂ z) c) : EndoShift φ x y c := by
  have sum := h.box (of_stab hφ)
  rwa [hz.box_opposite_cancel hx, hz.box_opposite_cancel hy, add_zero] at sum
end EndoShift
theorem approx_unitAction_iff {u : (EndomorphismAlgebra M)ˣ} {x y : M.F} {c : ℝ} :
    ControlledApprox (unitAction2 u • x) y c ↔ EndoShift u.1 x y c ∧ EndoShift u⁻¹.1 y x c :=
  and_congr Iff.rfl (forall_congr' fun _ => (unitAction2 u).1.symm_apply_le.symm)

end AuxiliaryTheory.CoordinateModels
