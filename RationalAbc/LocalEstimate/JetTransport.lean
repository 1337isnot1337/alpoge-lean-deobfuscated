import RationalAbc.LocalEstimate.JetTrace

/-!
# Working with native quotient interpolators

The quotient valuation agrees with the valuation on the interval
[O, ⊤]. Changing coordinates preserves distance, pairing, scalar
multiplication and the operation x ⊞₂ y, twice the midpoint of x
and y. Each quotient can thus express jet limits in its own space.
We still require jet limits and a four-point probe on the ambient
space and on each quotient.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Filter Topology RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open ValuedSpace Subquotients LatticeFiltration
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

namespace JetSteps

variable {K : Type} [Field K] {M : ValuedSpace.{0} K} (O : M.Sub Unit)

-- New in this reading, built on the interval identification in P.M21307 lines 51–69.
/-- Move filtrations along the order isomorphism with the subquotient. -/
def traceIso : LatticeFiltration (Set.Icc O ⊤) ≃ᵢ LatticeFiltration ((M.subquotient O ⊤ le_top).Sub Unit) :=
  let E := intervalTrace (M := M) (b := O) (a := ⊤) le_top
  let f : Set.Icc O ⊤ →o (M.subquotient O ⊤ le_top).Sub Unit := ⟨E, E.monotone⟩
  let g : (M.subquotient O ⊤ le_top).Sub Unit →o Set.Icc O ⊤ := ⟨E.symm, E.symm.monotone⟩
  have hf : ∀ x, val (f x) = val x := val_intervalTrace
  have hg : ∀ x, val (g x) = val x := fun x => (hf (E.symm x)).symm.trans
    (congrArg val (E.apply_symm_apply x))
  { toFun := mapPreserving f hf E.map_top
    invFun := mapPreserving g hg E.symm.map_top
    left_inv := fun x => LatticeFiltration.ext (funext fun a => E.symm_apply_apply (x.step a))
    right_inv := fun x => LatticeFiltration.ext (funext fun a => E.apply_symm_apply (x.step a))
    isometry_toFun := isometry_mapPreserving f hf E.map_top E.map_inf }

private theorem trace_zero : traceIso O 0 = 0 :=
  mapPreserving_zero ⟨intervalTrace (b := O) (a := ⊤) le_top, (intervalTrace (b := O) (a := ⊤) le_top).monotone⟩
    val_intervalTrace (intervalTrace (b := O) (a := ⊤) le_top).map_top

private theorem trace_smul (r : ℝ≥0) (x : LatticeFiltration (Set.Icc O ⊤)) :
    traceIso O (r • x) = r • traceIso O x :=
  mapPreserving_smul ⟨intervalTrace (b := O) (a := ⊤) le_top, (intervalTrace (b := O) (a := ⊤) le_top).monotone⟩
    val_intervalTrace (intervalTrace (b := O) (a := ⊤) le_top).map_top r x

private theorem trace_box (x y : LatticeFiltration (Set.Icc O ⊤)) :
    traceIso O (x ⊞₂ y) = traceIso O x ⊞₂ traceIso O y :=
  mapPreserving_box ⟨intervalTrace (b := O) (a := ⊤) le_top, (intervalTrace (b := O) (a := ⊤) le_top).monotone⟩
    val_intervalTrace (intervalTrace (b := O) (a := ⊤) le_top).map_top (intervalTrace (b := O) (a := ⊤) le_top).map_inf x y

private theorem trace_pair (x y : LatticeFiltration (Set.Icc O ⊤)) :
    coneInner (traceIso O x) (traceIso O y) = coneInner x y :=
  isometry_coneInner (traceIso O).isometry (trace_zero O) x y

private theorem trace_restrict (x : LatticeFiltration (M.Sub Unit)) :
    traceIso O (restrictInterval O ⊤ x) = traceFiltration (b := O) (a := ⊤) le_top x :=
  (traceFiltration_eq x).symm

private theorem trace_integer (q f : ℕ) (x : LatticeFiltration (Set.Icc O ⊤)) :
    integerInput q f (traceIso O x) = traceIso O (integerInput q f x) := by
  let E := intervalTrace (M := M) (b := O) (a := ⊤) le_top
  have step (y : LatticeFiltration (Set.Icc O ⊤)) (a : ℝ) : (traceIso O y).step a = E (y.step a) := rfl
  refine LatticeFiltration.ext (funext fun a => ?_)
  simp only [integerInput, clipRound, step_discretize, step_truncate, ← trace_smul, step]
  split_ifs <;> first | rfl | exact E.map_top.symm | exact E.map_bot.symm

variable {Y : Type} [MetricSpace Y] [MetricCone Y]
  (J : ProjectiveInterpolation K (LatticeFiltration ((M.subquotient O ⊤ le_top).Sub Unit)) Y)

/-- The same section and cost, evaluated in interval coordinates. -/
def onInterval : ProjectiveInterpolation K (LatticeFiltration (Set.Icc O ⊤)) Y where
  evaluate s y := (traceIso O).symm (J.evaluate s y)
  constant x := J.constant (traceIso O x)
  probe v x y := J.probe v (traceIso O x) y
  cost := J.cost
  eval_norm s y := by
    have h := (traceIso O).dist_eq ((traceIso O).symm (J.evaluate s y)) 0
    rw [IsometryEquiv.apply_symm_apply, trace_zero] at h
    exact h.symm.trans (J.eval_norm s y)
  eval_inner s y y' := by
    rw [← trace_pair O, IsometryEquiv.apply_symm_apply, IsometryEquiv.apply_symm_apply]
    exact J.eval_inner s y y'
  eval_const s x := by rw [J.eval_const, IsometryEquiv.symm_apply_apply]
  cost_const x := J.cost_const _
  probe_const v x u := (J.probe_const _ _ _).trans (trace_pair O x u)
  probe_zero v y := by rw [trace_zero, J.probe_zero]
  probe_box v x u y := by rw [trace_box]; exact J.probe_box _ _ _ _
  probe_sub v x x' y := by
    simpa only [(traceIso O).dist_eq] using J.probe_sub v (traceIso O x) (traceIso O x') y
  sectionOf N z := J.sectionOf N (fun v => traceIso O (z v))
  finite N z := J.finite _ _
  supports N z y fin := J.supports N (fun v => traceIso O (z v)) y fin
  attains N z := J.attains N (fun v => traceIso O (z v))
  off_nodes N z hN v hv ξ hξ ne y := by
    rw [trace_smul, IsometryEquiv.apply_symm_apply]
    exact J.off_nodes N (fun i => traceIso O (z i)) hN v hv ξ hξ ne y

theorem onInterval_four (four : J.FourPointProbe) : (onInterval O J).FourPointProbe := by
  intro v x x' u u'
  have h := four v (traceIso O x) (traceIso O x') u u'
  rw [(traceIso O).dist_eq] at h
  exact h

/-- Express the actual quotient stage in the ambient coefficient spaces. -/
theorem onInterval_limits {q : ℕ} {σ : ℕ → OnePoint K → OnePoint K}
    (h : J.HasJetLimits (M := M.subquotient O ⊤ le_top) ⊥ id q σ) :
    (onInterval O J).HasJetLimits O Subtype.val q σ := by
  intro N z s
  obtain ⟨y, lim, step⟩ := h N (fun v => traceIso O (z v)) s
  refine ⟨fun n => (traceIso O).symm (y n), ((traceIso O).symm.continuous.tendsto _).comp lim, ?_⟩
  intro f a
  change liftFromQuotient ((y f).step a) = _
  simp only [id_eq, trace_integer] at step
  rw [step, lift_output]
  have lift_step (x : LatticeFiltration (Set.Icc O ⊤)) (b : ℝ) :
      liftFromQuotient ((traceIso O x).step b) = (x.step b).1 :=
    lift_trace_interval (h := le_top) (x.step b)
  simp only [lift_step]

theorem onInterval_transfer {p : ℕ} [Fact p.Prime] (e : OnePoint (ZMod p) ↪ OnePoint K)
    (L : OnePoint K → LatticeFiltration (M.Sub Unit)) (B : Set (LatticeFiltration (M.Sub Unit)))
    (law : J.TransferLaw e (fun v => traceFiltration (b := O) (a := ⊤) le_top (L v))
      (traceFiltration (b := O) (a := ⊤) le_top '' B)) :
    (onInterval O J).TransferLaw e (fun v => restrictInterval O ⊤ (L v)) (restrictInterval O ⊤ '' B) := by
  have image (x) (hx : x ∈ restrictInterval O ⊤ '' B) :
      traceIso O x ∈ traceFiltration (b := O) (a := ⊤) le_top '' B := by
    obtain ⟨b, hb, rfl⟩ := hx
    exact ⟨b, hb, (trace_restrict O b).symm⟩
  constructor
  · intro N y hy ω w hw s
    apply (traceIso O).injective
    simp only [interpolate, onInterval, trace_box, trace_smul, trace_restrict, IsometryEquiv.apply_symm_apply]
    exact law.fibre N (fun i => traceIso O (y i)) (fun v hv => image _ (hy _ hv)) ω w hw s
  · intro y hy s t hst
    unfold IsConeOrthogonal
    rw [← trace_pair O y, ← trace_pair O y, trace_restrict, trace_restrict]
    exact law.cancels _ (image _ hy) s t hst

end JetSteps

open JetSteps

-- New reduction of the transfer in P.M34042 lines 33–47 to native limits and probes.
/-- The base q exceeds 1. Each quotient interpolator Q O acts in its own
space. Limits, probes and transfer for small quotients are inputs. -/
theorem transfer_of_native_limits {K Y : Type} [Field K] [MetricSpace Y] [MetricCone Y]
    {M : ValuedSpace.{0} K} {W : M.Sub Unit → Type} [∀ O, MetricSpace (W O)] [∀ O, MetricCone (W O)]
    (P : ProjectiveInterpolation K (LatticeFiltration (M.Sub Unit)) Y)
    (Q : ∀ O : M.Sub Unit, ProjectiveInterpolation K
      (LatticeFiltration ((M.subquotient O ⊤ le_top).Sub Unit)) (W O))
    {p : ℕ} [Fact p.Prime] (e : OnePoint (ZMod p) ↪ OnePoint K)
    (L : OnePoint K → LatticeFiltration (M.Sub Unit)) (B : Set (LatticeFiltration (M.Sub Unit)))
    {q : ℕ} {σ : ℕ → OnePoint K → OnePoint K}
    (hq : 1 < q) (upstairs : P.HasJetLimits (M := M) ⊥ id q σ)
    (down : ∀ O, (Q O).HasJetLimits (M := M.subquotient O ⊤ le_top) ⊥ id q σ)
    (four : P.FourPointProbe) (four' : ∀ O, (Q O).FourPointProbe)
    (small : ∀ ε > 0, ∃ O : M.Sub Unit, val O ≤ ε ∧
      (Q O).TransferLaw e (fun v => traceFiltration (b := O) (a := ⊤) le_top (L v))
        (traceFiltration (b := O) (a := ⊤) le_top '' B)) :
    P.TransferLaw e L B :=
  transfer_of_jet_limits (Q := fun O => onInterval O (Q O)) e L B hq upstairs
    (fun O => onInterval_limits O (Q O) (down O)) four (fun O => onInterval_four O (Q O) (four' O))
    fun ε hε => by
      obtain ⟨O, hO, law⟩ := small ε hε
      exact ⟨O, hO, onInterval_transfer O (Q O) e L B law⟩

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
