import RationalAbc.LocalEstimate.FiniteFibre
import RationalAbc.LocalEstimate.FiltrationApproximation
import RationalAbc.LocalEstimate.FiltrationBounds

/-!
# Exhaustion by finite weight windows

P.M45267:21–60 and 115–135. On any fixed window of radius r, the
finite fibre estimate applies at level l for every clipping radius
R ≥ max(r, |l|). A squared distance bound passes the inclusion to
the limit. Then inf_iSup_directed distributes intersection over the
increasing join of the windows, giving the inclusion on the entire
step. This avoids the archive's rank estimate for a tail projector.

For equality it suffices to compare first moments. The opposite
upper and lower filtrations contribute opposite moments. Their
translations by −1/2 and 1/2 also cancel. The diagonal unit preserves
the moment of the middle filtration b, so the two sides agree.
-/

noncomputable section
open Filter Topology RationalAbcReading.Lifts RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel Coordinates.GaussianGrid ValuedSpace LatticeFiltration ValuedLattice
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.Fibre
open WeightWindow

variable {p : ℕ} [Fact p.Prime] {M : ValuedSpace.{0} (PrimeFieldClosure p)}
    (G : IntegerResolution M) {b : M.UnitFiltration}

private theorem le_step_limit {A : M.Sub Unit} {x : ℕ → M.UnitFiltration} {y : M.UnitFiltration}
    (hx : Tendsto x atTop (𝓝 y)) {a : ℝ} (h : ∀ᶠ n in atTop, A ≤ (x n).step a) : A ≤ y.step a := by
  rw [y.left a]
  refine le_iInf₂ fun c hc => le_of_rel_nonpos ?_
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, c = a - r := ⟨a - c, sub_pos.2 hc, by ring⟩
  have lim : Tendsto (fun n => dist (x n) y ^ 2) atTop (𝓝 0) := by
    simpa using (hx.dist (tendsto_const_nhds (x := y))).pow 2
  apply nonpos_of_mul_nonpos_right _ (show 0 < r ^ 2 by positivity)
  refine ge_of_tendsto lim (h.mono fun n hn => ?_)
  exact (mul_le_mul_of_nonneg_left (rel_mono_left hn _) (sq_nonneg r)).trans
    (sq_shift_mul_rel_le_dist_sq (x n) y a hr)

private theorem dist_clipRound {z : M.UnitFiltration} (hz : ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) :
    Tendsto (fun R : ℕ => dist (clipRound R z) z) atTop (𝓝 0) := by
  refine (dist_truncate_nat_tendsto_zero z).congr fun R => ?_
  rw [dist_comm]
  congr 1
  refine LatticeFiltration.ext (funext fun a => ?_)
  rw [(integral_clipRound R z).1 a, step_clipRound_int, step_truncate, ← hz]
  simp only [Int.ceil_le, NNReal.coe_natCast, Int.cast_neg, Int.cast_natCast]

private def window (R : ℕ) : M.Sub Unit := operatorImage (G.projectOnto (Set.Icc (-R : ℤ) R))

private theorem window_mono : Monotone (window G) := by
  intro r s h
  rw [window, window, G.image_projectOnto, G.image_projectOnto]
  exact biSup_mono (Set.Icc_subset_Icc (by omega) (by omega))

private theorem window_top : ⨆ R, window G R = ⊤ := by
  apply top_le_iff.1
  refine G.iSup_atLeast.ge.trans (iSup_le fun i => iSup₂_le fun l _ => ?_)
  refine le_iSup_of_le l.natAbs ?_
  rw [window, G.image_projectOnto]
  exact le_iSup₂_of_le l (Set.mem_Icc.mpr ⟨by omega, by omega⟩) le_rfl

private theorem fixed_of_window {R : ℕ} {v : M.W} (hv : v ∈ slotSubspace (window G R)) :
    (G.projectOnto (Set.Icc (-R : ℤ) R)).1 v = v := by
  obtain ⟨x, -, e⟩ := hv
  have h := LinearMap.congr_fun (congrArg Subtype.val (G.projectOnto_idempotent (Set.Icc (-R : ℤ) R))) (x ())
  have eq : (G.projectOnto (Set.Icc (-R : ℤ) R)).1 (x ()) = v := congrFun e ()
  rw [← eq]
  exact h

variable {Y : Type} [MetricSpace Y] [MetricCone Y]
    (J : ProjectiveInterpolation (PrimeFieldClosure p) (LatticeFiltration (M.Sub Unit)) Y)
    (four : J.FourPointProbe) (integral : J.IntegralJetSteps)

include four in
theorem fibre_tendsto (int : ∀ a, b.step a = b.step (⌈a⌉ : ℤ)) (t : PrimeFieldClosure p) :
    Tendsto (fun R => J.interpolate (threeNodes p) (nodeData (clipped G b R)) t) atTop
      (𝓝 ((interpolationOperations J).triple G.upperAtIntegers b G.lowerAtIntegers t)) := by
  have left := dist_clipRound (z := G.upperAtIntegers) fun a => by
    rw [G.step_upperAtIntegers, G.step_upperAtIntegers, Int.ceil_intCast]
  have right := dist_clipRound (z := G.lowerAtIntegers) fun a => by
    rw [G.step_lowerAtIntegers, G.step_lowerAtIntegers, Int.ceil_intCast]
  have lim := left.add ((dist_clipRound int).add right)
  rw [add_zero, add_zero] at lim
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun R => ?_) lim)
  refine (J.sharp_dist four (threeNodes p) (nodeData (clipped G b R))
    (atThreeNodes G.upperAtIntegers b G.lowerAtIntegers) t).trans ?_
  simp [nodeData, threeNodes, atThreeNodes, clipped]

include four integral in
theorem integralFibre : (interpolationOperations J).IntegralFibre := by
  intro G b int low t h₀ h₁ u hu
  refine (eq_of_steps_and_firstMoment_ge (fun a => ?_) (le_of_eq ?_)).symm
  · rw [step_unitAction, int a]
    refine le_trans ?_ (LatticeFiltration.anti _ (Int.le_ceil a))
    let l := ⌈a⌉
    have cut : b.step l = ⨆ R, b.step l ⊓ window G R := by
      rw [← CompleteValuedLattice.inf_iSup_directed (window_mono G).directed_le, window_top, inf_top_eq]
    rw [cut, ValuedSpace.mapEnd_iSup]
    refine iSup_le fun r => le_step_limit (fibre_tendsto G J four int t) ?_
    filter_upwards [eventually_ge_atTop r, eventually_ge_atTop l.natAbs] with R hr hl
    rintro _ ⟨x, hx, rfl⟩
    have fix := fixed_of_window G (slot_mono (window_mono G hr) (slot_mem.1 hx.2))
    apply slot_mem.2
    change u.1.1 (x ()) ∈ _
    rw [hu]
    exact finite_fibre J integral G low (R := R) (l := l) (Set.mem_Icc.mpr ⟨by omega, by omega⟩)
      fix (slot_mem.1 hx.1) h₀ h₁
  · have mu : (unitAction u • b).firstMoment = b.firstMoment :=
      firstMoment_mapPreserving ⟨(unitAction u).1, (unitAction u).1.monotone⟩ (unitAction u).2 (unitAction u).1.map_top b
    rw [mu]
    change (J.interpolate (threeNodes p) (atThreeNodes G.upperAtIntegers b G.lowerAtIntegers) t).firstMoment = _
    rw [J.interpolate_firstMoment]
    simp [threeNodes, atThreeNodes, IntegerResolution.upperAtIntegers, IntegerResolution.lowerAtIntegers,
      firstMoment_translate, G.opposite_filtrations.firstMoment]
    ring

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.Fibre
end
