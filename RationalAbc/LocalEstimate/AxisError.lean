import RationalAbc.LocalEstimate.FrameJetAction
import RationalAbc.LocalEstimate.MovingQueries
import RationalAbc.LocalEstimate.BinomialShifts

/-!
# Frobenius twists and the inverse torus

P.M54925:39–110. For finite t, the jet limits, integral jet formula
and four-point probe identify scaling inputs by p^D at t with scaling
the output at t^(p^D). Assume that N.up has no atoms and that the
middle value is fixed at 1. Rounding at spacing 1 / p^D gives the
binomial lowering bounds (ShiftsFlag) needed by IntegralFibre.

For t ≠ 0, 1 this fibre law supplies the diagonal action (FibreLimit).
TripleSteps adds threshold changes (NodeShifts). Two comparisons
give error 2 in scaled coordinates. Dividing by p^D gives 2 / p^D,
which fits the archive bound 3 / p^D.
-/

noncomputable section
open Filter RationalAbcReading.Lifts
open RationalAbcReading.Preliminary.Exchange
open RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
open scoped NNReal
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid

variable {p : ℕ} [Fact p.Prime] {Ω : ValuedSpace.{0} (PrimeFieldClosure p)}
    {Y : Type} [MetricSpace Y] [MetricCone Y]
    (J : ProjectiveInterpolation (PrimeFieldClosure p) (LatticeFiltration (Ω.Sub Unit)) Y)

namespace IntegerResolution

-- P.M16723:68–77. Move the two half-integer cuts onto integer levels.
def upperAtIntegers (G : IntegerResolution Ω) := G.upperFiltration.translate (-(1 / 2))
def lowerAtIntegers (G : IntegerResolution Ω) := G.lowerFiltration.translate (1 / 2)

theorem step_upperAtIntegers (G : IntegerResolution Ω) (a : ℝ) :
    G.upperAtIntegers.step a = G.atLeast ⌈a⌉ := by
  rw [upperAtIntegers, LatticeFiltration.step_translate, G.step_upperFiltration]
  congr 2
  ring

theorem step_lowerAtIntegers (G : IntegerResolution Ω) (a : ℝ) :
    G.lowerAtIntegers.step a = G.below (1 - ⌈a⌉) := by
  rw [lowerAtIntegers, LatticeFiltration.step_translate, G.step_lowerFiltration,
    show a - 1 / 2 - 1 / 2 = a - 1 by ring, Int.ceil_sub_one, neg_sub]

end IntegerResolution

namespace FrameOperations

/-- P.M45267:88–96. -/
def TripleSteps (ops : FrameOperations Ω) : Prop :=
  ∀ {a b c a' b' c' : Ω.UnitFiltration} {α β γ : ℝ}, (∀ r, a.step r ≤ a'.step (r - α)) →
    (∀ r, b.step r ≤ b'.step (r - β)) → (∀ r, c.step r ≤ c'.step (r - γ)) →
    ∀ (s : OnePoint (PrimeFieldClosure p)) (r : ℝ),
      (ops.triple a b c s).step r ≤ (ops.triple a' b' c' s).step (r - (α + β + γ))

/-- P.M45267:124–135. The unit acts on weight i by the scalar t⁻ⁱ. -/
def IntegralFibre (ops : FrameOperations Ω) : Prop :=
  ∀ (G : IntegerResolution Ω) {b : Ω.UnitFiltration}, (∀ a, b.step a = b.step (⌈a⌉ : ℤ)) →
    (∀ n, ShiftsFlag (fun l : ℤ => b.step l) n (G.diagonal (chooseWeight (PrimeFieldClosure p) (-1) (-1) n))) →
    ∀ {t : PrimeFieldClosure p}, t ≠ 0 → t ≠ 1 → ∀ {u : (SpectralOperator Ω)ˣ},
      u.1 = G.diagonal (fun i => t⁻¹ ^ i) → ops.triple G.upperAtIntegers b G.lowerAtIntegers t = unitAction u • b

end FrameOperations

namespace AxisWindows
open IntegerResolution

variable [DecidableEq (PrimeFieldClosure p)] [DecidableEq (OnePoint (PrimeFieldClosure p))]
    (limits : J.HasJetLimits (M := Ω) ⊥ id p (inverseFrobenius (PrimeFieldClosure p) p))
    (integral : J.IntegralJetSteps) (four : J.FourPointProbe)
    (shift : (interpolationOperations J).TripleSteps)
    (fibre : (interpolationOperations J).IntegralFibre)

include limits integral four
theorem scaled_triple (a b c : Ω.UnitFiltration) (D : ℕ) (t : PrimeFieldClosure p) :
    (interpolationOperations J).triple ((p : ℝ≥0) ^ D • a) ((p : ℝ≥0) ^ D • b) ((p : ℝ≥0) ^ D • c) t =
      (p : ℝ≥0) ^ D • (interpolationOperations J).triple a b c (t ^ p ^ D : PrimeFieldClosure p) := by
  have hn : ∀ f, ∀ v ∈ threeNodes p, inverseFrobenius (PrimeFieldClosure p) p f v = v := by
    intro f v hv
    rw [← nodeSet] at hv
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hv
    exact inverseFrobenius_fixed (PrimeFieldClosure p) p f u
  refine Eq.trans ?_ (limits.movingScale integral four (threeNodes p) hn (atThreeNodes a b c) D t)
  apply J.interpolate_congr
  intro v _
  unfold atThreeNodes
  split_ifs <;> rfl

include shift fibre
variable {N : OppositePair Ω} {y : Ω.UnitFiltration}
    (atomless : ∀ a, N.up.distribution {a} = 0)
    (fix : (interpolationOperations J).triple N.up y N.down (1 : PrimeFieldClosure p) = y)

include atomless fix in
private theorem scaled_error (D : ℕ) {t : (PrimeFieldClosure p)ˣ} (ht : t ≠ 1) :
    StepError ((p : ℝ≥0) ^ D • (interpolationOperations J).triple N.up y N.down ((t : PrimeFieldClosure p) ^ p ^ D : PrimeFieldClosure p)) (unitAction (N.torus p D t)⁻¹ • (p : ℝ≥0) ^ D • y) 2 := by
  have hp := (Fact.out : p.Prime).ne_zero
  obtain ⟨G, -, fn, ge, lt⟩ := N.exists_floor_resolution hp D
  have hΛ : (p : ℝ≥0) ^ D ≠ 0 := by positivity
  have pos : (0 : ℝ) < p ^ D := by positivity
  have step : ∀ (z : Ω.UnitFiltration) a, ((p : ℝ≥0) ^ D • z).step a = z.step (a / p ^ D) := fun z a => by
    rw [LatticeFiltration.step_smul_of_ne_zero hΛ, NNReal.coe_pow, NNReal.coe_natCast]
  have anti : ∀ (z : Ω.UnitFiltration) {a a' : ℝ}, a ≤ a' → z.step (a' / p ^ D) ≤ z.step (a / p ^ D) := fun z _ _ h =>
    z.anti (div_le_div_of_nonneg_right h pos.le)
  have ceil : ∀ a : ℝ, (⌈a - 1⌉ : ℝ) ≤ a := fun a => by
    linarith [Int.ceil_lt_add_one (a - 1)]
  set b : Ω.UnitFiltration := ((p : ℝ≥0) ^ D • y).discretize 1 0 one_pos
  have step_b : ∀ a, b.step a = y.step (⌈a⌉ / p ^ D) := fun a => by simp [b, step]
  have low : ∀ n, ShiftsFlag (fun l : ℤ => b.step l) n (G.diagonal (chooseWeight (PrimeFieldClosure p) (-1) (-1) n)) := fun n l => by
    simp only [step_b, Int.ceil_intCast, fn]
    rw [Int.cast_sub, Int.cast_natCast, sub_div]
    exact binomial_bound J N y limits integral four fix atomless D n _
  have fib : (interpolationOperations J).triple (upperAtIntegers G) b (lowerAtIntegers G) (t : PrimeFieldClosure p) = unitAction (N.torus p D t)⁻¹ • b :=
    fibre G (fun a => by rw [step_b, step_b, Int.ceil_intCast]) low t.ne_zero
      (fun h => ht (Units.ext h)) (by rw [← map_inv, N.torus_val, fn, Units.val_inv_eq_inv_val])
  rw [← scaled_triple J limits integral four]
  refine ⟨fun a => ?_, fun a => ?_⟩
  · refine (shift (a' := upperAtIntegers G) (b' := b) (c' := lowerAtIntegers G) (α := 1) (β := 1) (γ := 0)
      (fun r => ?_) (fun r => ?_) (fun r => ?_) _ a).trans ?_
    · rw [step, step_upperAtIntegers, ge]
      exact anti _ (ceil r)
    · rw [step, step_b]
      exact anti _ (ceil r)
    · rw [step, step_lowerAtIntegers, lt, sub_zero]
      refine le_iSup₂_of_le (r / p ^ D) ?_ le_rfl
      rw [← neg_div, gt_iff_lt, div_lt_div_iff_of_pos_right pos]
      push_cast
      linarith [Int.ceil_lt_add_one r]
    · rw [fib, step_unitAction, step_unitAction, step_b, step]
      exact SubmoduleModel.Sub.mapEnd_mono _ (anti _ (le_trans (by linarith) (Int.le_ceil _)))
  · refine le_trans ?_ ((shift (a := upperAtIntegers G) (b := b) (c := lowerAtIntegers G) (α := 0) (β := 0) (γ := 1)
      (fun r => ?_) (fun r => ?_) (fun r => ?_) _ (a - 1)).trans (LatticeFiltration.anti _ (by linarith)))
    · rw [fib, step_unitAction, step_unitAction, step_b, step]
      exact SubmoduleModel.Sub.mapEnd_mono _ (anti _ (ceil a))
    · rw [step, step_upperAtIntegers, ge, sub_zero]
      exact anti _ (Int.le_ceil r)
    · rw [step, step_b, sub_zero]
      exact anti _ (Int.le_ceil r)
    · rw [step, step_lowerAtIntegers, lt]
      refine iSup₂_le fun c hc => N.down.anti (le_trans ?_ (le_of_lt hc))
      rw [← neg_div, div_le_div_iff_of_pos_right pos]
      push_cast
      linarith [Int.le_ceil r]

theorem twistedEstimate : (interpolationOperations J).TwistedEstimate := by
  intro N y atomless fix D t
  have hp := (Fact.out : p.Prime).pos
  rcases eq_or_ne t 1 with rfl | ht
  · rw [map_one, inv_one, map_one, one_smul, Units.val_one, one_pow, fix]
    exact StepError.refl y (by positivity)
  have hΛ : (p : ℝ≥0) ^ D ≠ 0 := by positivity
  have pos : (0 : ℝ) < p ^ D := by positivity
  have up : ∀ a : ℝ, a * p ^ D / ((p : ℝ≥0) ^ D : ℝ≥0) = a := fun a => by push_cast; field_simp
  have down : ∀ a : ℝ, a - 3 / (p : ℝ) ^ D ≤ (a * p ^ D - 2) / ((p : ℝ≥0) ^ D : ℝ≥0) := fun a => by
    rw [sub_div, up]
    push_cast
    gcongr
    norm_num
  obtain ⟨h₁, h₂⟩ := scaled_error J limits integral four shift fibre atomless fix D ht
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have := h₁ (a * p ^ D)
    rw [step_unitAction, LatticeFiltration.step_smul_of_ne_zero hΛ, LatticeFiltration.step_smul_of_ne_zero hΛ, up] at this
    exact this.trans (SubmoduleModel.Sub.mapEnd_mono _ (y.anti (down a)))
  · have := h₂ (a * p ^ D)
    rw [step_unitAction, LatticeFiltration.step_smul_of_ne_zero hΛ, LatticeFiltration.step_smul_of_ne_zero hΛ, up] at this
    exact this.trans (LatticeFiltration.anti _ (down a))

end AxisWindows
end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
end
