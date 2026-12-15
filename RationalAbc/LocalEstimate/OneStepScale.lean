import RationalAbc.LocalEstimate.TwistedScale

/-!
# One Frobenius step suffices

At precision f round the inputs after multiplying by pᶠ, then divide
back by pᶠ. The sharp distance bound gives convergence of these
interpolations. A single scaling identity, iterated f times, moves the
problem back onto the integer grid at inverse Frobenius images of the
points. There the integral interpolation law computes each step.

With that integral law and the four-point bound, this also gives a
converse to the scaling theorem derived from jet limits.
-/

open Function Filter Topology RationalAbcReading.Lifts
open RationalAbcReading.LocalGeometry.LinearSystems
open LatticeFiltration
open scoped NNReal
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
  {M : ValuedSpace.{0} K} {Y : Type} [MetricSpace Y] [MetricCone Y]

-- Project 11 · P.M12300 · lines 85–90, with exponent one
def OneStepScale (J : ProjectiveInterpolation K M.UnitFiltration Y) (p : ℕ)
    [Fact p.Prime] [CharP K p] [PerfectRing K p] : Prop :=
  ∀ (N : Finset (OnePoint K)) (z : OnePoint K → M.UnitFiltration) (s : OnePoint K),
    J.interpolate (N.map (fieldShift K p 1))
      (fun v => (p : ℝ≥0) • z (invFun (fieldShift K p 1) v)) (fieldShift K p 1 s) =
    (p : ℝ≥0) • J.interpolate N z s

variable {J : ProjectiveInterpolation K M.UnitFiltration Y}

theorem OneStepScale.iterate (h : J.OneStepScale p) (N : Finset (OnePoint K))
    (z : OnePoint K → M.UnitFiltration) (s : OnePoint K) (f : ℕ) :
    J.interpolate (N.map (fieldShift K p f))
      (fun v => (p : ℝ≥0) ^ f • z (invFun (fieldShift K p f) v)) (fieldShift K p f s) =
    (p : ℝ≥0) ^ f • J.interpolate N z s := by
  let σ := fieldShift K p
  induction f generalizing N z s with
  | zero =>
    have zero : fieldShift K p 0 = Function.Embedding.refl _ := by ext v; cases v <;> rfl
    rw [zero, Finset.map_refl, pow_zero, one_smul]
    apply J.interpolate_congr
    intro v _
    rw [one_smul]
    exact congrArg z (leftInverse_invFun (Function.Embedding.refl (OnePoint K)).injective v)
  | succ f ih =>
    let w := fun v => (p : ℝ≥0) • z (invFun (σ 1) v)
    have step := ih (N.map (σ 1)) w (σ 1 s)
    rw [Finset.map_map, show (σ 1).trans (fieldShift K p f) = fieldShift K p (f + 1)
      from (fieldShift_add f 1).symm] at step
    have eq : J.interpolate (N.map (σ 1)) w (σ 1 s) = (p : ℝ≥0) • J.interpolate N z s :=
      h N z s
    have point : fieldShift K p f (σ 1 s) = fieldShift K p (f + 1) s := by
      rw [fieldShift_add f 1]
      rfl
    rw [eq, ← mul_smul, ← pow_succ, point] at step
    refine (J.interpolate_congr _ _ _ _ ?_).trans step
    intro v hv
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.1 hv
    rw [leftInverse_invFun (fieldShift K p (f + 1)).injective u, fieldShift_add f 1]
    simp only [Function.Embedding.trans_apply, leftInverse_invFun (fieldShift K p f).injective _,
      w, σ, leftInverse_invFun (fieldShift K p 1).injective _, ← mul_smul, pow_succ]

-- Converse to the use of P.M12300:30–34 in the derivation of scaling.
theorem OneStepScale.jet_limits (h : J.OneStepScale p) (integral : J.IntegralJetSteps)
    (four : J.FourPointProbe) : J.HasJetLimits (M := M) ⊥ id p (inverseFrobenius K p) := by
  intro N z s
  let w := fun f v => scaledInput p f (z v)
  refine ⟨fun f => J.interpolate N (w f) s, ?_, ?_⟩
  · have hp := (Fact.out : p.Prime).one_lt
    have errors := tendsto_finsetSum N fun v _ =>
      (scaledInput_tendsto hp (z v)).dist (tendsto_const_nhds (x := z v))
    simp only [dist_self, Finset.sum_const_zero] at errors
    exact tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg) (fun f => J.sharp_dist four N (w f) z s) errors)
  · intro f a
    have pos : 0 < (p : ℝ≥0) ^ f := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) f
    have eq := (h.iterate N (w f) s f).symm
    simp only [w, scaledInput, ← mul_smul, mul_inv_cancel₀ pos.ne', one_smul] at eq
    have move (x : M.UnitFiltration) : x.step a =
        ((p : ℝ≥0) ^ f • x).step (a * (p : ℝ) ^ f) := by
      rw [step_smul_of_ne_zero pos.ne']
      push_cast
      rw [mul_div_cancel_right₀ _ (by exact_mod_cast pos.ne')]
    simp only [id_eq]
    rw [move, show (p : ℝ≥0) ^ f • J.interpolate N (w f) s = _ from eq,
      integral (N.map (fieldShift K p f))
        (fun v => integerInput p f (z (invFun (fieldShift K p f) v)))
        (fieldShift K p f s) (f * p ^ f) (fun _ _ => integral_clipRound _ _)]
    exact (JetSteps.output_reindexed N (fieldShift K p f) (f * p ^ f)
      (fun v => (integerInput p f (z v)).step) s _).symm

theorem jet_limits_iff (integral : J.IntegralJetSteps) (four : J.FourPointProbe) :
    J.HasJetLimits (M := M) ⊥ id p (inverseFrobenius K p) ↔ J.OneStepScale p := by
  refine ⟨fun limits N z s => ?_, fun h => h.jet_limits integral four⟩
  simpa only [pow_one] using limits.twisted_scale integral four N 1 z s

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
