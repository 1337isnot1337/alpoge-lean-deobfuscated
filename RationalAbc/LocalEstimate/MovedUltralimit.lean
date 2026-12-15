import RationalAbc.LocalEstimate.IntegralUltralimit
import RationalAbc.LocalEstimate.TwistedScale

/-!
# A common inverse prime power

Multiplying inputs by pᶠ and shifting the points by f inverse
Frobenius steps multiplies the output by pᶠ. Thus the integer
calculation on the shifted nodes also treats a common p⁻ᶠ grid
on the original nodes.

A single f can approximate the finitely many input sequences to
arbitrary accuracy along the ultrafilter. First choose a common
truncation radius using their tails. Then take f large enough both
to dominate this radius and to make the mesh error small.
-/

open Function Filter Topology RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open ValuedSpace LatticeFiltration FiltrationLimits
open scoped NNReal

noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.JetSteps

variable {K : Type} [Field K] {I : Type} {𝒰 : Ultrafilter I}
  {M : I → ValuedSpace.{0} K} {A : ValuedSpace.{0} K}
  {p : ℕ} [Fact p.Prime]
  {Y : ValuedSpace.{0} K → Type} [∀ B, MetricSpace (Y B)] [∀ B, MetricCone (Y B)]

section
variable [CharP K p] [PerfectRing K p]

private theorem inverse_interpolate (B : ValuedSpace.{0} K)
    {J : ProjectiveInterpolation K B.UnitFiltration (Y B)}
    (limits : J.HasJetLimits (M := B) ⊥ id p (inverseFrobenius K p))
    (integral : J.IntegralJetSteps) (four : J.FourPointProbe)
    (N : Finset (OnePoint K)) (f : ℕ) (s : OnePoint K) (x : OnePoint K → B.UnitFiltration) :
    J.interpolate N (fun v => ((p : ℝ≥0) ^ f)⁻¹ • x v) s =
      ((p : ℝ≥0) ^ f)⁻¹ • J.interpolate (N.map (fieldShift K p f))
        (fun v => x (invFun (fieldShift K p f) v)) (fieldShift K p f s) := by
  have ne : (p : ℝ≥0) ^ f ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have h := limits.twisted_scale integral four N f (fun v => ((p : ℝ≥0) ^ f)⁻¹ • x v) s
  simp only [← mul_smul, mul_inv_cancel₀ ne, one_smul] at h
  rw [h, ← mul_smul, inv_mul_cancel₀ ne, one_smul]

-- Project 11 · P.M68778 · lines 55–65
theorem scaled_interpolation (U : ValuedSpace.Ultraproduct 𝒰 M A)
    (J : ∀ B : ValuedSpace.{0} K, ProjectiveInterpolation K B.UnitFiltration (Y B))
    (integral : ∀ B, (J B).IntegralJetSteps) (mono : ∀ B, (J B).PreservesSteps)
    (limits : ∀ B, (J B).HasJetLimits (M := B) ⊥ id p (inverseFrobenius K p))
    (four : ∀ B, (J B).FourPointProbe)
    (N : Finset (OnePoint K)) (s : OnePoint K) (f : ℕ)
    (z : OnePoint K → ∀ i, (M i).UnitFiltration) :
    (J A).interpolate N
        (fun v => (U.lattice Unit).ultralimit (fun i => scaledInput p f (z v i))) s =
      (U.lattice Unit).ultralimit (fun i =>
        (J (M i)).interpolate N (fun v => scaledInput p f (z v i)) s) := by
  let q := ((p : ℝ≥0) ^ f)⁻¹
  let w := fun v i => integerInput p f (z v i)
  let V := U.lattice Unit
  have hw : ∀ v i, IntegralLevels (w v i) (f * p ^ f) := fun _ _ => integral_clipRound _ _
  have step (v : OnePoint K) :
      V.ultralimit (fun i => scaledInput p f (z v i)) = q • V.ultralimit (w v) :=
    (V.ultralimit_smul (integral_tails (hw v)) (tendsto_const_nhds (x := q))).2
  let τ := fieldShift K p f
  let y := fun i => (J (M i)).interpolate (N.map τ) (fun v => w (invFun τ v) i) (τ s)
  have tails : UniformTails 𝒰 y :=
    UniformTails.of_bounded (R := ((N.map τ).card : ℝ) * (↑(f * p ^ f) : ℝ))
      (Eventually.of_forall fun i => (J (M i)).interpolate_bounded _ _ _ (mono _) fun v _ =>
        (hw (invFun τ v) i).bounded)
  have eq (i : I) :
      (J (M i)).interpolate N (fun v => scaledInput p f (z v i)) s = q • y i :=
    inverse_interpolate (Y := Y) (M i) (limits _) (integral _) (four _) N f s (fun v => w v i)
  rw [funext step, funext eq, (V.ultralimit_smul tails (tendsto_const_nhds (x := q))).2]
  refine (inverse_interpolate (Y := Y) A (limits _) (integral _) (four _) N f s (fun v => V.ultralimit (w v))).trans ?_
  exact congrArg (fun t => q • t) (integral_interpolation U J integral mono
    (N.map τ) (fun v => w (invFun τ v)) (fun _ => hw _) (τ s))

end

-- Project 11 · P.M68778 · lines 67–80, using the existing
-- approximation with radius f and integer cut-off f p^f.
theorem common_mesh (p : ℕ) [Fact p.Prime] (bound : ∀ i, (M i).totalValue ≤ 1)
    (N : Finset (OnePoint K)) (z : OnePoint K → ∀ i, (M i).UnitFiltration)
    (tails : ∀ v ∈ N, UniformTails 𝒰 (z v)) {ε : ℝ} (pos : 0 < ε) :
    ∃ f : ℕ, ∀ᶠ i in (𝒰 : Filter I), ∀ v ∈ N, dist (z v i) (scaledInput p f (z v i)) ≤ ε := by
  obtain ⟨r, hr⟩ := UniformTails.common_cutoff N tails (show 0 < ε / 4 by positivity)
  have hp := (Fact.out : p.Prime).one_lt
  have grow : Tendsto (fun f : ℕ => (p : ℝ) ^ f) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 hp)
  have large : ∀ᶠ f : ℕ in atTop, r ≤ (f : ℝ≥0) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)
  obtain ⟨f, big, small⟩ := (large.and ((grow.const_div_atTop 1).eventually
    (gt_mem_nhds (show 0 < ε / 2 by positivity)))).exists
  refine ⟨f, hr.mono fun i hi v hv => (scaledInput_error hp f _).trans ?_⟩
  have trunc := (dist_truncate_le_of_le (z v i) big).trans
    (mul_le_mul_of_nonneg_left (hi v hv) zero_le_two)
  have h : √(RationalAbcReading.LocalGeometry.LinearSystems.totalValue ((M i).Sub Unit)) ≤ 1 :=
    (Real.sqrt_le_sqrt (show RationalAbcReading.LocalGeometry.LinearSystems.totalValue
      ((M i).Sub Unit) ≤ 1 from bound i)).trans_eq Real.sqrt_one
  refine (add_le_add (div_le_div_of_nonneg_right h (by positivity)) trunc).trans ?_
  linarith

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.JetSteps
