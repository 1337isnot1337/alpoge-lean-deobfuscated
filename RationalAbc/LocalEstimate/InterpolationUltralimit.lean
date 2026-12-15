import RationalAbc.LocalEstimate.MovedUltralimit
import RationalAbc.LocalEstimate.AtomExtension

/-!
# Interpolation in an ultraproduct

Truncating each input at r bounds the output by the number of nodes
times r. Sharp distance therefore controls the output tails.

Approximate all inputs on one inverse prime-power grid. On that grid
the interpolation identity is exact. For the original inputs each
side differs from the grid answer by at most the sum of the input
errors. Let the mesh error tend to zero.

This is P.M83911:49–90,105–108 for arbitrary nodes and queries.
The ultrafilter is arbitrary. The component masses are at most one.
-/

open Filter Topology RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open ValuedSpace LatticeFiltration FiltrationLimits
open scoped NNReal
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.JetSteps
variable {K : Type} [Field K] {I : Type} {𝒰 : Ultrafilter I}
  {M : I → ValuedSpace.{0} K} {A : ValuedSpace.{0} K}
  {Y : ValuedSpace.{0} K → Type} [∀ B, MetricSpace (Y B)] [∀ B, MetricCone (Y B)]
  (J : ∀ B : ValuedSpace.{0} K, ProjectiveInterpolation K B.UnitFiltration (Y B))
  (mono : ∀ B, (J B).PreservesSteps) (four : ∀ B, (J B).FourPointProbe)
include mono four

-- Project 11 · P.M83911 · lines 49–53
theorem truncate_output (B : ValuedSpace.{0} K) (N : Finset (OnePoint K))
    (z : OnePoint K → B.UnitFiltration) (s : OnePoint K) (r : ℝ≥0) :
    dist ((J B).interpolate N z s) (((J B).interpolate N z s).truncate (N.card * r)) ≤
      2 * ∑ v ∈ N, dist (z v) ((z v).truncate r) := by
  have b : BoundedLevels ((J B).interpolate N (fun v => (z v).truncate r) s)
      ((N.card * r : ℝ≥0) : ℝ) := by
    push_cast
    exact (J B).interpolate_bounded N _ s (mono B) fun _ _ => boundedLevels_truncate _ _
  exact (dist_truncate_le_of_bounded b).trans
    (mul_le_mul_of_nonneg_left ((J B).sharp_dist (four B) N _ _ s) zero_le_two)

-- Project 11 · P.M83911 · lines 59–66
theorem output_tails (N : Finset (OnePoint K)) (z : OnePoint K → ∀ i, (M i).UnitFiltration)
    (tails : ∀ v ∈ N, UniformTails 𝒰 (z v)) (s : OnePoint K) :
    UniformTails 𝒰 fun i => (J (M i)).interpolate N (fun v => z v i) s := by
  intro ε hε
  obtain ⟨r, hr⟩ := UniformTails.common_cutoff N tails
    (show 0 < ε / (2 * N.card + 1) by positivity)
  refine ⟨N.card * r, hr.mono fun i hi =>
    (truncate_output J mono four (M i) N (fun v => z v i) s r).trans ?_⟩
  have bound := Finset.sum_le_card_nsmul N _ _ hi
  have eq : ε / (2 * N.card + 1) * (2 * N.card + 1) = ε := div_mul_cancel₀ _ (by positivity)
  rw [nsmul_eq_mul] at bound
  nlinarith [show 0 < ε / (2 * N.card + 1) by positivity]

variable {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
  (integral : ∀ B, (J B).IntegralJetSteps)
  (limits : ∀ B, (J B).HasJetLimits (M := B) ⊥ id p (inverseFrobenius K p))
include integral limits

-- Project 11 · P.M83911 · lines 67–90,105–108
theorem interpolation_ultralimit (U : ValuedSpace.Ultraproduct 𝒰 M A)
    (bound : ∀ i, (M i).totalValue ≤ 1) (F : Finset (OnePoint K))
    (z : OnePoint K → ∀ i, (M i).UnitFiltration)
    (tails : ∀ v ∈ F, UniformTails 𝒰 (z v)) (s : OnePoint K) :
    (J A).interpolate F (fun v => (U.lattice Unit).ultralimit (z v)) s =
      (U.lattice Unit).ultralimit (fun i =>
        (J (M i)).interpolate F (fun v => z v i) s) := by
  let V := U.lattice Unit
  let top := fun w : OnePoint K → ∀ i, (M i).UnitFiltration =>
    (J A).interpolate F (fun v => V.ultralimit (w v)) s
  let bot := fun (w : OnePoint K → ∀ i, (M i).UnitFiltration) i =>
    (J (M i)).interpolate F (fun v => w v i) s
  change top z = V.ultralimit (bot z)
  suffices h : ∀ ε > 0, dist (top z) (V.ultralimit (bot z)) ≤ 2 * F.card * ε by
    have t : Tendsto (fun ε : ℝ => 2 * F.card * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_const_mul (2 * F.card : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    exact dist_le_zero.1 (ge_of_tendsto t (eventually_nhdsWithin_of_forall h))
  intro ε hε
  obtain ⟨f, close⟩ := common_mesh p bound F z tails hε
  let w := fun v i => scaledInput p f (z v i)
  have tw (v : OnePoint K) : UniformTails 𝒰 (w v) := by
    have t : UniformTails 𝒰 (fun i => integerInput p f (z v i)) :=
      integral_tails (R := f * p ^ f) fun i => integral_clipRound _ _
    exact (V.ultralimit_smul t (tendsto_const_nhds (x := ((p : ℝ≥0) ^ f)⁻¹))).1
  have equal : top w = V.ultralimit (bot w) :=
    scaled_interpolation U J integral mono limits four F s f z
  have h₁ : dist (top z) (top w) ≤ F.card * ε := by
    refine ((J A).sharp_dist (four A) F _ _ s).trans ?_
    refine (Finset.sum_le_card_nsmul F _ ε ?_).trans_eq (nsmul_eq_mul _ _)
    intro v hv
    exact le_of_tendsto (V.tendsto_dist (tails v hv) (tw v)) (close.mono fun i hi => hi v hv)
  have h₂ : dist (V.ultralimit (bot z)) (V.ultralimit (bot w)) ≤ F.card * ε := by
    apply le_of_tendsto (V.tendsto_dist (output_tails J mono four F z tails s)
      (output_tails J mono four F w (fun v _ => tw v) s))
    exact close.mono fun i hi =>
      ((J (M i)).sharp_dist (four _) F _ _ s).trans
        ((Finset.sum_le_card_nsmul F _ _ hi).trans_eq (nsmul_eq_mul _ _))
  rw [← equal] at h₂
  linarith only [h₁, h₂, dist_triangle_right (top z) (V.ultralimit (bot z)) (top w)]

omit mono in
theorem commutes : AtomRemoval.CommutesWithLimits J := by
  intro B N U bound F z tails s
  exact interpolation_ultralimit J
    (fun A => (limits A).preservesSteps (Fact.out : p.Prime).one_lt (fun _ _ => Iff.rfl))
    four integral limits U bound F z tails s

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.JetSteps
