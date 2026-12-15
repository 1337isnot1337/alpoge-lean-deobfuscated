import RationalAbc.LocalEstimate.TwistedNodes

/-!
# Scaling when the nodes move

Compare the approximation at precision f+j to the approximation
of the scaled input at precision f. The first uses f+j inverse
Frobenius steps. Start the second on the j-fold image of the nodes,
so both evaluate at exactly the same locations. The sharp distance
bound reduces their discrepancy to the rounding errors of the inputs.
-/

open Function Filter Topology RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open LatticeFiltration
open scoped NNReal

noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]

def fieldShift (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (j : ℕ) : OnePoint K ↪ OnePoint K :=
  ⟨inverseFrobenius K p j, Option.map_injective ((frobeniusEquiv K p).symm.injective.iterate j)⟩

theorem fieldShift_add (f j : ℕ) :
    fieldShift K p (f + j) = (fieldShift K p j).trans (fieldShift K p f) := by
  ext v
  cases v with
  | infty => rfl
  | coe x => exact congrArg OnePoint.some (Function.iterate_add_apply _ f j x)

private theorem scales_cancel {Z : Type} [MetricSpace Z] [MetricCone Z]
    (j f : ℕ) (x : Z) :
    (p : ℝ≥0) ^ j • ((p : ℝ≥0) ^ (f + j))⁻¹ • x = ((p : ℝ≥0) ^ f)⁻¹ • x := by
  have ne : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  rw [← mul_smul, pow_add, mul_inv, mul_left_comm, mul_inv_cancel₀ ne, mul_one]

variable {Y : Type} [MetricSpace Y] [MetricCone Y] {M : ValuedSpace.{0} K}
  {J : ProjectiveInterpolation K M.UnitFiltration Y}

-- Project 11 · P.M12300 · lines 85–90. Image sets are written
-- as Finset.map and the inverse is only evaluated on that image.
theorem HasJetLimits.twisted_scale (limits : J.HasJetLimits (M := M) ⊥ id p (inverseFrobenius K p))
    (integral : J.IntegralJetSteps) (four : J.FourPointProbe) (N : Finset (OnePoint K))
    (j : ℕ) (z : OnePoint K → M.UnitFiltration) (s : OnePoint K) :
    J.interpolate (N.map (fieldShift K p j))
        (fun v => (p : ℝ≥0) ^ j • z (invFun (fieldShift K p j) v)) (fieldShift K p j s) =
      (p : ℝ≥0) ^ j • J.interpolate N z s := by
  let σ := fieldShift K p
  let y := fun v => (p : ℝ≥0) ^ j • z v
  let w := fun v => y (invFun (σ j) v)
  have hp := (Fact.out : p.Prime).one_lt
  have cont : Continuous fun x : M.UnitFiltration => (p : ℝ≥0) ^ j • x :=
    continuous_scale.comp (continuous_const.prodMk continuous_id)
  have tend := HasJetLimits.reindexed_tendsto (σ := σ) limits integral hp
  have left := (cont.tendsto _).comp ((tend N z s).comp (tendsto_add_atTop_nat j))
  have right := tend (N.map (σ j)) w (σ j s)
  have errors := tendsto_finsetSum N fun v _ =>
    ((cont.tendsto _).comp ((scaledInput_tendsto hp (z v)).comp (tendsto_add_atTop_nat j))).dist
      (scaledInput_tendsto hp (y v))
  simp only [y, dist_self, Finset.sum_const_zero] at errors
  symm
  refine tendsto_nhds_unique (left.congr_dist ?_) right
  refine squeeze_zero (fun _ => dist_nonneg) (fun f => ?_) errors
  have add : σ (f + j) = (σ j).trans (σ f) := fieldShift_add f j
  simp only [Function.comp_apply, scaledInput, scales_cancel, Finset.map_map, add,
    Function.Embedding.trans_apply, MetricCone.dist_smul]
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (J.sharp_dist four _ _ _ _).trans_eq ?_
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro v _
  rw [leftInverse_invFun ((σ j).trans (σ f)).injective v]
  simp only [Function.Embedding.trans_apply, w, leftInverse_invFun (σ f).injective _,
    leftInverse_invFun (σ j).injective _, y]

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
