import RationalAbc.LocalEstimate.PrimeScaling

/-!
# Frobenius scaling at a moving query

P.M12300:94–101 and P.M45267:98–110. The nodes lie over the prime
field, while the point where we evaluate can travel under inverse
Frobenius. Comparing the f + j and f stages makes the two queries
coincide. The same distance estimate as for fixed queries then gives
the scaling identity from jet limits, the integral jet formula and
the four-point probe.
-/

open Filter Topology RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open LatticeFiltration
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

variable {K Y : Type} [Field K] [MetricSpace Y] [MetricCone Y] {M : ValuedSpace.{0} K}
    {J : ProjectiveInterpolation K (LatticeFiltration (M.Sub Unit)) Y}

namespace JetSteps

theorem output_fixed_nodes (N : Finset (OnePoint K)) (σ : OnePoint K → OnePoint K)
    (R : ℕ) (z : OnePoint K → ℝ → M.Sub Unit) (s : OnePoint K) (a : ℝ)
    (hn : ∀ v ∈ N, σ v = v) :
    output N σ R ⊥ z s a = output N id R ⊥ z (σ s) a := by
  have den : denominator N σ R = denominator N id R :=
    Finset.prod_congr rfl fun v hv => by rw [hn v hv, id_eq]
  have nodes (e : ℕ) : constraints N σ R ⊥ z e = constraints N id R ⊥ z e := by
    apply iInf_congr
    intro v
    rw [hn v v.property, id_eq]
  simp only [output, coefficients, span, nodes, den, id_eq]

end JetSteps

theorem HasJetLimits.moving_tendsto {q : ℕ} {σ : ℕ → OnePoint K → OnePoint K}
    (h : J.HasJetLimits (M := M) ⊥ id q σ)
    (integral : J.IntegralJetSteps) (hq : 1 < q) (N : Finset (OnePoint K))
    (z : OnePoint K → LatticeFiltration (M.Sub Unit)) (s : OnePoint K)
    (hn : ∀ f, ∀ v ∈ N, σ f v = v) :
    Tendsto (fun f => ((q : ℝ≥0) ^ f)⁻¹ • J.interpolate N (fun v => integerInput q f (z v)) (σ f s))
      atTop (𝓝 (J.interpolate N z s)) := by
  obtain ⟨y, lim, step⟩ := h N z s
  refine lim.congr fun f => LatticeFiltration.ext (funext fun a => ?_)
  have pos : 0 < (q : ℝ≥0) ^ f := pow_pos (Nat.cast_pos.2 (zero_lt_one.trans hq)) f
  simp only [id_eq] at step
  rw [step, JetSteps.output_fixed_nodes N (σ f) _ _ s _ (hn f),
    step_smul_of_ne_zero (inv_ne_zero pos.ne'),
    integral N (fun v => integerInput q f (z v)) (σ f s) (f * q ^ f) (fun _ _ => integral_clipRound _ _)]
  simp only [NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_natCast, div_inv_eq_mul]

variable {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]

private theorem inverseFrobenius_shift (f j : ℕ) (t : K) :
    inverseFrobenius K p (f + j) (t ^ p ^ j : K) = inverseFrobenius K p f t := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_mul, Nat.add_succ]
    change (↑(((frobeniusEquiv K p).symm^[f + j + 1]) ((t ^ p ^ j) ^ p)) : OnePoint K) = _
    rw [Function.iterate_succ_apply]
    have e : (frobeniusEquiv K p).symm ((t ^ p ^ j) ^ p) = t ^ p ^ j :=
      (frobeniusEquiv K p).symm_apply_apply _
    rw [e]
    exact ih

theorem HasJetLimits.movingScale (h : J.HasJetLimits (M := M) ⊥ id p (inverseFrobenius K p))
    (integral : J.IntegralJetSteps) (four : J.FourPointProbe) (N : Finset (OnePoint K))
    (hn : ∀ f, ∀ v ∈ N, inverseFrobenius K p f v = v)
    (z : OnePoint K → LatticeFiltration (M.Sub Unit)) (j : ℕ) (t : K) :
    J.interpolate N (fun v => (p : ℝ≥0) ^ j • z v) t =
      (p : ℝ≥0) ^ j • J.interpolate N z (t ^ p ^ j : K) := by
  let w := fun v => (p : ℝ≥0) ^ j • z v
  have hp := (Fact.out : p.Prime).one_lt
  have cancel (f : ℕ) (x : LatticeFiltration (M.Sub Unit)) :
      (p : ℝ≥0) ^ j • ((p : ℝ≥0) ^ (f + j))⁻¹ • x = ((p : ℝ≥0) ^ f)⁻¹ • x := by
    have ne : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    rw [← mul_smul, pow_add, mul_inv, mul_left_comm, mul_inv_cancel₀ ne, mul_one]
  have cont : Continuous fun x : LatticeFiltration (M.Sub Unit) => (p : ℝ≥0) ^ j • x :=
    continuous_scale.comp (continuous_const.prodMk continuous_id)
  have left := (cont.tendsto _).comp
    ((h.moving_tendsto integral hp N z (t ^ p ^ j : K) hn).comp (tendsto_add_atTop_nat j))
  have right := h.moving_tendsto integral hp N w t hn
  have errors := tendsto_finsetSum N fun v _ =>
    ((cont.tendsto _).comp ((scaledInput_tendsto hp (z v)).comp (tendsto_add_atTop_nat j))).dist
      (scaledInput_tendsto hp (w v))
  simp only [w, dist_self, Finset.sum_const_zero] at errors
  refine (tendsto_nhds_unique (left.congr_dist ?_) right).symm
  refine squeeze_zero (fun _ => dist_nonneg) (fun f => ?_) errors
  simp only [Function.comp_apply, scaledInput, cancel, inverseFrobenius_shift]
  simp only [MetricCone.dist_smul]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (J.sharp_dist four _ _ _ _) (by positivity)

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
