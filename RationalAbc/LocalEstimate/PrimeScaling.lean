import RationalAbc.LocalEstimate.EvenTransfer
import RationalAbc.LocalEstimate.JetLimits
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Finite.Basic

/-!
# Recovering prime-power scaling from the finite interpolation formula

For nodes and a query in the prime field, inverse Frobenius leaves all
the matrices unchanged. The integral formula therefore identifies the
stage at f with interpolation on the integer inputs, divided by p^f.
Compare this expression for p^j • z at f with the one for z at f+j.
The precision R = f * p^f changes between the stages. The four-point
estimate compares the two interpolations directly.

In this adaptation of P.M12300:91–101, primeScale assumes the integral
formula, jet limits and four-point probe. It allows any parameter maps σ
fixing the image of e. The last lemma verifies this for inverse Frobenius.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Filter Topology RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open LatticeFiltration
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

variable {K Y : Type} [Field K] [MetricSpace Y] [MetricCone Y] {M : ValuedSpace.{0} K}

-- Project 11 · P.M12300 · lines 33–35
-- The right side expands P.M67832 lines 32–33 via P.M49581 line 285.
def IntegralJetSteps (J : ProjectiveInterpolation K (LatticeFiltration (M.Sub Unit)) Y) : Prop :=
  ∀ (N : Finset (OnePoint K)) (z : OnePoint K → LatticeFiltration (M.Sub Unit))
    (s : OnePoint K) (R : ℕ), (∀ v ∈ N, IntegralLevels (z v) R) → ∀ a,
    (J.interpolate N z s).step a =
      JetSteps.output N id R ⊥ (fun v => (z v).step) s a

namespace JetSteps

-- New specialization of the fixed-node argument in P.M12300 lines 94–101.
theorem output_of_fixed (N : Finset (OnePoint K)) (σ : OnePoint K → OnePoint K)
    (R : ℕ) (z : OnePoint K → ℝ → M.Sub Unit) (s : OnePoint K) (a : ℝ)
    (hn : ∀ v ∈ N, σ v = v) (hs : σ s = s) :
    output N σ R ⊥ z s a = output N id R ⊥ z s a := by
  have den : denominator N σ R = denominator N id R :=
    Finset.prod_congr rfl fun v hv => by rw [hn v hv, id_eq]
  have nodes (e : ℕ) : constraints N σ R ⊥ z e = constraints N id R ⊥ z e := by
    apply iInf_congr
    intro v
    rw [hn v v.property, id_eq]
  simp only [output, coefficients, span, nodes, den, hs, id_eq]

end JetSteps

variable {J : ProjectiveInterpolation K (LatticeFiltration (M.Sub Unit)) Y}
  {q : ℕ} {σ : ℕ → OnePoint K → OnePoint K}

/-- With fixed nodes and query, the integral and jet hypotheses identify one sequence. -/
theorem HasJetLimits.fixed_tendsto (h : J.HasJetLimits (M := M) ⊥ id q σ)
    (integral : J.IntegralJetSteps) (hq : 1 < q) (N : Finset (OnePoint K))
    (z : OnePoint K → LatticeFiltration (M.Sub Unit)) (s : OnePoint K)
    (hn : ∀ f, ∀ v ∈ N, σ f v = v) (hs : ∀ f, σ f s = s) :
    Tendsto (fun f => ((q : ℝ≥0) ^ f)⁻¹ • J.interpolate N (fun v => integerInput q f (z v)) s)
      atTop (𝓝 (J.interpolate N z s)) := by
  obtain ⟨y, lim, step⟩ := h N z s
  refine lim.congr fun f => LatticeFiltration.ext (funext fun a => ?_)
  have pos : 0 < (q : ℝ≥0) ^ f := pow_pos (Nat.cast_pos.2 (zero_lt_one.trans hq)) f
  simp only [id_eq] at step
  rw [step, JetSteps.output_of_fixed N (σ f) _ _ s _ (hn f) (hs f),
    step_smul_of_ne_zero (inv_ne_zero pos.ne'),
    integral N (fun v => integerInput q f (z v)) s (f * q ^ f) (fun _ _ => integral_clipRound _ _)]
  simp only [NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_natCast, div_inv_eq_mul]

variable {p : ℕ} [Fact p.Prime]

private theorem cancel_scales (j f : ℕ) (x : LatticeFiltration (M.Sub Unit)) :
    (p : ℝ≥0) ^ j • ((p : ℝ≥0) ^ (f + j))⁻¹ • x = ((p : ℝ≥0) ^ f)⁻¹ • x := by
  have ne : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  rw [← mul_smul, pow_add, mul_inv, mul_left_comm, mul_inv_cancel₀ ne, mul_one]

/-- Compare at two precisions. Only the original inputs need to
converge, as sharp distance then controls the normalized outputs. -/
theorem HasJetLimits.primeScale (h : J.HasJetLimits (M := M) ⊥ id p σ)
    (integral : J.IntegralJetSteps) (four : J.FourPointProbe)
    (e : OnePoint (ZMod p) ↪ OnePoint K) (fixed : ∀ f v, σ f (e v) = e v) :
    J.PrimeScale e := by
  intro C j s z
  let N := C.map e
  let w := fun v => (p : ℝ≥0) ^ j • z v
  have hn (f : ℕ) : ∀ v ∈ N, σ f v = v := by
    intro v hv
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hv
    exact fixed f u
  have hp := (Fact.out : p.Prime).one_lt
  have cont : Continuous fun x : LatticeFiltration (M.Sub Unit) => (p : ℝ≥0) ^ j • x :=
    continuous_scale.comp (continuous_const.prodMk continuous_id)
  have left := (cont.tendsto _).comp
    ((h.fixed_tendsto integral hp N z (e s) hn (fun f => fixed f s)).comp (tendsto_add_atTop_nat j))
  have right := h.fixed_tendsto integral hp N w (e s) hn (fun f => fixed f s)
  have errors := tendsto_finsetSum N fun v _ =>
    ((cont.tendsto _).comp ((scaledInput_tendsto hp (z v)).comp (tendsto_add_atTop_nat j))).dist
      (scaledInput_tendsto hp (w v))
  simp only [w, dist_self, Finset.sum_const_zero] at errors
  refine tendsto_nhds_unique (left.congr_dist ?_) right
  refine squeeze_zero (fun _ => dist_nonneg) (fun f => ?_) errors
  simp only [Function.comp_apply, scaledInput, cancel_scales]
  simp only [MetricCone.dist_smul]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (J.sharp_dist four _ _ _ _) (by positivity)

section PrimeField

variable (K p) [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]

-- Project 11 · P.M67832 · lines 44–48
def primeNodes : OnePoint (ZMod p) ↪ OnePoint K :=
  ⟨OnePoint.map (algebraMap (ZMod p) K), Option.map_injective (algebraMap (ZMod p) K).injective⟩

-- Project 11 · P.M75980 · lines 52–58
def inverseFrobenius (f : ℕ) : OnePoint K → OnePoint K :=
  OnePoint.map ((frobeniusEquiv K p).symm^[f])

-- Project 11 · P.M12300 · lines 23–29
theorem inverseFrobenius_fixed (f : ℕ) (v : OnePoint (ZMod p)) :
    inverseFrobenius K p f (primeNodes K p v) = primeNodes K p v := by
  cases v with
  | infty => rfl
  | coe x =>
    have fixed : frobeniusEquiv K p (algebraMap (ZMod p) K x) = algebraMap (ZMod p) K x := by
      change (algebraMap (ZMod p) K x) ^ p = _
      rw [← map_pow, ZMod.pow_card]
    have inv : (frobeniusEquiv K p).symm (algebraMap (ZMod p) K x) = algebraMap (ZMod p) K x :=
      (congrArg (frobeniusEquiv K p).symm fixed.symm).trans ((frobeniusEquiv K p).symm_apply_apply _)
    exact congrArg (fun a : K => (a : OnePoint K)) (Function.iterate_fixed inv f)

end PrimeField

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
