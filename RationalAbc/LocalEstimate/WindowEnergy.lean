import RationalAbc.LocalEstimate.ReferenceFlags
import RationalAbc.LocalEstimate.FiltrationIndicators
import RationalAbc.PairApproximation

/-!
# A uniform linear bound along powers of p

At scale Λ the three exact inputs have size of order Λ. Rounding
and truncating them eventually costs a bounded amount in distance,
including the unit shift at infinity. The sharp interpolation estimate
adds the three input errors. At Λ = p^j the fixed value at node 1
and PrimeScale give the exact answer. This bounds the energy by EΛ
with E uniform in j once the truncation exceeds a threshold for j.

The energy below uses the interpolator itself. Identifying its output
with the finite coefficient construction in the window estimate is a
separate step.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Filter Topology Function RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open ValuedSpace LatticeFiltration
open scoped NNReal
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

-- Project 11 · P.M56535 · lines 16–38
theorem dist_translate_one (x : M.UnitFiltration) :
    dist (x.translate 1) x = √(totalValue (M.Sub Unit)) := by
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_eq, ← coneInner_self, ← coneInner_self,
    coneInner_translate_left, coneInner_translate_right, coneInner_translate_left, firstMoment_translate]
  congr 1
  ring
-- Here left names the rounded first argument of dist.
theorem eventually_clipRound_left (z : M.UnitFiltration) :
    ∀ᶠ R : ℕ in atTop, dist (clipRound R z) z ≤ √(totalValue (M.Sub Unit)) + 1 := by
  filter_upwards [(dist_truncate_nat_tendsto_zero z).eventually_le_const one_pos] with R hR
  refine (dist_triangle_left _ _ (z.truncate R)).trans (add_le_add ?_ (by rwa [dist_comm]))
  exact (dist_discretize_le one_pos _).trans_eq (one_mul _)

theorem energy_le {x y z : M.UnitFiltration} {c : ℝ}
    (hx : dist x z ≤ c) (hy : dist y z ≤ 3 * c) :
    (coneNorm x ^ 2 - coneNorm y ^ 2) / 2 ≤ 4 * c * (coneNorm z + 2 * c) := by
  have h₁ : coneNorm x ≤ dist x z + coneNorm z := dist_triangle x z 0
  have h₂ : coneNorm y ≤ dist y z + coneNorm z := dist_triangle y z 0
  have h₃ : coneNorm z ≤ dist y z + coneNorm y := dist_comm y z ▸ dist_triangle z y 0
  have hc : 0 ≤ c := dist_nonneg.trans hx
  have h₄ : (coneNorm x - coneNorm y) * (coneNorm x + coneNorm y) ≤ 4 * c * (2 * coneNorm z + 4 * c) :=
    mul_le_mul (by linarith) (by linarith) (add_nonneg (coneNorm_nonneg x) (coneNorm_nonneg y)) (by positivity)
  linarith

variable {p : ℕ} [Fact p.Prime] {Y : Type} [MetricSpace Y] [MetricCone Y]
  (J : ProjectiveInterpolation K (LatticeFiltration (M.Sub Unit)) Y)
  (e : OnePoint (ZMod p) ↪ OnePoint K) (D : OnePoint (ZMod p) → M.UnitFiltration)

-- Project 11 · P.M53369 · lines 105–107 on the three reference nodes
open Classical in
def roundedInput (Λ : ℝ≥0) (R : ℕ) (v : OnePoint K) : M.UnitFiltration :=
  let z := Λ • D (invFun e v)
  clipRound R (if invFun e v = OnePoint.infty then z.translate 1 else z)

/-- Half the loss in squared norm at node 1. The nonzero
witness keeps the same domain as the finite window estimate. -/
def windowEnergy (Λ : ℝ≥0) (_ : Λ ≠ 0) (R : ℕ) : ℝ :=
  (coneNorm (clipRound R (Λ • D (1 : ZMod p))) ^ 2 -
    coneNorm (J.interpolate ((referenceNodes p).map e) (roundedInput e D Λ R) (e (1 : ZMod p))) ^ 2) / 2

-- Project 11 · P.M05655 · lines 24–51 and P.M56535 · lines 75–93
theorem linear_windowEnergy_middle (four : J.FourPointProbe) (scale : J.PrimeScale e)
    (fixed : J.interpolate ((referenceNodes p).map e) (fun v => D (invFun e v)) (e (1 : ZMod p)) = D (1 : ZMod p)) :
    ∃ E : ℝ, ∀ (j : ℕ) (h : (p : ℝ≥0) ^ j ≠ 0),
      ∀ᶠ R in atTop, windowEnergy J e D _ h R ≤ E * (↑((p : ℝ≥0) ^ j) : ℝ) := by
  let c := 2 * √(totalValue (M.Sub Unit)) + 1
  have μ := Real.sqrt_nonneg (totalValue (M.Sub Unit))
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨4 * c * (coneNorm (D (1 : ZMod p)) + 2 * c), fun j h => ?_⟩
  let Λ := (p : ℝ≥0) ^ j
  let N := (referenceNodes p).map e
  let z := fun v => Λ • D (invFun e v)
  have exact_output : J.interpolate N z (e (1 : ZMod p)) = Λ • D (1 : ZMod p) := by
    exact (scale (referenceNodes p) j (1 : ZMod p) (fun v => D (invFun e v))).symm.trans
      (congrArg (Λ • ·) fixed)
  have approx : ∀ᶠ R : ℕ in atTop, ∀ v ∈ N, dist (roundedInput e D Λ R v) (z v) ≤ c := by
    refine (eventually_all_finset N).2 fun v _ => ?_
    classical
    by_cases hv : invFun e v = OnePoint.infty
    · filter_upwards [eventually_clipRound_left ((z v).translate 1)] with R hR
      have ht := dist_triangle (clipRound R ((z v).translate 1)) ((z v).translate 1) (z v)
      rw [dist_translate_one] at ht
      simp only [roundedInput, ite_eq_left hv]
      exact ht.trans (by unfold c; linarith)
    filter_upwards [eventually_clipRound_left (z v)] with R hR
    simp only [roundedInput, ite_eq_right hv]
    exact hR.trans (by unfold c; linarith)
  filter_upwards [eventually_clipRound_left (Λ • D (1 : ZMod p)), approx] with R hx ha
  have hy : dist (J.interpolate N (roundedInput e D Λ R) (e (1 : ZMod p))) (Λ • D (1 : ZMod p)) ≤ 3 * c := by
    rw [← exact_output]
    refine (J.sharp_dist four N _ _ _).trans ((Finset.sum_le_card_nsmul _ _ _ ha).trans_eq ?_)
    rw [show N.card = 3 by simp only [N, Finset.card_map, referenceNodes_card], nsmul_eq_mul]
    norm_num
  have scaled : (1 : ℝ≥0) ≤ Λ := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hΛ : (1 : ℝ) ≤ Λ := scaled
  refine (energy_le (hx.trans (show _ ≤ c by unfold c; linarith)) hy).trans ?_
  rw [coneNorm_smul, mul_assoc (4 * c)]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

/-- Apply the node 1 estimate when all three reference values are fixed. -/
theorem linear_windowEnergy (four : J.FourPointProbe) (scale : J.PrimeScale e)
    (fixed : J.ThreeNodeFixed e D) :
    ∃ E : ℝ, ∀ (j : ℕ) (h : (p : ℝ≥0) ^ j ≠ 0),
      ∀ᶠ R in atTop, windowEnergy J e D _ h R ≤ E * (↑((p : ℝ≥0) ^ j) : ℝ) :=
  linear_windowEnergy_middle J e D four scale (fixed (1 : ZMod p))

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
