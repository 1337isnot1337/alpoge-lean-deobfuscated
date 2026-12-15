import RationalAbc.LocalEstimate.IndicatorTriangle
import RationalAbc.LocalEstimate.DoubleModel

/-!
# Interpolating the new half-indicators

For a vector w in the old space, use the two coefficients (w,0)
and (0,w). Evaluation gives (w,tw) at a finite t and (0,w) at
infinity. This one test section therefore meets every line constraint.
Its values at the query exhaust the line there. This supplies precisely
the second-step bound for the indicator argument.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Function RationalAbcReading.Lifts
open RationalAbcReading.LocalGeometry.LinearSystems
open ValuedSpace LatticeFiltration
open scoped NNReal

noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.AtomRemoval

open JetSteps
namespace DoubleModel

variable {K Y : Type} [Field K] [MetricSpace Y] [MetricCone Y]
  (M : ValuedSpace.{0} K)

-- Project 11 · P.M69405 · lines 66–90, with columns as coefficients
def sectionVector (w : M.W) : Fin 2 → (space M).W :=
  ![![w, 0], ![0, w]]

theorem evaluate_section (s : OnePoint K) (w : M.W) :
    matrixAction (space M).W (evaluation (representative s) 2) (sectionVector M w) =
      fun _ k => direction s k • w := by
  funext j k
  change (∑ i : Fin 2, evaluation (representative s) 2 j i •
    (sectionVector M w i : Fin 2 → M.W)) k = _
  have both (a b : K) :
      a • ![w, (0 : M.W)] + b • ![0, w] = ![a • w, b • w] := by
    funext l
    fin_cases l <;> simp
  rw [Fin.sum_univ_two]
  refine (congrFun (both (evaluation (representative s) 2 j 0)
    (evaluation (representative s) 2 j 1)) k).trans ?_
  fin_cases k <;> simp [evaluation, direction]

variable [DecidableEq (OnePoint K)]
  {J : ProjectiveInterpolation K (space M).UnitFiltration Y}

-- Project 11 · P.M18442 · lines 75–83
theorem second_step (integral : J.IntegralJetSteps) (s : OnePoint K) :
    line M s ≤ (J.interpolate (nodes K) (fun v => indicatorFiltration (line M v)) s).step 2 := by
  intro x hx
  obtain ⟨w, rfl⟩ := (mem_line M).1 hx
  have test := linear_test integral (nodes K) (by simp [nodes]) (line M) s (sectionVector M w)
    fun v _ => by rw [evaluate_section]; exact (mem_line M).2 ⟨w, rfl⟩
  rw [evaluate_section, nodes_card] at test
  norm_num at test
  exact test

-- Project 11 · P.M69405 · lines 101–109, via the half-intersection formula
omit [DecidableEq (OnePoint K)] in
theorem value_line (hM : M.totalValue = 1) (s : OnePoint K) : val (line M s) = 1 / 2 := by
  have h := half M ⊤ s
  rw [(repeatHom M).app_top, top_inf_eq] at h
  exact h.trans (congrArg (fun r : ℝ => r / 2) (mass M hM))

-- Project 11 · P.M18442 · lines 95–99
theorem interpolate_half (integral : J.IntegralJetSteps) (mono : J.PreservesSteps)
    (four : J.FourPointProbe) (hM : M.totalValue = 1) (s : OnePoint K) :
    J.interpolate (nodes K) (fun v => halfIndicator (line M v)) s = halfIndicator (line M s) :=
  centered_result integral mono (mass M hM) (line M) (value_line M hM)
    (disjoint M (by simp)) four s (second_step M integral s)

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

-- Project 11 · P.M18442 · lines 20–34
open Classical in
theorem map_nodes :
    (nodes (ZMod p)).map (primeNodes K p) = nodes K := by
  have zero : primeNodes K p (0 : ZMod p) = (0 : K) :=
    congrArg OnePoint.some (map_zero (algebraMap (ZMod p) K))
  have one : primeNodes K p (1 : ZMod p) = (1 : K) :=
    congrArg OnePoint.some (map_one (algebraMap (ZMod p) K))
  have inf : primeNodes K p .infty = .infty := rfl
  simp only [nodes, Finset.map_insert, Finset.map_singleton, zero, one, inf]

open Classical in
theorem fixed_half (integral : J.IntegralJetSteps) (mono : J.PreservesSteps)
    (four : J.FourPointProbe) (hM : M.totalValue = 1) :
    J.ThreeNodeFixed (primeNodes K p)
      (fun s => halfIndicator (line M (primeNodes K p s))) := by
  intro s
  let e := primeNodes K p
  let N := nodes (ZMod p)
  have eq : ({((0 : ZMod p) : OnePoint _), ((1 : ZMod p) : OnePoint _), .infty} :
      Finset (OnePoint (ZMod p))) = N := Finset.insert_comm _ _ _
  rw [eq]
  refine (J.interpolate_congr _ _ (fun v => halfIndicator (line M v)) _ ?_).trans ?_
  · intro v hv
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.1 hv
    rw [leftInverse_invFun e.injective u]
  · rw [show N.map e = nodes K from map_nodes]
    exact interpolate_half M integral mono four hM _

end DoubleModel

-- Project 11 · P.M18442 · lines 36–43
open Classical in
theorem fixed_inverse_power {K Y : Type} [Field K] [MetricSpace Y] [MetricCone Y]
    {p : ℕ} [Fact p.Prime] {M : ValuedSpace.{0} K}
    {J : ProjectiveInterpolation K M.UnitFiltration Y} {e : OnePoint (ZMod p) ↪ OnePoint K}
    (scale : J.PrimeScale e) {D : OnePoint (ZMod p) → M.UnitFiltration}
    (fixed : J.ThreeNodeFixed e D) (i : ℕ) :
    J.ThreeNodeFixed e (fun s => ((p : ℝ≥0) ^ i)⁻¹ • D s) := by
  intro s
  have ne : (p : ℝ≥0) ^ i ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have h := scale {((0 : ZMod p) : OnePoint _), ((1 : ZMod p) : OnePoint _), .infty} i s
    (fun v => ((p : ℝ≥0) ^ i)⁻¹ • D (invFun e v))
  simp only [← mul_smul, mul_inv_cancel₀ ne, one_smul] at h
  have eq := congrArg (fun z => ((p : ℝ≥0) ^ i)⁻¹ • z) (h.trans (fixed s))
  simpa only [← mul_smul, inv_mul_cancel₀ ne, one_smul] using eq

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.AtomRemoval
