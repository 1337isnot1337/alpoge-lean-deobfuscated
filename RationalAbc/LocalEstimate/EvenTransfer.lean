import RationalAbc.PairApproximation
import RationalAbc.InterpolationTransfer
import RationalAbc.ScoreSelection
import RationalAbc.FrobeniusScore

/-!
# From even weights to the real fibre formula

Multiply all levels by p^j. Round the weights down to even integers,
and replace the background filtrations by integer steps after a common
cutoff. The interpolation error in the magnified picture is bounded
independently of j. On dividing back by p^j it goes to zero.

The fibre proof assumes EvenFibre, PrimeScale, the four-point probe,
a common norm for the directions at the nodes, and admissibility of
⊤ and ⊥. The full transfer law also needs orthogonality.

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M04596.
-/

open Filter Topology RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open LatticeFiltration
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
open ProjectiveScore

variable {A : Type} [CompleteValuedLattice A] {p : ℕ} [Fact p.Prime]

-- Project 11 · P.M04596 · line 16
theorem dist_box_fixed (x y y' : LatticeFiltration A) :
    dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by simpa using dist_box_le x y x y'

-- Project 11 · P.M04596 · lines 18–24
theorem clipRound_mem {U : A → Prop} (top : U ⊤) (bot : U ⊥)
    {y : LatticeFiltration A} (hy : ∀ a, U (y.step a)) {c : ℝ≥0} (hc : c ≠ 0) (R : ℕ) (a : ℝ) :
    U ((clipRound R (c • y)).step a) := by
  rw [clipRound, step_discretize, step_truncate, step_smul_of_ne_zero hc]
  split_ifs
  exacts [top, hy _, bot]

-- Project 11 · P.M04596 · lines 26–30
theorem eventually_clipRound (z : LatticeFiltration A) :
    ∀ᶠ R : ℕ in atTop, dist z (clipRound R z) ≤ 1 + √(totalValue A) := by
  filter_upwards [(dist_truncate_nat_tendsto_zero z).eventually_le_const one_pos] with R hR
  exact (dist_triangle _ (z.truncate R) _).trans
    (add_le_add hR ((dist_discretize_le one_pos _).trans_eq (one_mul _)))

-- Project 11 · P.M04596 · lines 34–42
omit [Fact p.Prime] in
theorem evenWeight_error (ω : OnePoint (ZMod p) → ℝ≥0) (j : ℕ) (v : OnePoint (ZMod p)) :
    |(((p : ℝ≥0) ^ j * ω v : ℝ≥0) : ℝ) - (evenWeight p ω j v : ℝ≥0)| ≤ 2 := by
  push_cast
  change |(p : ℝ) ^ j * ω v - (roundedWeight p (ω v) j : ℝ)| ≤ 2
  rw [abs_le]
  constructor <;> linarith [roundedWeight_le p (ω v) j, lt_roundedWeight_add_two p (ω v) j]

-- Project 11 · P.M04596 · lines 44–64
/-- At gain zero even a moving direction converges after scaling,
since the unscaled norms are all the same. -/
theorem weighted_direction_limit {X : Type*} [MetricSpace X] [MetricCone X]
    (x : OnePoint (ZMod p) → X) {r : ℝ} (hx : ∀ v, coneNorm (x v) = r)
    (C : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0)
    {f g : ℕ → Polynomial (ZMod p)} (win : ∀ j, Maximizes (evenWeight p ω j) C (f j) (g j))
    (s : OnePoint (ZMod p)) :
    Tendsto (fun j => (((p : ℝ≥0) ^ j)⁻¹ * ((score (evenWeight p ω j) C (f j) (g j)).toNat : ℝ≥0)) •
      x (projectiveMap (f j) (g j) s)) atTop (𝓝 (limitingGain C ω • x (limitingMap C ω s))) := by
  obtain ⟨gain, stable⟩ := maximizing_sequence_spec C ω f g win
  have coef : Tendsto (fun j => ((p : ℝ≥0) ^ j)⁻¹ *
      ((score (evenWeight p ω j) C (f j) (g j)).toNat : ℝ≥0)) atTop (𝓝 (limitingGain C ω)) := by
    refine NNReal.tendsto_coe.1 (gain.congr fun j => ?_)
    obtain ⟨f₀, g₀, best, nonneg⟩ := exists_nonnegative_maximizer _ (evenWeight_even ω j) C
    have cast : ((score (evenWeight p ω j) C (f j) (g j)).toNat : ℝ) =
        score (evenWeight p ω j) C (f j) (g j) := by
      exact_mod_cast Int.toNat_of_nonneg (nonneg.trans ((win j).2 f₀ g₀ best.1))
    push_cast
    rw [cast, div_eq_inv_mul]
  rcases (show 0 ≤ limitingGain C ω from zero_le).eq_or_lt with zero | pos
  · rw [← zero, MetricCone.zero_smul', tendsto_iff_dist_tendsto_zero]
    have lim := (NNReal.tendsto_coe.2 coef).mul_const r
    rw [← zero, NNReal.coe_zero, zero_mul] at lim
    exact lim.congr fun j => by
      rw [← hx (projectiveMap (f j) (g j) s), ← coneNorm_smul, coneNorm]
  · have lim := (continuous_scale.tendsto (limitingGain C ω, x (limitingMap C ω s))).comp
      (coef.prodMk_nhds tendsto_const_nhds)
    exact lim.congr' ((stable pos).mono fun j hj => by simp only [hj, Function.comp_apply])

variable {K Y : Type} [MetricSpace Y] [MetricCone Y]
  (J : ProjectiveInterpolation K (LatticeFiltration A) Y)
  (e : OnePoint (ZMod p) ↪ OnePoint K)
  (L : OnePoint K → LatticeFiltration A) (U : A → Prop)

-- Project 11 · P.M12300 · lines 91–101
-- Project 11 · P.M04596 · lines 85–87
def PrimeScale : Prop :=
  ∀ (C : Finset (OnePoint (ZMod p))) (j : ℕ) (s : OnePoint (ZMod p))
    (z : OnePoint K → LatticeFiltration A),
    (p : ℝ≥0) ^ j • J.interpolate (C.map e) z (e s) =
      J.interpolate (C.map e) (fun v => (p : ℝ≥0) ^ j • z v) (e s)

-- Project 11 · P.M14438 · lines 60–66
/-- For integral backgrounds with U-admissible steps at the nodes e v,
use even weights and a maximizing pair. The embedding e is arbitrary. -/
def EvenFibre : Prop :=
  ∀ (C : Finset (OnePoint (ZMod p))) (n : OnePoint (ZMod p) → ℕ)
    (f g : Polynomial (ZMod p)), Maximizes (fun v => 2 * n v) C f g →
    ∀ z z' : OnePoint K → LatticeFiltration A, (∀ v ∈ C, ∃ R, IntegralLevels (z (e v)) R) →
    (∀ v ∈ C, ∀ a, U ((z (e v)).step a)) →
    (∀ v ∈ C, z' (e v) = ((2 * n v : ℕ) : ℝ≥0) • L (e v) ⊞₂ z (e v)) → ∀ s,
    J.interpolate (C.map e) z' (e s) =
      ((score (fun v => 2 * n v) C f g).toNat : ℝ≥0) • L (e (projectiveMap f g s)) ⊞₂
        J.interpolate (C.map e) z (e s)

variable {L U} {r : ℝ} (norm : ∀ v, coneNorm (L (e v)) = r) (top : U ⊤) (bot : U ⊥)
  (four : J.FourPointProbe) (scale : J.PrimeScale e) (finite : J.EvenFibre e L U)
  (C : Finset (OnePoint (ZMod p))) {y : OnePoint K → LatticeFiltration A}
  (hy : ∀ v ∈ C, ∀ a, U ((y (e v)).step a))
  {ω : OnePoint (ZMod p) → ℝ≥0} {w : OnePoint K → ℝ≥0}
  (hw : ∀ v ∈ C, w (e v) = ω v) (s : OnePoint (ZMod p))

include norm top bot four scale finite

-- Project 11 · P.M04596 · lines 71–104
include hy hw in
theorem even_fibre_error (j : ℕ) {f g : Polynomial (ZMod p)} (win : Maximizes (evenWeight p ω j) C f g) :
    dist ((p : ℝ≥0) ^ j • J.interpolate (C.map e) (fun v => w v • L v ⊞₂ y v) (e s))
      (((score (evenWeight p ω j) C f g).toNat : ℝ≥0) • L (e (projectiveMap f g s)) ⊞₂
        (p : ℝ≥0) ^ j • J.interpolate (C.map e) y (e s)) ≤ C.card * (2 * r + 2 * (1 + √(totalValue A))) := by
  have ne : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨R, hR⟩ := (((C.map e).eventually_all).2 fun v _ =>
    eventually_clipRound ((p : ℝ≥0) ^ j • y v)).exists
  let z := fun v => clipRound R ((p : ℝ≥0) ^ j • y v)
  let a := Function.extend e (evenWeight p ω j) 0
  have ha : ∀ v, a (e v) = evenWeight p ω j v := e.injective.extend_apply _ _
  have eq := finite C (fun v => ⌊(p : ℝ≥0) ^ j * ω v / 2⌋₊) f g win
    z (fun v => (a v : ℝ≥0) • L v ⊞₂ z v) (fun v _ => ⟨R, integral_clipRound R _⟩)
    (fun v hv => clipRound_mem top bot (hy v hv) ne R) (fun v _ => by rw [ha, evenWeight]) s
  have bg : ∀ v ∈ C, dist ((p : ℝ≥0) ^ j • y (e v)) (z (e v)) ≤ 1 + √(totalValue A) :=
    fun v hv => hR _ (Finset.mem_map_of_mem _ hv)
  have joint := J.sharp_dist four (C.map e) (fun v => (p : ℝ≥0) ^ j • (w v • L v ⊞₂ y v))
    (fun v => (a v : ℝ≥0) • L v ⊞₂ z v) (e s)
  have back := J.sharp_dist four (C.map e) (fun v => (p : ℝ≥0) ^ j • y v) z (e s)
  rw [Finset.sum_map] at joint back
  replace back := back.trans (Finset.sum_le_card_nsmul C _ _ bg)
  replace joint := joint.trans (Finset.sum_le_card_nsmul C _ (2 * r + (1 + √(totalValue A))) fun v hv => by
    rw [smul_box, ← mul_smul, hw v hv, ha]
    refine (dist_box_le _ _ _ _).trans (add_le_add ?_ (bg v hv))
    rw [MetricCone.dist_smul_ray, ← coneNorm, norm]
    exact mul_le_mul_of_nonneg_right (evenWeight_error ω j v) ((coneNorm_nonneg (L (e v))).trans_eq (norm v)))
  rw [eq, nsmul_eq_mul] at joint
  rw [scale C j s, scale C j s]
  refine (dist_triangle _ _ _).trans ((add_le_add joint (dist_box_fixed _ _ _)).trans ?_)
  rw [nsmul_eq_mul, dist_comm] at back
  linarith only [back]

-- Project 11 · P.M04596 · lines 106–121
include hy hw in
theorem fibre_of_even :
    J.interpolate (C.map e) (fun v => w v • L v ⊞₂ y v) (e s) =
      limitingGain C ω • L (e (limitingMap C ω s)) ⊞₂ J.interpolate (C.map e) y (e s) := by
  obtain ⟨f, g, win⟩ := exists_maximizing_sequence ω C
  have star := weighted_direction_limit (fun v => L (e v)) norm C ω win s
  have sum := (continuous_box.tendsto (_, J.interpolate (C.map e) y (e s))).comp
    (star.prodMk_nhds tendsto_const_nhds)
  have small : Tendsto (fun j : ℕ => ((p : ℝ) ^ j)⁻¹ *
      (C.card * (2 * r + 2 * (1 + √(totalValue A))))) atTop (𝓝 0) := by
    have one : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    simpa using (tendsto_pow_atTop_atTop_of_one_lt one).inv_tendsto_atTop.mul_const _
  refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) small)) sum
  have ne : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have bound := mul_le_mul_of_nonneg_left
    (J.even_fibre_error e norm top bot four scale finite C hy hw s j (win j)) (((p : ℝ≥0) ^ j)⁻¹).coe_nonneg
  rw [← MetricCone.dist_smul, smul_box, inv_smul_smul₀ ne, inv_smul_smul₀ ne,
    ← mul_smul, dist_comm] at bound
  simpa using bound

theorem transfer_of_even
    (orth : ∀ y : LatticeFiltration A, (∀ a, U (y.step a)) →
      ∀ s t, s ≠ t → IsConeOrthogonal (L (e s)) (L (e t)) y) :
    J.TransferLaw e L {y | ∀ a, U (y.step a)} where
  fibre N _ h _ _ agrees t := J.fibre_of_even e norm top bot four scale finite N h agrees t
  cancels y h := orth y h

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
