import RationalAbc.LocalEstimate.ThirdFlag
import RationalAbc.LocalEstimate.PrimeScaling
import RationalAbc.TripleApproximation

/-!
# Sampling the directions at zero, one and infinity

At mesh p⁻ʲ the opposite filtrations D(0) and D(∞) supply the
upper and lower cuts of an integer resolution. The action must
carry the upper cuts to the sampled steps of D(1) by the lower
shear at one. The resolution gives projection stability. Splitting
along the other two pairs gives coefficient stability. We assume
all distinct directions opposite and D(0) and D(1) atomless.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Function Matrix RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel Coordinates.GaussianGrid ValuedSpace LatticeFiltration
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

open GapFrame WeightAction
variable {K : Type} [Field K] {M : ValuedSpace.{0} K} {p : ℕ} [Fact p.Prime]

-- Project 11 · P.M93192 · lines 19–29
open Classical in
def referenceNodes (p : ℕ) [Fact p.Prime] : Finset (OnePoint (ZMod p)) :=
  {((0 : ZMod p) : OnePoint _), ((1 : ZMod p) : OnePoint _), OnePoint.infty}

theorem referenceNodes_card : (referenceNodes p).card = 3 := by
  classical
  exact Finset.card_eq_three.2 ⟨(0 : ZMod p), (1 : ZMod p), _, by simp, OnePoint.coe_ne_infty _,
    OnePoint.coe_ne_infty _, by unfold referenceNodes; congr⟩

/-- The action required for a third flag. No compatibility with
backgrounds is assumed here. Compare P.M74278 lines 17–22. -/
def RealizesThirdFlag (P : IntegerResolution M) (F : ℤ → M.Sub Unit) : Prop :=
  ∃ ρ : SpecialLinearGroup (Fin 2) K →* M.toSubmoduleModel.endomorphismAlgebraˣ,
    Nonempty (WeightAction P ρ) ∧ ∀ i, (P.atLeast i).mapEnd (ρ (lower 1)).1 = F i

-- Project 11 · P.M83922 · lines 41–42
private theorem zero_step (P : IntegerResolution M)
    (ρ : SpecialLinearGroup (Fin 2) K →* M.toSubmoduleModel.endomorphismAlgebraˣ) (a : ℝ) :
    (weightDirection P ρ (0 : K)).step a = P.atLeast ⌈a - 1 / 2⌉ := by
  have zero : targetFrame ((0 : K) : OnePoint K) = 1 := by
    change lower (0 : K) = 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [lower]
  rw [weightDirection_step, zero, map_one, Units.val_one, Sub.mapEnd_one]

variable [Infinite K] [Algebra (ZMod p) K]

-- Project 11 · P.M93192 · lines 39–68 and 114–122
theorem sampled_flags (D : OnePoint (ZMod p) → M.UnitFiltration)
    (opp : ∀ v w, v ≠ w → D v ⊞₂ D w = 0)
    (zero : ∀ a, (D (0 : ZMod p)).distribution {a} = 0)
    (one : ∀ a, (D (1 : ZMod p)).distribution {a} = 0)
    (j : ℕ)
    (build : ∀ P : IntegerResolution M,
      (∀ i : ℤ, P.atLeast i = (D (0 : ZMod p)).step (i / (p : ℝ) ^ j)) →
      (∀ i : ℤ, P.below i = (D OnePoint.infty).step (-(i / (p : ℝ) ^ j))) →
      RealizesThirdFlag P (fun i => (D (1 : ZMod p)).step (i / (p : ℝ) ^ j))) :
    ∃ (P : IntegerResolution M) (ρ : SpecialLinearGroup (Fin 2) K →* M.toSubmoduleModel.endomorphismAlgebraˣ)
      (A : WeightAction P ρ), (∀ y ∈ tripleBackground D, ∀ a, A.Admissible (y.step a)) ∧
        ∀ v ∈ (referenceNodes p).map (primeNodes K p), ∀ a,
        (weightDirection P ρ v).step a =
          (D (invFun (primeNodes K p) v)).step ((⌈a - 1 / 2⌉ : ℤ) / (p : ℝ) ^ j) := by
  have pos : (0 : ℝ) < p ^ j := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j
  have pair : IsOpposite (D (0 : ZMod p)) (D OnePoint.infty) := opp _ _ (by simp)
  have left : IsOpposite (D (1 : ZMod p)) (D OnePoint.infty) := opp _ _ (by simp)
  have right : IsOpposite (D (1 : ZMod p)) (D (0 : ZMod p)) := opp _ _ (by simp)
  obtain ⟨P, hi, lo, stable⟩ := exists_resolution_of_opposite pair (inv_pos.2 pos)
  simp only [← div_eq_mul_inv, zero, forall_const] at hi lo
  obtain ⟨ρ, ⟨A⟩, third⟩ := build P hi lo
  refine ⟨P, ρ, A, ?_, ?_⟩
  · intro y hy a
    refine A.admissible_from_flags _ third (stable _ (hy.2.1 a)) (fun i => ?_) (fun i => ?_)
    · rw [lo]
      exact ⟨left.isCompl_of_no_atom (one _), (left.cancelsOnIndicator_iff_split _).1 (hy.2.2 a) _ (one _)⟩
    rw [hi, Int.cast_neg, neg_div]
    exact ⟨right.isCompl_of_no_atom (one _), (right.cancelsOnIndicator_iff_split _).1 (hy.1 a).symm _ (one _)⟩
  intro v hv a
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hv
  rw [leftInverse_invFun (primeNodes K p).injective x]
  classical
  simp only [referenceNodes, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · have at_zero : primeNodes K p (0 : ZMod p) = (0 : K) :=
      congrArg OnePoint.some (map_zero (algebraMap (ZMod p) K))
    rw [at_zero, zero_step, hi]
  · have at_one : primeNodes K p (1 : ZMod p) = (1 : K) :=
      congrArg OnePoint.some (map_one (algebraMap (ZMod p) K))
    rw [at_one, weightDirection_step]
    exact third _
  rw [show primeNodes K p OnePoint.infty = OnePoint.infty from rfl, A.infinity_direction,
    P.step_lowerFiltration, lo, Int.cast_neg, neg_div, neg_neg]

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
