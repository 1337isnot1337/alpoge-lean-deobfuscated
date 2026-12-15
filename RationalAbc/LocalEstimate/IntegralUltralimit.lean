import RationalAbc.LocalEstimate.JetUltraproduct
import RationalAbc.LocalEstimate.FiltrationUltralimit
import RationalAbc.LocalEstimate.QuotientInterpolation
import RationalAbc.LocalEstimate.PrimeScaling
import RationalAbc.IntegralMoment

/-!
# Passing integer jet interpolation to the limit

A real cut usually needs a left limit of classes. Integer jumps
simplify matters. Choose one real level strictly below the cut, still
with the same ceiling. Its step agrees with the step at the cut in
every model, so the left limit is that single class.

Now each integral input supplies the correct class at every step.
The jet calculation passes through those classes. Taking the left
limit just recovers the output filtration in the target model.
-/

open Filter RationalAbcReading.Lifts
open RationalAbcReading.LocalGeometry.LinearSystems
open ValuedSpace LatticeFiltration FiltrationLimits

noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.JetSteps
variable {K : Type} [Field K] {I : Type} {𝒰 : Ultrafilter I}
  {M : I → ValuedSpace.{0} K} {A : ValuedSpace.{0} K}
  (U : ValuedSpace.Ultraproduct 𝒰 M A)
  {R : ℕ} {x : ∀ i, (M i).UnitFiltration}

theorem integral_tails (h : ∀ i, IntegralLevels (x i) R) : UniformTails 𝒰 x :=
  UniformTails.of_bounded (R := (R : ℝ)) (Eventually.of_forall fun i => (h i).bounded)

-- Project 11 · P.M68778 · lines 44–54. Use the common integer grid
-- to compute a step of each input limit before evaluating the jets.
theorem integral_step (h : ∀ i, IntegralLevels (x i) R) (a : ℝ) :
    ((U.lattice Unit).ultralimit x).step a = U.subspaceClass (fun i => (x i).step a) := by
  rw [(U.lattice Unit).step_ultralimit (integral_tails h)]
  let b : ℝ := ((⌈a⌉ : ℝ) - 1 + a) / 2
  have lt : b < a := by unfold b; linarith [Int.ceil_lt_add_one a]
  have same : ⌈b⌉ = ⌈a⌉ := by
    rw [Int.ceil_eq_iff]
    unfold b
    constructor <;> linarith [Int.ceil_lt_add_one a, Int.le_ceil a]
  refine le_antisymm ((iInf₂_le b lt).trans ?_) (le_iInf₂ fun t ht => ?_)
  · exact U.class_monotone fun i => by rw [(h i).1 b, (h i).1 a, same]
  · exact U.class_monotone fun i => (x i).anti (le_of_lt ht)

theorem integral_ultralimit (h : ∀ i, IntegralLevels (x i) R) :
    IntegralLevels ((U.lattice Unit).ultralimit x) R := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [integral_step U h, integral_step U h]
    exact congrArg U.subspaceClass (funext fun i => (h i).1 a)
  · rw [integral_step U h]
    exact (congrArg U.subspaceClass (funext fun i => (h i).2.1)).trans U.class_top
  · rw [integral_step U h]
    exact (congrArg U.subspaceClass (funext fun i => (h i).2.2)).trans U.class_bot

variable {Y : ValuedSpace.{0} K → Type} [∀ B, MetricSpace (Y B)] [∀ B, MetricCone (Y B)]
  (J : ∀ B : ValuedSpace.{0} K, ProjectiveInterpolation K B.UnitFiltration (Y B))
  (integral : ∀ B, (J B).IntegralJetSteps)
  (mono : ∀ B, (J B).PreservesSteps)

-- Project 11 · P.M68778 · lines 44–54. We take bounded integral
-- values on the whole line. The later approximants satisfy this.
include integral mono in
theorem integral_interpolation (N : Finset (OnePoint K))
    (w : OnePoint K → ∀ i, (M i).UnitFiltration)
    (hw : ∀ v i, IntegralLevels (w v i) R) (s : OnePoint K) :
    (J A).interpolate N (fun v => (U.lattice Unit).ultralimit (w v)) s =
      (U.lattice Unit).ultralimit (fun i => (J (M i)).interpolate N (fun v => w v i) s) := by
  have tails : UniformTails 𝒰 (fun i => (J (M i)).interpolate N (fun v => w v i) s) :=
    UniformTails.of_bounded (R := (N.card : ℝ) * R) (Eventually.of_forall fun i =>
      (J (M i)).interpolate_bounded N _ s (mono _) fun v _ => (hw v i).bounded)
  apply LatticeFiltration.ext
  funext a
  rw [(U.lattice Unit).step_ultralimit tails,
    ((J A).interpolate N (fun v => (U.lattice Unit).ultralimit (w v)) s).left a]
  refine iInf_congr fun b => iInf_congr fun _ => ?_
  rw [integral A _ _ _ R (fun v _ => integral_ultralimit U (hw v))]
  have step (v : OnePoint K) :
      ((U.lattice Unit).ultralimit (w v)).step =
        fun t => U.subspaceClass (fun i => (w v i).step t) := funext (integral_step U (hw v))
  simp only [step, U.lattice_cls, fun i => integral (M i) N (fun v => w v i) s R
    (fun v _ => hw v i) b, class_output]

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.JetSteps
