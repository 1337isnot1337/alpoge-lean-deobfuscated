import RationalAbc.LocalEstimate.LinearJetTest
import RationalAbc.LocalEstimate.TranslationLaw

/-!
# Two complementary indicator inputs

At the query 1, the two coordinate sections realize every value in
either of the prescribed subspaces at 0 and infinity. If the subspaces
span, the first step of the output is top. Equality of first moments
then determines the entire filtration. The norm of the output is the
same at every query, so the identity extends even to the input nodes.

This proves the pair calculation needed by P.M18442:45–61 directly
from integral jet steps. The archived proof uses a general pair formula.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open LatticeFiltration

noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

variable {K Y : Type} [Field K] [MetricSpace Y] [MetricCone Y]
  {M : ValuedSpace.{0} K} {J : ProjectiveInterpolation K M.UnitFiltration Y}

-- Project 11 · P.M12300 · lines 46–50. Adding a zero input does not
-- change the sum of probes, hence does not change the section.
theorem interpolate_insert_zero [DecidableEq (OnePoint K)] (N : Finset (OnePoint K))
    (z : OnePoint K → M.UnitFiltration) {v : OnePoint K} (hv : v ∉ N) (hz : z v = 0)
    (s : OnePoint K) : J.interpolate (insert v N) z s = J.interpolate N z s := by
  have eq (y : Y) : ∑ u ∈ insert v N, J.probe u (z u) y = ∑ u ∈ N, J.probe u (z u) y := by
    rw [Finset.sum_insert hv, hz, J.probe_zero, zero_add]
  have a := J.supports N z _ (J.finite (insert v N) z)
  have b := J.supports (insert v N) z _ (J.finite N z)
  rw [← eq, J.attains] at a
  rw [eq, J.attains, coneInner_comm] at b
  apply congrArg (J.evaluate s)
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [dist_sq_eq]
  linarith only [a, b, sq_nonneg (dist (J.sectionOf (insert v N) z) (J.sectionOf N z)),
    dist_sq_eq (J.sectionOf (insert v N) z) (J.sectionOf N z)]

open JetSteps
private theorem eval_pair (M : ValuedSpace.{0} K) (u : Fin 2 → M.W) (s : OnePoint K) :
    matrixAction M.W (evaluation (representative s) 2) u =
      fun _ => (representative s).2 • u 0 + (representative s).1 • u 1 := by
  funext j
  simp [matrixAction_apply, evaluation, Fin.sum_univ_two]

variable [DecidableEq (OnePoint K)]

theorem pair_indicators (integral : J.IntegralJetSteps) (mass : M.totalValue = 1)
    (Λ : OnePoint K → M.Sub Unit) (span : Λ (0 : K) ⊔ Λ .infty = ⊤)
    (length : ∀ v, val (Λ v) = 1 / 2) (s : OnePoint K) :
    J.interpolate {((0 : K) : OnePoint K), .infty}
      (fun v => indicatorFiltration (Λ v)) s = const 1 := by
  let N : Finset (OnePoint K) := {((0 : K) : OnePoint K), .infty}
  let z := fun v => indicatorFiltration (Λ v)
  let x := J.interpolate N z
  have hm : RationalAbcReading.LocalGeometry.LinearSystems.totalValue (M.Sub Unit) = 1 := mass
  have moments (u : OnePoint K) : (x u).firstMoment = 1 := by
    simp [x, z, N, interpolate_firstMoment, firstMoment_indicator, length]
  have realize (u : Fin 2 → M.W) (hu : (fun _ : Unit => u 0) ∈ (Λ (0 : K)).1)
      (hv : (fun _ : Unit => u 1) ∈ (Λ .infty).1) :
      (fun _ : Unit => u 0 + u 1) ∈ ((x (1 : K)).step 1).1 := by
    have lift := linear_test integral N (by simp [N]) Λ (1 : K) u
    have test : ∀ v ∈ N, matrixAction M.W (evaluation (representative v) 2) u ∈ (Λ v).1 := by
      intro v h
      simp only [N, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl
      · rw [eval_pair M]
        simpa [representative] using hu
      · rw [eval_pair M]
        simpa [representative] using hv
    have card : (N.card : ℝ) - 1 = 1 := by norm_num [N]
    have lifted := lift test
    rw [card] at lifted
    rw [eval_pair M] at lifted
    simpa [x, z, representative] using lifted
  have top : (x (1 : K)).step 1 = ⊤ := by
    apply top_unique
    rw [← span]
    refine sup_le (fun u hu => ?_) (fun u hu => ?_)
    · simpa using realize ![u (), 0] hu (zero_mem _)
    · simpa using realize ![0, u ()] (zero_mem _) hu
  have fixed : x (1 : K) = const 1 := by
    refine (eq_of_steps_and_firstMoment_ge (fun a => ?_) ?_).symm
    · rw [step_const]
      split
      · exact top.ge.trans ((x (1 : K)).anti (by assumption))
      · exact bot_le
    · rw [moments, firstMoment_const, hm, one_mul]
  have norm : coneNorm (x s) = coneNorm (const 1 : M.UnitFiltration) := by
    rw [← fixed]
    exact (J.eval_norm s _).trans (J.eval_norm (1 : K) _).symm
  change x s = _
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [dist_comm, dist_sq_eq, norm, ← coneInner_self, coneInner_const, coneInner_const,
    firstMoment_const, moments, hm]
  norm_num

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
