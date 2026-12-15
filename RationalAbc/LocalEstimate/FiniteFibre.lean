import RationalAbc.LocalEstimate.FibreColumns
import RationalAbc.LocalEstimate.JetSaturation

/-!
# Evaluation away from zero and one

P.M16723:199–211 and P.M45267:75–81. Assume J.IntegralJetSteps
for the clipped data. At level l = R − m with |l| ≤ R, the required
coefficient count is 3R − l + 1 = 2R + m + 1 ≤ 2·(3R) + 1.
Thus GapFrame.short_inclusion applies without an additional
JetSaturation hypothesis.

Assume also the binomial lowering bounds low. Take a vector in
b.step l fixed by the projection to weights in [−R, R]. The diagonal
H ↦ t^(−H) maps it into the interpolated step at l. Here t ≠ 0, 1
lets us divide out the scalar (t − 1)^m t^R.
-/

noncomputable section
open Polynomial RationalAbcReading.Lifts RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel Coordinates.GaussianGrid ValuedSpace
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.Fibre
open WeightWindow JetSteps

private theorem denominator_bound {K : Type} [Field K] (N : Finset (OnePoint K)) (R : ℕ) :
    (denominator N id R).natDegree ≤ 2 * (N.card * R) := by
  classical
  induction N using Finset.induction_on with
  | empty => simp [denominator]
  | @insert v N hv ih =>
    have prod : denominator (insert v N) id R =
        linearForm (nodeMatrix v) 0 ^ (2 * R) * denominator N id R := Finset.prod_insert hv
    rw [prod, Finset.card_insert_of_notMem hv, show 2 * ((N.card + 1) * R) = 2 * R + 2 * (N.card * R) by ring]
    exact natDegree_mul_le.trans (Nat.add_le_add (degree_linearForm_pow _ _ _) ih)

variable {p : ℕ} [Fact p.Prime] {M : ValuedSpace.{0} (PrimeFieldClosure p)}
    {Y : Type} [MetricSpace Y] [MetricCone Y]
    (J : ProjectiveInterpolation (PrimeFieldClosure p) (LatticeFiltration (M.Sub Unit)) Y)
    (integral : J.IntegralJetSteps)

theorem card_threeNodes : (threeNodes p).card = 3 := by
  classical
  simp [threeNodes]

theorem integral_nodeData (T : IntegralTriple M) (v : OnePoint (PrimeFieldClosure p)) :
    IntegralLevels (nodeData T v) T.R := by
  unfold nodeData atThreeNodes
  split_ifs
  exacts [T.int₀, T.int₁, T.intInf]

include integral

theorem eval_columns (T : IntegralTriple M) (t : PrimeFieldClosure p)
    (m : ℕ) (hm : m ≤ 2 * T.R) :
    (columns T.A T.A' T.P (2 * T.R + m + 1) T.R).map (evaluation (t, 1) (2 * T.R + m + 1)) ≤
      (J.interpolate (threeNodes p) (nodeData T) t).step (T.R - m : ℤ) := by
  have idx : (((threeNodes p).card * T.R : ℕ) - (T.R - m : ℤ) + 1 : ℤ).toNat = 2 * T.R + m + 1 := by
    rw [card_threeNodes]
    omega
  have small : 2 * T.R + m + 1 ≤ 2 * ((threeNodes p).card * T.R) + 1 := by
    rw [card_threeNodes]
    omega
  rw [integral _ _ _ T.R (fun v _ => integral_nodeData T v)]
  rw [output, Int.ceil_intCast, idx, sup_bot_eq]
  apply Sub.map_mono2
  exact (T.columns_le_jets _).trans ((jets_le_constraints T _).trans
    (GapFrame.short_inclusion (z := nodeData T) small (denominator_bound _ _)))

theorem finite_fibre (G : IntegerResolution M) {b : M.UnitFiltration}
    (low : ∀ n, ShiftsFlag (fun l : ℤ => b.step l) n (G.diagonal (chooseWeight (PrimeFieldClosure p) (-1) (-1) n)))
    {R : ℕ} {l : ℤ} (hl : l ∈ Set.Icc (-(R : ℤ)) R)
    {v : M.W} (fixed : (G.projectOnto (Set.Icc (-R : ℤ) R)).1 v = v)
    (hb : v ∈ slotSubspace (b.step l)) {t : PrimeFieldClosure p} (h₀ : t ≠ 0) (h₁ : t ≠ 1) :
    (G.diagonal fun H => t⁻¹ ^ H).1 v ∈ slotSubspace
      ((J.interpolate (threeNodes p) (nodeData (clipped G b R)) t).step l) := by
  obtain ⟨lo, hi⟩ := hl
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, l = R - m := ⟨(R - l).toNat, by omega⟩
  have unit : (t - 1) ^ m * t ^ R ≠ 0 := mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 h₁)) (pow_ne_zero _ h₀)
  rw [← Submodule.smul_mem_iff _ unit, ← eval_fibreCoefficients G fixed h₀]
  refine slot_mono (eval_columns J integral (clipped G b R) t m (show m ≤ 2 * R by omega)) ?_
  exact ⟨_, mem_fibreColumns G low fixed hb, funext fun _ => rfl⟩

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.Fibre
end
