import RationalAbc.LocalEstimate.SectionProbe
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The probe on a pulled-back generator

A length m test uses the filtration thresholds a, a−1, …, a−(m−1).
After dilation by q, the thresholds in each residue class r correspond
to a single old test starting at (a−r)/q. Each residue therefore gives
q times the integral, and there are q classes. Normalizing by q m
leaves just one factor of q.

The argument requires a decomposition of the finite tests, integrability
after subtracting the zero test, and existence of the normalized limits.
-/

open MeasureTheory Filter Topology RationalAbcReading.Lifts
open RationalAbcReading.LocalGeometry.LinearSystems
open LatticeFiltration
open scoped NNReal

noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.Pullback
variable {K : Type} [Field K] {M : ValuedSpace.{0} K} {q : ℕ}

abbrev Tests (M : ValuedSpace.{0} K) := ℕ → (ℕ → M.Sub Unit) → ℝ

-- Project 11 · P.M17947 · lines 92–95,108–110
def profile (B : Tests M) (m : ℕ) (z : M.UnitFiltration) (a : ℝ) : ℝ :=
  B m (fun i => z.step (a - i))

def integral (B : Tests M) (m : ℕ) (z : M.UnitFiltration) : ℝ :=
  ∫ a : ℝ, profile B m z a - profile B m 0 a

def ReadsProbe (B : Tests M) (probe : M.UnitFiltration → ℝ) : Prop :=
  ∀ z, Tendsto (fun m : ℕ => integral B m z / m) atTop (𝓝 (probe z))

variable {B A : Tests M} (hq : 0 < q)
  (split : ∀ m X, A (q * m) X = ∑ r : Fin q, B m (fun j => X (q * j + r)))
include hq split

-- Project 11 · P.M49649 · lines 69–79
theorem profile_eq (m : ℕ) (z : M.UnitFiltration) (a : ℝ) :
    profile A (q * m) ((q : ℝ≥0) • z) a =
      ∑ r : Fin q, profile B m z ((a - (r : ℕ)) / q) := by
  have h : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  rw [profile, split]
  refine Finset.sum_congr rfl fun r _ => congrArg (B m) (funext fun j => ?_)
  rw [step_smul_of_ne_zero (Nat.cast_ne_zero.2 hq.ne')]
  congr 1
  push_cast
  field_simp
  ring

variable (finite : ∀ m z, Integrable fun a => profile B m z a - profile B m 0 a)
include finite

-- Project 11 · P.M49649 · lines 81–93
theorem integral_eq (m : ℕ) (z : M.UnitFiltration) :
    integral A (q * m) ((q : ℝ≥0) • z) = q * (q * integral B m z) := by
  have h : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  have int := finite m z
  rw [integral, ← MetricCone.smul_zero (X := M.UnitFiltration) (q : ℝ≥0)]
  simp only [profile_eq hq split, ← Finset.sum_sub_distrib]
  rw [integral_finsetSum _ fun (r : Fin q) _ => (int.comp_div h).comp_sub_right (r : ℕ),
    Finset.sum_congr rfl fun (r : Fin q) _ => (integral_sub_right_eq_self (fun a =>
      profile B m z (a / q) - profile B m 0 (a / q)) (r : ℕ)),
    Measure.integral_comp_div fun a => profile B m z a - profile B m 0 a]
  simp [integral]

-- Project 11 · P.M75561 · lines 75–81
theorem probe_eq {b a : M.UnitFiltration → ℝ} (base : ReadsProbe B b) (pull : ReadsProbe A a)
    (z : M.UnitFiltration) : a ((q : ℝ≥0) • z) = q * b z := by
  have h : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  refine tendsto_nhds_unique ((pull _).comp (tendsto_id.const_mul_atTop' hq))
    (((base z).const_mul _).congr fun m => ?_)
  rw [Function.comp_apply, id, integral_eq hq split finite, Nat.cast_mul, mul_div_mul_left _ _ h,
    mul_div_assoc]

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.Pullback
