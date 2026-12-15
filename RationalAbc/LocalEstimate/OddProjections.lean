import RationalAbc.LocalEstimate.GapResolution
import RationalAbc.LocalEstimate.JetStability
import RationalAbc.LocalEstimate.SpectralTransport

/-!
# Turning the weight projections into query coordinates

In a weight basis the direction has levels i + 1/2. Scaling by 2G
gives the odd shifts G(2i+1). At the query the basis has moved by u.
On a vector we must first undo u, project and then apply u again.
The inverse preserves the background jet by stability at the nodes.

The algebraic transfer on one projected jet is still an input. This
is the part of P.M96181 lines 26–37 that uses rational sections.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open LatticeFiltration SubmoduleModel Coordinates.GaussianGrid ValuedSpace
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

variable {K : Type} [Field K] {M : ValuedSpace.{0} K}
  (P : IntegerResolution M) {m : ℕ} (u : M.toSubmoduleModel.endomorphismAlgebraˣ)

-- Project 11 · P.M41338 · line 75
-- Project 11 · P.M83111 · lines 26–37
theorem finite_resolution_sum
    (bound : ∀ i : ℤ, i < -m ∨ m ≤ i → P.π i = 0) :
    ∑ i ∈ Finset.Ico (-(m : ℤ)) m, P.π i = 1 := by
  refine P.ext_columns fun j => ?_
  rw [one_mul, Finset.sum_mul, Finset.sum_eq_single j]
  · exact P.idem j
  · exact fun i _ h => P.orthogonal i j h
  · intro hj
    rw [Finset.mem_Ico] at hj
    rw [bound j (by omega), mul_zero]

-- Project 11 · P.M83111 · lines 40–47
private theorem kill_lower {i j : ℤ} (h : i < j) :
    (P.atLeast j).mapEnd (P.π i) ≤ ⊥ := by
  unfold IntegerResolution.atLeast
  rw [mapEnd_iSup (M := M)]
  refine iSup_le fun k => ?_
  rw [mapEnd_iSup (M := M)]
  refine iSup_le fun hk => ?_
  rw [operatorImage, ← Sub.mapEnd_mul, P.orthogonal i k (by omega), Sub.mapEnd_zero]

-- Project 11 · P.M41338 · lines 303–305
-- Project 11 · P.M83111 · lines 48–52, 60–69
theorem weight_cutoff {d : LatticeFiltration (M.Sub Unit)}
    (direction : ∀ a, d.step a = (P.atLeast ⌈a - 1 / 2⌉).mapEnd u.1)
    (G : ℕ) (i : ℤ) (a : ℝ) (high : G * (2 * i + 1 : ℝ) < a) :
    ((((2 * G : ℕ) : ℝ≥0) • d).step a).mapEnd (u.1 * P.π i * u⁻¹.1) ≤ ⊥ := by
  by_cases zero : G = 0
  · subst G
    have ha : 0 < a := by simpa using high
    simp only [mul_zero, Nat.cast_zero, MetricCone.zero_smul', step_zero, ite_eq_right ha.not_ge,
      Sub.mapEnd_bot, le_refl]
  rw [step_smul_of_ne_zero (by positivity), direction, Sub.mapEnd_mul, Sub.mapEnd_inv_after_unit,
    Sub.mapEnd_mul]
  refine (Sub.mapEnd_mono _ (kill_lower P ?_)).trans (Sub.mapEnd_bot _).le
  apply Int.lt_ceil.2
  push_cast
  rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
  linarith

-- Project 11 · P.M96181 · lines 26–37, 43–57
/-- Given the projected integer transfer before conjugation, recover
the three requirements of OddShifts. The inverse need only stabilize
the input levels at the prescribed nodes. -/
theorem oddShifts_of_projected_transfer
    {N : Finset (OnePoint K)} {z z' : OnePoint K → LatticeFiltration (M.Sub Unit)}
    {R R' G : ℕ} {s : OnePoint K} {d : LatticeFiltration (M.Sub Unit)}
    (bound : ∀ i : ℤ, i < -m ∨ m ≤ i → P.π i = 0)
    (direction : ∀ a, d.step a = (P.atLeast ⌈a - 1 / 2⌉).mapEnd u.1)
    (stable : ∀ v ∈ N, ∀ a, ((z v).step a).mapEnd u⁻¹.1 ≤ (z v).step a)
    (shift : ∀ (i c : ℤ),
      (JetSteps.output N id R ⊥ (fun v => (z v).step) s c).mapEnd (u.1 * P.π i) ≤
        JetSteps.output N id R' ⊥ (fun v => (z' v).step) s (c + G * (2 * i + 1) : ℤ)) :
    OddShifts N z z' R R' s G d := by
  refine ⟨Finset.Ico (-(m : ℤ)) m, fun i => u.1 * P.π i * u⁻¹.1, ?_,
    fun i _ => weight_cutoff P u direction G i, fun i _ c => ?_⟩
  · rw [← Finset.sum_mul, ← Finset.mul_sum, finite_resolution_sum P bound, mul_one, Units.mul_inv]
  · rw [Sub.mapEnd_mul]
    have back := JetSteps.output_mapEnd_le N id R
      (z := fun v => (z v).step) (z' := fun v => (z v).step) (f := u⁻¹.1) stable s c
    exact (Sub.mapEnd_mono _ back).trans (shift i c)

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
