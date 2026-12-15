import RationalAbc.LocalEstimate.QuotientInterpolation

/-!
# Translating every input by its own constant

At total value one a translation by c moves a filtration a distance
|c| and increases its first moment by c. For nonnegative offsets the
sum of these distances is exactly the change in output moment. The
sharp distance estimate therefore forces a pure translation. To compare
offsets of either sign, move both families up to their common maximum.

This derives the mass-one instance of P.M12300:73–75 from the
four-point probe. The source uses a direct law of the section operator.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open LatticeFiltration

noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

variable {K A Y : Type} [CompleteValuedLattice A] [MetricSpace Y] [MetricCone Y]

private theorem eq_translate_of_short (mass : totalValue A = 1)
    {x y : LatticeFiltration A} {c : ℝ} (short : dist x y ≤ c)
    (moment : x.firstMoment = y.firstMoment + c) : x = y.translate c := by
  have sq := pow_le_pow_left₀ dist_nonneg short 2
  rw [dist_sq_eq] at sq
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  rw [dist_sq_eq, ← coneInner_self (y.translate c), coneInner_translate_left,
    coneInner_translate_right y, coneInner_translate_right, firstMoment_translate, mass,
    coneInner_self, moment]
  linarith only [sq]

variable (J : ProjectiveInterpolation K (LatticeFiltration A) Y)
  (four : J.FourPointProbe) (mass : totalValue A = 1)
  (N : Finset (OnePoint K)) (z : OnePoint K → LatticeFiltration A) (s : OnePoint K)
include four mass

private theorem interpolate_translate_nonneg (c : OnePoint K → ℝ) (hc : ∀ v, 0 ≤ c v) :
    J.interpolate N (fun v => (z v).translate (c v)) s =
      (J.interpolate N z s).translate (∑ v ∈ N, c v) := by
  apply eq_translate_of_short mass
  · exact (J.sharp_dist four N _ z s).trans (Finset.sum_le_sum fun v _ =>
      (dist_translate_self mass (z v) (c v)).trans_le (abs_of_nonneg (hc v)).le)
  · simp only [interpolate_firstMoment, firstMoment_translate, mass, mul_one, Finset.sum_add_distrib]

-- Project 11 · P.M12300 · lines 73–75, at total value one
theorem interpolate_translate (c : OnePoint K → ℝ) :
    J.interpolate N (fun v => (z v).translate (c v)) s =
      (J.interpolate N z s).translate (∑ v ∈ N, c v) := by
  let u := fun v => max (c v) 0
  have upper := J.interpolate_translate_nonneg four mass N z s u (fun _ => le_max_right _ _)
  have lower := J.interpolate_translate_nonneg four mass N
    (fun v => (z v).translate (c v)) s (fun v => u v - c v)
    (fun v => sub_nonneg.2 (le_max_left _ _))
  have cancel (a b : ℝ) : a + (b - a) = b := by ring
  have erase (a b : ℝ) : (a - b) + (b - a) = 0 := by ring
  simp only [translate_translate, cancel, Finset.sum_sub_distrib] at lower
  rw [upper] at lower
  have h := congrArg (fun x : LatticeFiltration A =>
    x.translate ((∑ v ∈ N, c v) - ∑ v ∈ N, u v)) lower
  simpa only [translate_translate, cancel, erase, translate_zero]
    using h.symm

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
