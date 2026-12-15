import RationalAbc.LocalEstimate.AxisWindows
import RationalAbc.LocalEstimate.FiltrationIdentities

/-!
# Three-node compatibility from the four-point probe

We derive both parts of TripleCompatibility in P.M87166:43–44.
For n = N.up and n′ = N.down the sum of the two pairings with any
filtration is nonpositive. If that sum vanishes at each input, the
two lower bounds from interpolation force cancellation for every
query s. The lemma triple_pair also records equality in the bound
for n.

Replace the last input c by its box sum c ⊞₂ n. The lemma cancels_box
preserves cancellation, so the output pairing with n rises by ‖n‖².
The four-point probe bounds the distance between the old output x
and the new output y by dist c (c ⊞₂ n) = ‖n‖. Expanding the square
of dist y (x ⊞₂ n) gives zero. This proves the box-sum shift law.
-/

noncomputable section
open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.Preliminary.Exchange
open RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid.AxisWindows

variable {p : ℕ} [Fact p.Prime] {Ω : ValuedSpace.{0} (PrimeFieldClosure p)}
    {Y : Type} [MetricSpace Y] [MetricCone Y]
    (J : ProjectiveInterpolation (PrimeFieldClosure p) (LatticeFiltration (Ω.Sub Unit)) Y)
    {a b c : Ω.UnitFiltration} {N : OppositePair Ω}

private theorem triple_inner_le (x : Ω.UnitFiltration) (s : OnePoint (PrimeFieldClosure p)) :
    coneInner a x + (coneInner b x + coneInner c x) ≤
      coneInner ((interpolationOperations J).triple a b c s) x := by
  change _ ≤ coneInner (J.interpolate (threeNodes p) (atThreeNodes a b c) s) x
  simpa [threeNodes, atThreeNodes, add_assoc] using J.inner_le (threeNodes p) (atThreeNodes a b c) s x

theorem triple_pair (ha : N.CancelsOnSteps a) (hb : N.CancelsOnSteps b)
    (hc : N.CancelsOnSteps c) (s : OnePoint (PrimeFieldClosure p)) :
    N.CancelsOnSteps ((interpolationOperations J).triple a b c s) ∧
    coneInner ((interpolationOperations J).triple a b c s) N.up =
      coneInner a N.up + (coneInner b N.up + coneInner c N.up) := by
  have up := triple_inner_le J (a := a) (b := b) (c := c) N.up s
  have down := triple_inner_le J (a := a) (b := b) (c := c) N.down s
  have nonpos := N.opposite.coneInner_sum_nonpos ((interpolationOperations J).triple a b c s)
  have e₀ := (N.opposite.cancelsOnSteps_iff a).1 ha
  have e₁ := (N.opposite.cancelsOnSteps_iff b).1 hb
  have e₂ := (N.opposite.cancelsOnSteps_iff c).1 hc
  refine ⟨(N.opposite.cancelsOnSteps_iff _).2 ?_, ?_⟩ <;> linarith only [up, down, nonpos, e₀, e₁, e₂]

private theorem eq_shift_of_pairing {x y : Ω.UnitFiltration}
    (hx : N.CancelsOnSteps x) (hy : N.CancelsOnSteps y)
    (hpair : coneInner y N.up = coneInner x N.up + coneNorm N.up ^ 2)
    (hd : dist x y ≤ coneNorm N.up) : y = x ⊞₂ N.up := by
  have short := pow_le_pow_left₀ dist_nonneg hd 2
  rw [dist_comm, dist_sq_eq] at short
  apply dist_eq_zero.1
  have zero : dist y (x ⊞₂ N.up) ^ 2 ≤ 0 := by
    rw [dist_sq_eq, coneNorm_box_sq, N.opposite.pair_shift hx hy]
    linarith only [short, hpair]
  nlinarith only [zero]

theorem tripleCompatibility (four : J.FourPointProbe) :
    (interpolationOperations J).TripleCompatibility := by
  refine ⟨fun ha hb hc s => (triple_pair J ha hb hc s).1, ?_⟩
  intro a b c N ha hb hc s
  obtain ⟨hx, ex⟩ := triple_pair J ha hb hc s
  obtain ⟨hy, ey⟩ := triple_pair J ha hb (N.opposite.cancels_box hc N.opposite.cancels_left) s
  apply eq_shift_of_pairing (N := N) hx hy
  · rw [ey, ex, coneInner_comm (c ⊞₂ N.up) N.up, N.opposite.pair_shift hc N.opposite.cancels_left,
      coneInner_self, coneInner_comm N.up c]
    simp only [add_assoc]
  · change dist (J.interpolate (threeNodes p) (atThreeNodes a b c) s)
      (J.interpolate (threeNodes p) (atThreeNodes a b (c ⊞₂ N.up)) s) ≤ _
    simpa [threeNodes, atThreeNodes, dist_self_box] using
      J.sharp_dist four (threeNodes p) (atThreeNodes a b c) (atThreeNodes a b (c ⊞₂ N.up)) s

end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid.AxisWindows
end
