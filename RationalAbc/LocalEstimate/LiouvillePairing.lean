import RationalAbc.LocalEstimate.FiltrationCentering
import RationalAbc.LocalEstimate.FiltrationIdentities
import RationalAbc.LocalEstimate.PrimeCosts

/-!
# From a separated cut to a bound on the defect away from q

The pairing with the indicator of T minus that with the indicator of K
is the first moment of the filtration on [K,T]. The step conditions give
upper and lower bounds on this first moment. Apply one to [K,S ⊔ K] and
the other to [S ⊓ K,S]. Combine both bounds and add the errors
for perturbing the filtration and moving the potential.

Project 11, P.M82282:20–42 and P.M79075:87–134. This takes the arithmetic
action and point estimates through the equalities and bounds they supply
on the relevant subspaces. It assumes a total lattice value of one.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open RationalAbcReading.Lifts
open LinearSystems LinearSystems.LatticeFiltration MetricCone
namespace PrimeCosts

section Pairing
variable {L : Type*} [CompleteValuedLattice L] {S T K : L} {x : LatticeFiltration L} {c : ℝ}

-- P.M82282:20–30. Above level c the interval projection is bottom.
theorem pairing_upper (h : K ≤ T) (hc : T ⊓ x.step c ≤ K) :
    coneInner (indicatorFiltration T) x - coneInner (indicatorFiltration K) x ≤ c * (val T - val K) := by
  have : Fact (K ≤ T) := ⟨h⟩
  have le : restrictInterval K T x ≤ const c := fun a => by
    rcases le_or_gt a c with ha | ha
    · rw [step_const_of_le ha]; exact le_top
    · rw [step_const_of_lt ha]
      change x.step a ⊓ T ⊔ K ≤ K
      exact sup_le ((le_inf inf_le_right (inf_le_left.trans (x.anti ha.le))).trans hc) le_rfl
  have mean := firstMoment_mono le
  rwa [firstMoment_restrictInterval, firstMoment_const] at mean

-- P.M82282:32–42. Up to level c the interval projection is top.
theorem pairing_lower (h : K ≤ T) (hc : T ≤ x.step c) :
    c * (val T - val K) ≤ coneInner (indicatorFiltration T) x - coneInner (indicatorFiltration K) x := by
  have : Fact (K ≤ T) := ⟨h⟩
  have le : const c ≤ restrictInterval K T x := fun a => by
    rcases le_or_gt a c with ha | ha
    · rw [step_const_of_le ha]
      change T ≤ x.step a ⊓ T ⊔ K
      exact le_sup_of_le_left (le_inf (hc.trans (x.anti ha)) le_rfl)
    · rw [step_const_of_lt ha]; exact bot_le
  have mean := firstMoment_mono le
  rwa [firstMoment_restrictInterval, firstMoment_const] at mean

def centeredPairing (T : L) (x : LatticeFiltration L) : ℝ :=
  coneInner (indicatorFiltration T).subtractFirstMoment x.subtractFirstMoment

theorem centeredPairing_eq (hm : totalValue L = 1) (T : L) (x : LatticeFiltration L) :
    centeredPairing T x = coneInner (indicatorFiltration T) x - val T * x.firstMoment := by
  rw [centeredPairing, coneInner_centered hm, firstMoment_indicator]

/-- P.M79075:107–132. The two rank differences agree by modularity.
Modularity and the equal first moments of z and x cancel the centering terms. -/
theorem pairing_gap (hm : totalValue L = 1) (y z : LatticeFiltration L)
    (same : z.firstMoment = x.firstMoment)
    (cut : (S ⊔ K) ⊓ x.step c ≤ K) (inside : S ≤ y.step 0) :
    centeredPairing (S ⊔ K) x + centeredPairing (S ⊓ K) x -
      centeredPairing K x - centeredPairing S z ≤
        c * ValuedLattice.rel S K + (dist z x + 2 * dist x y) := by
  have upper := pairing_upper (le_sup_right : K ≤ S ⊔ K) cut
  have lower := pairing_lower (inf_le_left : S ⊓ K ≤ S) inside
  have error (T : L) (u v : LatticeFiltration L) :
      coneInner (indicatorFiltration T) u - coneInner (indicatorFiltration T) v ≤ dist u v :=
    (coneInner_sub_le _ _ _).trans (mul_le_of_le_one_left dist_nonneg
      (FiniteLevels.Pairings.coneNorm_indicator_le_one hm T))
  have balance : val (S ⊔ K) * x.firstMoment + val (S ⊓ K) * x.firstMoment =
      val S * x.firstMoment + val K * x.firstMoment := by
    rw [← add_mul, ← add_mul, ValuedLattice.valuation_sup_add_inf]
  have left := error S y x
  have right := error S x z
  rw [dist_comm y x] at left
  rw [dist_comm x z] at right
  simp only [centeredPairing_eq hm, same, ValuedLattice.rel_eq_val_sup_sub]
  linarith only [upper, lower, balance, left, right, error (S ⊓ K) x y]

end Pairing

/-- P.M79075:87–134. R plays the role of the inverse translate of S.
The last three hypotheses record how the action transports the pairing
and the two point potentials. Only the final point incurs a loss. -/
theorem away_defect_of_pairings {A : Places} (d : Degree A) {q : Nat.Primes}
    {base moved p : A.point q} {S K R : A.space}
    {x y z : LatticeFiltration A.space} {J c eU eL eg : ℝ}
    (hm : totalValue A.space = 1) (hS : A.regular S) (hK : A.regular K)
    (hJ : 0 ≤ J) (same : z.firstMoment = x.firstMoment)
    (cut : (S ⊔ K) ⊓ x.step c ≤ K) (inside : S ≤ y.step 0)
    (upper : ∀ T, T = S ⊔ K ∨ T = S ⊓ K →
      potential d q p T ≤ J * centeredPairing T x + eU)
    (lower : ∀ T, potential d q base T + J * centeredPairing T x - eL ≤ potential d q p T)
    (pull : centeredPairing R x = centeredPairing S z)
    (transfer : potential d q base R = potential d q moved S)
    (loss : potential d q p R ≤ potential d q p S + eg) :
    awayDefect A q S K ≤ J * c * ValuedLattice.rel S K - potential d q moved S -
      potential d q base K + 4 + 2 * eU + 2 * eL + eg + J * (dist z x + 2 * dist x y) := by
  have lattice := (potential_lattice A d q p S K hS hK).2
  have estimate := mul_le_mul_of_nonneg_left (pairing_gap hm y z same cut inside) hJ
  have moved_lower := lower R
  rw [pull, transfer] at moved_lower
  linarith only [lattice, estimate, upper (S ⊔ K) (Or.inl rfl), upper (S ⊓ K) (Or.inr rfl),
    lower K, moved_lower, loss]

end PrimeCosts
end RationalAbcReading.LocalGeometry
