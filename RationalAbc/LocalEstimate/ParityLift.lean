import RationalAbc.LocalEstimate.RegularWeights
import RationalAbc.LocalEstimate.TwoCoordinates

/-!
# Growth of a submodule regular at the weight i ↦ i

Archive P.M01067. The parity and growth lemmas use the level-zero case
of P.M39982:66 as a seed. To obtain it from AxisBinomial we apply the
binomial criterion as in P.M11445:84–85 with P.M54925:23–24 at the first
two coordinates. Then change the slope by a unit as in P.M82057:22–28.

Write eᵢ for a basis vector. The construction sends eᵢ to e₂ᵢ₊₁ − e₂ᵢ
and also takes p times its even copy. Give even coordinates weight 0 and
odd ones weight 1. Regularity at this parity weight follows by applying
the two-coordinate estimate to each generator separately. Independently,
regularity at the weight i passes to weight ⌊i/2⌋ on the new module.
Add these two weights and merge equal levels to obtain the desired shift.
-/

noncomputable section
open Filter Finsupp
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open BlockSubmodule ValuedSpace OppositePair PeriodTests
open RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

variable {p m : ℕ}

section Seed
variable [Fact p.Prime] {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : ℝ}
    {ops : FrameOperations Ω} (X : WeightedFrame m Ω κ ops)

namespace WeightedFrame

/-- P.M54925:23–24 at the slope-one two-coordinate span. -/
def AxisBinomial : Prop :=
  let y := X.assign (twoLevelSpan 0 0 1 1)
  ∀ j i : ℕ, MapsSteps ((X.singlePair 0).spectralEval fun a =>
    chooseWeight (PrimeFieldClosure p) (-1) (-1) i (floorIndex p j a)) y y (i / (p : ℝ) ^ j)

/-- P.M82057:22–28 restricted to coordinates 0 and 1. -/
theorem regular_axis_of_binomial (input : X.AxisBinomial) {s : ZMod (p ^ (m + 1))} (hs : IsUnit s) :
    X.RegularAt (Finsupp.single 0 1) (twoLevelSpan 0 0 1 s) := by
  obtain ⟨u, rfl⟩ := hs
  have one : X.RegularAt (Finsupp.single 0 1) (twoLevelSpan 0 0 1 1) :=
    ⟨1, .of_forall fun D _ => periodicBound_of_binomial p (N := X.singlePair 0)
      (y := X.assign (twoLevelSpan 0 0 1 1)) input D⟩
  have mapped := one.map (scaleCoordinate_preserves_weights u 1 _) (.inl (TwoCoordinates.twoLevelSpan_fg 0 1))
  rwa [TwoCoordinates.scaleCoordinate_image zero_ne_one, one_mul] at mapped

end WeightedFrame
end Seed

def parityLift (G : BlockSubmodule p m) : BlockSubmodule p m :=
  G.map (reindexCoordinates p m (2 * · + 1) - reindexCoordinates p m (2 * ·)) ⊔ G.map ((p : ZMod (p ^ (m + 1))) • reindexCoordinates p m (2 * ·))

theorem parityLift_bot : parityLift (⊥ : BlockSubmodule p m) = ⊥ := by simp [parityLift]

theorem parityLift_sup (G G' : BlockSubmodule p m) : parityLift (G ⊔ G') = parityLift G ⊔ parityLift G' := by
  simp only [parityLift, Submodule.map_sup]
  exact sup_sup_sup_comm _ _ _ _

def parityMap (y : BlockVector p m) : BlockVector p m →ₗ[ZMod (p ^ (m + 1))] BlockVector p m :=
  (Finsupp.lapply 0).smulRight (reindexCoordinates p m (2 * · + 1) y) + (Finsupp.lapply 1).smulRight (reindexCoordinates p m (2 * ·) y)

theorem parityMap_apply (y v : BlockVector p m) : parityMap y v = v 0 • reindexCoordinates p m (2 * · + 1) y + v 1 • reindexCoordinates p m (2 * ·) y := rfl

theorem parityMap_image (y : BlockVector p m) : (twoLevelSpan 0 0 1 (-1)).map (parityMap y) = parityLift (vectorSpan y) := by
  simp only [twoLevelSpan, parityLift, Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  congr 3
  · simp [parityMap_apply, sub_eq_add_neg]
  · simp [parityMap_apply, Nat.cast_smul_eq_nsmul]

theorem parityMap_preserves_weights (y : BlockVector p m) : PreservesWeights (parityMap y) (Finsupp.single (0 : ℕ) (1 : ℤ)) fun l => (l % 2 : ℕ) := by
  intro l
  rcases l with _ | _ | l
  · simpa [parityMap_apply] using
      map_reindex_support_le (le_univ_support ⊤) (fun l _ => show ((2 * l + 1 : ℕ) : ℤ) % 2 = 1 by omega) ⟨y, trivial, rfl⟩
  · simpa [parityMap_apply] using
      map_reindex_support_le (le_univ_support ⊤) (fun l _ => show (2 : ℤ) ∣ (2 * l : ℕ) by omega) ⟨y, trivial, rfl⟩
  · simp [parityMap_apply]

variable [Fact p.Prime] {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : ℝ} {ops : FrameOperations Ω} {X : WeightedFrame m Ω κ ops}
    (seed : X.RegularAt (Finsupp.single 0 1) (twoLevelSpan 0 0 1 (-1)))

namespace WeightedFrame.RegularWeight

include seed in
theorem parity {G : BlockSubmodule p m} (hG : G.FG) : X.RegularWeight (fun l => (l % 2 : ℕ)) (parityLift G) := by
  have base : X.RegularWeight (Finsupp.single (0 : ℕ) (1 : ℤ)) (twoLevelSpan 0 0 1 (-1)) :=
    of_regularAt ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))
      seed
  obtain ⟨s, rfl⟩ := hG
  induction s using Finset.induction_on with
  | empty => simpa [parityLift_bot] using bot
  | insert y s _ ih =>
    rw [Finset.coe_insert, Submodule.span_insert, parityLift_sup]
    exact (parityMap_image y ▸ base.map (parityMap_preserves_weights y)).sup ih

theorem halved {w : ℕ → ℤ} {G : BlockSubmodule p m} (h : X.RegularWeight w G) : X.RegularWeight (fun l => w (l / 2)) (parityLift G) := by
  have g₀ : PreservesWeights (reindexCoordinates p m (2 * ·)) w fun l => w (l / 2) := reindex_preservesWeights fun l => congrArg w (by omega)
  have g₁ : PreservesWeights (reindexCoordinates p m (2 * · + 1)) w fun l => w (l / 2) := reindex_preservesWeights fun l => congrArg w (by omega)
  exact (h.map (g₁.sub g₀)).sup (h.map (g₀.smul _))

include seed in
theorem grow {G : BlockSubmodule p m} (h : X.RegularWeight Nat.cast G) :
    X.RegularWeight Nat.cast (G.map (reindexCoordinates p m (· + 1) - LinearMap.id) ⊔ G.map ((p : ZMod (p ^ (m + 1))) • LinearMap.id)) := by
  have key := (h.halved.add (parity seed h.1)).map (w' := Nat.cast)
    (reindex_preservesWeights (r := fun l => l / 2 + l % 2) fun l => by simp)
  have e₀ : reindexCoordinates p m (fun l => l / 2 + l % 2) ∘ₗ reindexCoordinates p m (2 * ·) = LinearMap.id := reindexCoordinates_comp_id fun l => by omega
  have e₁ : reindexCoordinates p m (fun l => l / 2 + l % 2) ∘ₗ reindexCoordinates p m (2 * · + 1) = reindexCoordinates p m (· + 1) := by
    rw [reindexCoordinates_comp]
    exact congrArg _ (funext fun l => show (2 * l + 1) / 2 + (2 * l + 1) % 2 = l + 1 by omega)
  rwa [parityLift, Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp, LinearMap.comp_sub,
    LinearMap.comp_smul, e₀, e₁] at key
end WeightedFrame.RegularWeight

end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
end
