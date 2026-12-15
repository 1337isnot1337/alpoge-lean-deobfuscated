import RationalAbc.LocalEstimate.BlockLines
import RationalAbc.LocalEstimate.MotionResidues
import RationalAbc.LocalEstimate.RenamingTransport

/-!
# Obtaining the two coordinate families from embedded blocks

Archive P.M30832:93–104 supplies local block assignments, embeddings,
zero cross pairings and two image formulas. We use the pairing laws
of P.M30832:62–70. For p ≠ 2 we assume the motion estimates of
P.M90351:146–148,160–166, proved there with more block geometry.
The field `EmbeddedBlocks.motion` supplies bounds to `BlockLaws.motion`.

Both the first coordinate and its motion use the same `twistedPair`,
so their lines agree by construction. The lower halves use the
coordinate hyperplanes omitting e₀ and e₁, respectively. See
BlockLaws.twistedPair_down and the definition of secondPair.
-/

noncomputable section
open Filter RationalAbcReading.Lifts
open MetricCone
namespace RationalAbcReading.LocalGeometry
open LinearSystems
namespace LinearSystems.Coordinates.GaussianGrid
open Sampling ValuedSpace SlotTransport BlockSubmodule

variable {p m : ℕ} [Fact p.Prime] {κ : ℝ}
  {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {Z : BlockSubmodule p m → Ω.UnitFiltration}

namespace BlockLaws
variable (X : BlockLaws m κ Z)

/-- For p ≠ 2 the defect is uniform, while the constant and starting resolution can depend
on r in the integer estimate. We ask for all r as in the source and use only residue representatives. -/
structure MotionBounds : Prop where
  defect : p ≠ 2 → ∃ c : ℝ, ∀ᶠ D in atTop,
    ∀ q : WittVector p (PrimeFieldClosure p) × WittVector p (PrimeFieldClosure p),
      let U := (spectralCharacters Ω).slotAction X.twistedPair D
      MovesSteps ((U q.2)⁻¹ * (U q.1)⁻¹ * U (q.1 + q.2))
        (X.twistedPair 0).up (X.twistedPair 0).up (c / (p : ℝ) ^ D)
  integer : p ≠ 2 → ∀ r : ℤ, ∃ c : ℝ, ∀ᶠ D in atTop,
    MovesSteps ((spectralCharacters Ω).slotAction X.twistedPair D r)
      (X.twistedPair 0).up (X.twistedPair r).up (c / (p : ℝ) ^ D)

def motion (est : X.MotionBounds) : BlockMotion (spectralCharacters Ω) m :=
  BlockMotion.ofResidues (spectralCharacters Ω) X.twistedPair (fun _ => rfl) est.defect
    fun hp a => by
      have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
      simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using est.integer hp a.val

def secondPair : OppositePair Ω :=
  ⟨_, _, X.coordinate_opposite 1⟩

end BlockLaws

variable [NeZero p] {W : PrimeModel p} {n : ℕ} {ζ : ResidueGeometry.ResidueFamily W n}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ}
  {E : σ × Bool → Sample → ZMod (p ^ n)}

/-- For every i : Fin n with i ≤ j β, both image equalities use
levelSpan at depth i + 1. The first must hold for every shear y. -/
structure EmbeddedBlocks (ζ : ResidueGeometry.ResidueFamily W n) (κ : ℝ)
    (j : σ → ℕ) (E : σ × Bool → Sample → ZMod (p ^ n)) where
  Ω : σ → ValuedSpace.{0} (PrimeFieldClosure p)
  assign : ∀ β, BlockSubmodule p (j β) → (Ω β).UnitFiltration
  laws : ∀ β, BlockLaws (j β) κ (assign β)
  motion : ∀ β, (laws β).MotionBounds
  φ : ∀ β, (Ω β).toSubmoduleModel.Hom W.M.toSubmoduleModel
  length : ∀ β, PreservesLength (φ β)
  cross : ∀ β γ (A : BlockSubmodule p (j β)) (B : BlockSubmodule p (j γ)),
    β ≠ γ → Admissible A → Admissible B →
    coneInner (mapUnitFiltration (φ β) (length β Unit) (assign β A))
      (mapUnitFiltration (φ γ) (length γ Unit) (assign γ B)) = 0
  first_image : ∀ β (y : ZMod (p ^ n)) (i : Fin n), (i : ℕ) ≤ j β →
    mapUnitFiltration (φ β) (length β Unit)
      (assign β (levelSpan (basisVector 0 + residueAt p (j β + 1) y • basisVector 1) (i + 1))) =
      ζ (fun _ : Unit => E (β, false) + y • E (β, true)) (Pi.single ((), i) 1)
  second_image : ∀ β (i : Fin n), (i : ℕ) ≤ j β →
    mapUnitFiltration (φ β) (length β Unit) (assign β (levelSpan (basisVector 1) (i + 1))) =
      ζ (fun _ : Unit => E (β, true)) (Pi.single ((), i) 1)

namespace EmbeddedBlocks
variable (d : EmbeddedBlocks ζ κ j E) (linear : ResidueGeometry.LinearLaws ζ κ)
  (lt : ∀ β, j β < n) (uniform : UniformSample fun ω α => E α ω)

def images : BlockImages ζ κ j E where
  lt := lt
  uniform := uniform
  linear := linear
  Ω := d.Ω
  assign := d.assign
  bot β := (d.laws β).bot
  φ := d.φ
  length := d.length
  first_image := d.first_image
  second_image := d.second_image
  first β z := pair (d.length β) ((d.laws β).twistedPair z)
  second β := pair (d.length β) (d.laws β).secondPair
  first_span β z := by
    rw [← level_full]
    exact congrArg (mapUnitFiltration (d.φ β) (d.length β Unit)) ((d.laws β).twistedPair_up z)
  second_span β := by rw [level_full]; rfl

theorem pairings : (d.images linear lt uniform).PairingLaws where
  top β := (d.laws β).top
  modular β := (d.laws β).modular
  finite β := (d.laws β).finite
  mixed β := (d.laws β).mixed
  tails β := (d.laws β).tails
  cross := d.cross
  first_down _ _ := rfl
  second_down _ := rfl

def moving : MovingBlocks ζ κ j E where
  b := d.images linear lt uniform
  laws := d.pairings linear lt uniform
  motions β := ⟨(d.laws β).motion (d.motion β), rfl⟩

end EmbeddedBlocks
end LinearSystems.Coordinates.GaussianGrid

namespace PrimeGeometry.Estimates
open LinearSystems.Coordinates LinearSystems.Coordinates.GaussianGrid

/-- Given positive κ, linearity and renaming transport, require CenteredGaussian on uniform tuples and blocks when E is uniform and every j β < n. -/
theorem sampling_of_embedded_blocks {p : ℕ} [Fact p.Prime] [NeZero p] {W : Sampling.PrimeModel p}
    {n : ℕ} {ζ : ResidueGeometry.ResidueFamily W n} {κ : ℝ}
    (pos : 0 < κ) (linear : ResidueGeometry.LinearLaws ζ κ) (action : RespectsRenamings ζ)
    (normal : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (F : τ → Sampling.Sample → ZMod (p ^ n)) a,
      Sampling.UniformSample (fun ω α => F α ω) → CenteredGaussian (ζ F a))
    (blocks : ∀ {B : Type} [Fintype B] [DecidableEq B] (j : B → ℕ)
      (E : B × Bool → Sampling.Sample → ZMod (p ^ n)), (∀ β, j β < n) →
      Sampling.UniformSample (fun ω α => E α ω) → Nonempty (EmbeddedBlocks ζ κ j E)) :
    SamplingHypothesis ζ κ := by
  apply sampling_of_moving_blocks action pos normal
  intro B _ _ j E hj hE
  obtain ⟨d⟩ := blocks j E hj hE
  exact ⟨d.moving linear hj hE⟩

end PrimeGeometry.Estimates
end RationalAbcReading.LocalGeometry
