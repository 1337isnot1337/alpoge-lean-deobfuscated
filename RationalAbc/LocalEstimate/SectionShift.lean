import RationalAbc.LocalEstimate.TwistedScale
import RationalAbc.LocalEstimate.StepErrors

/-!
# The shift on a lattice of projective sections

At stage f read a generator at the f-fold inverse Frobenius image
of each point. A family belongs to the lattice exactly when such
samples approximate it uniformly. Here C indexes the admissible
generators, bundling the archive's admissibility proof into the index.

There are two ways to shift. Precomposing by Frobenius replaces
each approximant by the pullback of its generator. Precomposing by
inverse Frobenius simply increases the stage by one. This constructs
both directions of the order isomorphism.

The realization assumptions describe the ambient completed lattice.
This file takes those assumptions and the finite pullback identity
as inputs. It constructs the shift without an action on that lattice
as an additional input.
-/

open Function RationalAbcReading.LocalGeometry.LinearSystems
open ValuedSpace ValuedLattice Coordinates.GaussianGrid

noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
  {M : ValuedSpace.{0} K} {L : Type} [CompleteValuedLattice L] {C : Type}

-- Project 11 · P.M57330 · lines 15–19
def ApproximatedAt (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (sample : C → OnePoint K → M.Sub Unit) (z : OnePoint K → M.Sub Unit)
    (f : ℕ) (c : C) (ε : ℝ) : Prop :=
  ∀ s, latticeDistance (z s) (sample c (fieldShift K p f s)) ≤ ε

-- Project 11 · P.M57330 · lines 19–28 and P.M82466 · line 52
structure SectionModel (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (M : ValuedSpace.{0} K) (L : Type) [CompleteValuedLattice L] (C : Type) where
  read : OnePoint K → L → M.Sub Unit
  order : ∀ x y, x ≤ y ↔ ∀ s, read s x ≤ read s y
  value : ∀ x, val x = val (read .infty x)
  uniform : ∀ x y ε,
    latticeDistance x y ≤ ε ↔ ∀ s, latticeDistance (read s x) (read s y) ≤ ε
  sample : C → OnePoint K → M.Sub Unit
  realize : ∀ z, (∃ x, ∀ s, read s x = z s) ↔
    ∀ ε > 0, ∃ f c, ApproximatedAt p sample z f c ε
  pull : C → C
  pulled : ∀ c s, sample (pull c) (fieldShift K p 1 s) = sample c s

namespace SectionModel
variable (D : SectionModel p M L C)

theorem fieldShift_onto : Surjective (fieldShift K p 1) := by
  intro s
  cases s with
  | infty => exact ⟨.infty, rfl⟩
  | coe t =>
    obtain ⟨u, hu⟩ := (frobeniusEquiv K p).symm.surjective t
    exact ⟨(u : OnePoint K), congrArg OnePoint.some hu⟩

theorem ext {x y : L} (h : ∀ s, D.read s x = D.read s y) : x = y :=
  le_antisymm ((D.order x y).2 fun s => (h s).le) ((D.order y x).2 fun s => (h s).ge)

theorem dense (x : L) {ε : ℝ} (hε : 0 < ε) :
    ∃ f c, ApproximatedAt p D.sample (fun s => D.read s x) f c ε :=
  (D.realize _).1 ⟨x, fun _ => rfl⟩ ε hε

theorem fieldShift_comm (f : ℕ) (s : OnePoint K) :
    fieldShift K p f (fieldShift K p 1 s) = fieldShift K p 1 (fieldShift K p f s) := by
  have eq : (fieldShift K p 1).trans (fieldShift K p f) =
      (fieldShift K p f).trans (fieldShift K p 1) := by
    rw [← fieldShift_add, ← fieldShift_add, Nat.add_comm f]
  exact congrArg (fun g : OnePoint K ↪ OnePoint K => g s) eq

-- Project 11 · P.M75643 · lines 100–106
theorem pull_approx {x y : L} (h : ∀ s, D.read (fieldShift K p 1 s) y = D.read s x)
    {f : ℕ} {c : C} {ε : ℝ} (a : ApproximatedAt p D.sample (fun s => D.read s x) f c ε) :
    ApproximatedAt p D.sample (fun s => D.read s y) f (D.pull c) ε := by
  intro t
  obtain ⟨s, rfl⟩ := fieldShift_onto (p := p) t
  change latticeDistance (D.read (fieldShift K p 1 s) y) _ ≤ ε
  rw [h, fieldShift_comm, D.pulled]
  exact a s

theorem next_approx {x y : L} (h : ∀ s, D.read (fieldShift K p 1 s) y = D.read s x)
    {f : ℕ} {c : C} {ε : ℝ} (a : ApproximatedAt p D.sample (fun s => D.read s y) f c ε) :
    ApproximatedAt p D.sample (fun s => D.read s x) (f + 1) c ε := by
  intro s
  change latticeDistance (D.read s x) _ ≤ ε
  rw [← h s, fieldShift_add]
  exact a _

-- Project 11 · P.M14359 · lines 74–91
private theorem forward (x : L) : ∃ y, ∀ s, D.read (fieldShift K p 1 s) y = D.read s x := by
  let σ := fieldShift K p 1
  let z := fun v => D.read (invFun σ v) x
  have a : ∀ ε > 0, ∃ f c, ApproximatedAt p D.sample z f c ε := by
    intro ε hε
    obtain ⟨f, c, close⟩ := D.dense x hε
    refine ⟨f, D.pull c, fun t => ?_⟩
    obtain ⟨s, rfl⟩ := fieldShift_onto (p := p) t
    unfold z σ
    rw [leftInverse_invFun (fieldShift K p 1).injective s, fieldShift_comm, D.pulled]
    exact close s
  obtain ⟨y, hy⟩ := (D.realize z).2 a
  exact ⟨y, fun s => (hy (σ s)).trans (congrArg (fun t => D.read t x) (leftInverse_invFun σ.injective s))⟩

private theorem backward (y : L) : ∃ x, ∀ s, D.read s x = D.read (fieldShift K p 1 s) y := by
  refine (D.realize _).2 fun ε hε => ?_
  obtain ⟨f, c, close⟩ := D.dense y hε
  refine ⟨f + 1, c, fun s => ?_⟩
  rw [fieldShift_add]
  exact close (fieldShift K p 1 s)

def shift : valuePreservingAutos L := by
  let F := fun x => (D.forward x).choose
  let G := fun y => (D.backward y).choose
  have hf (x s) : D.read (fieldShift K p 1 s) (F x) = D.read s x := (D.forward x).choose_spec s
  have hg (y s) : D.read s (G y) = D.read (fieldShift K p 1 s) y := (D.backward y).choose_spec s
  refine ⟨{ toFun := F
            invFun := G
            left_inv := fun x => D.ext fun s => (hg _ s).trans (hf x s)
            right_inv := fun y => D.ext fun t => ?_
            map_rel_iff' := ?_ }, ?_⟩
  · obtain ⟨s, rfl⟩ := fieldShift_onto (p := p) t
    exact (hf _ s).trans (hg y s)
  · intro x y
    change F x ≤ F y ↔ x ≤ y
    rw [D.order, D.order x y]
    constructor
    · intro h s
      simpa only [hf] using h (fieldShift K p 1 s)
    · intro h t
      obtain ⟨s, rfl⟩ := fieldShift_onto (p := p) t
      rw [hf, hf]
      exact h _
  · intro x
    change val (F x) = val x
    rw [D.value, D.value x]
    exact congrArg val (hf x .infty)

theorem read_shift (s : OnePoint K) (x : L) :
    D.read (fieldShift K p 1 s) (D.shift.1 x) = D.read s x :=
  (D.forward x).choose_spec s

end SectionModel
end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
