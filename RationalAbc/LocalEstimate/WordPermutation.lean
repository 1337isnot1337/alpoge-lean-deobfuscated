import RationalAbc.LocalEstimate.WordFactorization
import RationalAbc.LocalEstimate.PeriodicBounds
/-!
# From distinct coordinates to arbitrary words

P.M99968:87–151. Each letter is given a fresh basis vector. The same
projection handles both orderings, including repeated letters. Along
the complementary pair of its kernel and range, the torus products
have diagonal limits and the resulting orbits have graded limits.
The proof reuses the lifted word’s constant in the two-sided error bound.
The conclusion asserts existence. The periodic test has a separate input.

We leave the two distinct-coordinate estimates at P.M30984:45–48 as
explicit assumptions. Only the permutation estimate enters permutationLaw,
which supplies X.shears.PermutationLaw. These two proofs and the defect
product estimate from P.M62968 are outside this reduction.
-/

noncomputable section
open Filter RationalAbcReading.Lifts
open MetricCone
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open ValuedSpace SlotTransport BlockSubmodule BlockLaws

namespace FrameSystem
variable {p m : ℕ} [Fact p.Prime] {Ω : ValuedSpace.{0} (PrimeFieldClosure p)}
    {κ : ℝ} (X : FrameSystem m Ω κ) {ι : Type}

-- P.M30984:18–21,28
def atIndex (w : BlockWord p m ι) (i : ι) : List (BlockVector p m × PrimeFieldClosure p) :=
  w.map fun l => (l.1, l.2 i)
def familyOrbit (w : BlockWord p m ι) (D : ℕ) (i : ι) : Ω.UnitFiltration :=
  X.wordOrbit D (atIndex w i)
def basisWord (p m : ℕ) [Fact p.Prime] (a : List (ℕ × (ι → PrimeFieldClosure p))) :
    BlockWord p m ι := a.map fun l => (basisVector l.1, l.2)

-- P.M44548:16,21–22,170
def PeriodicControl (N : OppositePair Ω) (q : ℕ) (y : ℕ → ι → Ω.UnitFiltration) : Prop :=
  -- One eventual bound for every family index and every admissible
  -- spectral test of period 1/q^D at the same resolution D.
  UniformPeriodicBound N q y

/-- P.M30984:45–47. Scalar labels may repeat. The basis coordinates must be distinct and nonzero. -/
def BasisPermutation (ι : Type) : Prop :=
  ∀ {a b : List (ℕ × (ι → PrimeFieldClosure p))}, (a.map Prod.fst).Nodup →
    (∀ l ∈ a, l.1 ≠ 0) → a.Perm b →
      UniformStepError p (X.familyOrbit (basisWord p m a)) (X.familyOrbit (basisWord p m b))

/-- P.M30984:48 with the same restrictions on basis coordinates. -/
def BasisPeriodic (ι : Type) : Prop :=
  ∀ {a : List (ℕ × (ι → PrimeFieldClosure p))}, (a.map Prod.fst).Nodup →
    (∀ l ∈ a, l.1 ≠ 0) → PeriodicControl (X.coordinatePair 0) p (X.familyOrbit (basisWord p m a))

-- P.M99968:87–151
section Projection
variable {π : BlockVector p m →ₗ[ZMod (p ^ (m + 1))] BlockVector p m}

private theorem activeSum_map (w : List (BlockVector p m × PrimeFieldClosure p)) : activeSum (w.map fun l => (π l.1, l.2)) = π (activeSum w) := by
  rw [activeSum, activeSum, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun l _ => ?_)
  by_cases h : l.2 = 0 <;> simp [h]

private theorem torusPath_limit (hπ : WordProjection π) (D : ℕ) (v : BlockVector p m) (w : List (BlockVector p m × PrimeFieldClosure p)) :
    (X.projectionPair hπ).UnitDiagonalLimit (X.torusPath D v w) (X.torusPath D (π v) (w.map fun l => (π l.1, l.2))) := by
  induction w generalizing v with
  | nil => exact .one
  | cons l w ih =>
    rw [List.map_cons]
    by_cases h : l.2 = 0
    · rw [torusPath_skip X D v h, torusPath_skip X D _ (l := (π l.1, l.2)) h]; exact ih v
    · rw [torusPath_cons X D v h, torusPath_cons X D _ (l := (π l.1, l.2)) h, ← map_add π]
      exact ((X.unitDiagonalLimit_torus hπ v D _).inv.mul (X.unitDiagonalLimit_torus hπ _ D _)).mul (ih _)

private theorem wordOrbit_limit (hπ : WordProjection π) (D : ℕ) (w : List (BlockVector p m × PrimeFieldClosure p)) :
    (X.projectionPair hπ).GradedLimit (X.wordOrbit D w) (X.wordOrbit D (w.map fun l => (π l.1, l.2))) := by
  have h := torusPath_limit X hπ D 0 w
  rw [map_zero] at h
  rw [wordOrbit_eq, wordOrbit_eq, activeSum_map]
  exact .unitAction h.1 h.2 (X.gradedLimit_up hπ _)

private def indexedLetters (z : List ((BlockVector p m × (ι → PrimeFieldClosure p)) × ℕ)) : List (ℕ × (ι → PrimeFieldClosure p)) := z.map fun q => (q.2, q.1.2)

private theorem familyOrbit_limit (hπ : WordProjection π) {z : List ((BlockVector p m × (ι → PrimeFieldClosure p)) × ℕ)}
    (hz : ∀ q ∈ z, π (basisVector q.2) = q.1.1.erase 0) (D : ℕ) (i : ι) :
    (X.projectionPair hπ).GradedLimit (X.familyOrbit (basisWord p m (indexedLetters z)) D i) (X.familyOrbit (z.map Prod.fst) D i) := by
  have e : (atIndex (basisWord p m (indexedLetters z)) i).map (fun l => (π l.1, l.2)) =
      (atIndex (z.map Prod.fst) i).map fun l => (l.1.erase 0, l.2) := by
    simp only [atIndex, basisWord, indexedLetters, List.map_map]
    exact List.map_congr_left fun q hq => Prod.ext (hz q hq) rfl
  have h := wordOrbit_limit X hπ D (atIndex (basisWord p m (indexedLetters z)) i)
  rwa [e, wordOrbit_erase] at h
end Projection

omit [Fact p.Prime] in
private theorem map_indices {β : Type} (z : List ((BlockVector p m × β) × ℕ)) :
    (z.map fun q => (q.2, q.1.2)).map Prod.fst = z.map Prod.snd := by
  rw [List.map_map]; rfl

private theorem indices_ne_zero {z : List ((BlockVector p m × (ι → PrimeFieldClosure p)) × ℕ)} (h : ∀ q ∈ z, q.2 ≠ 0) : ∀ l ∈ indexedLetters z, l.1 ≠ 0 := by
  intro l hl
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
  exact h q hq

theorem permute_of_basis (basis : X.BasisPermutation ι) {w w' : BlockWord p m ι} (h : w.Perm w') : UniformStepError p (X.familyOrbit w) (X.familyOrbit w') := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := exists_word_projection w
  obtain ⟨z', e, rfl⟩ := lift_mapped_permutation Prod.fst h z rfl
  obtain ⟨c, hc⟩ := basis (a := indexedLetters z) (b := indexedLetters z') (map_indices z ▸ nd) (indices_ne_zero fun q hq => (hz q hq).1)
    (e.map _)
  exact ⟨c, hc.mono fun D hD i => OppositePair.stepError_of_limits (familyOrbit_limit X hπ (fun q hq => (hz q hq).2) D i)
    (familyOrbit_limit X hπ (fun q hq => (hz q (e.mem_iff.2 hq)).2) D i) (hD i)⟩

theorem periodic_of_basis (basis : X.BasisPeriodic ι) (w : BlockWord p m ι) : PeriodicControl (X.coordinatePair 0) p (X.familyOrbit w) := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := exists_word_projection w
  obtain ⟨c, hc⟩ := basis (a := indexedLetters z) (map_indices z ▸ nd) (indices_ne_zero fun q hq => (hz q hq).1)
  refine ⟨c, hc.mono fun D hD i f hf hp => ?_⟩
  have hφ := X.diagonalLimit_spectralEval hπ 0 f
  rw [map_zero, X.linePair_zero] at hφ
  have hx := familyOrbit_limit X hπ (fun q hq => (hz q hq).2) D i
  exact OppositePair.mapsSteps_of_limits hφ hx hx (hD i f hf hp)

/-- The base pair is the specialization of the perturbed pair at zero. -/
theorem twistedPair_zero : X.laws.twistedPair 0 = X.coordinatePair 0 := by
  rw [BlockLaws.twistedPair, zero_smul]
  exact X.linePair_zero

def shears := BlockLaws.FrameAction.toBlockShears X.laws X.action

theorem letter_zero_axis (v : BlockVector p m) (D : ℕ) (t : PrimeFieldClosure p) :
    X.shears.letter v D t = X.letterAt 0 v D t := by
  rw [BlockLaws.BlockShears.letter, letterAt, X.twistedPair_zero] <;> rfl

theorem orbit_eq (w : BlockWord p m ι) : X.shears.orbit w = X.familyOrbit w := by
  funext D i
  rw [BlockLaws.BlockShears.orbit, X.twistedPair_zero]
  simp only [BlockLaws.BlockShears.action, familyOrbit, wordOrbit, wordAction, atIndex,
    List.map_map, Function.comp_def, letter_zero_axis] <;> rfl

theorem permutationLaw (basis : X.BasisPermutation ι) : X.shears.PermutationLaw ι := by
  intro w w' perm
  rw [X.orbit_eq, X.orbit_eq]
  exact X.permute_of_basis basis perm

end FrameSystem
end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
