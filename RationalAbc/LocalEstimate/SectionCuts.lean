import RationalAbc.LocalEstimate.OffNodeJets
import RationalAbc.LocalEstimate.SectionRows
import RationalAbc.LocalEstimate.SectionSpecialization
import RationalAbc.LocalEstimate.GapFibre

/-!
# Specialization at an affine query away from all nodes

Project 11, P.M35098:70–87 and P.M49581:285–295. Use the order
e = j+1 corresponding to level kρ−j. At a finite query away from
every node, evaluation of the cleared coefficient space agrees
with evaluation of the original node constraints. Use this over
both fields before comparing the evaluated spaces by reduction.

The two jet descriptions, reduction on their constraint boxes and
on the rational output steps, and the graph penalties are inputs.
-/

noncomputable section
open scoped ENNReal
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
open LinearSystems
open Preliminary.Exchange.ProjectiveInterpolation
open GapFrame JetSteps

variable {k ρ : ℕ} {K : Type} [Field K] {M : ValuedSpace.{0} K}

def valueRow (q : ℤ) (e : ℕ) : Matrix Unit (Fin e) ℤ := fun _ i => q ^ (i : ℕ)

/-- The common integral row for evaluating a section at (q,1). -/
theorem valueRow_cast (q : ℤ) (e : ℕ) :
    (valueRow q e).map (Int.castRingHom K) = evaluation ((q : K), 1) e := by
  ext i j
  simp [valueRow, evaluation]

theorem output_cut (N : Fin k → ℤ) (ρ : ℕ) (q : ℤ)
    {T : Finset (OnePoint K)} {z : OnePoint K → LatticeFiltration (M.Sub Unit)}
    {x : LatticeFiltration (M.Sub Unit)}
    (inj : Function.Injective (fun v => (N v : K)))
    (cover : ∀ v, v ∈ T ↔ ∃ i, ((N i : K) : OnePoint K) = v)
    (levels : ∀ i, IntegralLevels (z (N i : K)) ρ)
    (away : ∀ i, (q : K) ≠ (N i : K)) (jet : ReadsJet T z (q : K) ρ x) (j : ℕ) :
    x.step (((k * ρ : ℕ) : ℝ) - j) =
      ((cutBox N ρ z).comap2 ((rows N ρ (j + 1)).map (Int.castRingHom K))).map
        ((valueRow q (j + 1)).map (Int.castRingHom K)) := by
  have index : (((T.card * ρ : ℕ) : ℤ) - ⌈((k * ρ : ℕ) : ℝ) - j⌉ + 1).toNat = j + 1 := by
    rw [node_count inj cover,
      show ((k * ρ : ℕ) : ℝ) - j = ((((k * ρ : ℕ) : ℤ) - j : ℤ) : ℝ) by push_cast; rfl,
      Int.ceil_intCast]
    omega
  rw [jet _, JetSteps.output, index]
  simp only [id_eq, sup_bot_eq,
    show representative ((q : K) : OnePoint K) = ((q : K), 1) from rfl]
  rw [valueRow_cast, off_node_evaluation inj cover levels away, constraints_eq N ρ z cover levels]

variable {G : ValuedSpace.{0} ℚ}

/-- The height of the common query does not enter the cut bound. It
appears when excluding primes where the query hits a node. -/
theorem reduced_cut (D : FieldReduction G M) (N : Fin k → ℤ) (ρ : ℕ) (q : ℤ)
    {T : Finset (OnePoint K)} {z : OnePoint K → LatticeFiltration (M.Sub Unit)}
    {T₀ : Finset (OnePoint ℚ)} {z₀ : OnePoint ℚ → LatticeFiltration (G.Sub Unit)}
    {x y : LatticeFiltration (M.Sub Unit)} {y₀ : LatticeFiltration (G.Sub Unit)}
    (inj : Function.Injective (fun v => (N v : K)))
    (cover : ∀ v, v ∈ T ↔ ∃ i, ((N i : K) : OnePoint K) = v)
    (levels : ∀ i, IntegralLevels (z (N i : K)) ρ)
    (away : ∀ i, (q : K) ≠ (N i : K)) (jet : ReadsJet T z (q : K) ρ x)
    (cover₀ : ∀ v, v ∈ T₀ ↔ ∃ i, ((N i : ℚ) : OnePoint ℚ) = v)
    (levels₀ : ∀ i, IntegralLevels (z₀ (N i : ℚ)) ρ) (jet₀ : ReadsJet T₀ z₀ (q : ℚ) ρ y₀)
    (box : D.red _ (cutBox N ρ z₀) = cutBox N ρ z)
    (steps : ∀ a, D.red Unit (y₀.step a) = y.step a)
    (j : ℕ) {δ : ℝ≥0∞} (finite : δ ≠ ⊤)
    (price : let g := graphMatrix (rows N ρ (j + 1))
             let B := (⊤ : G.Sub (Fin (j + 1))).blockSum (cutBox N ρ z₀)
             M.rel (D.red _ (B.map (g.map (Int.castRingHom ℚ))))
               ((D.red _ B).map (g.map (Int.castRingHom K))) ≤ δ) :
    ValuedLattice.rel (x.step (((k * ρ : ℕ) : ℝ) - j)) (y.step (((k * ρ : ℕ) : ℝ) - j)) ≤
      δ.toReal := by
  have inj₀ : Function.Injective (fun v => (N v : ℚ)) := by
    intro i i' eq
    have h : N i = N i' := Int.cast_injective (α := ℚ) eq
    exact inj (congrArg (Int.cast : ℤ → K) h)
  have away₀ (i : Fin k) : (q : ℚ) ≠ (N i : ℚ) := by
    intro eq
    have h : q = N i := by exact_mod_cast eq
    exact away i (congrArg (Int.cast : ℤ → K) h)
  rw [output_cut N ρ q inj cover levels away jet, ← steps,
    output_cut N ρ q inj₀ cover₀ levels₀ away₀ jet₀, ← box]
  exact D.evaluation_cut (rows N ρ (j + 1)) (cutBox N ρ z₀) (valueRow q (j + 1)) finite price

end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
