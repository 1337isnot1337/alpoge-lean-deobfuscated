import RationalAbc.LocalEstimate.AtomExtension
import RationalAbc.LocalEstimate.WindowConclusion
import RationalAbc.LocalEstimate.JetHomomorphisms

/-!
# Descending centred interpolation using atomless directions

For each tolerance the extension can change. The jet limit makes
interpolation compatible with the map into that extension. Apply the
reference-node theorem upstairs and transport a single error bound
back down before letting the tolerance tend to zero.

We assume mass one, jet limits, the four-point probe, integral jet
steps, compatibility with ultralimits, and finite perturbations for
every opposite family fixed by three-node interpolation. The theorem
`finite_perturbations` in the companion module FinitePerturbation can
supply the latter from one-step data.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Function
open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open ValuedSpace LatticeFiltration

noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.AtomRemoval

variable {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K] [DecidableEq (OnePoint K)]
  {p : ℕ} [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [PerfectRing K p]
  {Y : ValuedSpace.{0} K → Type} [∀ M, MetricSpace (Y M)] [∀ M, MetricCone (Y M)]
  (J : ∀ M : ValuedSpace.{0} K, ProjectiveInterpolation K M.UnitFiltration (Y M))
  {M : ValuedSpace.{0} K}

variable
    (limits : ∀ A, (J A).HasJetLimits (M := A) ⊥ id p (inverseFrobenius K p))
    (four : ∀ A, (J A).FourPointProbe) (integral : ∀ A, (J A).IntegralJetSteps)
    (limit : CommutesWithLimits J) (mass : M.totalValue = 1)
    (supply : ∀ D : OnePoint (ZMod p) → M.UnitFiltration,
      (∀ v w, v ≠ w → IsOpposite (D v) (D w)) → (J M).ThreeNodeFixed (primeNodes K p) D →
      ∀ i₀ n, Nonempty (Perturbation J (primeNodes K p) D
        (noiseScale p i₀ 0 - noiseScale p i₀ n) (noise (noiseScale p i₀) n)))
include limits four integral limit mass supply

-- Project 11 · P.M35418 · lines 37–44 via P.M57972 · lines 16–30
private theorem error_of_perturbations
    (D : OnePoint (ZMod p) → M.UnitFiltration)
    (opp : ∀ v w, v ≠ w → IsOpposite (D v) (D w))
    (fixed : (J M).ThreeNodeFixed (primeNodes K p) D) (ε : ℝ) (hε : 0 < ε) :
    (J M).TransferError (primeNodes K p) (fun v => D (invFun (primeNodes K p) v))
      (tripleBackground D) ε := by
  obtain ⟨A, φ, hφ, T, opposite, nodes, noAtoms, close, keep⟩ :=
    atomless_extension J (primeNodes K p) D limit mass (supply D opp fixed) hε
  have law := transfer_of_reference_nodes
    (W := fun O => Y (A.subquotient O ⊤ le_top))
    (fun O => J (A.subquotient O ⊤ le_top)) (limits A) (fun _ => limits _)
    (four A) (fun _ => four _) (fun _ => integral _) T opposite nodes
    (noAtoms _) (noAtoms _) (integral A)
  have compat := (limits M).mapUnit (φ := φ) (limits A) (Fact.out : p.Prime).one_lt hφ
  exact TransferError.of_extension
    (⟨φ.app Unit, OrderHomClass.mono (φ.app Unit)⟩ : M.Sub Unit →o A.Sub Unit)
    hφ (φ.app Unit).map_top' φ.app_inf compat (four A) law keep
    (fun v => close (invFun (primeNodes K p) (primeNodes K p v)))

-- Project 11 · P.M35418 · lines 37–51
-- See TransferLaw.fibre in InterpolationTransfer for the two weight
-- functions. Only their agreement at the selected nodes is required.
theorem transfer_of_perturbations (D : OnePoint (ZMod p) → M.UnitFiltration)
    (opp : ∀ v w, v ≠ w → IsOpposite (D v) (D w))
    (fixed : (J M).ThreeNodeFixed (primeNodes K p) D) :
    (J M).TransferLaw (primeNodes K p) (fun v => D (invFun (primeNodes K p) v))
      (tripleBackground D) :=
  TransferLaw.of_errors (error_of_perturbations J limits four integral limit mass supply D opp fixed)

theorem centered_of_perturbations
    (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)) :
    (J M).CenteredInterpolation (primeNodes K p) N s :=
  centered_of_errors (J M) (primeNodes K p)
    (error_of_perturbations J limits four integral limit mass supply) N s

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.AtomRemoval
