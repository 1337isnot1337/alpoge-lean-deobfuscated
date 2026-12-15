"""Selected source signatures and the conditional atom-removal composition."""
import re


def atom_comparisons(directory, original):
    names = {
        "w560912.w307669": "UniformTails", "w560912.w880964": "IsOpposite",
        "w560912.w746031": "CancelsOnSteps", "v234420": "IntervalBound",
        "v008408": "distribution", "v054060": "ultralimit", "w692204": "noiseScale",
        "w322504": "ValuedSpace", "tov747052": "toSubmoduleModel",
        "v798387": "diagonalHom", "v500975": "subspaceClass", "w289513": "PreservesLength",
    }
    pattern = re.compile(r"\b(?:" + "|".join(map(re.escape, names)) + r")\b")

    def check(module, i, j, name, proof):
        raw = original(directory, "P.M" + module, (i, j)).strip()
        header, sep, _ = raw.partition(" :=")
        prefix = "theorem " + name
        if not header.startswith(prefix + " ") or not sep:
            raise ValueError(f"Unexpected atom-removal statement in P.M{module}:{i}–{j}")
        ty = pattern.sub(lambda m: names[m[0]], header.removeprefix(prefix))
        return "example" + ty + " :=\n  " + proof

    return "\n".join([
        """section
open Filter MeasureTheory
open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open ValuedSpace LatticeFiltration FiltrationLimits ProjectiveInterpolation
open ProjectiveInterpolation.AtomRemoval
open scoped NNReal ENNReal Measure
section
variable {p : ℕ} [Fact p.Prime]""",
        check("70192", 135, 135, "w315235", "noiseScale_pos i₀ n"),
        check("70192", 140, 140, "w307233", "noiseScale_decay i₀ n"),
        """end
section
universe u
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteValuedLattice (L i)]
  {N : Type u} [CompleteValuedLattice N] (U : CompleteValuedLattice.Ultraproduct 𝒰 L N)
  {x y z : ∀ i, LatticeFiltration (L i)} (hx : UniformTails 𝒰 x)
include hx""",
        check("68785", 21, 21, "w985535", "opposite_limit U hx hy h"),
        check("68785", 25, 26, "w772567", "cancel_limit U hx hy hz o h"),
        check("68785", 31, 32, "w024423", "atom_le U (U.step_ultralimit hx) hg hm h a"),
        """end
section
universe u
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I}
  {M : I → ValuedSpace.{u} R} {N : ValuedSpace.{u} R} (U : ValuedSpace.Ultraproduct 𝒰 M N)""",
        check("17972", 90, 91, "w462131", "U.diagonalHom_app φ ι A"),
        check("17972", 92, 93, "w156494", "U.diagonalHom_preserves φ h"),
        # This last test is a typed composition in the teaching model.
        # In particular it does not assume a supply of arbitrary-depth perturbations.
        """end
variable {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K] [DecidableEq (OnePoint K)]
  {p : ℕ} [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [PerfectRing K p]
  {Y : ValuedSpace.{0} K → Type} [∀ M, MetricSpace (Y M)] [∀ M, MetricCone (Y M)]
  (J : ∀ M : ValuedSpace.{0} K, ProjectiveInterpolation K M.UnitFiltration (Y M))
  {M : ValuedSpace.{0} K}
example (limits : ∀ A, (J A).HasJetLimits (M := A) ⊥ id p (inverseFrobenius K p))
    (four : ∀ A, (J A).FourPointProbe) (integral : ∀ A, (J A).IntegralJetSteps)
    (limit : CommutesWithLimits J) (mass : M.totalValue = 1)
    (step : ∀ (A : ValuedSpace.{0} K), A.totalValue = 1 →
      ∀ T : OnePoint (ZMod p) → A.UnitFiltration,
        (∀ s t, s ≠ t → IsOpposite (T s) (T t)) → (J A).ThreeNodeFixed (primeNodes K p) T →
        ∀ i : ℕ, ∃ F : HalfFrame p A,
          (J F.N).ThreeNodeFixed (primeNodes K p) (F.shift ((p : ℝ≥0) ^ i)⁻¹ T))
    (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)) :
    (J M).CenteredInterpolation (primeNodes K p) N s :=
  centered_of_perturbations J limits four integral limit mass (finite_perturbations step mass) N s
end""",
    ])
