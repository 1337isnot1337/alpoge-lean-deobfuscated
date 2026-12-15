"""Selected source signatures and the conditional atom-removal composition."""
import re


def atom_comparisons(directory, original):
    names = {
        "w560912.w307669": "UniformTails", "w560912.w880964": "IsOpposite",
        "w560912.w746031": "CancelsOnSteps", "v234420": "IntervalBound",
        "v008408": "distribution", "v054060": "ultralimit", "w692204": "noiseScale",
        "w322504": "ValuedSpace", "tov747052": "toSubmoduleModel",
        "v798387": "diagonalHom", "v500975": "subspaceClass", "w289513": "PreservesLength",
        "v532100": "DoubleModel.line", "v821038": "DoubleModel.direction",
        "w284285": "DoubleModel.space", "v296260": "totalValue", "w553964": "val",
        "w327685": "IntegralLevels", "w560912.v777704": "indicatorFiltration",
        "M.F": "M.UnitFiltration", "w926984 p": "I.interpolate", "v933416": "translate",
        "v259673 K": "{((0 : K) : OnePoint K), ((1 : K) : OnePoint K), .infty}",
        "w282760 M": "(fun v => halfIndicator (DoubleModel.line M v))",
        "v311397": "truncate", "w307669": "UniformTails",
        "v725453": "ProjectiveInterpolation.Pullback.width",
    }
    pattern = re.compile(r"\b(?:" + "|".join(map(re.escape, names)) + r")\b")

    def check(module, i, j, name, proof):
        raw = original(directory, "P.M" + module, (i, j)).strip()
        header, sep, _ = raw.partition(" :=")
        prefix = "theorem " + name
        if not header.startswith(prefix + " ") or not sep:
            raise ValueError(f"Unexpected atom-removal statement in P.M{module}:{i}–{j}")
        if module == "83911":
            # Each occurrence belongs to the base model, a component,
            # or the target of U. Keep the two sides of line 106 distinct.
            header = header.replace("w926984 p N z", "(J M).interpolate N z")
            header = header.replace("w926984 p N (fun v => x v i)", "(J (B i)).interpolate N (fun v => x v i)")
            header = header.replace("w926984 p N", "(J A).interpolate N")
            header = header.replace("U.v054060", "(U.lattice Unit).ultralimit")
        # The translation lemma at lines 73–74 fixes I on a single model.
        # Only the iterated scaling lemma uses the family J.
        if module == "12300" and name == "w385714":
            # In P.M75980:52–58 the two maps are inverse and forward
            # Frobenius, respectively. Keep the explicit forward map.
            header = header.replace("w926984 p", "(J M).interpolate")
            header = header.replace("v485831 p", "inverseFrobenius K p")
            header = header.replace("(w143928.v254319 K p).up e", "OnePoint.map ((frobeniusEquiv K p)^[e])")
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
        # The line in the rescaled double is represented by a column
        # image. Compare its membership formula and numerical properties.
        """end
section
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}""",
        check("69405", 25, 25, "w211319", "JetSteps.integral_indicator U"),
        check("69405", 73, 74, "w843598", "DoubleModel.mem_line M"),
        check("69405", 92, 92, "w097359", "DoubleModel.disjoint M h"),
        check("69405", 101, 101, "w289895", "DoubleModel.value_line M hM s"),
        check("69405", 111, 111, "w624788", "DoubleModel.mass M hM"),
        """variable (hM : M.totalValue = 1)
include hM""",
        check("18442", 92, 92, "w194319",
              """opposite_halfIndicator (L := (DoubleModel.space M).Sub Unit)
    (DoubleModel.mass M hM) (DoubleModel.value_line M hM s)
    (DoubleModel.value_line M hM s') (DoubleModel.disjoint M h)"""),
        # The next two checks use the teaching interpolator with its
        # explicit laws. They do not compare the construction of I.
        """variable {Y : Type} [MetricSpace Y] [MetricCone Y]
section
variable (I : ProjectiveInterpolation K M.UnitFiltration Y) (four : I.FourPointProbe)
  (N : Finset (OnePoint K)) (z : OnePoint K → M.UnitFiltration) (s : OnePoint K)
include four""",
        check("12300", 73, 74, "w318305", "I.interpolate_translate four hM N z s c"),
        """end
variable [DecidableEq (OnePoint K)]
  (I : ProjectiveInterpolation K (DoubleModel.space M).UnitFiltration Y)
  (integral : I.IntegralJetSteps) (mono : I.PreservesSteps)
include integral mono""",
        check("18442", 67, 68, "w525941",
              """by
    rw [Finset.insert_comm]
    exact indicator_result integral mono (DoubleModel.mass M hM) (DoubleModel.line M)
      (DoubleModel.value_line M hM) (DoubleModel.disjoint M (by simp)) s
      (DoubleModel.second_step M integral s)"""),
        # Specialize archived interpolation to the indicated ambient
        # model. The last source check uses the mass bound C = 1.
        """end
section
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
  {Y : ValuedSpace.{0} K → Type} [∀ M, MetricSpace (Y M)] [∀ M, MetricCone (Y M)]
  (J : ∀ M : ValuedSpace.{0} K, ProjectiveInterpolation K M.UnitFiltration (Y M))
  (mono : ∀ B, (J B).PreservesSteps) (four : ∀ B, (J B).FourPointProbe)
  (N : Finset (OnePoint K)) (s : OnePoint K)
include mono four
section
variable (M : ValuedSpace.{0} K) (z : OnePoint K → M.UnitFiltration)""",
        check("83911", 49, 50, "w526460", "JetSteps.truncate_output J mono four M N z s A"),
        """end
variable {ι : Type} {𝒰 : Ultrafilter ι} {B : ι → ValuedSpace.{0} K}
  (x : OnePoint K → ∀ i, (B i).UnitFiltration)""",
        check("83911", 59, 59, "w000455", "JetSteps.output_tails J mono four N x hx s"),
        """variable {A : ValuedSpace.{0} K} (U : ValuedSpace.Ultraproduct 𝒰 B A)
  (hC : ∀ i, (B i).totalValue ≤ 1)
  (integral : ∀ B, (J B).IntegralJetSteps)
  (limits : ∀ B, (J B).HasJetLimits (M := B) ⊥ id p (inverseFrobenius K p))
include hC integral limits""",
        check("83911", 105, 106, "w844592", "JetSteps.interpolation_ultralimit J mono four integral limits U hC N x hx s"),
        """end
section
variable {q : ℕ}""",
        check("59150", 18, 18, "w942709", "ProjectiveInterpolation.Pullback.lt_width hr"),
        check("59150", 27, 27, "w595774", "ProjectiveInterpolation.Pullback.width_mul hr m"),
        check("59150", 53, 55, "w875621", "ProjectiveInterpolation.Pullback.width_succ hq r e"),
        # Replay the scaling formula on images with the explicit upward map,
        # given the one-step rule in the teaching model. Reindexing and
        # identity of the two inverse maps must typecheck in Lean.
        """end
section
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
  {Y : ValuedSpace.{0} K → Type} [∀ M, MetricSpace (Y M)] [∀ M, MetricCone (Y M)]
  (J : ∀ M : ValuedSpace.{0} K, ProjectiveInterpolation K M.UnitFiltration (Y M))
  (M : ValuedSpace.{0} K) (N : Finset (OnePoint K)) (z : OnePoint K → M.UnitFiltration)
  (s : OnePoint K) (step : (J M).OneStepScale p)
include step""",
        check("12300", 85, 87, "w385714", """by
    have h := step.iterate N z s e
    rw [Finset.map_eq_image] at h
    have up (v : OnePoint K) : Function.invFun (fieldShift K p e) v =
        OnePoint.map ((frobeniusEquiv K p)^[e]) v := by
      have undo : fieldShift K p e (OnePoint.map ((frobeniusEquiv K p)^[e]) v) = v := by
        cases v with
        | infty => rfl
        | coe t =>
          have left : Function.LeftInverse (frobeniusEquiv K p).symm (frobeniusEquiv K p) :=
            (frobeniusEquiv K p).symm_apply_apply
          exact congrArg OnePoint.some (left.iterate e t)
      exact (congrArg (Function.invFun (fieldShift K p e)) undo.symm).trans
        (Function.leftInverse_invFun (fieldShift K p e).injective _)
    simp only [up] at h
    exact h"""),
        # Final typed composition in the teaching model.
        """end
variable {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K] [DecidableEq (OnePoint K)]
  {p : ℕ} [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [PerfectRing K p]
  {Y : ValuedSpace.{0} K → Type} [∀ M, MetricSpace (Y M)] [∀ M, MetricCone (Y M)]
  (J : ∀ M : ValuedSpace.{0} K, ProjectiveInterpolation K M.UnitFiltration (Y M))
  {M : ValuedSpace.{0} K}
example (limits : ∀ A, (J A).HasJetLimits (M := A) ⊥ id p (inverseFrobenius K p))
    (four : ∀ A, (J A).FourPointProbe) (integral : ∀ A, (J A).IntegralJetSteps)
    (mass : M.totalValue = 1)
    (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)) :
    (J M).CenteredInterpolation (primeNodes K p) N s :=
  DoubleModel.centered J limits four integral mass N s
end""",
    ])
