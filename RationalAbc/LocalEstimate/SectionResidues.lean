import RationalAbc.LocalEstimate.SectionComparison
import RationalAbc.LocalEstimate.IndexedStability

/-!
# Reading the residue interpolation as a jet

At a prime where the labels are distinct, indexedAffine extends the
values by zero and interpolates on the image of the labels. Project 11,
P.M46990:21–24 and P.M12300:33–35. Assume the integral jet law for
that operation and compatibility of reduction with the node steps.

The hypothesis query identifies w with the reduction of the rational
output at q, step by step. We carry it into the conclusion with y = w.
The last equality identifies the distance needed in good_of_degree.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
open LinearSystems RationalAbcReading.Lifts Preliminary.Exchange
open ProjectiveInterpolation

variable {k ρ p : ℕ} [Fact p.Prime] {N : Fin k → ℤ} {q : ℤ}
  {G : ValuedSpace.{0} ℚ} {M : ValuedSpace.{0} (AlgebraicClosure (ZMod p))}
  {Y : Type} [MetricSpace Y] [MetricCone Y]

open Classical in
theorem residue_realization (E₀ : AffineJet G N ρ q) (D : FieldReduction G M)
    (J : ProjectiveInterpolation (AlgebraicClosure (ZMod p)) M.UnitFiltration Y)
    (read : J.IntegralJetSteps) (inj : Function.Injective (fun i => (N i : ZMod p)))
    (u : Fin k → M.UnitFiltration) (w : M.UnitFiltration)
    (nodes : ∀ i a, D.red Unit ((E₀.z (N i : ℚ)).step a) = (u i).step a)
    (query : ∀ a, D.red Unit (E₀.x.step a) = w.step a) :
    ∃ (E : AffineJet M N ρ q) (y : M.UnitFiltration),
      (∀ i a, D.red Unit ((E₀.z (N i : ℚ)).step a) =
        (E.z (N i : AlgebraicClosure (ZMod p))).step a) ∧
      (∀ a, D.red Unit (E₀.x.step a) = y.step a) ∧
        dist w (J.indexedAffine (fun i => (N i : ZMod p)) u (q : ZMod p)) = dist y E.x := by
  let b := fun i => affineNode (N i : ZMod p)
  let T := Finset.univ.image b
  let z := Function.extend b u 0
  have cast (a : ℤ) : affineNode (a : ZMod p) =
      ((a : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p))) := by
    simp only [affineNode, map_intCast]
  have cover : ∀ v, v ∈ T ↔ ∃ i, ((N i : AlgebraicClosure (ZMod p)) :
      OnePoint (AlgebraicClosure (ZMod p))) = v := by
    intro v
    simp [T, b, cast]
  have distinct : Function.Injective b := affineNode_injective.comp inj
  have entry (i : Fin k) : z (N i : AlgebraicClosure (ZMod p)) = u i := by
    rw [← cast]
    exact distinct.extend_apply u 0 i
  have levels (i : Fin k) : IntegralLevels (z (N i : AlgebraicClosure (ZMod p))) ρ := by
    rw [entry]
    exact D.levels (E₀.levels i) (nodes i)
  let x := J.interpolate T z (affineNode (q : ZMod p))
  have jet : ReadsJet T z (q : AlgebraicClosure (ZMod p)) ρ x := by
    rw [← cast]
    refine read T z _ ρ ?_
    intro v hv
    obtain ⟨i, rfl⟩ := (cover v).mp hv
    exact levels i
  refine ⟨⟨T, z, x, cover, levels, jet⟩, w, ?_, query, rfl⟩
  intro i a
  change D.red Unit ((E₀.z (N i : ℚ)).step a) = (z (N i : AlgebraicClosure (ZMod p))).step a
  rw [entry, nodes]

end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
