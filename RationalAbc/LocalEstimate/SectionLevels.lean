import RationalAbc.LocalEstimate.SectionCuts
import RationalAbc.LocalEstimate.GapResolution

/-!
# Radius and integer levels for the two outputs

Project 11, P.M07097:36–45 and P.M35098:89–95. The order of the
coefficient space depends only on the ceiling of the level.
At −kρ evaluation is onto at order 2kρ+1, even at a node. At kρ+1
the order is zero. The radius survives field reduction by agreement
of the steps and preservation of subspace lengths and total value.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
open LinearSystems LinearSystems.ValuedSpace LinearSystems.SubmoduleModel
open Preliminary.Exchange.ProjectiveInterpolation
open JetSteps GapFrame

variable {K : Type} [Field K] {M : ValuedSpace.{0} K} {G : ValuedSpace.{0} ℚ}
  {R ρ k : ℕ}

theorem finite_levels {b : Fin k → K} {T : Finset (OnePoint K)}
    {z : OnePoint K → LatticeFiltration (M.Sub Unit)} {x : LatticeFiltration (M.Sub Unit)}
    (inj : Function.Injective b) (cover : ∀ v, v ∈ T ↔ ∃ i, (b i : OnePoint K) = v)
    (levels : ∀ i, IntegralLevels (z (b i)) ρ)
    {q : K} (jet : ReadsJet T z (q : OnePoint K) ρ x) :
    IntegralLevels x (k * ρ) := by
  refine ⟨jet.ceil, ?_, ?_⟩
  · have index : (((T.card * ρ : ℕ) : ℤ) - ⌈-((k * ρ : ℕ) : ℝ)⌉ + 1).toNat = 2 * (T.card * ρ) + 1 := by
      rw [node_count inj cover, Int.ceil_neg, Int.floor_natCast]
      omega
    rw [jet _, JetSteps.output, index]
    simp only [id_eq, sup_bot_eq,
      show representative (q : OnePoint K) = (q, 1) from rfl]
    exact long_coefficients inj cover levels le_rfl q
  · have index : (((T.card * ρ : ℕ) : ℤ) - ⌈((k * ρ : ℕ) : ℝ) + 1⌉ + 1).toNat = 0 := by
      rw [node_count inj cover, Int.ceil_add_one, Int.ceil_natCast]
      omega
    have empty : evaluation (representative (q : OnePoint K)) 0 = 0 := by
      ext i j
      exact Fin.elim0 j
    rw [jet _, JetSteps.output, index]
    simp only [id_eq, empty, Sub.map_zero2, sup_bot_eq]

theorem FieldReduction.levels (D : FieldReduction G M)
    {y₀ : LatticeFiltration (G.Sub Unit)} {y : LatticeFiltration (M.Sub Unit)}
    (h₀ : IntegralLevels y₀ R) (steps : ∀ a, D.red Unit (y₀.step a) = y.step a) :
    IntegralLevels y R := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [← steps, ← steps, h₀.1 a]
  · rw [← steps, h₀.2.1]
    by_contra ne
    have strict := length_strictMono (M := M) (lt_of_le_of_ne le_top ne)
    rw [D.length] at strict
    exact (lt_irrefl _) (show G.totalValue < G.totalValue from
      (show G.totalValue < M.totalValue from strict).trans_eq D.same.symm)
  · rw [← steps, h₀.2.2]
    by_contra ne
    have strict := length_strictMono (M := M) (lt_of_le_of_ne bot_le (Ne.symm ne))
    rw [D.length, dim_bot, dim_bot] at strict
    exact lt_irrefl _ strict

end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
