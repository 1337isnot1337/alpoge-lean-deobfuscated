import RationalAbc.LocalEstimate.SectionNodeDegree
import RationalAbc.LocalEstimate.SectionCharges
import RationalAbc.LocalEstimate.SectionComparison

/-!
# The distance conclusion from the arithmetic laws

Project 11, P.M40518:66–94 and P.M70770:42–105, with finite integer
nodes and query (−s,1). Given equal node degrees, common_degree gives
degree −kd for the product of local conditions. The graph estimate
supplies the section costs. Both the field realizations and the
comparison between field-level and integral losses are hypotheses.
-/

noncomputable section
open scoped NNReal ENNReal Real
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
open LinearSystems Preliminary Preliminary.Selection

variable {G : ValuedSpace.{0} ℚ} {k ρ H : ℕ}

/-- Use the degree laws with the correction set empty. The finite budget
follows from these laws and the assumed image comparison supplies price. -/
theorem good_of_degree {A : ArithmeticData} {n : ℕ} {d : ℝ}
    {L : DegreeData G} (law : L.Laws) (prod : L.Products)
    (S : SizeWitness A n) (cost : 90 ≤ S.c₀) (hH : 1 ≤ H)
    (N : Fin k → ℤ) (inj : Function.Injective N) (bound : ∀ v, |N v| ≤ H)
    (s : ℕ) (off : ∀ v, -(s : ℤ) ≠ N v)
    (E₀ : AffineJet G N ρ (-(s : ℤ)))
    (adm : ∀ i a, L.admissible ((E₀.z (N i : ℚ)).step a))
    (same : ∀ i, L.nodeDegree (E₀.z (N i : ℚ)) = d)
    (distance : Nat.Primes → ℝ)
    (F : Nat.Primes → Type) [∀ P, Field (F P)] [∀ P, CharP (F P) (P : ℕ)]
    (V : ∀ P, ValuedSpace.{0} (F P)) (D : ∀ P, FieldReduction G (V P))
    (realize : ∀ P ∈ S.primes, Function.Injective (fun v => (N v : ZMod (P : ℕ))) →
      (∀ v, ((-(s : ℤ) - N v : ℤ) : ZMod (P : ℕ)) ≠ 0) →
      ∃ (E : AffineJet (V P) N ρ (-(s : ℤ))) (y : LatticeFiltration ((V P).Sub Unit)),
        (∀ i a, (D P).red Unit ((E₀.z (N i : ℚ)).step a) = (E.z (N i : F P)).step a) ∧
        (∀ a, (D P).red Unit (E₀.x.step a) = y.step a) ∧ distance P = dist y E.x)
    (comparison : ∀ P ∈ S.primes, ∀ {I J : Type} [Fintype I] [Fintype J]
      (t : Matrix J I ℤ) (B : G.Sub I),
      (V P).rel ((D P).red _ (B.map (t.map (Int.castRingHom ℚ))))
        (((D P).red _ B).map (t.map (Int.castRingHom (F P)))) ≤ L.loss t B P) :
    ∀ T : ℝ, 2 * H < S.minPrime → Real.log ((max s 1 : ℕ) : ℝ) + Real.log (H + 1) ≤ T →
      S.exceptAtMost (4 * ((k : ℝ) * ρ) * nodeBudget S k ρ H d / S.η + 2 * ((k : ℝ) + 1) * T)
        fun P => Function.Injective (fun v => (N v : ZMod (P : ℕ))) ∧
          distance P ≤ √(4 * ((k : ℝ) * ρ) * S.η) := by
  obtain ⟨box, input⟩ := DegreeData.common_degree law prod N E₀.z E₀.levels adm same
  let C := DegreeData.section_costs law hH bound box input
  refine good_of_jets C S cost N inj bound s off E₀ distance F V D realize ?_
  intro P hp j _
  exact DegreeData.section_price law hH bound box input (D P) P (comparison P hp) (j + 1)

end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
