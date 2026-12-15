import RationalAbc.LocalEstimate.SectionDegree
import RationalAbc.LocalEstimate.SectionHeight

/-!
# The section budget from the general degree laws

Project 11, P.M66684:81–115 and P.M40518:66–94. Start with an admissible
subspace Λ of degree −kd. The graph matrix has 2kρ rows, so its image
length is at most 2kρ by normalization. The finite-prime defect estimate
and the projection bound give the section budget under the degree laws.
Comparing the field-level relative value with the local loss requires
an additional hypothesis on images of integral matrices.
-/

noncomputable section
open scoped ENNReal
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts.DegreeData
open LinearSystems LinearSystems.ValuedSpace LinearSystems.SubmoduleModel.Sub

variable {G : ValuedSpace.{0} ℚ} {D : DegreeData G}
  {k ρ H : ℕ} {d : ℝ} {N : Fin k → ℤ} {Λ : G.Sub (Fin k × Fin (2 * ρ))}

/-- P.M40518 with the dimension parameter m = kρ and no correction primes. -/
def section_costs (law : D.Laws) (hH : 1 ≤ H) (bound : ∀ i, |N i| ≤ H)
    (adm : D.admissible Λ) (input : D.degree Λ = -(k * d)) : SectionCosts k ρ H d := by
  refine of_graph hH (fun e P =>
    (D.loss (graphMatrix (rows N ρ e)) ((⊤ : G.Sub (Fin e)).blockSum Λ) P).toReal)
    (fun e => D.degree (Λ.comap2 ((rows N ρ e).map (Int.castRingHom ℚ))))
    (fun _ _ => ENNReal.toReal_nonneg)
    (fun e => law.nonpos _ (projection_bound law (rows N ρ e) adm).1) ?_
  intro e _ _
  let t := rows N ρ e
  let g := graphMatrix t
  let B := (⊤ : G.Sub (Fin e)).blockSum Λ
  have hB : D.admissible B := (law.free (I := Fin e) Λ adm).1
  have card : Fintype.card (Fin k × Fin (2 * ρ)) = 2 * (k * ρ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  refine ⟨D.degree (B ⊓ comap2 (g.map (Int.castRingHom ℚ)) ⊥),
    D.degree (B.map (g.map (Int.castRingHom ℚ))), D.defect g B,
    subspaceLength (M := G) (B.map (g.map (Int.castRingHom ℚ))), ?_, ?_, ?_, ?_,
    law.nonpos _ (law.image g B hB)⟩
  · intro F
    have h := finite_bound law g hB F
    rw [show D.degree B = -(k * d) from (law.free (I := Fin e) Λ adm).2.trans input] at h
    exact h
  · have height := law.height g B hB _ (by positivity : 0 < (2 * (H : ℝ)) ^ (e - 1))
      (graph_bound N ρ e hH bound)
    rw [Fintype.card_sum, card, Fintype.card_fin, add_assoc, ← two_mul] at height
    exact height
  · have h := (projection_bound law t adm).2
    rw [card, Fintype.card_fin] at h
    unfold g
    rw [FieldReduction.graphMatrix_cast]
    exact h
  · refine ((length_strictMono (M := G)).monotone
      (show (B.map (g.map (Int.castRingHom ℚ)) : G.Sub (Fin k × Fin (2 * ρ))) ≤ ⊤ from le_top)).trans_eq ?_
    rw [length_top, law.mass, mul_one, card]

/-- P.M32461:60–68. Specialize the assumed comparison to the graph.
Admissibility gives finiteness, so the loss survives conversion to ℝ. -/
theorem section_price (law : D.Laws) (hH : 1 ≤ H) (bound : ∀ i, |N i| ≤ H)
    (adm : D.admissible Λ) (input : D.degree Λ = -(k * d))
    {K : Type} [Field K] {M : ValuedSpace.{0} K} (R : FieldReduction G M)
    (P : Nat.Primes)
    (comparison : ∀ {I J : Type} [Fintype I] [Fintype J] (t : Matrix J I ℤ) (S : G.Sub I),
      M.rel (R.red _ (S.map (t.map (Int.castRingHom ℚ))))
        ((R.red _ S).map (t.map (Int.castRingHom K))) ≤ D.loss t S P)
    (e : ℕ) :
    let g := graphMatrix (rows N ρ e)
    let B := (⊤ : G.Sub (Fin e)).blockSum Λ
    M.rel (R.red _ (B.map (g.map (Int.castRingHom ℚ))))
      ((R.red _ B).map (g.map (Int.castRingHom K))) ≤
      ENNReal.ofReal ((section_costs law hH bound adm input).penalty e P) := by
  intro g B
  exact (comparison g B).trans_eq (ENNReal.ofReal_toReal
    (loss_finite law g (law.free (I := Fin e) Λ adm).1 P)).symm

end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts.DegreeData
