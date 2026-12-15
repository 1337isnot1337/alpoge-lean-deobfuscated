/- Reading edition
Reduces the local pairing inequality at an arbitrary projective point to the case of a
fixed origin. The general point is transported to the origin by a change of coordinates.
-/

module
public import P.Zeta.G.GradedPullbackByPolynomialPair
public import P.Zeta.G.GLActionOnSaturatedFamilies

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ZetaTheory.WeightedSupport2.OriginReduction
open AuxiliaryTheory AuxiliaryTheory.LocalModels AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedSupport2
open ZetaTheory.HomogenizedSubstitution

variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {F G : K[X]} {𝔟 : SaturatedFamily M}

theorem localPairing_bound_of_origin
    (H : ∀ (F G : K[X]) (𝔟 : SaturatedFamily M), IsCoprime F G → 1 ≤ pairDegree F G → 𝔟.HasFiniteDegree →
      projectivePairEval F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K) → ∀ z : M.F,
        (projectiveVanishingOrder ((0 : K) : OnePoint K) (pairDegree F G) (targetPolynomial (projectivePairEval F G ((0 : K) : OnePoint K)) F G) : ℝ) * 𝔟.localPairing (chartMatrix (projectivePairEval F G ((0 : K) : OnePoint K))) z ≤
          (pullbackSaturated F G (pairDegree F G) 𝔟).localPairing (chartMatrix ((0 : K) : OnePoint K)) ((projectiveVanishingOrder ((0 : K) : OnePoint K) (pairDegree F G) (targetPolynomial (projectivePairEval F G ((0 : K) : OnePoint K)) F G) : ℝ≥0) • z))
    (hFG : IsCoprime F G) (hδ : 1 ≤ pairDegree F G) (hFamily14 : 𝔟.HasFiniteDegree) (s : OnePoint K) (z : M.F) :
    (projectiveVanishingOrder s (pairDegree F G) (targetPolynomial (projectivePairEval F G s) F G) : ℝ) * 𝔟.localPairing (chartMatrix (projectivePairEval F G s)) z ≤
      (pullbackSaturated F G (pairDegree F G) 𝔟).localPairing (chartMatrix s) ((projectiveVanishingOrder s (pairDegree F G) (targetPolynomial (projectivePairEval F G s) F G) : ℝ≥0) • z) := by
  classical
  have hF : F.natDegree ≤ pairDegree F G := le_max_left _ _
  have hG : G.natDegree ≤ pairDegree F G := le_max_right _ _
  obtain ⟨β, hβ⟩ := exists_GL_smul_zero_eq s
  obtain ⟨α, hα⟩ := exists_GL_smul_zero_eq (projectivePairEval F G s)
  have base := fun (N : Finset Unit) (A : ℕ) => pairScore_mobius_points β (fun _ : Unit => A) N
    (fun _ => ((0 : K) : OnePoint K)) (fun _ => projectivePairEval F G s) hFG
  have hBase := (base ∅ 0).1
  have fibre := fun (N : Finset Unit) (A : ℕ) => pairScore_mobius_labels α⁻¹ (fun _ : Unit => A) N
    (fun _ => ((0 : K) : OnePoint K)) (fun _ => projectivePairEval F G s) hBase
  set mobiusF := homogenizedMobius β (pairDegree F G) F with hOneLeF
  set mobiusG := homogenizedMobius β (pairDegree F G) G with hGOne
  set fibreForm := C ((α⁻¹ : GL (Fin 2) K) 1 0) * mobiusG + C ((α⁻¹ : GL (Fin 2) K) 1 1) * mobiusF with hNormSq
  set G2 := C ((α⁻¹ : GL (Fin 2) K) 0 0) * mobiusG + C ((α⁻¹ : GL (Fin 2) K) 0 1) * mobiusF with hGSq
  have hCoprime : IsCoprime fibreForm G2 := (fibre ∅ 0).1
  have hMapZero : (α⁻¹ : GL (Fin 2) K) • projectivePairEval F G s = ((0 : K) : OnePoint K) := by
    rw [← hα, inv_smul_smul]
  have hEvalZero : projectivePairEval fibreForm G2 ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K) := by
    rw [(fibre ∅ 0).2.2, (base ∅ 0).2.2, hβ, hMapZero]
  have hDegEq : pairDegree mobiusF mobiusG = pairDegree F G := by
    have := (base ∅ 0).2.1
    rw [pairScore_empty, pairScore_empty] at this
    omega
  have hDegFibre : pairDegree fibreForm G2 = pairDegree F G := by
    have := (fibre ∅ 0).2.1
    rw [pairScore_empty, pairScore_empty] at this
    omega
  have hδ2 : 1 ≤ pairDegree fibreForm G2 := hDegFibre ▸ hδ
  have hSpec : projectiveVanishingOrder s (pairDegree F G) (targetPolynomial (projectivePairEval F G s) F G) =
      projectiveVanishingOrder ((0 : K) : OnePoint K) (pairDegree fibreForm G2) (targetPolynomial ((0 : K) : OnePoint K) fibreForm G2) := by
    apply vanishingOrder_eq_of_localScore_eq (targetPolynomial_ne_zero hFG hδ _) (targetPolynomial_ne_zero hCoprime hδ2 _)
    have h1 := (base Finset.univ (projectiveVanishingOrder s (pairDegree F G) (targetPolynomial (projectivePairEval F G s) F G) +
      projectiveVanishingOrder ((0 : K) : OnePoint K) (pairDegree fibreForm G2) (targetPolynomial ((0 : K) : OnePoint K) fibreForm G2))).2.1
    have h2 := (fibre Finset.univ (projectiveVanishingOrder s (pairDegree F G) (targetPolynomial (projectivePairEval F G s) F G) +
      projectiveVanishingOrder ((0 : K) : OnePoint K) (pairDegree fibreForm G2) (targetPolynomial ((0 : K) : OnePoint K) fibreForm G2))).2.1
    rw [pairScore_unit, pairScore_unit] at h1 h2
    simp only [hβ, hMapZero] at h1 h2
    omega
  have hB : pullbackSaturated fibreForm G2 (pairDegree F G) (𝔟.changeCoordinates α) = (pullbackSaturated F G (pairDegree F G) 𝔟).changeCoordinates β := by
    apply SaturatedFamily.ext
    funext e
    show StructuralData.saturation2 (pullbackGraded fibreForm G2 (pairDegree F G) (𝔟.changeCoordinates α).b) e =
      ((pullbackGraded F G (pairDegree F G) 𝔟.b).saturation2 e).map (symPowMatrix (β : Matrix (Fin 2) (Fin 2) K) e)
    rw [map_symPow_saturation_eq]
    congr 1
    funext e'
    exact (map_symPow_powerFamily α β hF hG rfl rfl 𝔟.b e').symm
  have hfin : (𝔟.changeCoordinates α).HasFiniteDegree := (SaturatedFamily.change_coordinates_growth_and_degree 𝔟 α).2.1.2 hFamily14
  have hH := H fibreForm G2 (𝔟.changeCoordinates α) hCoprime hδ2 hfin hEvalZero z
  rw [hEvalZero, ← hSpec, hDegFibre, hB, Averaging.localPairing_changeCoordinates, Averaging.localPairing_changeCoordinates, hβ, hα] at hH
  exact hH

end ZetaTheory.WeightedSupport2.OriginReduction
