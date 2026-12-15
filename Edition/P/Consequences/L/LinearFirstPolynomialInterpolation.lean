/- Reading edition
Uses a dimension comparison to find polynomials A and B of degree at most n, not both
zero, satisfying zA(w) + B(w) = 0 at fewer than 2(n + 1) prescribed points.
-/

module
public import P.Consequences.C.ConjugateInterpolationAndDistanceGeometry

@[expose] public section

namespace ArithmeticResults.AuxiliaryLemmas

open Module Polynomial

private noncomputable def interpolationMap {K : Type} [Field K] {M : ℕ} (n : ℕ)
    (points11 : Fin M → K × K) :
    (degreeLT K (n + 1) × degreeLT K (n + 1)) →ₗ[K] Fin M → K :=
  LinearMap.pi fun i ↦
    (points11 i).1 • (leval (points11 i).2 ∘ₗ (degreeLT K (n + 1)).subtype ∘ₗ LinearMap.fst K _ _) +
      leval (points11 i).2 ∘ₗ (degreeLT K (n + 1)).subtype ∘ₗ LinearMap.snd K _ _

private lemma interpolationMap_apply {K : Type} [Field K] {M : ℕ} (n : ℕ) (points11 : Fin M → K × K)
    (AB : degreeLT K (n + 1) × degreeLT K (n + 1)) (i : Fin M) :
    interpolationMap n points11 AB i = linearFirstEval AB.1 AB.2 (points11 i).1 (points11 i).2 := by
  simp [interpolationMap, linearFirstEval, leval]

private lemma natDegree_le_of_mem_degreeLT {K : Type} [Field K] {n : ℕ} {A : K[X]}
    (hA : A ∈ degreeLT K (n + 1)) : A.natDegree ≤ n := by
  rw [degreeLT_succ_eq_degreeLE, mem_degreeLE] at hA
  exact natDegree_le_of_degree_le hA

theorem exists_linear_first_interpolation : LinearFirstInterpolation := by
  intro K _ M n points11 hM
  have hdim : finrank K (Fin M → K) <
      finrank K (degreeLT K (n + 1) × degreeLT K (n + 1)) := by
    rw [finrank_fin_fun, finrank_eq_card_basis (degreeLT.basisProd K (n + 1) (n + 1)),
      Fintype.card_fin]
    lia
  obtain ⟨⟨A, B⟩, hMemKer, hABNeZero⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot ((interpolationMap n points11).ker_ne_bot_of_finrank_lt hdim)
  refine ⟨A, B, ?_, natDegree_le_of_mem_degreeLT A.2,
    natDegree_le_of_mem_degreeLT B.2, fun i ↦ ?_⟩
  · by_contra! h
    exact hABNeZero (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
  · rw [← interpolationMap_apply n points11 (A, B) i, LinearMap.mem_ker.1 hMemKer, Pi.zero_apply]

end ArithmeticResults.AuxiliaryLemmas
