/- Reading edition
Shows the weighted maximal minor, largest weighted entry, distortion factor and Cramer
quotient of algebraically definable matrices with ratio definable weights are themselves
ratio definable.
-/

import P.SurfaceInequalities.H.HeightTheoryStatementsBundle

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph

namespace MatrixRulesProof

open Filter

variable {K : Type} [Field K] {A : Subfield K}

theorem updateCol_algebraic {r : ℕ} (M : ∀ τ : ValuedPoint K, Matrix (Fin r) (Fin r) τ.k)
    (p : ∀ τ : ValuedPoint K, Fin r → τ.k) (c : Fin r) (hM : ∀ i j, IsRegularFamily2 A fun τ => M τ i j)
    (hp : ∀ i, IsRegularFamily2 A fun τ => p τ i) (i j : Fin r) :
    IsRegularFamily2 A fun τ => (M τ).updateCol c (p τ) i j := by
  by_cases h : j = c
  · subst h
    simpa [Matrix.updateCol_self] using hp i
  · simpa [Matrix.updateCol_ne h] using hM i j

variable (hA : AlgebraicRules A) (hm : RatioRules A) {J : Type} [Fintype J] {r : ℕ}
  (M : ∀ τ : ValuedPoint K, Matrix (Fin r) J τ.k) (ω : ValuedPoint K → J → ℝ)
  (hM : ∀ i j, IsRegularFamily2 A fun τ => M τ i j) (hω : ∀ j, IsRatioOfValuationSuprema A fun τ => ω τ j)
include hA hm hM hω

theorem weightedMaxMinor_ratio : IsRatioOfValuationSuprema A fun τ => weightedMaxMinor τ.v (M τ) (ω τ) :=
  hm.sup (Fin r → J) (fun σ τ => τ.v ((M τ).submatrix id σ).det * ∏ j, ω τ (σ j)) fun σ =>
    hm.mul _ _ (hm.atom _ (hA.det r (fun τ => (M τ).submatrix id σ) fun i j => hM i (σ j)))
      (hm.prod (Fin r) Finset.univ (fun j τ => ω τ (σ j)) fun j _ => hω (σ j))

omit hA in
theorem topEntry_ratio : IsRatioOfValuationSuprema A fun τ => top τ.v (M τ) (ω τ) :=
  hm.sup (Fin r × J) (fun q τ => τ.v (M τ q.1 q.2) * ω τ q.2) fun q =>
    hm.mul _ _ (hm.atom _ (hM q.1 q.2)) (hω q.2)

theorem distortionFactor_ratio : IsRatioOfValuationSuprema A fun τ => distortionFactor τ.v (M τ) (ω τ) :=
  hm.mul _ _ (hm.pow _ r (hm.max _ _ hm.one (topEntry_ratio hm M ω hM hω)))
    (hm.max _ _ hm.one (hm.inv _ (weightedMaxMinor_ratio hA hm M ω hM hω)))

theorem cramerQuotient_ratio (p : ∀ τ : ValuedPoint K, Fin r → τ.k) (hp : ∀ i, IsRegularFamily2 A fun τ => p τ i) :
    IsRatioOfValuationSuprema A fun τ => weightedCramerRatio τ.v (M τ) (ω τ) (p τ) := by
  have hs : IsRatioOfValuationSuprema A fun τ => ⨆ x : (Fin r → J) × Fin r,
      τ.v (((M τ).submatrix id x.1).updateCol x.2 (p τ)).det *
        ∏ j ∈ Finset.univ.erase x.2, ω τ (x.1 j) :=
    hm.sup ((Fin r → J) × Fin r) (fun x τ => τ.v (((M τ).submatrix id x.1).updateCol x.2 (p τ)).det *
        ∏ j ∈ Finset.univ.erase x.2, ω τ (x.1 j)) fun x =>
      hm.mul _ _ (hm.atom _ (hA.det r _ (updateCol_algebraic (fun τ => (M τ).submatrix id x.1) p x.2
          (fun i j => hM i (x.1 j)) hp)))
        (hm.prod (Fin r) _ (fun j τ => ω τ (x.1 j)) fun j _ => hω (x.1 j))
  exact hm.congr _ _ (hm.mul _ _ hs (hm.inv _ (weightedMaxMinor_ratio hA hm M ω hM hω)))
    (Eventually.of_forall fun τ => (div_eq_mul_inv _ _).symm)

end MatrixRulesProof

open MatrixRulesProof in
theorem matrix_rules_statement_holds : matrixRulesStatement := fun hA hm K _ _ _ A _ M ω hM hω =>
  ⟨weightedMaxMinor_ratio (hA K A) (hm K A) M ω hM hω, distortionFactor_ratio (hA K A) (hm K A) M ω hM hω,
    fun p hp => cramerQuotient_ratio (hA K A) (hm K A) M ω hM hω p hp⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph
