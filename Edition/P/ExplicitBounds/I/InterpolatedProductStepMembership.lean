/- Reading edition
For nonzero homogeneous h (deg δ ≤ κ), 1 ≤ d, 2 ≤ r, 2s+1 ≤ l, j < d, prime p > k ≥ D
= requiredDegree, degree bounds place the Witt Frobenius lift of interpolatedProduct
(j+1) in (c-power span ⊔ relationSubspaceProd ⊔ j-lift span) * weightAtMost (D/2).
-/

import P.ExplicitBounds.C.CopyEmbeddingCompatibility
import P.ExplicitBounds.H.HomogeneousIdealDecomposition
import P.ExplicitBounds.E.EncodingBudgetInequalities

section

noncomputable section

namespace ArithBounds.AlgebraicStep

open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithBounds.WittPolynomials
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

section Factors

variable {K : Type} [Field K] {d r : ℕ}

private def interpolatedFactor (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) (i : Fin d) :
    MvPolynomial (ArithmeticCore.HeightElimination.AuxVar2 r × Fin d) K :=
  if j ≤ (i : ℕ) then substFormCopy K d r h i else monomialFactor K d r κ δ i

private theorem interpolatedProduct_eq_prod (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) :
    interpolatedProduct K d r h κ δ j = ∏ i, interpolatedFactor (r := r) h κ δ j i := by
  simp only [interpolatedProduct, interpolatedFactor, Finset.prod_ite, not_le]

private theorem interpolatedProduct_eq_mul_erase (h : MvPolynomial (Fin 2) K) (κ δ : ℕ) {j : ℕ}
    (hj : j < d) :
    interpolatedProduct K d r h κ δ j = substFormCopy K d r h ⟨j, hj⟩ *
        ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, interpolatedFactor (r := r) h κ δ j i ∧
      interpolatedProduct K d r h κ δ (j + 1) = monomialFactor K d r κ δ ⟨j, hj⟩ *
        ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, interpolatedFactor (r := r) h κ δ j i := by
  simp only [interpolatedProduct_eq_prod]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d)),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
  refine ⟨by simp [interpolatedFactor], ?_⟩
  congr 1
  · simp [interpolatedFactor]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hCastINeJ : (i : ℕ) ≠ j := fun e ↦ (Finset.mem_erase.1 hi).1 (Fin.ext e)
  simp only [interpolatedFactor]
  split_ifs <;> first | rfl | omega

private theorem prod_X_totalDegree_le (s : Finset (Fin d)) (y : ArithmeticCore.HeightElimination.AuxVar2 r) :
    (∏ i ∈ s, (X (y, i) : MvPolynomial (ArithmeticCore.HeightElimination.AuxVar2 r × Fin d) K)).totalDegree ≤ d := by
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ ↦ (totalDegree_X _).le).trans ?_
  simpa using s.card_le_univ

private theorem substFormCopy_totalDegree_le (h : MvPolynomial (Fin 2) K) {δ : ℕ}
    (hh : h.IsHomogeneous δ) (i : Fin d) : (substFormCopy K d r h i).totalDegree ≤ δ := by
  have H : (substFormCopy K d r h i).IsHomogeneous (1 * δ) := by
    rw [substFormCopy, aeval_def]
    refine hh.eval₂ _ _ (fun c ↦ isHomogeneous_C _ c) fun k ↦ ?_
    fin_cases k
    · exact isHomogeneous_X _ _
    · exact (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)
  rw [one_mul] at H
  exact H.totalDegree_le

private theorem monomialFactor_totalDegree_le (κ δ : ℕ) (i : Fin d) :
    (monomialFactor K d r κ δ i).totalDegree ≤
      δ + degreeStepExponent d κ i + degreeStepExponent d κ i * d := by
  refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans
    (add_le_add ?_ ?_)) ?_) <;> refine (totalDegree_pow _ _).trans ?_
  · simp
  · simp
  · exact Nat.mul_le_mul_left _ (prod_X_totalDegree_le _ _)

end Factors

private theorem frobenius_mem_weightAtMost_of_totalDegree {ι : Type} {p : ℕ}
    [Fact p.Prime] {dep : ι → ℕ} (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K]
    (f : MvPolynomial ι K) {N : ℕ} (hf : f.totalDegree ≤ N) : wittFrobeniusSubstitution p dep K f ∈ weightAtMost p dep K 1 N := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha ↦
    mem_weight_at_most_of_le (frobeniusLift_mem_weightAtMost2 h0 (isHomogeneous_monomial _ rfl)) ?_
  exact_mod_cast (le_totalDegree ha).trans hf

private theorem degreeStepFactor_mono {d : ℕ} (hd : 1 ≤ d) (κ : ℕ) {i j : ℕ} (h : i ≤ j) : ArithmeticCore.HeightElimination.degreeStepFactor d κ i ≤
    ArithmeticCore.HeightElimination.degreeStepFactor d κ j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

private theorem step_degree_le_half_bound {d : ℕ} (hd : 1 ≤ d) {r : ℕ} (hr : 2 ≤ r) (s l m κ : ℕ)
    {j : ℕ} (hj : j < d) :
    d * (κ + (d + 1) * ArithmeticCore.HeightElimination.degreeStepFactor d κ j) + ArithmeticCore.HeightElimination.degreeStepFactor d κ (j + 1) * d + 3 * ArithmeticCore.HeightElimination.degreeStepFactor d κ (j +
        1) + κ ≤
      ArithmeticCore.HeightElimination.requiredDegree d r s l m κ / 2 := by
  have hG : ArithmeticCore.HeightElimination.degreeStepFactor d κ (j + 1) = 8 * d * ArithmeticCore.HeightElimination.degreeStepFactor d κ j := by unfold ArithmeticCore.HeightElimination.degreeStepFactor; ring
  have hκ : κ + 1 ≤ ArithmeticCore.HeightElimination.degreeStepFactor d κ j := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have hDegreeStepLower : 8 * d * (κ + 1) ≤ ArithmeticCore.HeightElimination.degreeStepFactor d κ (j + 1) := hG ▸ Nat.mul_le_mul_left _ hκ
  have hScaledDegreeStepLe := Nat.mul_le_mul_left (50 * d) (degreeStepFactor_mono hd κ (show j + 1 ≤ d + 1 by omega))
  have hDegreeStepLeHalf : 50 * d * ArithmeticCore.HeightElimination.degreeStepFactor d κ (d + 1) ≤ ArithmeticCore.HeightElimination.requiredDegree d r s l m κ / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num), ArithmeticCore.HeightElimination.requiredDegree]
    calc 50 * d * ArithmeticCore.HeightElimination.degreeStepFactor d κ (d + 1) * 2 = 100 * d * 1 * ArithmeticCore.HeightElimination.degreeStepFactor d κ (d + 1) := by ring
      _ ≤ 100 * d * r ^ 4 * (ArithmeticCore.HeightElimination.baseMultiplicity m * (l + s + 1) + ArithmeticCore.HeightElimination.degreeStepFactor d κ (d + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))) (Nat.le_add_left                      _ _)
  have ha : (d + 1) * ArithmeticCore.HeightElimination.degreeStepFactor d κ j ≤ ArithmeticCore.HeightElimination.degreeStepFactor d κ (j + 1) := by
    rw [hG]; exact Nat.mul_le_mul_right _ (by omega)
  have hb := Nat.mul_le_mul_left d ha
  have hc : ArithmeticCore.HeightElimination.degreeStepFactor d κ (j + 1) ≤ d * ArithmeticCore.HeightElimination.degreeStepFactor d κ (j + 1) := Nat.le_mul_of_pos_left _ hd
  nlinarith

theorem interpolatedProduct_succ_mem (s l m κ d r k : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l)
    (hk : ArithmeticCore.HeightElimination.requiredDegree d r s l m κ ≤ k) (p : ℕ) [Fact p.Prime] (hp : k < p)
    (h : MvPolynomial (Fin 2) (PrimeFieldClosure p)) (δ : ℕ) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hδ : δ ≤ κ) (j : ℕ) (hj : j < d) :
    wittFrobeniusSubstitution p (uniformDepthProd d r m) _ (interpolatedProduct (PrimeFieldClosure p) d r h κ δ (j + 1)) ∈
      (Submodule.span (PrimeFieldClosure p)
          {(∏ i, wittFrobeniusSubstitution p (uniformDepthProd d r m) _ (X (ArithmeticCore.HeightElimination.AuxVar2.c, i))) ^ ArithmeticCore.HeightElimination.degreeStepFactor d κ (j +
              1)} ⊔
              relationSubspaceProd p (PrimeFieldClosure p) d r m k ⊔
        Submodule.span (PrimeFieldClosure p)
          {wittFrobeniusSubstitution p (uniformDepthProd d r m) _ (interpolatedProduct (PrimeFieldClosure p) d r h κ δ j)}) *
      weightAtMost p (uniformDepthProd d r m) _ 1 ((ArithmeticCore.HeightElimination.requiredDegree d r s l m κ / 2 : ℕ) : ℝ) := by
  have hB := step_degree_le_half_bound hd hr s l m κ hj
  obtain ⟨hAuxLeft, hAuxRight⟩ := interpolatedProduct_eq_mul_erase (r := r) h κ δ hj
  obtain ⟨Q₁, Q₂, Q₃, Q₄, h1, h2, h3, h4, hE⟩ :=
    exists_ideal_membership_decomposition (PrimeFieldClosure p) d r h δ (ArithmeticCore.HeightElimination.degreeStepFactor d κ (j + 1)) ⟨j, hj⟩ h0 hh
  set i₀ : Fin d := ⟨j, hj⟩
  set G := ArithmeticCore.HeightElimination.degreeStepFactor d κ (j + 1)
  set R := ∏ i ∈ Finset.univ.erase i₀, interpolatedFactor (K := PrimeFieldClosure p) (r := r) h κ δ j i
  set C := (∏ i ∈ Finset.univ.erase i₀, (X (ArithmeticCore.HeightElimination.AuxVar2.c, i) : MvPolynomial (ArithmeticCore.HeightElimination.AuxVar2 r ×
      Fin d) (PrimeFieldClosure p))) ^ G
  have hXPowMulEqProd :
      (X (ArithmeticCore.HeightElimination.AuxVar2.c, i₀) : MvPolynomial (ArithmeticCore.HeightElimination.AuxVar2 r × Fin d) (PrimeFieldClosure p)) ^ G * C = (∏ i, X
          (ArithmeticCore.HeightElimination.AuxVar2.c, i)) ^ G := by
    rw [← mul_pow, Finset.mul_prod_erase Finset.univ
        (fun i ↦ X (ArithmeticCore.HeightElimination.AuxVar2.c, i)) (Finset.mem_univ i₀)]
  have key : interpolatedProduct (PrimeFieldClosure p) d r h κ δ (j + 1) =
      interpolatedProduct (PrimeFieldClosure p) d r h κ δ j * (C * Q₁) + (∏ i, X (ArithmeticCore.HeightElimination.AuxVar2.c, i)) ^ G * (R * Q₂) +
        relationCopy (PrimeFieldClosure p) d r 4 i₀ * (R * C * Q₃) + relationCopy (PrimeFieldClosure p) d r 5 i₀ * (R * C * Q₄) := by
    have hm : monomialFactor (PrimeFieldClosure p) d r κ δ i₀ = X (ArithmeticCore.HeightElimination.AuxVar2.c, i₀) ^ δ * X
        (ArithmeticCore.HeightElimination.AuxVar2.m, i₀) ^ G * C := rfl
    rw [hAuxRight, hAuxLeft, hm, hE, ← hXPowMulEqProd]
    ring
  have hOneLeK : 1 ≤ k := by have := (encode_dominates_parameters s l m κ d r hd hr).1; omega
  have hrel (t : Fin 7) : wittFrobeniusSubstitution p (uniformDepthProd d r m) _ (relationCopy (PrimeFieldClosure p) d r t i₀) ∈
      relationSubspaceProd p (PrimeFieldClosure p) d r m k := by
    have := relationSubspace_map_le p d r m k i₀
      (Submodule.mem_map_of_mem (frobenius_rel_mem_relationSubspace p r m k t hOneLeK))
    rwa [AlgHom.toLinearMap_apply, embedCopy_frobenius] at this
  have hFactorDegLe (i : Fin d) :
      (interpolatedFactor (K := PrimeFieldClosure p) (r := r) h κ δ j i).totalDegree ≤ κ + (d + 1) * ArithmeticCore.HeightElimination.degreeStepFactor d κ j :=
          by
    unfold interpolatedFactor
    split_ifs with hji
    · exact (substFormCopy_totalDegree_le h hh i).trans (by omega)
    · refine (monomialFactor_totalDegree_le κ δ i).trans ?_
      have := degreeStepFactor_mono hd κ (show (i : ℕ) + 1 ≤ j by omega)
      have := Nat.mul_le_mul_right d this
      unfold degreeStepExponent
      nlinarith
  have hR : R.totalDegree ≤ d * (κ + (d + 1) * ArithmeticCore.HeightElimination.degreeStepFactor d κ j) := by
    refine (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ hFactorDegLe i).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have hC : C.totalDegree ≤ G * d := (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (prod_X_totalDegree_le _ _))
  have hD (y : MvPolynomial (ArithmeticCore.HeightElimination.AuxVar2 r × Fin d) (PrimeFieldClosure p)) (hy : y.totalDegree ≤ ArithmeticCore.HeightElimination.requiredDegree d
      r s l m κ / 2) :
      wittFrobeniusSubstitution p (uniformDepthProd d r m) _ y ∈
        weightAtMost p (uniformDepthProd d r m) _ 1 ((ArithmeticCore.HeightElimination.requiredDegree d r s l m κ / 2 : ℕ) : ℝ) :=
    frobenius_mem_weightAtMost_of_totalDegree (fun _ ↦ Nat.succ_pos m) y hy
  have hMulDegreeBound := totalDegree_mul R C
  rw [key, map_add, map_add, map_add]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;> rw [map_mul] <;>
    refine Submodule.mul_mem_mul ?_ (hD _ ((totalDegree_mul _ _).trans (by omega)))
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · rw [map_pow, map_prod]
    exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 4))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 5))

end ArithBounds.AlgebraicStep
