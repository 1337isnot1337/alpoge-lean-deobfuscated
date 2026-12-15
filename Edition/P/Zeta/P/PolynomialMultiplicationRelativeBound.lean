/- Reading edition
Bounds the ℓ-adic relative index of a node jet space against its image under polynomial
multiplication. Uses the valuation of the constant coefficient and that of a truncated
inverse constant times a growth gap.
-/

module

public import P.Zeta.N.NodeFactorDefinitions
public import P.Zeta.L.LocalDefectAndRelativeIndexLemmas
public import P.Zeta.M.MultiplicationMatrixAlgebra
public import P.Zeta.C.CofactorPowerRelativeIndex
public import P.Zeta.S.StackedSelectionDefectBound

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.StackedRelative

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial
open scoped ENNReal

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

theorem growth_rate_nonneg2 {𝔟 : SaturatedFamily A.M} (hFamily14 : 𝔟.HasFiniteDegree) : 0 ≤ 𝔟.growthRate := by
  have h := FiniteRankModel.dim_nonneg (𝔟.jets (1 : Matrix (Fin 2) (Fin 2) ℚ) 1)
  rw [SaturatedFamily.val_jet 𝔟 (by simp) 1] at h
  simpa using h

theorem cast_multMatrix_square (r : ℤ[X]) (b : ℕ) :
    intMatrixCast ℚ (multMatrix r b b) = multMatrix (r.map (Int.castRingHom ℚ)) b b :=
  map_multMatrix (Int.castRingHom ℚ) r b b

theorem rel_map_sup_le (ℓ : Nat.Primes) {𝔟 : SaturatedFamily A.M} (hFamily14 : 𝔟.HasFiniteDegree) {b : ℕ} (m : Fin k)
    {I : (A.pl ℓ).T.Sub (Fin b)} (hI : I ∈ (A.pl ℓ).T.C (Fin b)) (hIJ : I ≤ nodeJetSpace F ℓ 𝔟 b m)
    (p q f' : ℤ[X]) (hp : p.coeff 0 ≠ 0) {c : ℤ} (hc : c ≠ 0)
    (hqf : ∀ j < b, (q * f').coeff j = if j = 0 then c else 0) :
    (A.pl ℓ).T.rel (nodeJetSpace F ℓ 𝔟 b m)
        ((I ⊔ (nodeJetSpace F ℓ 𝔟 b m).map (multMatrix q b b)).map (multMatrix p b b)) ≤
      ENNReal.ofReal (padicValInt ℓ (p.coeff 0) * (b * 𝔟.growthRate)) +
        (padicValInt ℓ c : ℝ≥0∞) * ENNReal.ofReal (b * 𝔟.growthRate - (A.pl ℓ).T.growthRate I) := by
  have hg := CofactorRelative.det_ne_zero6 F m
  have hValid : (A.pl ℓ).T.isIntegralSaturated (nodeJetSpace F ℓ 𝔟 b m) := (A.pure2 ℓ _).1
  have hJC : nodeJetSpace F ℓ 𝔟 b m ∈ (A.pl ℓ).T.C (Fin b) := hValid.1
  have hlg : FiniteRankModel.size2 (𝔟.jets (F.E.g m) b) = b * 𝔟.growthRate := SaturatedFamily.val_jet 𝔟 hg b
  have hGrowthRateMul : (A.pl ℓ).T.growthRate (nodeJetSpace F ℓ 𝔟 b m) = b * 𝔟.growthRate := by
    rw [← hlg]
    exact (A.pure2 ℓ _).2
  have hstab : ∀ r : ℤ[X], (nodeJetSpace F ℓ 𝔟 b m).map (multMatrix r b b) ≤ nodeJetSpace F ℓ 𝔟 b m := fun r =>
    (A.map_frobenius_lift2 ℓ _ _).trans ((A.placeImage ℓ).monotone (by
      rw [cast_multMatrix_square]
      exact SaturatedFamily.map_poly_jets_le 𝔟 hg _ b))
  have hMatMul : multMatrix q b b * multMatrix f' b b = c • (1 : Matrix (Fin b) (Fin b) ℤ) := by
    rw [← Loc.LocalIndex2.MatrixFamily.mult_matrix_mul, ← Loc.LocalIndex2.MatrixFamily.mult_matrix_C]
    exact Loc.LocalIndex2.MatrixFamily.mult_matrix_congr_trunc fun j hj => by rw [hqf j hj, Polynomial.coeff_C]
  have hTensorLe : (A.pl ℓ).T.scale2 (padicValInt ℓ c : ℕ) (nodeJetSpace F ℓ 𝔟 b m) ≤
      (nodeJetSpace F ℓ 𝔟 b m).map (multMatrix q b b) := by
    rw [← A.place_tree_compatible ℓ _ hJC c hc, ← hMatMul, ← SubmoduleModel.Sub.map_map2]
    exact SubmoduleModel.Sub.map_mono2 _ (hstab f')
  have hX : ((𝔟.jets (F.E.g m) b).map (intMatrixCast ℚ (multMatrix (Polynomial.X : ℤ[X]) b b)) :
      A.M.Sub (Fin b)) ≤ 𝔟.jets (F.E.g m) b := by
    rw [CofactorRelative.cast_multMatrix_X]
    exact SaturatedFamily.map_poly_jets_le 𝔟 hg _ b
  have h1 := MeasuredSystem.rel_triangle (A.pl ℓ).T.toMeasuredSystem (nodeJetSpace F ℓ 𝔟 b m)
    ((nodeJetSpace F ℓ 𝔟 b m).map (multMatrix p b b))
    ((I ⊔ (nodeJetSpace F ℓ 𝔟 b m).map (multMatrix q b b)).map (multMatrix p b b))
  have h2 := MeasuredSystem.rel_map_le (A.pl ℓ).T.toMeasuredSystem (multMatrix p b b) (nodeJetSpace F ℓ 𝔟 b m)
    (I ⊔ (nodeJetSpace F ℓ 𝔟 b m).map (multMatrix q b b))
  have h3 : (A.pl ℓ).T.rel (nodeJetSpace F ℓ 𝔟 b m) ((nodeJetSpace F ℓ 𝔟 b m).map (multMatrix p b b)) =
      ENNReal.ofReal (padicValInt ℓ (p.coeff 0) * (b * 𝔟.growthRate)) := by
    rw [← hlg]
    exact rel_map_poly_eq_const_valuation ℓ hX hp
  have h4 : (A.pl ℓ).T.rel (nodeJetSpace F ℓ 𝔟 b m) (I ⊔ (nodeJetSpace F ℓ 𝔟 b m).map (multMatrix q b b)) ≤
      (padicValInt ℓ c : ℝ≥0∞) * ENNReal.ofReal (b * 𝔟.growthRate - (A.pl ℓ).T.growthRate I) := by
    refine (InterpolationInjectivity.rel_anti_right _ (sup_le_sup_left hTensorLe I)).trans ?_
    refine (rel_tensor_pow_le_mul _ hI hJC hIJ _).trans (le_of_eq ?_)
    rw [rel_tensor_one_eq_growth_diff_of_mem _ hI hValid hIJ, hGrowthRateMul]
  calc _ ≤ _ := h1
    _ ≤ _ := add_le_add (le_of_eq h3) (h2.trans h4)

end ZetaTheory.Probabilistic.StackedRelative
