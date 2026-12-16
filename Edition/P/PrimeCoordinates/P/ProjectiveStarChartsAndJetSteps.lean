/- Reading edition
Factors plane charts to map P.E n slices into star sections of radius (p+1)*R. For
infinite K, P.H j has integer steps containing projected tightenedE coefficients.
-/

module

public import P.Auxiliary.O.OppositeFiltrationCellsAndJetBounds
public import P.PrimeCoordinates.T.TernarySymmetricPowerSlices

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
namespace ProjectiveStarData
open LocalModels LocalModels.ProjectiveStarData SubmoduleModel.Sub FiniteRankModel GradedReduction
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem card_embedded_projective_line : (primeFieldProjectivePoints p K).card = p + 1 := by
  have : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
  rw [primeFieldProjectivePoints, Finset.card_map, Finset.card_univ, this, Fintype.card_option, ZMod.card]

theorem totalRadius_projective_line (z : OnePoint K → M.F) (R : ℕ) : (chartSupportData (primeFieldProjectivePoints p K) z R).totalRadius = (p + 1) * R := by
  simp [Data2.totalRadius, chartSupportData, card_embedded_projective_line]

theorem exists_chart_and_value {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, IsIntegerStep (y t) R) (v : Fin (primeFieldProjectivePoints p K).card) :
    ∃ t, (chartSupportData (primeFieldProjectivePoints p K) (extendProjectiveFamily p y) R).g v = chartMatrix (embed2 p t) ∧
      (chartSupportData (primeFieldProjectivePoints p K) (extendProjectiveFamily p y) R).z v = y t := by
  obtain ⟨t, -, ht⟩ := Finset.mem_map.1 ((primeFieldProjectivePoints p K).equivFin.symm v).2
  refine ⟨t, congrArg chartMatrix ht.symm, ?_⟩
  change normalizeTrunc R (y (Function.invFun (embed2 p) ((primeFieldProjectivePoints p K).equivFin.symm v).1)) = _
  rw [← ht, Function.leftInverse_invFun (embed2 p).injective, (hy t).normalizeTrunc]

variable (K) in
def directionMatrix (j : OnePoint (ZMod p)) : Matrix (Fin 2) (Fin 2) K :=
  j.elim !![0, 1; 1, 0] fun s => !![1, algebraMap _ K s; 0, 1]
def shearMatrix (a : K) : Matrix (Fin 3) (Fin 3) K := !![1, a, 0; 0, 1, 0; 0, 0, 1]

theorem directionMatrix_det_ne_zero (j : OnePoint (ZMod p)) : (directionMatrix K j).det ≠ 0 := by
  cases j <;> simp [directionMatrix]

theorem planeChart_det_ne_zero (j : OnePoint (ZMod p)) (a : ZMod p) : (lineChartMatrix2 (K := K) p j a).det ≠ 0 := by
  cases j <;> simp [lineChartMatrix2, Matrix.det_fin_three]

theorem planeChart_row_one (j : OnePoint (ZMod p)) (a : ZMod p) : lineChartMatrix2 (K := K) p j a 1 = Pi.single 0 1 := by
  funext i
  cases j <;> fin_cases i <;> simp [lineChartMatrix2]

theorem planeChart_eq_shear_mul (j : OnePoint (ZMod p)) (a : ZMod p) :
    lineChartMatrix2 (K := K) p j a = shearMatrix (algebraMap _ K a) * lineChartMatrix2 p j 0 := by
  ext r i
  cases j <;> fin_cases r <;> fin_cases i <;> simp [lineChartMatrix2, shearMatrix, Matrix.mul_apply, Fin.sum_univ_three]

theorem planeChart_zero_block_form (j : OnePoint (ZMod p)) :
    IsPermutedBlock (lineChartMatrix2 (K := K) p j 0) (Equiv.swap 1 2) (finRotate 3) (directionMatrix K j) := by
  ext r i
  cases j <;> fin_cases r <;> fin_cases i <;> simp [lineChartMatrix2, directionMatrix, Equiv.swap_apply_def]

theorem shear_block_form (a : K) : IsPermutedBlock (shearMatrix a) 1 (Equiv.swap 0 1) !![a, 1; 1, 0] := by
  ext r i
  fin_cases r <;> fin_cases i <;> simp [shearMatrix, Equiv.swap_apply_def]

theorem inverse_polynomial_action_cancel {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) {n : ℕ} (y : TernaryMultiIndex n → M.W) :
    matrixAction M.W (homogeneousSubstitutionMatrix g⁻¹ n) (matrixAction M.W (homogeneousSubstitutionMatrix g n) y) = y := by
  rw [matrixAction_comp_apply, ← homogeneous_substitution_matrix_mul, Matrix.mul_nonsing_inv g hg.isUnit, homogeneous_substitution_matrix_one, matrixAction_one_apply]

variable (P : ProjectivePlaneFiltrationData p M) {n : ℕ}

theorem mem_E_iff {x : TernaryMultiIndex n → M.W} : x ∈ (P.E n).1 ↔ (∀ m : TernaryMultiIndex n, (fun _ => x m) ∈ (P.c.z.step (P.c.R - m.1 0)).1) ∧
    ∀ j a, x ∈ (transformedStepSubmodule (lineChartMatrix2 p j a) (P.z j a) P.c.R n).1 := by
  rw [ProjectivePlaneFiltrationData.E, mem_inf2, transformedStepSubmodule, homogeneous_substitution_matrix_one, SubmoduleModel.Sub.map_one2, mem_productSub_iff]
  simp only [PolynomialTruncation.mem_iInf_iff]

def tightenedE (n i : ℕ) : M.Sub (TernaryMultiIndex n) :=
  P.E n ⊓ productSub fun m : TernaryMultiIndex n => P.c.z.step (P.c.R - m.1 0 + if m.1 0 < i then 1 else 0)

theorem planeChart_action_mem_constraint {i : ℕ} {j : OnePoint (ZMod p)} {y : TernaryMultiIndex n → M.W}
    (hy : matrixAction M.W (homogeneousSubstitutionMatrix (lineChartMatrix2 (K := K) p j 0) n) y ∈ (tightenedE P n i).1) (m : TernaryMultiIndex n) :
    (fun _ => y m) ∈ (P.c.z.step (P.c.R - m.1 1 + if m.1 1 < i then 1 else 0)).1 := by
  have hm : m.1 1 ≤ n := by have := sum_permuted_exponents 1 m; simp at this; omega
  have hd : n - m.1 1 ≤ n := Nat.sub_le ..
  obtain ⟨r, hr⟩ := exists_slice_of_third_eq (Equiv.swap 1 2) hd (m := m) (by simp; omega)
  have : y ∘ slice (Equiv.swap 1 2) hd ∈
      (productSub fun _ => P.c.z.step (P.c.R - m.1 1 + if m.1 1 < i then 1 else 0)).1 := by
    refine mem_const_productSub_of_action_mem (det_symPowMatrix_ne_zero (directionMatrix_det_ne_zero j) _) ?_
    rw [← (planeChart_zero_block_form j).symPow_action_slice hd]
    refine (mem_productSub_iff _ _).2 fun r => ?_
    have e : (slice (finRotate 3) hd r).1 0 = m.1 1 := (slice_two (finRotate 3) hd r).trans (by omega)
    simpa only [e, Function.comp_apply] using (mem_productSub_iff _ _).1 hy.2 (slice (finRotate 3) hd r)
  simpa only [Function.comp_apply, hr] using (mem_productSub_iff _ _).1 this r

abbrev star (j : OnePoint (ZMod p)) : Data2 M (primeFieldProjectivePoints p K).card := chartSupportData (primeFieldProjectivePoints p K) (parallelLineFamily P.c.z P.z j) P.c.R

theorem infty_chart_action_of_mem_E {j : OnePoint (ZMod p)} {y : TernaryMultiIndex n → M.W}
    (hy : matrixAction M.W (homogeneousSubstitutionMatrix (lineChartMatrix2 (K := K) p j 0) n) y ∈ (P.E n).1) {d : ℕ} (hd : d ≤ n) :
    matrixAction M.W (symPowMatrix (chartMatrix (K := K) OnePoint.infty) (d + 1)) (y ∘ slice (Equiv.swap 0 1) hd) ∈
      ((star P j).sectionSpace (d + 1)).1 := by
  refine PolynomialTruncation.mem_iInf_iff.2 fun v => ?_
  obtain ⟨t, hg, hz⟩ := exists_chart_and_value (y := fun t => t.elim P.c.z (P.z j)) (R := P.c.R)
    (fun t => by cases t; exacts [P.c.int, P.int j _]) v
  change _ ∈ (PolynomialAction.transformedFamily ((star P j).g v) (fun r => ((star P j).z v).step (P.c.R - r)) (d + 1)).1
  rw [show (star P j).g v = _ from hg, show (star P j).z v = _ from hz]
  cases t with
  | infty =>
    refine ⟨_, (mem_productSub_iff _ _).2 fun r => ?_, rfl⟩
    have hy' : matrixAction M.W (homogeneousSubstitutionMatrix (lineChartMatrix2 (K := K) p j 0) n) y ∈ (tightenedE P n 0).1 :=
      ⟨hy, (mem_productSub_iff _ _).2 fun m => by simpa using ((mem_E_iff P).1 hy).1 m⟩
    have e : (slice (Equiv.swap 0 1) hd r).1 1 = r := slice_zero (Equiv.swap 0 1) hd r
    simpa [e] using planeChart_action_mem_constraint P hy' (slice (Equiv.swap 0 1) hd r)
  | coe a =>
    obtain ⟨y', hy', e⟩ := ((mem_E_iff P).1 hy).2 j a
    rw [planeChart_eq_shear_mul, homogeneous_substitution_matrix_mul, matrixAction_mul_apply] at e
    obtain rfl : matrixAction M.W (homogeneousSubstitutionMatrix (shearMatrix (algebraMap _ K a)) n) y' = y := by
      rw [← inverse_polynomial_action_cancel (planeChart_det_ne_zero j 0) y, ← e, inverse_polynomial_action_cancel (planeChart_det_ne_zero j 0)]
    rw [(shear_block_form _).symPow_action_slice hd, matrixAction_comp_apply, ← symPowMatrix_mul]
    refine transformedFamily_le_of_row_smul (c := -1) (by rw [det_chartMatrix]; exact one_ne_zero) ?_
      (fun r r' h => Filtration2.anti _ (sub_le_sub_left (by exact_mod_cast h) _)) _ ⟨_, (mem_productSub_iff _ _).2 fun r => ?_, rfl⟩
    · funext i
      fin_cases i <;> simp [chartMatrix, embed2, Matrix.mul_apply, Fin.sum_univ_two]
    · have e : (slice 1 hd r).1 0 = r := slice_zero 1 hd r
      simpa [e] using (mem_productSub_iff _ _).1 hy' (slice 1 hd r)

variable [Infinite K]

theorem step_H_eq_star_gradedJetSpace (j : OnePoint (ZMod p)) (a : ℝ) :
    (P.H j).step a = ((star P j).generatedFamily ((star P j).stepIndex a)).gradedJetSpace (chartMatrix OnePoint.infty) P.c := rfl

theorem integerStep_H (j : OnePoint (ZMod p)) : IsIntegerStep (P.H j) ((p + 1) * P.c.R) := by
  have hg : (chartMatrix (K := K) OnePoint.infty).det ≠ 0 := by rw [det_chartMatrix]; exact one_ne_zero
  rw [← totalRadius_projective_line (K := K) (parallelLineFamily P.c.z P.z j)]
  refine ⟨fun a => by simp only [step_H_eq_star_gradedJetSpace, Data2.stepIndex, Int.ceil_intCast], ?_, ?_⟩
  · have : (star P j).generatedFamily ((star P j).stepIndex (-(star P j).totalRadius)) = SaturatedFamily.const ⊤ := SaturatedFamily.ext (funext fun e =>
      (Data2.saturatedFamily_eq_top_of_large _ (by rw [Data2.stepIndex, Int.ceil_neg, Int.floor_natCast]; omega) e).trans (SaturatedFamily.const_top_apply e).symm)
    rw [step_H_eq_star_gradedJetSpace, this, SaturatedFamily.gradedJetSpace_const hg, CellDecomposition.cellSplit_top]
  · have h₀ : (star P j).stepIndex ((star P j).totalRadius + 1) = 0 := by
      rw [Data2.stepIndex, Int.ceil_add_one, Int.ceil_natCast]; omega
    have : (star P j).generatedFamily 0 = SaturatedFamily.const ⊥ :=
      SaturatedFamily.ext (funext fun e => (Data2.saturatedFamily_zero_eq_bot _ e).trans (SaturatedFamily.const_bot_apply e).symm)
    rw [step_H_eq_star_gradedJetSpace, h₀, this, SaturatedFamily.gradedJetSpace_const hg, CellDecomposition.cellSplit_bot]

theorem planeChart_projected_coeff_mem_H {j : OnePoint (ZMod p)} {y : TernaryMultiIndex n → M.W} {m : TernaryMultiIndex n}
    (hy : matrixAction M.W (homogeneousSubstitutionMatrix (lineChartMatrix2 (K := K) p j 0) n) y ∈ (tightenedE P n (m.1 1)).1) {π}
    (hπ : IsCellProjection P.c (P.c.R - m.1 1) π) :
    (fun _ => π (y m)) ∈ ((P.H j).step (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ))).1 := by
  have hm := sum_permuted_exponents 1 m
  simp only [Equiv.Perm.one_apply] at hm
  have hd : m.1 1 + m.1 0 ≤ n := by omega
  obtain ⟨i, hi⟩ := exists_slice_of_third_eq (Equiv.swap 0 1) hd (m := m) (by simp [Equiv.swap_apply_def]; omega)
  have e : ∀ r, (slice (Equiv.swap 0 1) hd r).1 1 = r := slice_zero (Equiv.swap 0 1) hd
  have hi' : m.1 1 = i := by rw [← e, hi]
  have idx : (star P j).stepIndex (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ)) = m.1 1 + m.1 0 + 1 := by
    rw [Data2.stepIndex, Int.ceil_sub_natCast, Int.ceil_natCast, totalRadius_projective_line]
    omega
  rw [step_H_eq_star_gradedJetSpace, idx]
  have := IsCellProjection.projected_coeff_mem_gradedJetSpace P.c (𝔟 := (star P j).generatedFamily _) (by rw [det_chartMatrix]; exact one_ne_zero)
    ((star P j).sections_le_saturatedFamily le_rfl (infty_chart_action_of_mem_E P hy.1 hd)) (i := i)
    (fun r => by simpa only [e, ← hi', Function.comp_apply] using planeChart_action_mem_constraint P hy (slice (Equiv.swap 0 1) hd r))
    (hi' ▸ hπ)
  simpa only [Function.comp_apply, hi] using this

end ProjectiveStarData
end AuxiliaryTheory.PrimeCoordinates
