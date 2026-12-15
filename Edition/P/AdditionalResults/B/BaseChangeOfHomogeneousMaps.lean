/- Reading edition
Tracks a homogeneous map under a field embedding up to a nonzero scalar, showing iterates,
conjugations, coefficient heights, budget, size and canonical heights transform with the
ratio of degrees over ℚ.
-/

import Mathlib
import P.AdditionalResults.D.DynamicalUniformBoundednessFramework
import P.AdditionalResults.H.HeightUnderFieldExtension

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace TwoEmbeddingInterpolation.M
open NumberField Height Module Filter Topology

section Lift
variable {K L : Type} [Field K] [Field L]

theorem eval₂_comp (s : K →+* L) (F : MvPolynomial (Fin 2) K) (w : Fin 2 → K) :
    MvPolynomial.eval₂ s (fun i => s (w i)) F = s (MvPolynomial.eval w F) := by
  rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, RingHom.comp_id]
  rfl

theorem eval_map_comp (s : K →+* L) (F : MvPolynomial (Fin 2) K) (w : Fin 2 → K) :
    MvPolynomial.eval (fun i => s (w i)) (F.map s) = s (MvPolynomial.eval w F) := by
  rw [MvPolynomial.eval_map, eval₂_comp]

theorem action_map_eq_smul {de : ℕ} (s : K →+* L) (f : HomogeneousMap2 K de) (g : HomogeneousMap2 L de) (c : L)
    (hF : g.F = MvPolynomial.C c * f.F.map s) (hG : g.G = MvPolynomial.C c * f.G.map s)
    (w : Fin 2 → K) : g.act2 (fun i => s (w i)) = c • fun i => s (f.act2 w i) := by
  funext i
  fin_cases i <;> simp [HomogeneousMap2.act2, hF, hG, eval₂_comp]

theorem iterate_map_eq_smul (hFrobNorm : TwoEmbeddingInterpolation.Resultant3.HomogeneousMapProperties) {de : ℕ} (s : K →+* L) (f : HomogeneousMap2 K de)
    (g : HomogeneousMap2 L de) (hl : TwoEmbeddingInterpolation.Resultant3.IsScalarBaseChange s f g) (v : Fin 2 → K) :
    ∀ n : ℕ, ∃ c : L, c ≠ 0 ∧ g.act2^[n] (fun i => s (v i)) = c • fun i => s (f.act2^[n] v i)
  | 0 => ⟨1, one_ne_zero, by simp⟩
  | n + 1 => by
    obtain ⟨c, hc, h⟩ := iterate_map_eq_smul hFrobNorm s f g hl v n
    obtain ⟨a, ha, hF, hG⟩ := hl
    have hom := (hFrobNorm L de g).2.2.2.2.2.2.2.2
    refine ⟨c ^ de * a, mul_ne_zero (pow_ne_zero _ hc) ha, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, hom,
      action_map_eq_smul s f g a hF hG, smul_smul]

theorem linearSubst_map (s : K →+* L) (M : Matrix (Fin 2) (Fin 2) K) (j : Fin 2) :
    matrixRowForm (M.map s) j = (matrixRowForm M j).map s := by
  simp [matrixRowForm, Matrix.map_apply]

theorem bind_linearSubst_map_smul (s : K →+* L) (M : Matrix (Fin 2) (Fin 2) K) (a : L)
    (F : MvPolynomial (Fin 2) K) :
    MvPolynomial.bind₁ (matrixRowForm (M.map s)) (MvPolynomial.C a * F.map s) =
      MvPolynomial.C a * (MvPolynomial.bind₁ (matrixRowForm M) F).map s := by
  have hA : matrixRowForm (M.map s) = fun j => (matrixRowForm M j).map s := funext (linearSubst_map s M)
  rw [map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.map_bind₁, hA]

theorem conjugateMap_map (s : K →+* L) (u : GL (Fin 2) K) (a : L) (F G : MvPolynomial (Fin 2) K)
    (i : Fin 2) :
    conjugateMap2 (Matrix.GeneralLinearGroup.map s u) (MvPolynomial.C a * F.map s)
        (MvPolynomial.C a * G.map s) i =
      MvPolynomial.C a * (conjugateMap2 u F G i).map s := by
  have hinv : (((Matrix.GeneralLinearGroup.map s u)⁻¹ : GL (Fin 2) L) :
      Matrix (Fin 2) (Fin 2) L) = ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).map s := by
    rw [← map_inv]
    rfl
  simp only [conjugateMap2, hinv]
  rw [bind_linearSubst_map_smul, bind_linearSubst_map_smul]
  simp only [map_add, map_mul, MvPolynomial.map_C, Matrix.GeneralLinearGroup.map_apply]
  ring

section NF
variable [NumberField K] [NumberField L]

theorem coeffLogHeight_base_change (s : K →+* L) (de : ℕ) (a : L) (ha : a ≠ 0)
    (P : Fin 2 → MvPolynomial (Fin 2) K) (Q : Fin 2 → MvPolynomial (Fin 2) L)
    (hQ : ∀ i, Q i = MvPolynomial.C a * (P i).map s) :
    (finrank ℚ K : ℝ) * coeffLogHeight de Q = finrank ℚ L * coeffLogHeight de P := by
  have hc : coefficientVector de Q = a • fun p => s (coefficientVector de P p) := by
    funext p
    simp [coefficientVector, hQ, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
  simp only [coeffLogHeight]
  rw [hc, logHeight_smul_eq_logHeight _ ha]
  exact logHeight_base_change_scaling K L _ s _

theorem budget_base_change {de : ℕ} (s : K →+* L) (f : HomogeneousMap2 K de) (g : HomogeneousMap2 L de) (a : L) (ha : a ≠ 0)
    (hF : g.F = MvPolynomial.C a * f.F.map s) (hG : g.G = MvPolynomial.C a * f.G.map s) :
    (finrank ℚ K : ℝ) * TwoEmbeddingInterpolation.Resultant3.budget g = finrank ℚ L * TwoEmbeddingInterpolation.Resultant3.budget f := by
  have h := coeffLogHeight_base_change s de a ha ![f.F, f.G] ![g.F, g.G] (by
    intro i
    fin_cases i <;> simp [hF, hG])
  simp only [TwoEmbeddingInterpolation.Resultant3.budget]
  rw [mul_add, mul_add, h]
  ring

theorem size_base_change_le {de : ℕ} (s : K →+* L) (f : HomogeneousMap2 K de) (g : HomogeneousMap2 L de) (a : L) (ha : a ≠ 0)
    (hF : g.F = MvPolynomial.C a * f.F.map s) (hG : g.G = MvPolynomial.C a * f.G.map s) :
    (finrank ℚ K : ℝ) * size g ≤ finrank ℚ L * size f := by
  have hFinrankPos : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hDegPos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hu : ∀ u : GL (Fin 2) K, (finrank ℚ K : ℝ) *
      coeffLogHeight de (conjugateMap2 (Matrix.GeneralLinearGroup.map s u) g.F g.G) =
        finrank ℚ L * coeffLogHeight de (conjugateMap2 u f.F f.G) := by
    intro u
    refine coeffLogHeight_base_change s de a ha _ _ fun i => ?_
    rw [hF, hG, conjugateMap_map]
  have hbdd : BddBelow (Set.range fun u : GL (Fin 2) L => coeffLogHeight de (conjugateMap2 u g.F g.G)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact logHeight_nonneg _
  have hinf : (finrank ℚ K : ℝ) * (⨅ u : GL (Fin 2) L, coeffLogHeight de (conjugateMap2 u g.F g.G)) /
      finrank ℚ L ≤ ⨅ u : GL (Fin 2) K, coeffLogHeight de (conjugateMap2 u f.F f.G) := by
    refine le_ciInf fun u => ?_
    rw [div_le_iff₀ hDegPos]
    calc (finrank ℚ K : ℝ) * (⨅ u : GL (Fin 2) L, coeffLogHeight de (conjugateMap2 u g.F g.G))
        ≤ finrank ℚ K * coeffLogHeight de (conjugateMap2 (Matrix.GeneralLinearGroup.map s u) g.F g.G) :=
          mul_le_mul_of_nonneg_left (ciInf_le hbdd _) hFinrankPos.le
      _ = finrank ℚ L * coeffLogHeight de (conjugateMap2 u f.F f.G) := hu u
      _ = coeffLogHeight de (conjugateMap2 u f.F f.G) * finrank ℚ L := mul_comm _ _
  rw [div_le_iff₀ hDegPos] at hinf
  simp only [size]
  rw [mul_add, mul_add]
  nlinarith [hinf]

theorem canonical_height_base_change (hFrobNorm : TwoEmbeddingInterpolation.Resultant3.HomogeneousMapProperties) (hM3 : TwoEmbeddingInterpolation.Resultant3.CanonicalHeightProperties) {de : ℕ} (hde : 2 ≤ de) (s : K →+* L)
    (f : HomogeneousMap2 K de) (g : HomogeneousMap2 L de) (hl : TwoEmbeddingInterpolation.Resultant3.IsScalarBaseChange s f g) (v : Fin 2 → K)
    (hNz2 : v ≠ 0) :
    (finrank ℚ K : ℝ) * TwoEmbeddingInterpolation.Resultant3.hWitness g (fun i => s (v i)) = finrank ℚ L * TwoEmbeddingInterpolation.Resultant3.hWitness f v := by
  obtain ⟨C, -, hC⟩ := hM3 de hde
  have hSNe : (fun i => s (v i)) ≠ 0 := by
    intro h
    apply hNz2
    funext i
    have hi := congrFun h i
    simp only [Pi.zero_apply] at hi
    exact s.injective (by rw [hi]; simp)
  have hBoundL := ((hC L g _ hSNe).1).const_mul (finrank ℚ K : ℝ)
  have hBoundK := ((hC K f v hNz2).1).const_mul (finrank ℚ L : ℝ)
  have hseq : (fun n : ℕ => (finrank ℚ K : ℝ) *
      (logHeight (g.act2^[n] (fun i => s (v i))) / (de : ℝ) ^ n)) =
      fun n : ℕ => (finrank ℚ L : ℝ) * (logHeight (f.act2^[n] v) / (de : ℝ) ^ n) := by
    funext n
    obtain ⟨c, hc, h⟩ := iterate_map_eq_smul hFrobNorm s f g hl v n
    rw [h, logHeight_smul_eq_logHeight _ hc, mul_div_assoc', mul_div_assoc',
      logHeight_base_change_scaling K L (Fin 2) s _]
  rw [hseq] at hBoundL
  exact tendsto_nhds_unique hBoundL hBoundK

end NF

end Lift

theorem base_change_compat_holds (hFrobNorm : TwoEmbeddingInterpolation.Resultant3.HomogeneousMapProperties) (hSqCube : TwoEmbeddingInterpolation.Resultant3.LogHeightEmbeddingScaling) (hM3 : TwoEmbeddingInterpolation.Resultant3.CanonicalHeightProperties) : TwoEmbeddingInterpolation.Resultant3.baseChangeCompat2 := by
  intro de hde K L _ _ _ _ s f g hl
  obtain ⟨a, ha, hF, hG⟩ := hl
  exact ⟨budget_base_change s f g a ha hF hG, size_base_change_le s f g a ha hF hG, fun v hNz2 =>
    ⟨canonical_height_base_change hFrobNorm hM3 hde s f g ⟨a, ha, hF, hG⟩ v hNz2, iterate_map_eq_smul hFrobNorm s f g ⟨a, ha, hF, hG⟩ v⟩⟩

end TwoEmbeddingInterpolation.M
