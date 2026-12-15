/- Reading edition
Shows the node matrices are invertible and computes the constant term of shifted cofactor
powers. Evaluates the ℓ-adic relative index of stacked jet spaces against their images
under these powers via valuations of node discriminants.
-/

module

public import P.Zeta.S.SampledJetSpacesAndLocalWeights
public import P.Zeta.L.LocalDefectAndRelativeIndexLemmas

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.CofactorRelative

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)


theorem det_ne_zero6 (v : Fin k) : (F.E.g v).det ≠ 0 := by
  have h1 := (Int.castRingHom ℚ).map_det (F.E.mappedLift v)
  rw [RingHom.mapMatrix_apply, F.E.one v] at h1
  rw [F.E.cast v]
  have : (intMatrixCast ℚ (F.E.mappedLift v)).det = 1 := by simpa [intMatrixCast] using h1.symm
  rw [this]; exact one_ne_zero

theorem cast_multMatrix_X (b : ℕ) :
    intMatrixCast ℚ (multMatrix (Polynomial.X : ℤ[X]) b b) = multMatrix (Polynomial.X : ℚ[X]) b b := by
  ext r j
  simp only [intMatrixCast, Matrix.map_apply, multMatrix, ← pow_succ', Polynomial.coeff_X_pow]
  split_ifs <;> simp

theorem node_difference_product_ne_zero (v : Fin k) : F.nodePolyExceptEval v ≠ 0 := by
  unfold UniformNodeData.nodePolyExceptEval UniformNodeData.nodePolyExcept2
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem padic_val_int_pow2 (ℓ : Nat.Primes) (d : ℤ) (i : ℕ) :
    padicValInt ℓ (d ^ i) = i * padicValInt ℓ d := by
  haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  unfold padicValInt
  rw [Int.natAbs_pow]
  exact padicValNat.pow _ i

theorem cofactor_shift_pow_coeff_zero (v : Fin k) (i : ℕ) :
    (((F.nodePolyExcept2 v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i).coeff 0 = F.nodePolyExceptEval v ^ i := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_comp]
  simp [UniformNodeData.nodePolyExceptEval]

theorem rel_stack_map_cofactor_pow_eq (ℓ : Nat.Primes) (𝔟 : SaturatedFamily A.M) (b i : ℕ) :
    (A.pl ℓ).T.rel (SubmoduleModel.Sub.stack fun v => A.placeImage ℓ (𝔟.jets (F.E.g v) b))
        (SubmoduleModel.Sub.stack fun v => (A.placeImage ℓ (𝔟.jets (F.E.g v) b)).map
          (multMatrix (((F.nodePolyExcept2 v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b)) =
      ENNReal.ofReal (𝔟.growthRate * (i * b) * ∑ v, (padicValInt ℓ (F.nodePolyExceptEval v) : ℝ)) := by
  haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rw [MeasuredSystem.rel_stack]
  have key : ∀ v, (A.pl ℓ).T.rel (A.placeImage ℓ (𝔟.jets (F.E.g v) b))
      ((A.placeImage ℓ (𝔟.jets (F.E.g v) b)).map
        (multMatrix (((F.nodePolyExcept2 v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b)) =
      ENNReal.ofReal ((i * (padicValInt ℓ (F.nodePolyExceptEval v) : ℝ)) * FiniteRankModel.size2 (𝔟.jets (F.E.g v) b)) := by
    intro v
    have hPolynomialMap : ((𝔟.jets (F.E.g v) b).map (intMatrixCast ℚ (multMatrix (Polynomial.X : ℤ[X]) b b)) :
        A.M.Sub (Fin b)) ≤ 𝔟.jets (F.E.g v) b := by
      rw [cast_multMatrix_X]; exact SaturatedFamily.map_poly_jets_le 𝔟 (det_ne_zero6 F v) _ b
    have hf : (((F.nodePolyExcept2 v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i).coeff 0 ≠ 0 := by
      rw [cofactor_shift_pow_coeff_zero F]; exact pow_ne_zero _ (node_difference_product_ne_zero F v)
    rw [rel_map_poly_eq_const_valuation ℓ hPolynomialMap hf, cofactor_shift_pow_coeff_zero F, padic_val_int_pow2 ℓ]
    push_cast; ring_nf
  simp_rw [key]
  rw [← ENNReal.ofReal_sum_of_nonneg fun v _ => mul_nonneg (by positivity) (FiniteRankModel.dim_nonneg _)]
  congr 1
  simp_rw [SaturatedFamily.val_jet 𝔟 (det_ne_zero6 F _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end ZetaTheory.Probabilistic.CofactorRelative
