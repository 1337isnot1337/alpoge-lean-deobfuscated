/- Reading edition
Proves injectivity of the interpolation matrix and combines single-node defect estimates
to bound the local map defect of stacked sampled jets by weighted dimension losses.
-/

module

public import P.Zeta.S.SampledJetSpacesAndLocalWeights
public import P.Zeta.S.StackedSelectionDefectBound
public import P.Zeta.P.ProjectorLeftInverseExistence

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial

namespace InterpolationInjectivity

variable {A : ArithmeticModel} {k : ℕ}

theorem eval_ne_zero2 (F : UniformNodeData A k) (v : Fin k) : F.nodePolyExceptEval v ≠ 0 := by
  unfold UniformNodeData.nodePolyExceptEval UniformNodeData.nodePolyExcept2
  rw [Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun w hw => ?_
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem interpMatrix_mulVec_injective (F : UniformNodeData A k) : Function.Injective F.nodeInterpolationMatrix.mulVec := by
  intro x y hxy
  funext lift2
  obtain ⟨Q, hQ⟩ := exists_left_inverse_projector F lift2.2
  have h := congrArg Q.mulVec hxy
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQ, Matrix.smul_mulVec, Matrix.smul_mulVec] at h
  have hc : F.nodePolyExceptEval lift2.2 ^ (2 * (2 * F.radius8)) ≠ 0 := pow_ne_zero _ (eval_ne_zero2 F lift2.2)
  have h2 := congrFun (smul_right_injective _ hc h) lift2.1
  simpa [Matrix.mulVec, dotProduct, selectionMatrix] using h2

theorem dim_mono11 {ι : Type} [Fintype ι] {U U' : A.M.Sub ι} (h : U ≤ U') : FiniteRankModel.size2 U ≤ FiniteRankModel.size2 U' := by
  unfold FiniteRankModel.size2
  refine ENNReal.toReal_mono (FiniteRankModel.rel_ne_top _ _) ?_
  have h1 := MeasuredSystem.rel_inf_le _ U' ⊥ U
  rwa [inf_eq_right.2 h, inf_comm, A.M.rel_refl] at h1

end InterpolationInjectivity

namespace UniformNodeData

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

theorem localMapDefect_le_of_shrink_node (ℓ : Nat.Primes) (T T' : Fin k → A.M.Sub (Fin (2 * F.radius8))) (v : Fin k)
    (hoff : ∀ w, w ≠ v → T' w = T w) (hle : T' v ≤ T v) :
    A.localMapDefect ℓ F.nodeInterpolationMatrix (SubmoduleModel.Sub.stack T) ≤ A.localMapDefect ℓ F.nodeInterpolationMatrix (SubmoduleModel.Sub.stack T') +
      ENNReal.ofReal (F.localValuationWeight ℓ v * (FiniteRankModel.size2 (T v) - FiniteRankModel.size2 (T' v))) := by
  obtain ⟨Q, hQ⟩ := InterpolationInjectivity.exists_left_inverse_projector F v
  have hd := InterpolationInjectivity.eval_ne_zero2 F v
  have h := InterpolationInjectivity.localMapDefect_le_add_padic ℓ F.nodeInterpolationMatrix Q (pow_ne_zero (2 * (2 * F.radius8)) hd) v hQ T T' hoff hle
  have he : (padicValInt ℓ (F.nodePolyExceptEval v ^ (2 * (2 * F.radius8))) : ℝ) = F.localValuationWeight ℓ v := by
    haveI := Fact.mk ℓ.2
    have hp : padicValInt ℓ (F.nodePolyExceptEval v ^ (2 * (2 * F.radius8))) = 2 * (2 * F.radius8) * padicValInt ℓ (F.nodePolyExceptEval v) := by
      simp only [padicValInt, Int.natAbs_pow, padicValNat.pow]
    rw [hp]
    unfold UniformNodeData.localValuationWeight
    push_cast
    ring
  rwa [he] at h

theorem localMapDefect_sampledJets_le (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (hBDvd : b ∣ 2 * F.radius8)
    {B : ℕ → SaturatedFamily A.M} (hB : Antitone B) (hfin : ∀ i, (B i).HasFiniteDegree) :
    A.localMapDefect ℓ F.nodeInterpolationMatrix (F.stackedSampledJets b B) ≤
      A.localMapDefect ℓ F.nodeInterpolationMatrix F.S + ENNReal.ofReal (∑ v, F.localValuationWeight ℓ v * F.delta b B v) := by
  classical
  let U : Finset (Fin k) → Fin k → A.M.Sub (Fin (2 * F.radius8)) := fun s w =>
    if w ∈ s then F.nodeJetSubspace b B w ⊓ jetStepSpace (F.E.z w) F.radius8 else F.nodeJetSubspace b B w
  have he0 : ∀ v, 0 ≤ F.localValuationWeight ℓ v := fun v => by
    unfold UniformNodeData.localValuationWeight
    positivity
  have hDeltaNonneg : ∀ v, 0 ≤ F.delta b B v := fun v =>
    sub_nonneg.2 (InterpolationInjectivity.dim_mono11 inf_le_left)
  have hEmptySubBound : ∀ s : Finset (Fin k), A.localMapDefect ℓ F.nodeInterpolationMatrix (SubmoduleModel.Sub.stack (U ∅)) ≤
      A.localMapDefect ℓ F.nodeInterpolationMatrix (SubmoduleModel.Sub.stack (U s)) + ENNReal.ofReal (∑ v ∈ s, F.localValuationWeight ℓ v * F.delta b B v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hoff : ∀ w, w ≠ a → U (insert a s) w = U s w := fun w hw => by
        simp only [U, Finset.mem_insert, hw, false_or]
      have hle : U (insert a s) a ≤ U s a := by
        simp only [U, Finset.mem_insert, true_or, if_true, ha, if_false]
        exact inf_le_left
      have hlg : FiniteRankModel.size2 (U s a) - FiniteRankModel.size2 (U (insert a s) a) = F.delta b B a := by
        simp only [U, Finset.mem_insert, true_or, if_true, ha, if_false]
        rfl
      have h1 := F.localMapDefect_le_of_shrink_node ℓ (U s) (U (insert a s)) a hoff hle
      rw [hlg] at h1
      calc A.localMapDefect ℓ F.nodeInterpolationMatrix (SubmoduleModel.Sub.stack (U ∅))
          ≤ A.localMapDefect ℓ F.nodeInterpolationMatrix (SubmoduleModel.Sub.stack (U s)) + ENNReal.ofReal (∑ v ∈ s, F.localValuationWeight ℓ v * F.delta b B v) := ih
        _ ≤ A.localMapDefect ℓ F.nodeInterpolationMatrix (SubmoduleModel.Sub.stack (U (insert a s))) + ENNReal.ofReal (F.localValuationWeight ℓ a * F.delta b B a) +
            ENNReal.ofReal (∑ v ∈ s, F.localValuationWeight ℓ v * F.delta b B v) := add_le_add h1 le_rfl
        _ = A.localMapDefect ℓ F.nodeInterpolationMatrix (SubmoduleModel.Sub.stack (U (insert a s))) +
            ENNReal.ofReal (∑ v ∈ insert a s, F.localValuationWeight ℓ v * F.delta b B v) := by
          rw [add_assoc, ← ENNReal.ofReal_add (mul_nonneg (he0 a) (hDeltaNonneg a))
            (Finset.sum_nonneg fun v _ => mul_nonneg (he0 v) (hDeltaNonneg v)), Finset.sum_insert ha]
  have h0 : SubmoduleModel.Sub.stack (U ∅) = F.stackedSampledJets b B := by
    unfold UniformNodeData.stackedSampledJets
    congr 1
  have hS : SubmoduleModel.Sub.stack (U Finset.univ) ≤ F.S := SubmoduleModel.Sub.pi_mono2 fun w => by
    simp only [U, Finset.mem_univ, if_true]
    exact inf_le_right
  rw [← h0]
  calc A.localMapDefect ℓ F.nodeInterpolationMatrix (SubmoduleModel.Sub.stack (U ∅))
      ≤ A.localMapDefect ℓ F.nodeInterpolationMatrix (SubmoduleModel.Sub.stack (U Finset.univ)) +
          ENNReal.ofReal (∑ v, F.localValuationWeight ℓ v * F.delta b B v) := hEmptySubBound Finset.univ
    _ ≤ A.localMapDefect ℓ F.nodeInterpolationMatrix F.S + ENNReal.ofReal (∑ v, F.localValuationWeight ℓ v * F.delta b B v) :=
        add_le_add (local_defect_mono ℓ (InterpolationInjectivity.interpMatrix_mulVec_injective F) hS) le_rfl

end UniformNodeData

end ZetaTheory.Probabilistic
