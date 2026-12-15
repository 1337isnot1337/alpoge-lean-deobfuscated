/- Reading edition
Proves an induction principle for the theta Jacobian algebra and uses multilinearity of
normalized Jacobians to decompose every algebra element into a finite sum of
scale-homogeneous pieces, defining its homogeneous subspaces.
-/

module
public import P.AbelianHeights.S.ScaleGradingOfSiegelChartJacobians
public import P.AbelianHeights.T.ThetaChartTransformationInvariance

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension

theorem theta_jacobian_algebra_induction {M : ℕ} {p : SiegelChartAlgebra g → Prop}
    (root : p (algebraMap ℂ (SiegelChartAlgebra g) (thetaRootOfUnity M))) (rat : ∀ q : ℚ, p (algebraMap ℚ (SiegelChartAlgebra g) q))
    (theta : ∀ c, p (thetaGenerator M c)) (gradient : ∀ E, p (scaledGradientDet M E))
    (add : ∀ F G, F ∈ thetaJacobianAlgebra g M → G ∈ thetaJacobianAlgebra g M → p F → p G → p (F + G))
    (mul : ∀ F G, F ∈ thetaJacobianAlgebra g M → G ∈ thetaJacobianAlgebra g M → p F → p G → p (F * G))
    (jacobian : ∀ F, F ∈ thetaJacobianAlgebra g M → p F → ∀ (f : Frame g M) (i : ExtendedSymmetricIndex g),
      p (normalizedJacobian (Function.update (fun s => thetaGenerator M (f s)) i F))) :
    ∀ F ∈ thetaJacobianAlgebra g M, p F := by
  let S : Subalgebra ℚ (SiegelChartAlgebra g) :=
    { carrier := {F | F ∈ thetaJacobianAlgebra g M ∧ p F}
      mul_mem' := fun {F G} hF hG => ⟨mul_mem hF.1 hG.1, mul F G hF.1 hG.1 hF.2 hG.2⟩
      add_mem' := fun {F G} hF hG => ⟨add_mem hF.1 hG.1, add F G hF.1 hG.1 hF.2 hG.2⟩
      algebraMap_mem' := fun q => ⟨Subalgebra.algebraMap_mem _ q, rat q⟩ }
  have hS : thetaJacobianAlgebra g M ≤ S := by
    refine sInf_le ⟨⟨twist_root_mem_jacobian_algebra M, root⟩, fun c => ⟨theta_constant_mem_jacobian_algebra M c, theta c⟩,
      fun E => ⟨scaled_gradient_mem_jacobian_algebra M E, gradient E⟩, fun F hF f i => ?_⟩
    exact ⟨normalized_jacobian_mem_algebra hF.1 f i, jacobian F hF.1 hF.2 f i⟩
  exact fun F hF => (hS hF).2

private def hasHomogeneousDecomp (g M : ℕ) (F : SiegelChartAlgebra g) : Prop :=
  ∃ (D : ℕ) (G : ℕ → SiegelChartAlgebra g),
    (∀ d, G d ∈ thetaJacobianAlgebra g M ∧ isHomogeneousInScale d (G d)) ∧ F = ∑ d ∈ Finset.range D, G d

private theorem has_homogeneous_decomp_single {M k : ℕ} {H : SiegelChartAlgebra g} (hH : H ∈ thetaJacobianAlgebra g M)
    (hk : isHomogeneousInScale k H) : hasHomogeneousDecomp g M H := by
  refine ⟨k + 1, fun j => if j = k then H else 0, fun j => ?_, ?_⟩
  · dsimp only
    split_ifs with hj
    · exact ⟨hH, hj ▸ hk⟩
    · exact ⟨zero_mem _, is_homogeneous_in_scale_zero j⟩
  · rw [Finset.sum_ite_eq']
    simp

private theorem has_homogeneous_decomp_zero (M : ℕ) : hasHomogeneousDecomp g M 0 :=
  has_homogeneous_decomp_single (zero_mem _) (is_homogeneous_in_scale_zero 0)

private theorem sum_range_add_ite_lt (D E : ℕ) (G : ℕ → SiegelChartAlgebra g) :
    ∑ d ∈ Finset.range (D + E), (if d < D then G d else 0) = ∑ d ∈ Finset.range D, G d := by
  rw [Finset.sum_range_add]
  have h : ∑ x ∈ Finset.range E, (if D + x < D then G (D + x) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by simp
  rw [h, add_zero]
  exact Finset.sum_congr rfl fun d hd => by simp [Finset.mem_range.mp hd]

private theorem mem_algebra_and_homogeneous_ite {M D : ℕ} {G : ℕ → SiegelChartAlgebra g}
    (h : ∀ d, G d ∈ thetaJacobianAlgebra g M ∧ isHomogeneousInScale d (G d)) (d : ℕ) :
    (if d < D then G d else 0) ∈ thetaJacobianAlgebra g M ∧ isHomogeneousInScale d (if d < D then G d else 0) := by
  split_ifs
  · exact h d
  · exact ⟨zero_mem _, is_homogeneous_in_scale_zero d⟩

private theorem hasHomogeneousDecomp.add {M : ℕ} {F G : SiegelChartAlgebra g} (hF : hasHomogeneousDecomp g M F) (hG : hasHomogeneousDecomp g M G) :
    hasHomogeneousDecomp g M (F + G) := by
  obtain ⟨D, A, hA, rfl⟩ := hF
  obtain ⟨E, B, hB, rfl⟩ := hG
  refine ⟨D + E, fun d => (if d < D then A d else 0) + (if d < E then B d else 0), fun d => ?_, ?_⟩
  · exact ⟨add_mem (mem_algebra_and_homogeneous_ite hA d).1 (mem_algebra_and_homogeneous_ite hB d).1, (mem_algebra_and_homogeneous_ite hA d).2.add (mem_algebra_and_homogeneous_ite hB d).2⟩
  · rw [Finset.sum_add_distrib, sum_range_add_ite_lt, add_comm D E, sum_range_add_ite_lt]

private theorem has_homogeneous_decomp_sum {M : ℕ} {ι : Type*} (s : Finset ι) (f : ι → SiegelChartAlgebra g)
    (h : ∀ i ∈ s, hasHomogeneousDecomp g M (f i)) : hasHomogeneousDecomp g M (∑ i ∈ s, f i) :=
  Finset.sum_induction f (hasHomogeneousDecomp g M) (fun _ _ => hasHomogeneousDecomp.add) (has_homogeneous_decomp_zero M) h

private theorem normalized_jacobian_update_add (v : ExtendedSymmetricIndex g → SiegelChartAlgebra g) (i : ExtendedSymmetricIndex g)
    (F G : SiegelChartAlgebra g) : normalizedJacobian (Function.update v i (F + G)) =
      normalizedJacobian (Function.update v i F) + normalizedJacobian (Function.update v i G) := by
  have key : ∀ H : SiegelChartAlgebra g, holomorphicAlgebra.jacobianDet6 (Function.update v i H) =
      (Matrix.updateRow (Matrix.of fun s t : ExtendedSymmetricIndex g => holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single t 1) (v s))
        i (fun t => holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single t 1) H)).det := by
    intro H
    unfold holomorphicAlgebra.jacobianDet6
    congr 1
    ext s t
    rcases eq_or_ne s i with rfl | hs
    · simp
    · simp [Matrix.updateRow_ne hs, Function.update_of_ne hs]
  have hFunEq : (fun t => holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single t 1) (F + G)) =
      (fun t => holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single t 1) F) +
        fun t => holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single t 1) G := by
    ext1 t
    simp
  unfold normalizedJacobian
  rw [key, key, key, hFunEq, Matrix.det_updateRow_add, mul_add, smul_add]

private theorem normalized_jacobian_update_sum (v : ExtendedSymmetricIndex g → SiegelChartAlgebra g) (i : ExtendedSymmetricIndex g) {ι : Type*}
    (s : Finset ι) (A : ι → SiegelChartAlgebra g) : normalizedJacobian (Function.update v i (∑ d ∈ s, A d)) =
      ∑ d ∈ s, normalizedJacobian (Function.update v i (A d)) :=
  map_sum (AddMonoidHom.mk' (fun F => normalizedJacobian (Function.update v i F))
    (normalized_jacobian_update_add v i)) A s

private theorem is_homogeneous_in_scale_rat (q : ℚ) : isHomogeneousInScale 0 (algebraMap ℚ (SiegelChartAlgebra g) q) := by
  rw [IsScalarTower.algebraMap_apply ℚ ℂ (SiegelChartAlgebra g)]
  exact is_homogeneous_in_scale_const _

theorem theta_jacobian_homogeneous_decomp (g M : ℕ) : thetaJacobianHomogeneousDecomposition g M := by
  intro F hF
  refine theta_jacobian_algebra_induction (p := hasHomogeneousDecomp g M)
    (has_homogeneous_decomp_single (twist_root_mem_jacobian_algebra M) (is_homogeneous_in_scale_const _))
    (fun q => has_homogeneous_decomp_single (Subalgebra.algebraMap_mem _ q) (is_homogeneous_in_scale_rat q))
    (fun c => has_homogeneous_decomp_single (theta_constant_mem_jacobian_algebra M c) (scaled_theta_constant_homogeneous M c))
    (fun E => has_homogeneous_decomp_single (scaled_gradient_mem_jacobian_algebra M E) (scaled_gradient_det_homogeneous M E))
    (fun _ _ _ _ hF hG => hF.add hG) ?_ ?_ F hF
  · rintro _ _ _ _ ⟨D, A, hA, rfl⟩ ⟨E, B, hB, rfl⟩
    rw [Finset.sum_mul_sum]
    exact has_homogeneous_decomp_sum _ _ fun d _ => has_homogeneous_decomp_sum _ _ fun e _ =>
      has_homogeneous_decomp_single (mul_mem (hA d).1 (hB e).1) ((hA d).2.mul (hB e).2)
  · rintro _ _ ⟨D, A, hA, rfl⟩ f i
    rw [normalized_jacobian_update_sum]
    refine has_homogeneous_decomp_sum _ _ fun d _ => has_homogeneous_decomp_single (normalized_jacobian_mem_algebra (hA d).1 f i)
      (normalized_jacobian_homogeneous (d := Function.update (fun _ => 1) i d) fun s => ?_)
    rcases eq_or_ne s i with rfl | hs
    · simpa using (hA d).2
    · simpa [Function.update_of_ne hs] using scaled_theta_constant_homogeneous M (f s)

def boundedDegreeSpan2 (g M d : ℕ) : Submodule ℂ (SiegelChartAlgebra g) :=
  Submodule.span ℂ {F | F ∈ thetaJacobianAlgebra g M ∧ isHomogeneousInScale d F}

end ArithmeticCore.AbelianHeights2
