/- Reading edition
Shows that every element of the level-M theta subalgebra has a finite set of subalgebra
elements covering all its lifts. The proof uses closure under root-of-unity scalings,
binary operations and products.
-/

module
public import P.AbelianHeights.T.ThetaJacobianAlgebraGrading
public import P.AbelianHeights.T.ThetaChartTransformationInvariance

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension

private def discriminantRootPowers (M : ℕ) : Finset ℂ := (Finset.range (8 * M ^ 2 + 1)).image (thetaRootOfUnity M ^ ·)

private theorem root_pow_mem_rootPowers (M n : ℕ) : thetaRootOfUnity M ^ n ∈ discriminantRootPowers M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine Finset.mem_image.2 ⟨0, by simp, ?_⟩
    simp [thetaRootOfUnity]
  · have hN : 8 * M ^ 2 ≠ 0 := by positivity
    have hζ : IsPrimitiveRoot (thetaRootOfUnity M) (8 * M ^ 2) := by
      have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) hN
      rw [thetaRootOfUnity]
      convert h using 3
      push_cast
      ring
    refine Finset.mem_image.2 ⟨n % (8 * M ^ 2), Finset.mem_range.2 ?_, ?_⟩
    · have := Nat.mod_lt n (Nat.pos_of_ne_zero hN)
      omega
    · conv_rhs => rw [← Nat.mod_add_div n (8 * M ^ 2), pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

private theorem root_pow_smul_mem {M : ℕ} (n : ℕ) {F : SiegelChartAlgebra g} (hF : F ∈ thetaJacobianAlgebra g M) :
    thetaRootOfUnity M ^ n • F ∈ thetaJacobianAlgebra g M := by
  rw [Algebra.smul_def, map_pow]
  exact mul_mem (pow_mem (twist_root_mem_jacobian_algebra M) n) hF

private theorem exists_finset_of_lift_eq_root_pow_smul {M : ℕ} {F : SiegelChartAlgebra g} (T : Finset (SiegelChartAlgebra g))
    (hT : ∀ G ∈ T, G ∈ thetaJacobianAlgebra g M)
    (h : ∀ Γ : ThetaChartTransformation g M, ∃ G ∈ T, ∃ n : ℕ, F = thetaRootOfUnity M ^ n • Γ.comap7 G) :
    ∃ S : Finset (SiegelChartAlgebra g), (∀ G ∈ S, G ∈ thetaJacobianAlgebra g M) ∧
      ∀ Γ : ThetaChartTransformation g M, ∃ G ∈ S, Γ.comap7 G = F := by
  classical
  refine ⟨(discriminantRootPowers M ×ˢ T).image fun p => p.1 • p.2, fun G hG => ?_, fun Γ => ?_⟩
  · obtain ⟨⟨c, H⟩, hp, rfl⟩ := Finset.mem_image.1 hG
    obtain ⟨hc, hH⟩ := Finset.mem_product.1 hp
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hc
    exact root_pow_smul_mem k (hT H hH)
  · obtain ⟨G, hG, n, rfl⟩ := h Γ
    refine ⟨thetaRootOfUnity M ^ n • G, Finset.mem_image.2 ⟨(thetaRootOfUnity M ^ n, G), ?_, rfl⟩, map_smul _ _ _⟩
    exact Finset.mem_product.2 ⟨root_pow_mem_rootPowers M n, hG⟩

private theorem prod_smul_eq_smul_prod (c : ExtendedSymmetricIndex g → ℂ) (F : ExtendedSymmetricIndex g → SiegelChartAlgebra g) :
    normalizedJacobian (fun s => c s • F s) = (∏ s, c s) • normalizedJacobian F := by
  have h : holomorphicAlgebra.jacobianDet6 (fun s => c s • F s) =
      algebraMap ℂ (SiegelChartAlgebra g) (∏ s, c s) * holomorphicAlgebra.jacobianDet6 F := by
    unfold holomorphicAlgebra.jacobianDet6
    rw [map_prod, ← Matrix.det_mul_column]
    congr 1
    refine Matrix.ext fun s t => ?_
    simp only [Matrix.of_apply]
    rw [Derivation.map_smul, Algebra.smul_def]
  unfold normalizedJacobian
  rw [h]
  simp only [Algebra.smul_def]
  ring

private theorem exists_lift_finset_of_binop {M : ℕ} {F G : SiegelChartAlgebra g} (op : SiegelChartAlgebra g → SiegelChartAlgebra g → SiegelChartAlgebra g)
    (hOpClosed : ∀ A B, A ∈ thetaJacobianAlgebra g M → B ∈ thetaJacobianAlgebra g M → op A B ∈ thetaJacobianAlgebra g M)
    (hΓ : ∀ (Γ : ThetaChartTransformation g M) A B, Γ.comap7 (op A B) = op (Γ.comap7 A) (Γ.comap7 B))
    (hF : ∃ S : Finset (SiegelChartAlgebra g), (∀ G ∈ S, G ∈ thetaJacobianAlgebra g M) ∧
      ∀ Γ : ThetaChartTransformation g M, ∃ G ∈ S, Γ.comap7 G = F)
    (hG : ∃ S : Finset (SiegelChartAlgebra g), (∀ H ∈ S, H ∈ thetaJacobianAlgebra g M) ∧
      ∀ Γ : ThetaChartTransformation g M, ∃ H ∈ S, Γ.comap7 H = G) :
    ∃ S : Finset (SiegelChartAlgebra g), (∀ H ∈ S, H ∈ thetaJacobianAlgebra g M) ∧
      ∀ Γ : ThetaChartTransformation g M, ∃ H ∈ S, Γ.comap7 H = op F G := by
  classical
  obtain ⟨frameSet, hSubset46, hF⟩ := hF
  obtain ⟨ProjectiveVarieties2, hFinMem, hG⟩ := hG
  refine ⟨(frameSet ×ˢ ProjectiveVarieties2).image fun p => op p.1 p.2, fun H hH => ?_, fun Γ => ?_⟩
  · obtain ⟨⟨A, B⟩, hp, rfl⟩ := Finset.mem_image.1 hH
    obtain ⟨hA, hB⟩ := Finset.mem_product.1 hp
    exact hOpClosed A B (hSubset46 A hA) (hFinMem B hB)
  · obtain ⟨A, hA, hAF⟩ := hF Γ
    obtain ⟨B, hB, hBEq⟩ := hG Γ
    refine ⟨op A B, Finset.mem_image.2 ⟨(A, B), Finset.mem_product.2 ⟨hA, hB⟩, rfl⟩, ?_⟩
    rw [hΓ, hAF, hBEq]
theorem exists_lift_finset_of_mem {M : ℕ} {F : SiegelChartAlgebra g} (hF : F ∈ thetaJacobianAlgebra g M) :
    ∃ S : Finset (SiegelChartAlgebra g), (∀ G ∈ S, G ∈ thetaJacobianAlgebra g M) ∧
      ∀ Γ : ThetaChartTransformation g M, ∃ G ∈ S, Γ.comap7 G = F := by
  classical
  refine theta_jacobian_algebra_induction (p := fun F => ∃ S : Finset (SiegelChartAlgebra g), (∀ G ∈ S, G ∈ thetaJacobianAlgebra g M) ∧
      ∀ Γ : ThetaChartTransformation g M, ∃ G ∈ S, Γ.comap7 G = F) ?_ ?_ ?_ ?_ ?_ ?_ ?_ F hF
  · refine ⟨{algebraMap ℂ (SiegelChartAlgebra g) (thetaRootOfUnity M)}, fun G hG => ?_, fun Γ => ⟨_, Finset.mem_singleton_self _,
      Γ.comap7.commutes _⟩⟩
    rw [Finset.mem_singleton.1 hG]
    exact twist_root_mem_jacobian_algebra M
  · intro q
    refine ⟨{algebraMap ℚ (SiegelChartAlgebra g) q}, fun G hG => ?_, fun Γ => ⟨_, Finset.mem_singleton_self _, ?_⟩⟩
    · rw [Finset.mem_singleton.1 hG]
      exact Subalgebra.algebraMap_mem _ q
    · exact RingHom.congr_fun (RingHom.ext_rat (Γ.comap7.toRingHom.comp (algebraMap ℚ (SiegelChartAlgebra g)))
        (algebraMap ℚ (SiegelChartAlgebra g))) q
  · intro c
    refine exists_finset_of_lift_eq_root_pow_smul (Finset.univ.image (thetaGenerator M)) ?_ fun Γ => ?_
    · intro G hG
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hG
      exact theta_constant_mem_jacobian_algebra M b
    · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (Γ.perm c)), _, Γ.theta_constants_transform c⟩
  · intro E
    refine exists_finset_of_lift_eq_root_pow_smul (Finset.univ.image (scaledGradientDet M)) ?_ fun Γ => ?_
    · intro G hG
      obtain ⟨E', -, rfl⟩ := Finset.mem_image.1 hG
      exact scaled_gradient_mem_jacobian_algebra M E'
    · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (Γ.perm ∘ E)), _, Γ.scaled_gradient_det_transform E⟩
  · intro F G hF hG hFLift2 hProj5
    exact exists_lift_finset_of_binop (· + ·) (fun _ _ => add_mem) (fun Γ => map_add Γ.comap7) hFLift2 hProj5
  · intro F G hF hG hFLift2 hProj5
    exact exists_lift_finset_of_binop (· * ·) (fun _ _ => mul_mem) (fun Γ => map_mul Γ.comap7) hFLift2 hProj5
  · intro F hF hFLift2 f i
    obtain ⟨frameSet, hSubset46, hCover⟩ := hFLift2
    refine exists_finset_of_lift_eq_root_pow_smul ((Finset.univ ×ˢ frameSet).image fun p : Frame g M × SiegelChartAlgebra g =>
      normalizedJacobian (Function.update (fun s => thetaGenerator M (p.1 s)) i p.2)) ?_ fun Γ => ?_
    · intro H hH
      obtain ⟨⟨f', G⟩, hp, rfl⟩ := Finset.mem_image.1 hH
      exact normalized_jacobian_mem_algebra (hSubset46 G (Finset.mem_product.1 hp).2) f' i
    · obtain ⟨G, hG, hGEq⟩ := hCover Γ
      refine ⟨_, Finset.mem_image.2 ⟨(Γ.perm ∘ f, G), Finset.mem_product.2 ⟨Finset.mem_univ _, hG⟩, rfl⟩,
        ∑ s, Function.update (fun s => Γ.exponent (f s)) i 0 s + Γ.slope2, ?_⟩
      have hUpdateEq : Function.update (fun s => thetaGenerator M (f s)) i F = fun s =>
          thetaRootOfUnity M ^ Function.update (fun s => Γ.exponent (f s)) i 0 s •
            Γ.comap7 (Function.update (fun s => thetaGenerator M ((Γ.perm ∘ f) s)) i G s) := by
        funext s
        by_cases hs : s = i
        · subst hs
          simp [hGEq]
        · simp only [Function.update_of_ne hs, Function.comp_apply]
          exact Γ.theta_constants_transform (f s)
      rw [hUpdateEq, prod_smul_eq_smul_prod, Γ.normalized_jacobian_pullback, smul_smul, Finset.prod_pow_eq_pow_sum,
        ← pow_add]

end ArithmeticCore.AbelianHeights2
