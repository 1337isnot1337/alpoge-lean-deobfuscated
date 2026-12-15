/- Reading edition
Shows that a diagonalizable matrix whose eigenvalues lie in a torsion-free multiplicative
group belongs to the subgroup U, and that the standard algebraic group is contained in U.
-/

import P.PureShimura.U.UnipotentGroupFromNilpotentExponentials
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.E.EffectiveAlgebraicGroupBounds
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.B
open Matrix
open IsNilpotent (exp exp_eq_sum exp_add_of_commute exp_zero)
open L (harm)
open Lie (isAutomorphismMatrix)
open E.Estimates31 (adCentralizer mem_centralizer_iff3 ad_mulVec_of_mem)
variable {n m : ℕ} {L : LieLattice2 n} {L' : LieLattice2 m} {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K']
variable {u g s ε : SquareMatrix n K} {x : Vec2 n K}
variable [IsAlgClosed K] (coordStepRel_spec : EffectiveTorusFromUnipotents) (hk : (killingMatrix2 L ℚ).det ≠ 0)
include coordStepRel_spec hk
theorem frame_bound_of_torus_conjugation (a : harm L s) (t : extendedDegree s) (φ : K → ℤ) (hφ : ∀ μ ∈ consistentBlockSum s, ∀ ν ∈ consistentBlockSum s, φ (μ * ν) = φ μ + φ ν) {z : K} (z0 : z ≠ 0) :
    ∃ τ ∈ U L K, ∀ (μ : K) v, s *ᵥ v = μ • v → τ *ᵥ v = z ^ φ μ • v := by
  classical
  obtain ⟨δ, hδ⟩ : ∃ δ : SquareMatrix n K, ∀ (μ : K) v, s *ᵥ v = μ • v → δ *ᵥ v = (φ μ : K) • v := ⟨_, fun μ v h => by
    by_cases o : v = 0
    · rw [o, mulVec_zero, smul_zero]
    · exact (aeval_mulVec_eigenvector3 h (Lagrange.interpolate (eval_eq_sum2 (s := s)).toFinset id fun μ => (φ μ : K))).trans (congrArg (· • v)
        (Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) (eval_eq_sum2.mem_toFinset.2 ⟨v, o, h⟩)))⟩
  obtain ⟨y, rfl⟩ := tripleUltrafilter hk (δ := δ) (linearMap_eq_on_eigenvectors t (f := PureShimura2.L.adLinear L K ∘ₗ δ.mulVecLin)
    (f' := (LinearMap.mulLeft K δ - LinearMap.mulRight K δ) ∘ₗ PureShimura2.L.adLinear L K) fun μ v o h => matrix_eq_on_eigenvectors t fun ν w o' h' => by
      show ad L K (δ *ᵥ v) *ᵥ w = (δ * ad L K v - ad L K v * δ) *ᵥ w
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hδ μ v h, hδ ν w h', hδ (μ * ν) _ (by
        rw [a.monoElt, h, h', PureShimura2.L.ad_smul, smul_mulVec, mulVec_smul, mul_smul]), hφ μ ⟨v, o, h⟩ ν ⟨w, o', h'⟩, PureShimura2.L.ad_smul, smul_mulVec,
        mulVec_smul, Int.cast_add, add_smul, add_sub_cancel_right])
  obtain ⟨c, c0, hc⟩ := coordStepRel_spec n L hk
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z c0
  obtain ⟨τ, m, hτ⟩ := hc K y r (ne_zero_pow c0.ne' z0) ⟨(eval_eq_sum2 (s := s)).toFinset.image φ, matrix_eq_on_eigenvectors t fun μ v o h => by
    rw [← Polynomial.aeval_map_algebraMap K, aeval_mulVec_eigenvector3 (hδ μ v h), zero_mulVec, Polynomial.map_prod, Polynomial.eval_prod,
      Finset.prod_eq_zero (Finset.mem_image_of_mem φ (eval_eq_sum2.mem_toFinset.2 ⟨v, o, h⟩)) (by simp), zero_smul]⟩
  exact ⟨τ, m, fun μ v h => by rw [hτ v _ (hδ μ v h), _root_.zpow_mul, _root_.zpow_natCast]⟩
theorem mem_U_of_torsionFree_eigenvalues (a : harm L s) (t : extendedDegree s) (Γ : Subgroup Kˣ) [IsMulTorsionFree Γ] (h : ∀ μ ∈ consistentBlockSum s, ∃ γ : Γ, γ.1.1 = μ) : s ∈ U L K := by
  classical
  let w : Additive Γ → K := fun γ => γ.toMul.1.1
  have hInjective28 : Function.Injective w := fun _ _ e => Additive.toMul.injective (Subtype.ext (Units.ext e))
  let M := Submodule.span ℤ (w ⁻¹' consistentBlockSum s)
  haveI : Module.Finite ℤ M := .span_of_finite ℤ (eval_eq_sum2.preimage hInjective28.injOn)
  have b := Module.Free.chooseBasis ℤ M
  have e : ∀ j (x : M), Function.extend (fun x : M => w x) (b.coord j) 0 (w x) = b.coord j x := fun j =>
    (hInjective28.comp Subtype.val_injective).extend_apply _ _
  have k : ∀ μ ∈ consistentBlockSum s, ∃ x : M, w x = μ := fun μ m => let ⟨γ, e⟩ := h μ m
    ⟨⟨.ofMul γ, Submodule.subset_span (show w (.ofMul γ) ∈ consistentBlockSum s from Set.mem_of_eq_of_mem e m)⟩, e⟩
  have l : ∀ T : Finset _, ∃ τ ∈ U L K, ∀ (x : M) v, s *ᵥ v = w x • v → τ *ᵥ v = w (∑ j ∈ T, b.repr x j • b j : M) • v := fun T => by
    induction T using Finset.cons_induction with
    | empty => exact ⟨1, one_mem _, fun x v _ => (one_mulVec v).trans (one_smul K v).symm⟩
    | cons j T m ih =>
      obtain ⟨τ, t1, t2⟩ := ih
      obtain ⟨τ', hTauSpec, hTauExtend⟩ := frame_bound_of_torus_conjugation coordStepRel_spec hk a t (Function.extend (fun x : M => w x) (b.coord j) 0) (fun μ m ν m' => by
        obtain ⟨x, rfl⟩ := k μ m
        obtain ⟨y, rfl⟩ := k ν m'
        rw [e, e, ← map_add, ← e]
        rfl) (z := w (b j)) (Units.ne_zero _)
      refine ⟨τ * τ', mul_mem t1 hTauSpec, fun x v o => ?_⟩
      rw [← mulVec_mulVec, hTauExtend _ v o, mulVec_smul, t2 x v o, e, smul_smul, Finset.sum_cons]
      exact congrArg (fun c => (c * _) • v) (Units.val_zpow_eq_zpow_val _ _).symm
  obtain ⟨τ, m, hτ⟩ := l Finset.univ
  rwa [matrix_eq_on_eigenvectors t (A := s) (B := τ) fun μ v o c => by
    obtain ⟨x, rfl⟩ := k μ ⟨v, o, c⟩
    rw [hτ x v c, b.sum_repr, c]]
omit hk in
theorem group_le_U_of_std {l : ℕ} {H : Transfer4.WeightedLieData n l} (σ : FiniteGrowthAlgebra.Std H) : FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring K) ≤ U H.L K := by
  refine sup_le (Submonoid.closure_le.2 ?_) (unipotentRadical_le_expGroup σ _)
  · rintro _ ⟨ν, z, -, -, rfl⟩
    have hInjective28 : Function.Injective fun k : ℤ => (2 : K) ^ k := fun a b e => zpow_right_injective₀ (a := (2 : ℚ)) two_pos (by norm_num)
      (Rat.cast_injective (α := K) (by simpa using e))
    have d : ∀ (z : Kˣ) i, H.scale2 ν z *ᵥ Pi.single i 1 = z.1 ^ (H.wt i ⬝ᵥ ν) • (Pi.single i 1 : Vec2 n K) := fun z i => by
      rw [Transfer4.WeightedLieData.scale2, diagonal_mulVec_single, ← Pi.single_smul', Units.val_zpow_eq_zpow_val, smul_eq_mul]
    have k : ∀ μ ∈ consistentBlockSum (H.scale2 ν (Units.mk0 (2 : K) two_ne_zero)), ∃ k : ℤ, (2 : K) ^ k = μ := fun μ ⟨v, o, e⟩ =>
      let ⟨i, c⟩ := Function.ne_iff.1 o
      ⟨_, (Units.val_zpow_eq_zpow_val (Units.mk0 (2 : K) two_ne_zero) _).symm.trans
        (mul_right_cancel₀ c ((mulVec_diagonal _ _ i).symm.trans (congrFun e i)))⟩
    obtain ⟨τ, m, hτ⟩ := frame_bound_of_torus_conjugation coordStepRel_spec σ.killingMatrix2 (FiniteGrowthAlgebra.torusElt_preserves_bracket ν (Units.mk0 (2 : K) two_ne_zero)) (eq_top_iff.2 ((Pi.basisFun K _).span_eq.ge.trans
      (Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        rw [Pi.basisFun_apply]
        exact Submodule.mem_iSup_of_mem _ (Module.End.mem_eigenspace_iff.2 (d _ i))))))
      (Function.extend (fun k : ℤ => (2 : K) ^ k) id 0) (fun μ m ν m' => by
        obtain ⟨a, rfl⟩ := k μ m
        obtain ⟨b, rfl⟩ := k ν m'
        rw [← zpow_add₀ two_ne_zero, hInjective28.extend_apply, hInjective28.extend_apply, hInjective28.extend_apply]
        rfl) z.ne_zero
    rwa [ext_of_mulVec_single (M := H.scale2 ν z) (N := τ) fun i => by rw [hτ _ _ (d _ i), d, Units.val_mk0, hInjective28.extend_apply]; rfl]
end PureShimura2.LatticeModel.B
