/- Reading edition
Studies coordinate maps on a mixed period domain, showing they vanish at the base point,
are injective with convex image, are locally open onto fixed vectors, and transfer
componentwise membership between base points.
-/

import P.Shimura.R.RationalChartsAndBoundedFrames
import P.PureShimura.P.PolynomialCoordinatesOfPeriodPerturbation
import P.PureShimura.K.KillingProjectionsAndAnalyticLines
import P.PureShimura.S.SymplecticLieAlgebraIntegralBasis
import P.SpecialSubvarieties.S.SiegelPoincareSeriesModularForms

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.LocalUniformization
open Matrix Complex PureShimura2 PureShimura2.negStep Filter Topology
section
variable {D : Datum2} {y₀ y : Vec2 D.n ℝ} (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties)
theorem pm_mulVec_base_eq_zero : D.pm y *ᵥ permutationTags y = 0 := (eigen_zero_self y).pm (by simp)
theorem co_self : D.co y y = 0 := by rw [Datum2.co, pm_mulVec_base_eq_zero, mulVec_zero, smul_zero]
theorem coord_image_convex (hc : Lie.Comparison2) (co : Lie.PeriodDomainCompatibility) (h : y ∈ D.X) : Convex ℝ (D.co y '' D.X) := by
  obtain ⟨a, b, -⟩ := hc _ _ y (bilin_reduction h)
  obtain ⟨e, -, c⟩ := co D y h
  rw [← e, ← a.image_eq, Set.image_image, Set.image_congr fun b m => (c b m).1]
  refine b.is_linear_image ⟨fun u v => funext fun i => ?_, fun t u => funext fun i => ?_⟩ <;>
    simp [Lie.residue_partition_sum_mem, Lie.monoElt, permutationTags, mulVec_add, mulVec_smul] <;> ring
include ch
theorem coord_fixed_and_locally_open (h : y₀ ∈ D.X) (h' : y ∈ D.X) : D.pm y₀ *ᵥ D.co y₀ y = D.co y₀ y ∧
    ∀ᶠ ξ in 𝓝 (D.co y₀ y), D.pm y₀ *ᵥ ξ = ξ → ξ ∈ D.co y₀ '' D.X :=
  let k := ((ch D).1 y₀ h).2 y h'
  ⟨k.1, eventually_nhdsWithin_iff.1 (k.2.2.2 _ self_mem_nhdsWithin)⟩
include idealUnit
theorem coord_injOn (h : y ∈ D.X) : D.X.InjOn (D.co y) := fun _ a u b e =>
  (((idealUnit D).2.2 y h).2.2.2 _ u (chart2 ch idealUnit h b).2.1 (chart2 ch idealUnit h b).2.2).1 _ (e ▸ (chart2 ch idealUnit h a).2.2)
theorem coord_mem_of_change_basepoint (h₀ : y₀ ∈ D.X) (h : y ∈ D.X) {A ι : Type} {S : Set A} {c : A → ι → ℂ} {p : A → Vec2 D.n ℝ} (m : ∀ z ∈ S, p z ∈ D.X)
    (r : scaleFactor6 (embed2 S c) fun z => D.co y₀ (p z)) : scaleFactor6 (embed2 S c) fun z => D.co y (p z) := by
  have r1 : scaleFactor6 (embed2 S c) fun z => ad D.L ℂ (-D.co y₀ (p z)) := r.ratio_scalar_descends (adLinear D.L ℂ ∘ₗ (-LinearMap.id))
  have r2 : scaleFactor6 (embed2 S c) fun z => D.e2 (-D.co y₀ (p z)) := by
    simp only [Datum2.e2, sq]
    exact ((scaleFactor6.const 1).add r1).add ((r1.bilinear r1 (LinearMap.mul ℂ _)).ratio_scalar_descends ((2 : ℂ)⁻¹ • LinearMap.id))
  refine .solve ((r2.ratio_scalar_descends (LinearMap.mulRight ℂ (D.pm y) ∘ₗ LinearMap.mulLeft ℂ (D.pm y₀))).add (.const ((1 - D.pm y₀) * (1 - D.pm y))))
    ((r2.bilinear (.const (permutationTags y)) toLin'.toLinearMap).ratio_scalar_descends (I • (D.pm y₀).mulVecLin)) fun z a => ?_
  replace a := m z a
  generalize p z = u at a
  obtain ⟨baseChart, a1, t1⟩ := chart2 ch idealUnit h₀ a
  obtain ⟨nextChart, -, t2⟩ := chart2 ch idealUnit h a
  obtain ⟨f1, f2⟩ := laurent_transfer_of_shift h₀ baseChart a1 t1
  have i0 := (L.projections_idempotent h₀).1
  have i := (L.projections_idempotent h).1
  have k := fun u a => (((ch D).1 y h).2 u a).2.2.1
  change (D.pm y₀ * _ * D.pm y + _).det ≠ 0 ∧ (D.pm y₀ * _ * D.pm y + _) *ᵥ _ = I • D.pm y₀ *ᵥ _ *ᵥ permutationTags y
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨v, z, e⟩ := exists_mulVec_eq_zero_iff.2 e
    have e1 := congrArg (D.pm y₀ *ᵥ ·) e
    simp only [mulVec_mulVec, mul_add, ← mul_assoc, mul_sub, i0, mul_one, sub_self, zero_mul, add_zero, mulVec_zero] at e1
    rw [← mulVec_mulVec, ← mulVec_mulVec] at e1
    have e2 : D.pm y *ᵥ v = 0 := eq_zero_of_mulVec_eq_zero (k u a) (by
      rw [mulVec_mulVec, add_mul, mul_assoc, mul_assoc, sub_mul 1 (D.pm y), one_mul, i, sub_self, mul_zero, add_zero, ← mulVec_mulVec, f2 _ e1])
    refine z (eq_zero_of_mulVec_eq_zero (k y₀ h₀) ?_)
    rw [add_mulVec, ← mulVec_mulVec, e2, mulVec_zero] at e ⊢
    exact e
  · have e1 := (f1 _ (t1.2 ▸ proj_mulVec_eigen_I a _)).pm rfl
    have e2 := (f1 _ (t2.2 ▸ proj_mulVec_eigen_I a _)).pm rfl
    rw [mulVec_sub, mulVec_mulVec (permutationTags y₀), (e2_neg_mul_self h₀ baseChart).1, one_mulVec, mulVec_sub, pm_mulVec_base_eq_zero, sub_zero] at e1
    rw [exp_mulVec_self nextChart, mulVec_sub, mulVec_sub, e1, zero_sub, neg_eq_zero, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul] at e2
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (D.pm y), (coord_fixed_and_locally_open ch h a).1, one_mulVec, sub_self,
      mulVec_zero, add_zero, eq_neg_of_add_eq_zero_left e2, smul_neg, smul_smul, I_mul_I, neg_smul, one_smul, neg_neg]
end

section
open Siegel2 (CoordinateFamily MatrixFamily siegelProof periodGraphInclusion conjugateTauMatrix hcLe2 toC)
open LinearGroup.ResidueSubspaceFamily
variable {g : ℕ} {D : Datum2} {b : Fin D.n → MatrixFamily g ℤ} {π : CoordinateFamily g → Vec2 D.n ℝ} (h : termModel D b π) {τ τ' Y : CoordinateFamily g} {a : Vec2 D.n ℂ} {c : ℂ}
include h
theorem toC_frame_eq_two_smul (t : τ ∈ siegelProof g) : toC (hcLe2 τ) = (2 : ℂ) • taggedConsistencyRows ℂ b (permutationTags (π τ)) := by
  rw [h.hcLe2 τ t, ← map_smul, ← map_smul, toC]
  exact (basisCombination_map ofRealHom _).trans (congrArg _ (funext fun i => by simp [permutationTags]))
theorem matrix_mul_eq_zero_of_eigenvalue (l1 : Siegel2.coefficientNorm2) (t : τ ∈ siegelProof g) (w : LaurentPoly (π τ) c a) {B : Matrix (Siegel2.SymplecticIndex g) (Fin g) ℂ} (e : toC (hcLe2 τ) * B = c • B)
    (c2 : c * c = -1) : taggedConsistencyRows ℂ b a * B = 0 := by
  have j : toC (hcLe2 τ) * toC (hcLe2 τ) = -1 := by
    have := congrArg ofRealHom.mapMatrix ((l1 g).1 τ t).1
    rwa [map_mul, map_neg, map_one] at this
  have k : toC (hcLe2 τ) * taggedConsistencyRows ℂ b a = taggedConsistencyRows ℂ b a * toC (hcLe2 τ) + (2 * c) • taggedConsistencyRows ℂ b a := by
    rw [mul_smul, ← map_smul _ c, ← w, Datum2.complexAdjoint, h.toAuxVar2.monoElt, toC_frame_eq_two_smul h t, smul_mul_assoc, mul_smul_comm, smul_sub, add_sub_cancel]
  have k' : toC (hcLe2 τ) * (taggedConsistencyRows ℂ b a * B) = (3 * c) • (taggedConsistencyRows ℂ b a * B) := by
    rw [← Matrix.mul_assoc, k, Matrix.add_mul, Matrix.mul_assoc, e, Matrix.mul_smul, Matrix.smul_mul, ← add_smul]
    congr 1; ring
  have : toC (hcLe2 τ) * (toC (hcLe2 τ) * (taggedConsistencyRows ℂ b a * B)) = (3 * c) • (3 * c) • (taggedConsistencyRows ℂ b a * B) := by rw [k', Matrix.mul_smul, k']
  rw [← Matrix.mul_assoc, j, Matrix.neg_mul, Matrix.one_mul, smul_smul, ← neg_one_smul ℂ, ← sub_eq_zero, ← sub_smul,
    show -1 - 3 * c * (3 * c) = 8 by linear_combination -9 * c2] at this
  exact (smul_eq_zero.1 this).resolve_left (by norm_num)
theorem exists_linear_map_for_period_coordinates (l1 : Siegel2.coefficientNorm2) (hBounds22 : Siegel2.SiegelCoordinateChart) (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) (t : τ ∈ siegelProof g) : ∃ Λ : CoordinateFamily g →ₗ[ℂ] Vec2 D.n ℂ,
    ∀ τ' ∈ siegelProof g, ∀ Y, τ' * (1 + Y) = τ + conjugateTauMatrix τ * Y → D.co (π τ) (π τ') = Λ Y := by
  obtain ⟨e1, e2, -⟩ := Siegel4.HasPermutationExpansion.hodge_eigen_relations t
  have c2 : -I * -I = -1 := by rw [neg_mul_neg, I_mul_I]
  let V := Module.End.eigenspace (D.complexAdjoint (π τ)).mulVecLin (-I)
  obtain ⟨l, hl⟩ := (mulRightLinearMap _ ℂ (periodGraphInclusion τ) ∘ₗ taggedConsistencyRows ℂ b ∘ₗ V.subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun a e => Subtype.ext (h.toAuxVar2.basisCombination_injective (by
      have e' := matrix_mul_eq_zero_of_eigenvalue h l1 t (Module.End.mem_eigenspace_iff.1 a.2) e2 c2
      change taggedConsistencyRows ℂ b a * periodGraphInclusion τ = 0 at e
      obtain ⟨d1, d2, d3, -⟩ := hBounds22 g τ t
      have d := (d2 _ (d1 τ t).1).2.2
      rw [d3, add_zero, ← isUnit_iff_ne_zero, isUnit_nonsing_inv_det_iff] at d
      rw [← fromCols_toCols (taggedConsistencyRows ℂ b a)] at e e' ⊢
      rw [periodGraphInclusion, fromCols_mul_fromRows, Matrix.mul_one] at e e'
      have z : (taggedConsistencyRows ℂ b a).toCols₁ = 0 := by
        rw [← mul_nonsing_inv_cancel_right _ (toCols₁ _) d, Matrix.mul_sub, eq_neg_of_add_eq_zero_left e, eq_neg_of_add_eq_zero_left e',
          sub_self, Matrix.zero_mul]
      rw [z, Matrix.zero_mul, zero_add] at e
      rw [z, e, fromCols_zero]
      exact (map_zero _).symm)))
  refine ⟨V.subtype ∘ₗ l ∘ₗ mulLeftLinearMap _ ℂ (periodGraphInclusion (conjugateTauMatrix τ)), fun τ' t' Y e => ?_⟩
  obtain ⟨w, -, s⟩ := chart2 ch idealUnit (h.bij.mapsTo t) (h.bij.mapsTo t')
  have k := matrix_mul_eq_zero_of_eigenvalue h l1 t' (s.2 ▸ proj_mulVec_eigen_I s.1 _) (Siegel4.HasPermutationExpansion.hodge_eigen_relations t').1 I_mul_I
  have o : periodGraphInclusion τ' * (1 + Y) = periodGraphInclusion τ + periodGraphInclusion (conjugateTauMatrix τ) * Y := by
    rw [periodGraphInclusion, periodGraphInclusion, periodGraphInclusion, fromRows_mul, fromRows_mul, e, Matrix.one_mul, Matrix.one_mul]
    ext (i | i) j <;> rfl
  refine (congrArg V.subtype (LinearMap.congr_fun hl ⟨_, Module.End.mem_eigenspace_iff.2 w⟩)).symm.trans (congrArg (V.subtype ∘ₗ l) ?_)
  replace k := congrArg (fun B : Matrix (Siegel2.SymplecticIndex g) (Fin g) ℂ => ((2 : ℂ) • B) * (1 + Y)) k
  simp only [exp_mulVec_self w, map_sub, map_add, map_smul, ← Matrix.smul_mul, smul_sub, smul_add, ← toC_frame_eq_two_smul h t, ← toC_frame_eq_two_smul h t'] at k
  rw [Matrix.sub_mul, (Siegel4.HasPermutationExpansion.hodge_eigen_relations t').1, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, o] at k
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, ← Matrix.mul_assoc, e1, e2, matrix_mul_eq_zero_of_eigenvalue h l1 t w e2 c2, Matrix.zero_mul] at k
  change taggedConsistencyRows ℂ b (D.co (π τ) (π τ')) * periodGraphInclusion τ = periodGraphInclusion (conjugateTauMatrix τ) * Y
  refine smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) ?_
  beta_reduce
  linear_combination (norm := module) -k
end
end MixedShimura3.LocalUniformization
