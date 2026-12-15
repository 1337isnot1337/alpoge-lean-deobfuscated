/- Reading edition
Embeds real period vectors into complex space via J ↦ −iJ and shows that period points,
domains, automorphisms and frames of the complexified model correspond exactly to the real
ones.
-/

import P.Shimura.E.ExplicitLieDatumExamples
import P.PureShimura.C.CayleyParametrizationOfDomain
import P.PureShimura.C.CayleyChartComplexProjectors
import P.PureShimura.H.HermitianDomainChartGeometry

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.C
open Matrix Complex
open PureShimura2 (LieLattice2 ad killingMatrix2 permutationTags act2)
open PureShimura2.L (harm ad_transpose_killing killing_det_ne_zero killing_matrix_transpose ad_complexify complexify_mulVec2 killing_complexify ad_smul ad_zero hgZero2 cast_integral_matrix_inv_products cast_matrix_intertwines_ad)
variable {n : ℕ} {L : LieLattice2 n} {J₀ J : Fin n → ℝ}

def twistedBlock (J : Fin n → ℝ) : Fin n → ℂ := fun i => -I * J i
def negImPart (μ : Fin n → ℂ) : Fin n → ℝ := fun i => -(μ i).im
theorem negIm_negIMul_eq (J : Fin n → ℝ) : negImPart (twistedBlock J) = J := funext fun i => by simp [negImPart, twistedBlock]
theorem negIMul_injective : Function.Injective (twistedBlock (n := n)) := Function.LeftInverse.injective negIm_negIMul_eq
theorem twistedBlock_eq (J : Fin n → ℝ) : twistedBlock J = -I • permutationTags J := rfl
theorem realMatrix_mulVec_negIMul (a : Matrix (Fin n) (Fin n) ℝ) (J : Fin n → ℝ) : a.map ofReal *ᵥ twistedBlock J = twistedBlock (a *ᵥ J) := by
  rw [twistedBlock_eq, twistedBlock_eq, complexify_mulVec2, mulVec_smul]
theorem eq_zero_of_mem {R : Type} [Field R] [CharZero R] {k : ℕ} (hk : k ≠ 0) {x : Fin n → R} (h : x ∈ inducedMap L 0 R k) : x = 0 :=
  (smul_eq_zero.1 ((mem_eigenspace_zero_iff L R k x).1 h)).resolve_left (Nat.cast_ne_zero.2 hk)

theorem periodPoints_complexModel_eq_image : MixedShimura3.periodPoints2 (trivialDatum L) = twistedBlock '' PureShimura2.periodPoints2 L := by
  refine Set.Subset.antisymm ?_ (by rintro _ ⟨J, h, rfl⟩; exact period_point_of_trivial L J h)
  rintro _ ⟨J, v, s, p, hP, hs, rfl⟩
  obtain rfl := eq_zero_of_mem one_ne_zero hP
  obtain rfl := eq_zero_of_mem two_ne_zero hs
  have q := fun x => p.2.1 x ((mem_eigenspace_zero_iff L ℝ 0 x).2 (by simp))
  refine ⟨J, ⟨Matrix.ext_of_mulVec_single fun i => ?_, PosDef.of_dotProduct_mulVec_pos (IsHermitian.neg ?_) fun x hx => ?_⟩, ?_⟩
  · rw [neg_mulVec]; exact (q _).1
  · show (killingMatrix2 L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))ᵀ = _
    rw [transpose_mul, killing_matrix_transpose, transpose_add, transpose_one, transpose_smul, pow_two, transpose_mul, add_mul, mul_add,
      smul_mul_assoc, mul_assoc, ad_transpose_killing, mul_neg, ← mul_assoc, ad_transpose_killing, neg_mul, neg_neg, mul_assoc, one_mul, mul_one,
      mul_smul_comm]
  · rw [neg_mulVec, dotProduct_neg, star_trivial]
    refine neg_pos.2 ((q x).2 hx ?_)
    rw [show splitting_map ℝ (trivialDatum L).w = 0 from funext fun i => by simp [splitting_map, trivialDatum], mulVec_zero, dotProduct_zero]
  · funext i; simp [trivialDatum, ad, twistedBlock]

theorem hermitianDomain_complexModel_eq_image (h : J₀ ∈ PureShimura2.periodPoints2 L) : MixedShimura3.hermitianDomain2 (trivialDatum L) (twistedBlock J₀) = twistedBlock '' PureShimura2.hermitianDomain2 L J₀ := by
  have c1 : Continuous (twistedBlock (n := n)) := continuous_pi fun i => by unfold twistedBlock; fun_prop
  have c2 : Continuous (negImPart (n := n)) := continuous_pi fun i => by unfold negImPart; fun_prop
  unfold MixedShimura3.hermitianDomain2 PureShimura2.hermitianDomain2
  rw [periodPoints_complexModel_eq_image]
  refine Set.Subset.antisymm (fun μ m => ?_) ((isPreconnected_connectedComponentIn.image _ c1.continuousOn).subset_connectedComponentIn
    ⟨_, mem_connectedComponentIn h, rfl⟩ (Set.image_mono (connectedComponentIn_subset _ _)))
  obtain ⟨J, -, rfl⟩ := connectedComponentIn_subset _ _ m
  refine ⟨J, (isPreconnected_connectedComponentIn.image _ c2.continuousOn).subset_connectedComponentIn
    ⟨_, mem_connectedComponentIn (Set.mem_image_of_mem _ h), negIm_negIMul_eq _⟩ ?_ ⟨_, m, negIm_negIMul_eq _⟩, rfl⟩
  rintro _ ⟨μ, m, rfl⟩
  obtain ⟨J, j, rfl⟩ := connectedComponentIn_subset _ _ m
  rwa [negIm_negIMul_eq]

theorem mem_domain_iff2 (h : J₀ ∈ PureShimura2.periodPoints2 L) : twistedBlock J ∈ MixedShimura3.hermitianDomain2 (trivialDatum L) (twistedBlock J₀) ↔ J ∈ PureShimura2.hermitianDomain2 L J₀ := by
  rw [hermitianDomain_complexModel_eq_image h, negIMul_injective.mem_set_image]

theorem isAut_complexModel_iff (h : J₀ ∈ PureShimura2.periodPoints2 L) {a : Matrix (Fin n) (Fin n) ℝ} : MixedShimura3.IsAut2 (trivialDatum L) (twistedBlock J₀) a ↔
    a.det ≠ 0 ∧ harm L a ∧ a.mulVec '' PureShimura2.hermitianDomain2 L J₀ = PureShimura2.hermitianDomain2 L J₀ := by
  unfold MixedShimura3.IsAut2
  rw [hermitianDomain_complexModel_eq_image h, Set.image_image, ← negIMul_injective.image_injective.eq_iff (a := a.mulVec '' _), Set.image_image]
  simp only [realMatrix_mulVec_negIMul]
  exact ⟨fun e => ⟨e.1, e.2.1, e.2.2.2⟩, fun e => ⟨e.1, e.2.1, fun s hs => by rw [eq_zero_of_mem two_ne_zero hs, mulVec_zero], e.2.2⟩⟩

theorem isAut_intCast_iff (h : J₀ ∈ PureShimura2.periodPoints2 L) {γ : GL (Fin n) ℤ} :
    MixedShimura3.IsAut2 (trivialDatum L) (twistedBlock J₀) (γ.1.map (Int.cast : ℤ → ℝ)) ↔ PureShimura2.IsAut2 L J₀ γ := by
  rw [isAut_complexModel_iff h]
  refine ⟨fun e => ⟨fun x => ?_, e.2.2⟩, fun e => ⟨(isUnit_det_of_right_inverse (cast_integral_matrix_inv_products (R := ℝ) γ).1).ne_zero, cast_matrix_intertwines_ad e, e.2⟩⟩
  have a : ∀ x : Fin n → ℤ, ad L ℝ (fun i => x i) = (ad L ℤ x).map (Int.castRingHom ℝ) := fun x => by
    ext p q
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, eq_intCast, Int.cast_id]
  have b := e.2.1 fun i => x i
  rw [show γ.1.map (Int.cast : ℤ → ℝ) *ᵥ (fun i => (x i : ℝ)) = fun i => ((γ.1 *ᵥ x) i : ℝ) from
    funext fun i => by simp [mulVec, dotProduct], a, a] at b
  refine Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective ?_
  simp only [Matrix.map_mul]
  exact b

theorem mulVec_image_subset {a a' : Matrix (Fin n) (Fin n) ℝ} (m : harm L a) (e : a * a' = 1) (h : J ∈ PureShimura2.hermitianDomain2 L J₀) (h' : a *ᵥ J ∈ PureShimura2.hermitianDomain2 L J₀) :
    a.mulVec '' PureShimura2.hermitianDomain2 L J₀ ⊆ PureShimura2.hermitianDomain2 L J₀ := by
  refine subset_of_subset_of_eq ((isPreconnected_connectedComponentIn.image _
    a.mulVecLin.continuous_of_finiteDimensional.continuousOn).subset_connectedComponentIn ⟨_, h, rfl⟩ ?_)
    (connectedComponentIn_eq h').symm
  rintro _ ⟨y, p, rfl⟩
  exact m.periodPoints2 e (connectedComponentIn_subset _ _ p)

theorem trans (h : J₀ ∈ PureShimura2.periodPoints2 L) (j : J ∈ PureShimura2.hermitianDomain2 L J₀) : ∃ a, MixedShimura3.IsAut2 (trivialDatum L) (twistedBlock J₀) a ∧ a *ᵥ J = J₀ := by
  obtain ⟨Y, -, ⟨u, m⟩, e⟩ := (PureShimura2.L.cayley_param_bijection _ L _ h).2.2.2.2.2.1 J j
  generalize NormedSpace.exp (ad L ℝ Y) = a at u m e
  have u' := (isUnit_iff_isUnit_det _).1 u
  have e1 := mul_nonsing_inv a u'
  have e2 := nonsing_inv_mul a u'
  have e' : a⁻¹ *ᵥ J = J₀ := by rw [e, mulVec_mulVec, e2, one_mulVec]
  have hMem : J₀ ∈ PureShimura2.hermitianDomain2 L J₀ := mem_connectedComponentIn h
  refine ⟨a⁻¹, (isAut_complexModel_iff h).2 ⟨(isUnit_det_of_right_inverse e2).ne_zero, harm.inv2 m e1,
    (mulVec_image_subset (harm.inv2 m e1) e2 j (e' ▸ hMem)).antisymm fun y p => ⟨a *ᵥ y, mulVec_image_subset m e1 hMem (e ▸ j) ⟨y, p, rfl⟩, ?_⟩⟩, e'⟩
  rw [mulVec_mulVec, e2, one_mulVec]

variable (L J₀) in
def IsEigenFrame {d : ℕ} (J : Fin n → ℝ) (B : Fin n → Fin d → ℂ) : Prop :=
  J ∈ PureShimura2.hermitianDomain2 L J₀ ∧ (ad L ℝ J).map ofReal * of B = I • of B ∧ (of B).rank = d

theorem frames (h : J₀ ∈ PureShimura2.periodPoints2 L) {d : ℕ} (hd : d = PureShimura2.complexDimension2 L J₀) (j : J ∈ PureShimura2.hermitianDomain2 L J₀) : ∃ B : Fin n → Fin d → ℂ, IsEigenFrame L J₀ J B ∧
    ∀ F : Fin n → Fin d → ℂ, IsEigenFrame L J₀ J F → ((of F)ᴴ * killingMatrix2 L ℂ * of F).det ≠ 0 ∧
      ∃ u : Matrix (Fin d) (Fin d) ℂ, u.det ≠ 0 ∧ of F = of B * u := by
  subst hd
  obtain ⟨B₀, T, d, c, -, -, -, f⟩ := PureShimura2.HasLocalProductExpansion.height_condition_of_subgroup_vanishing PureShimura2.L.cayley_param_bijection PureShimura2.L.lie_domain_chart_structure ⟨n, L, J₀, h⟩
  obtain ⟨f1, -, -, -, -, f2⟩ := f J j
  exact ⟨_, f1, fun F p => ⟨HermitianTransfer.FrameCompactness.blockMinGram p, (f2 F p).2.imp fun u q => ⟨q.1, q.2.1⟩⟩⟩

theorem ad_negIMul_eq (J : Fin n → ℝ) : ad L ℂ (twistedBlock J) = -I • (ad L ℝ J).map ofReal := by rw [twistedBlock_eq, ad_smul, ad_complexify]

theorem norm_charpoly_root_le {d : Type} (A : Matrix (Fin n) (Fin n) ℂ) (F : Matrix (Fin n) d ℂ) : (-I • A) * F = F ↔ A * F = I • F := by
  rw [Matrix.smul_mul]
  refine ⟨fun e => ?_, fun e => by rw [e, smul_smul]; simp⟩
  conv_rhs => rw [← e, smul_smul]
  simp

theorem complex_dimension_sl_two (h : J₀ ∈ PureShimura2.periodPoints2 L) : MixedShimura3.complexDimension2 (trivialDatum L) (twistedBlock J₀) = PureShimura2.complexDimension2 L J₀ := by
  have k := (killing_det_ne_zero (R := ℂ) h).isUnit
  obtain ⟨B, b, -⟩ := frames h rfl (mem_connectedComponentIn h)
  have e : (ad L ℂ (twistedBlock J₀) + 1).rank = (1 - ad L ℂ (twistedBlock J₀)).rank := by
    rw [← rank_transpose, ← rank_mul_eq_left_of_isUnit_det _ _ k, ← rank_mul_eq_right_of_isUnit_det _ (1 - _) k,
      transpose_add, transpose_one, add_mul, ad_transpose_killing, mul_sub, mul_one, one_mul, neg_add_eq_sub]
  have r := (1 - ad L ℂ (twistedBlock J₀)).mulVecLin.finrank_range_add_finrank_ker
  have s : (1 - ad L ℂ (twistedBlock J₀)).mulVecLin.ker = (of B).mulVecLin.range := by
    refine le_antisymm (fun x hx => ?_) ?_
    · have hx' : ad L ℂ (twistedBlock J₀) * replicateCol Unit x = replicateCol Unit x := by
        rw [← replicateCol_mulVec]
        rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero] at hx
        rw [← hx]
      rw [ad_negIMul_eq, norm_charpoly_root_le] at hx'
      have := HermitianTransfer.FrameCompactness.mul_eq_self2 (D := HermitianTransfer.FrameCompactness.hMem8 (ad L ℝ J₀)) hx'
      rw [HermitianTransfer.FrameCompactness.projector_eq_frame_formula (B := B) b, ← replicateCol_mulVec, ← mulVec_mulVec] at this
      exact ⟨_, replicateCol_injective this⟩
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, Matrix.sub_mul, ad_negIMul_eq, (norm_charpoly_root_le _ _).2 b.2.1,
        Matrix.one_mul, sub_self, zero_mulVec]
  rw [s, show Module.finrank ℂ (of B).mulVecLin.range = _ from b.2.2, Module.finrank_fin_fun] at r
  show n - (ad L ℂ (twistedBlock J₀) + 1).rank = _
  rw [e]
  change (1 - ad L ℂ (twistedBlock J₀)).rank + _ = n at r
  omega

theorem isFrame_complexModel_iff (h : J₀ ∈ PureShimura2.periodPoints2 L) (F : Frame2 (trivialDatum L) (twistedBlock J₀)) :
    MixedShimura3.IsAdaptedFrame2 (trivialDatum L) (twistedBlock J₀) (twistedBlock J) (killingMatrix2 L ℂ * of F :) ↔ IsEigenFrame L J₀ J F := by
  have k := (killing_det_ne_zero (R := ℂ) h).isUnit
  refine and_congr (mem_domain_iff2 h) (and_congr ?_ ?_)
  · show (ad L ℂ (twistedBlock J))ᵀ * (killingMatrix2 L ℂ * of F) = -(killingMatrix2 L ℂ * of F) ↔ _
    rw [← Matrix.mul_assoc, ad_transpose_killing, Matrix.neg_mul, neg_inj, Matrix.mul_assoc, ← norm_charpoly_root_le, ← ad_negIMul_eq]
    refine ⟨fun e => ?_, fun e => by rw [e]⟩
    rw [← nonsing_inv_mul_cancel_left _ (ad L ℂ (twistedBlock J) * of F) k, e, nonsing_inv_mul_cancel_left _ _ k]
  · show (killingMatrix2 L ℂ * of F).rank = _ ↔ _
    rw [rank_mul_eq_right_of_isUnit_det _ _ k]

theorem exists_of_frame (h : J₀ ∈ PureShimura2.periodPoints2 L) {μ : Fin n → ℂ} {B : Frame2 (trivialDatum L) (twistedBlock J₀)} (f : MixedShimura3.IsAdaptedFrame2 (trivialDatum L) (twistedBlock J₀) μ B) :
    ∃ (J : Fin n → ℝ) (F : Frame2 (trivialDatum L) (twistedBlock J₀)), IsEigenFrame L J₀ J F ∧ μ = twistedBlock J ∧ B = (killingMatrix2 L ℂ * of F :) := by
  obtain ⟨J, -, rfl⟩ := (hermitianDomain_complexModel_eq_image h).le f.1
  have e : B = (killingMatrix2 L ℂ * ((killingMatrix2 L ℂ)⁻¹ * of B) :) := (mul_nonsing_inv_cancel_left _ (of B) (killing_det_ne_zero (R := ℂ) h).isUnit).symm
  refine ⟨J, ((killingMatrix2 L ℂ)⁻¹ * of B :), (isFrame_complexModel_iff h _).1 ?_, rfl, e⟩
  rw [e] at f
  exact f

theorem frame_of_aut (h : J₀ ∈ PureShimura2.periodPoints2 L) {a : Matrix (Fin n) (Fin n) ℝ} (m : MixedShimura3.IsAut2 (trivialDatum L) (twistedBlock J₀) a) {d : ℕ}
    {F : Fin n → Fin d → ℂ} (f : IsEigenFrame L J₀ J F) : ∃ (J' : Fin n → ℝ) (F' : Fin n → Fin d → ℂ), IsEigenFrame L J₀ J' F' ∧ a *ᵥ J' = J ∧
      of F = a.map ofReal * of F' ∧ (a.map ofReal)ᵀ * (killingMatrix2 L ℂ * of F) = killingMatrix2 L ℂ * of F' ∧
      (of F)ᴴ * killingMatrix2 L ℂ * of F = (of F')ᴴ * killingMatrix2 L ℂ * of F' := by
  obtain ⟨u, m, s⟩ := (isAut_complexModel_iff h).1 m
  obtain ⟨J', j, rfl⟩ := s.ge f.1
  have e := mul_nonsing_inv a u.isUnit
  have mm : ∀ x y : Matrix (Fin n) (Fin n) ℝ, (x * y).map ofReal = x.map ofReal * y.map ofReal := fun x y =>
    Matrix.map_mul (f := ofRealHom)
  have e1 : a.map ofReal * a⁻¹.map ofReal = 1 := by rw [← mm, e, Matrix.map_one _ ofReal_zero ofReal_one]
  have e2 := mul_eq_one_comm.1 e1
  have k : (a.map ofReal)ᵀ * killingMatrix2 L ℂ * a.map ofReal = killingMatrix2 L ℂ := by rw [killing_complexify, ← transpose_map, ← mm, ← mm, m.killingMatrix2 e]
  obtain ⟨F', hF⟩ : ∃ F' : Fin n → Fin d → ℂ, of F = a.map ofReal * of F' :=
    ⟨(a⁻¹.map ofReal * of F :), show _ = a.map ofReal * (a⁻¹.map ofReal * of F) by rw [← Matrix.mul_assoc, e1, Matrix.one_mul]⟩
  obtain ⟨-, f2, hF2⟩ := f
  rw [hF] at f2 hF2
  refine ⟨J', F', ⟨j, ?_, ?_⟩, rfl, hF, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← mm, ← m J', mm, Matrix.mul_assoc, ← Matrix.mul_smul] at f2
    rw [← Matrix.one_mul (_ * of F'), ← e2, Matrix.mul_assoc, f2, ← Matrix.mul_assoc, e2, Matrix.one_mul]
  · rwa [rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse e1)] at hF2
  · rw [hF, ← Matrix.mul_assoc, ← Matrix.mul_assoc, k]
  · conv_rhs => rw [← k]
    rw [hF, conjTranspose_mul, show (a.map ofReal)ᴴ = (a.map ofReal)ᵀ from Matrix.ext fun i j => by simp]
    simp only [Matrix.mul_assoc]
end MixedShimura3.C
