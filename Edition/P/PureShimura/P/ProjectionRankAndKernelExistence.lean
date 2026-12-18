/- Reading edition
Shows idempotent matrices factor through their rank with trace equal to rank, that ad is
Killing-skew and traceless, and combines these projection facts to build graded kernel
data.
-/

import P.PureShimura.Q.QuasiPeriodicFieldsAndJetRows
import P.PureShimura.C.ComplexifiedProjectionProperties
import P.PureShimura.C.ComplexStructureProjectorAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimura2.matrixSubring2.FinitenessStatement
open Matrix Complex Filter Topology PureShimura2.L
open normProduct (GradedPairingData Frame)

theorem branchSelector {F : Type} [Field F] {n : ℕ} {p : SquareMatrix n F} (h : p * p = p) :
    ∃ (A : Matrix (Fin p.rank) (Fin n) F) (B : Matrix (Fin n) (Fin p.rank) F), A * B = 1 ∧ B * A = p := by
  let V := LinearMap.range p.mulVecLin
  let b : Module.Basis (Fin p.rank) F V := Module.finBasis F V
  refine ⟨LinearMap.toMatrix (Pi.basisFun F _) b p.mulVecLin.rangeRestrict,
    LinearMap.toMatrix b (Pi.basisFun F _) V.subtype, ?_, ?_⟩
  · rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id b]
    congr 1
    refine LinearMap.ext fun ⟨_, x, rfl⟩ => Subtype.ext ?_
    show p *ᵥ p *ᵥ x = p *ᵥ x
    rw [mulVec_mulVec, h]
  · rw [← LinearMap.toMatrix_comp]; ext i j; simp
theorem trace_eq_rank_of_idempotent2 {F : Type} [Field F] {n : ℕ} {p : SquareMatrix n F} (h : p * p = p) : p.trace = p.rank := by
  obtain ⟨A, B, a, b⟩ := branchSelector h
  exact (congrArg trace b).symm.trans (by rw [trace_mul_comm, a]; simp)
variable {D : Datum2}
theorem fiberPerm (x : Vec2 D.n ℂ) : (ad D.L ℂ x)ᵀ * killingMatrix2 D.L ℂ = -(killingMatrix2 D.L ℂ * ad D.L ℂ x) := matrix_ext_of_dot_mul_vec fun u v => by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, killing_ad_mulVec_left, neg_mulVec, dotProduct_neg, mulVec_mulVec]
theorem trace_ad_eq_zero (x : Vec2 D.n ℂ) : (ad D.L ℂ x).trace = 0 := by
  have u := (killing_det_ne_zero (R := ℂ) D.mem).isUnit
  have := congrArg (fun M => trace (M * (killingMatrix2 D.L ℂ)⁻¹)) (fiberPerm x)
  simp only [mul_nonsing_inv_cancel_right _ _ u, trace_transpose, neg_mul, trace_neg] at this
  rw [trace_mul_comm, nonsing_inv_mul_cancel_left _ _ u] at this
  linear_combination this / 2
theorem projection_rank_eq_dim_and_trace (D : Datum2) : (D.bracket2 D.y₀).rank = complexDimension2 D.L D.y₀ ∧ (D.pm D.y₀).trace = (D.bracket2 D.y₀).rank := by
  have t := trace_eq_rank_of_idempotent2 (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.antiholoProj_idempotent (D := D) D.mem)
  have z : (D.complexAdjoint D.y₀).trace = 0 := trace_ad_eq_zero _
  have c := D.mem.1
  have q : -ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀ = ad D.L ℝ D.y₀ := by rw [neg_mul, neg_mul, ← pow_three', c, neg_neg]
  have r : (-ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀).rank = (ad D.L ℝ D.y₀).rank :=
    (rank_mul_le_right _ _).antisymm ((congrArg rank q).ge.trans (rank_mul_le_left _ _))
  have s := trace_eq_rank_of_idempotent2 (p := -ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀) (by rw [← mul_assoc, mul_neg, q])
  have s' : (D.complexAdjoint D.y₀ ^ 2).trace = -((ad D.L ℝ D.y₀).rank : ℂ) := by
    rw [r, neg_mul, trace_neg, neg_eq_iff_eq_neg] at s
    rw [Datum2.complexAdjoint, FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.ad_ofReal_eq_map, ← map_pow, sq, ← ofReal_natCast, ← ofReal_neg, ← s]
    simp [trace, Matrix.mul_apply]
  have p : (D.bracket2 D.y₀).trace = 2⁻¹ * ((ad D.L ℝ D.y₀).rank : ℂ) := by
    rw [Datum2.bracket2, trace_neg, trace_smul, trace_add, trace_smul, z, s']; simp
  refine ⟨?_, by rw [← t, p, Datum2.pm, trace_smul, trace_sub, trace_smul, z, s']; simp⟩
  have : ((ad D.L ℝ D.y₀).rank : ℂ) = (2 * (D.bracket2 D.y₀).rank : ℕ) := by push_cast; rw [← t, p]; ring
  rw [complexDimension2, Nat.cast_injective this]; omega
theorem lieCenter {e : SquareMatrix D.n ℝ} (hFlag4 : scaleFactor5.IsCompactFactorProjection D e) (v : Vec2 D.n ℂ) (h : ad D.L ℂ v * D.complexAdjoint D.y₀ = 0) : e.map ofReal *ᵥ v = 0 := by
  have c := ad_complex_cube D.mem
  refine scaleFactor5.SpanProjection.defectIdeal hFlag4 scaleFactor5.SpanProjection.basePoint_mem one_ne_zero (W := {v | ad D.L ℂ v * ad D.L ℂ (permutationTags D.y₀) = 0}) (fun Z w m => ?_) (fun w m => ?_) v h
  · have m : ad D.L ℂ w * ad D.L ℂ (permutationTags D.y₀) = 0 := m
    have k : ad D.L ℂ (permutationTags D.y₀) *ᵥ (permutationTags Z + ad D.L ℂ (permutationTags D.y₀) *ᵥ ad D.L ℂ (permutationTags D.y₀) *ᵥ permutationTags Z) = 0 := by
      rw [mulVec_add, FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.ResidueVector D.mem, add_neg_cancel]
    have e : ad D.L ℂ (permutationTags Z) *ᵥ w = ad D.L ℂ (permutationTags Z + ad D.L ℂ (permutationTags D.y₀) *ᵥ ad D.L ℂ (permutationTags D.y₀) *ᵥ permutationTags Z) *ᵥ w := by
      rw [ad_add, add_mulVec, ad_mul_vec_antisymm (_ *ᵥ _) w, mulVec_mulVec, m]; simp
    replace k := congrArg (ad D.L ℂ) k
    rw [ad_bracket_eq_commutator, ad_zero, sub_eq_zero] at k
    show _ * _ = 0
    rw [e, ad_bracket_eq_commutator, sub_mul, mul_assoc, m, mul_assoc, ← k, ← mul_assoc, m]; simp
  · have m : ad D.L ℂ w * ad D.L ℂ (permutationTags D.y₀) = 0 := m
    have m' : ad D.L ℂ (permutationTags D.y₀) * ad D.L ℂ w = 0 := by
      have := congrArg (·ᵀ * killingMatrix2 D.L ℂ) m
      simp only [transpose_mul, mul_assoc, fiberPerm, mul_neg, transpose_zero, zero_mul] at this
      rw [← mul_assoc, fiberPerm, neg_mul, neg_neg, mul_assoc] at this
      exact ((isUnit_iff_isUnit_det _).2 (killing_det_ne_zero (R := ℂ) D.mem).isUnit).mul_right_eq_zero.1 this
    have : ad D.L ℂ (permutationTags D.y₀) *ᵥ w = 0 := eq_zero_of_ad_eq_zero D.mem (by rw [ad_bracket_eq_commutator, m, m', sub_zero])
    simp [this]

theorem exists_compatible_graded_pairing_of_split_proj (s0 : semisimpleGradingNormalForm) (sq : existsInvariantPolynomials) {N : ℕ} {A : Matrix (Fin N) (Fin D.n) ℂ} {B : Matrix (Fin D.n) (Fin N) ℂ} (exists_fourth_roots : A * B = 1)
    (l : ∀ x, B * A * ad D.L ℂ x = ad D.L ℂ ((B * A) *ᵥ x) ∧ ad D.L ℂ x * (B * A) = ad D.L ℂ ((B * A) *ᵥ x))
    (kl : (B * A)ᵀ * killingMatrix2 D.L ℂ = killingMatrix2 D.L ℂ * (B * A)) (hStripIff : ∀ x, stripRegion D x ↔ (B * A) *ᵥ x = 0)
    (id : ∀ v, ad D.L ℂ v * D.complexAdjoint D.y₀ = 0 → (B * A) *ᵥ v = 0) (hFix16 : (B * A) *ᵥ permutationTags D.y₀ = permutationTags D.y₀) :
    ∃ (s : GradedPairingData) (l : ℕ) (H : Transfer4.WeightedLieData s.N l), ∃ ν 𝒬 E₀, TaggedSlotIndex s H ν 𝒬 ∧ CompatibleData D s E₀ := by
  let c : Fin N → SquareMatrix N ℂ := fun i => A * ad D.L ℂ (B *ᵥ Pi.single i 1) * B
  have ae : A * (B * A) = A := by rw [← Matrix.mul_assoc, exists_fourth_roots, Matrix.one_mul]
  have hBABEqB : B * A * B = B := by rw [Matrix.mul_assoc, exists_fourth_roots, Matrix.mul_one]
  have hc : ∀ x, continuous_ad c x = A * ad D.L ℂ (B *ᵥ x) * B := fun x => by
    have : B *ᵥ x = ∑ i, x i • B *ᵥ Pi.single i 1 := by
      ext j; simp [mulVec, dotProduct, mul_comm, Finset.sum_apply]
    rw [this, ad_sum, Matrix.mul_sum, Matrix.sum_mul]; simp only [ad_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl
  have hAdCancelBA : ∀ x, A * ad D.L ℂ x * B * A = A * ad D.L ℂ x := fun x => by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, (l x).2, ← (l x).1, ← Matrix.mul_assoc, ae]
  have hAdConjugate : ∀ x, continuous_ad c (A *ᵥ x) = A * ad D.L ℂ x * B := fun x => by rw [hc, mulVec_mulVec, ← (l x).1, ← Matrix.mul_assoc, ae]
  have hConjugateAdMul : ∀ x (M : SquareMatrix D.n ℂ), A * ad D.L ℂ x * B * (A * M * B) = A * (ad D.L ℂ x * M) * B := fun x M => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hAdCancelBA, Matrix.mul_assoc A]
  have en : ∀ i k j, c i k j = (A *ᵥ ad D.L ℂ (B *ᵥ Pi.single i 1) *ᵥ B *ᵥ Pi.single j 1) k := fun i k j => by
    rw [mulVec_mulVec, mulVec_mulVec, mulVec_single_one]; rfl
  have hAdNegISmul : ad D.L ℂ (-I • permutationTags D.y₀) = -I • D.complexAdjoint D.y₀ := ad_smul _ _
  have hConjugateCube : continuous_ad c (A *ᵥ (-I • permutationTags D.y₀)) ^ 3 = continuous_ad c (A *ᵥ (-I • permutationTags D.y₀)) := by
    rw [hAdConjugate, pow_three, hConjugateAdMul, hConjugateAdMul, ← pow_three, hAdNegISmul, smul_pow, Datum2.complexAdjoint, ad_complex_cube D.mem]
    congr 2; rw [smul_neg, ← neg_smul]; congr 1; rw [pow_three]; linear_combination I * I_mul_I
  obtain ⟨r, H, ν, g, st, hGIsUnit, hConjugation, hWeightProperty⟩ := s0 N c (A *ᵥ (-I • permutationTags D.y₀))
    ⟨fun i j k => by rw [en, en, ad_mul_vec_antisymm, mulVec_neg]; rfl, fun i j => by
      rw [show ∑ k, c i k j • c k = continuous_ad c _ from Finset.sum_congr rfl fun k _ => congrArg (· • c k) (en i k j), hAdConjugate, ad_bracket_eq_commutator,
        hConjugateAdMul, hConjugateAdMul, Matrix.mul_sub, Matrix.sub_mul]⟩
    (fun d => by
      obtain ⟨x, x0, hx⟩ := exists_mulVec_eq_zero_iff.2 d
      have e : (of fun i j => (c i * c j).trace) = Bᵀ * killingMatrix2 D.L ℂ * B := by
        ext i j
        rw [of_apply, hConjugateAdMul, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, (l _).2, mulVec_mulVec, hBABEqB, ← killing_eq_trace_ad_mul,
          mulVec_mulVec, mulVec_single_one, mulVec_single_one, Matrix.mul_assoc]; rfl
      have := congrArg (Aᵀ *ᵥ ·) hx
      simp only [e, mulVec_mulVec, mulVec_zero] at this
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, kl, Matrix.mul_assoc, hBABEqB, ← mulVec_mulVec] at this
      have := congrArg (A *ᵥ ·) (eq_zero_of_mulVec_eq_zero (killing_det_ne_zero D.mem) this)
      exact x0 (by simpa [exists_fourth_roots] using this)) hConjugateCube
    (fun z hz => by
      rw [hAdConjugate, hc, hConjugateAdMul] at hz
      have := congrArg (B * · * A) hz
      simp only [Matrix.mul_zero, Matrix.zero_mul] at this
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (l _).1, mulVec_mulVec, hBABEqB, Matrix.mul_assoc, Matrix.mul_assoc,
        (l _).2, mulVec_smul, hFix16, hAdNegISmul, Matrix.mul_smul, smul_eq_zero_iff_right (neg_ne_zero.2 I_ne_zero)] at this
      have := congrArg (A *ᵥ ·) (id _ this)
      simpa [exists_fourth_roots, hBABEqB, ae] using this)
  obtain ⟨𝒬, hQSpec⟩ := sq N r H st
  have d3 : ∀ i, -(H.wt i ⬝ᵥ ν) = -1 ∨ -(H.wt i ⬝ᵥ ν) = 0 ∨ -(H.wt i ⬝ᵥ ν) = 1 := fun i => by
    have := congrArg (g * ·) hConjugateCube
    simp only [pow_three] at this
    rw [← mul_assoc, hWeightProperty, mul_assoc, ← mul_assoc g, hWeightProperty, mul_assoc, hWeightProperty, ← mul_assoc, ← mul_assoc, hGIsUnit.mul_left_inj,
      diagonal_mul_diagonal, diagonal_mul_diagonal] at this
    have := congrFun (diagonal_injective this) i
    generalize -(H.wt i ⬝ᵥ ν) = d at this ⊢
    have e : (d + 1) * d * (d - 1) = 0 := by
      have : d * d * d = d := by exact_mod_cast this
      linear_combination this
    simp only [mul_eq_zero] at e; omega
  let w : Fin N → Fin 3 := fun i => ⟨(1 - H.wt i ⬝ᵥ ν).toNat, by have := d3 i; omega⟩
  have hw : ∀ i, ((w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ ν := fun i => Int.toNat_of_nonneg (by have := d3 i; omega)
  let s : GradedPairingData := ⟨N, H.L, w, fun a b c h => by
    have := congrArg (· ⬝ᵥ ν) (H.inducedMap a b c h)
    simp only [add_dotProduct] at this
    have := hw a; have := hw b; have := hw c; omega, _, (Fintype.equivFin _).symm⟩
  have gi : g * A * (B * g⁻¹) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, exists_fourth_roots, Matrix.one_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hGIsUnit)]
  have hCancelInvG : B * g⁻¹ * (g * A) = B * A := by
    rw [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 hGIsUnit)]
  have inducedMap : g * A * (-I • D.complexAdjoint D.y₀) = (diagonal fun a => ((w a : ℕ) : ℂ) - 1) * (g * A) := by
    rw [Matrix.mul_assoc, ← hAdNegISmul, ← hAdCancelBA, ← hAdConjugate, ← Matrix.mul_assoc, hWeightProperty, Matrix.mul_assoc]
    congr 2; funext a
    have := congrArg (Int.cast : ℤ → ℂ) (hw a)
    push_cast at this ⊢
    rw [this]; ring
  have g1 : ∀ a, (g * A) a ᵥ* D.complexAdjoint D.y₀ = (I * (((w a : ℕ) : ℂ) - 1)) • (g * A) a := fun a => funext fun k => by
    have := congrFun (congrFun inducedMap a) k
    rw [Matrix.mul_smul, diagonal_mul] at this
    have e : -I * ((g * A) a ᵥ* D.complexAdjoint D.y₀) k = _ := this
    rw [Pi.smul_apply, smul_eq_mul]
    linear_combination I * e + ((g * A) a ᵥ* D.complexAdjoint D.y₀) k * I_mul_I
  have g2 : ∀ a, (g * A) a ᵥ* D.bracket2 D.y₀ = (if w a = 2 then (1 : ℂ) else 0) • (g * A) a ∧
      (g * A) a ᵥ* D.pm D.y₀ = (if w a = 0 then (1 : ℂ) else 0) • (g * A) a := fun a => by
    simp only [Datum2.bracket2, Datum2.pm, Matrix.vecMul_neg, vecMul_smul, vecMul_add, vecMul_sub, pow_two, ← vecMul_vecMul, g1, smul_vecMul, smul_smul,
      ← add_smul, ← sub_smul, ← neg_smul]
    generalize w a = t
    constructor <;> congr 1 <;> fin_cases t <;> simp <;> norm_num
  have hBAFixAdjoint : B * A * D.complexAdjoint D.y₀ = D.complexAdjoint D.y₀ := by rw [Datum2.complexAdjoint, (l _).1, hFix16]
  have m1 : (Fintype.card {a // w a = 0}) = (D.bracket2 D.y₀).rank := by
    have e : g * A * D.pm D.y₀ = (diagonal fun a => if w a = 0 then (1 : ℂ) else 0) * (g * A) := by
      ext a k; rw [diagonal_mul]; exact congrFun (g2 a).2 k
    have := congrArg (fun M => trace (B * g⁻¹ * M)) e
    rw [← Matrix.mul_assoc, hCancelInvG, trace_mul_comm (B * g⁻¹), Matrix.mul_assoc (diagonal _), gi, Matrix.mul_one, Datum2.pm, mul_smul_comm,
      mul_sub, mul_smul_comm, pow_two, ← mul_assoc, hBAFixAdjoint, ← pow_two, ← Datum2.pm, (projection_rank_eq_dim_and_trace D).2, trace_diagonal, Finset.sum_boole] at this
    rw [Fintype.card_subtype]; exact_mod_cast this.symm
  refine ⟨s, r, H, ν, 𝒬, g * A, ⟨⟨rfl, st, hw⟩, hQSpec⟩, m1.trans (projection_rank_eq_dim_and_trace D).1, ⟨?_, fun x => ?_, fun x => ?_, ?_, fun a => ⟨fun h => ?_, fun h => ?_⟩⟩, inducedMap⟩
  · exact (rank_le_height _).antisymm (by simpa [gi] using rank_mul_le_left (g * A) (B * g⁻¹))
  · show g * A * _ = ad H.L ℂ ((g * A) *ᵥ x) * (g * A)
    rw [Matrix.mul_assoc, ← hAdCancelBA, ← hAdConjugate, ← Matrix.mul_assoc, hConjugation, mulVec_mulVec, Matrix.mul_assoc]
  · refine .trans ⟨fun h => ?_, fun h => ?_⟩ (hStripIff x).symm
    · have h : (g * A) *ᵥ x = 0 := h
      rw [← hCancelInvG, ← mulVec_mulVec, h, mulVec_zero]
    · show (g * A) *ᵥ x = 0
      rw [← ae, ← Matrix.mul_assoc, ← mulVec_mulVec, h, mulVec_zero]
  · have e : B * g⁻¹ * (g * A * D.bracket2 D.y₀) = D.bracket2 D.y₀ := by
      rw [← Matrix.mul_assoc, hCancelInvG, Datum2.bracket2, mul_neg, mul_smul_comm, mul_add, mul_smul_comm, pow_two, ← mul_assoc, hBAFixAdjoint]
    exact ((rank_mul_le_right _ _).antisymm ((congrArg rank e).ge.trans (rank_mul_le_right _ _))).trans m1.symm
  · exact (g2 a).1.trans (by rw [ite_eq_right h, zero_smul])
  · exact (g2 a).2.trans (by rw [ite_eq_left h, one_smul])

theorem exists_twisted_conjugate2 (s0 : semisimpleGradingNormalForm) (sq : existsInvariantPolynomials) : RectangleKernelExistence := fun D => by
  obtain ⟨e, hFlag4⟩ := scaleFactor5.SpanProjection.ex D
  have E := scaleFactor5.SpanProjection.flip_conjugate_holds D e hFlag4
  have hMapIdempotent : e.map ofReal * e.map ofReal = e.map ofReal := by
    have := congrArg ofRealHom.mapMatrix E.1
    rwa [map_mul] at this
  obtain ⟨A, B, exists_fourth_roots, hBAEq⟩ := branchSelector hMapIdempotent
  refine exists_compatible_graded_pairing_of_split_proj s0 sq exists_fourth_roots (by rw [hBAEq]; exact E.2.1) (by rw [hBAEq]; exact (scaleFactor5.SpanProjection.squareSlot_map_ofReal hFlag4).killingMatrix2) (fun x => ?_) (by rw [hBAEq]; exact lieCenter hFlag4)
    (by rw [hBAEq]; exact scaleFactor5.SpanProjection.projection_complex_fixes_point hFlag4 scaleFactor5.SpanProjection.basePoint_mem)
  rw [hBAEq]
  refine ⟨fun h => scaleFactor5.SpanProjection.defectIdeal hFlag4 scaleFactor5.SpanProjection.basePoint_mem (neg_ne_zero.2 I_ne_zero) scaleFactor5.SpanProjection.ad_mulVec_mem_localEigenSpace
    (fun w m => m.self_of_nhdsWithin scaleFactor5.SpanProjection.basePoint_mem) x (eventually_mem_nhdsWithin.mono fun z m => by
      simp [show ad D.L ℂ (permutationTags z) *ᵥ x = 0 from h z m]), fun h y hy => ?_⟩
  rw [Datum2.complexAdjoint, ← scaleFactor5.SpanProjection.projection_complex_fixes_point hFlag4 hy, ← (E.2.1 _).2, ← mulVec_mulVec, h, mulVec_zero]

end PureShimura2.matrixSubring2.FinitenessStatement
