/- Reading edition
Uses a nondegenerate Killing-type trace matrix to represent derivations as inner ones and
to build sl2 triples, assembling a Jordan decomposition with compatible sl2 data.
-/

import P.PureShimura.N.NilpotentExponentialAndSl2Commutators
import P.PureShimura.C.ChevalleyGroupStructureStatements
import P.PureShimura.S.StructureConstantAdjointAlgebra
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra.evalSup
open Matrix PureShimura2.L
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] [CharZero K]
section
variable (u : (killingMatrix2 L K).det ≠ 0)
include u
theorem rep (φ : Vec2 n K →ₗ[K] K) : ∃ y, ∀ x, x ⬝ᵥ killingMatrix2 L K *ᵥ y = φ x := ⟨(killingMatrix2 L K)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
  rw [mulVec_mulVec, mul_nonsing_inv _ u.isUnit, one_mulVec]
  exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
theorem auxNode {y : Vec2 n K} (h : ∀ x, x ⬝ᵥ killingMatrix2 L K *ᵥ y = 0) : y = 0 :=
  eq_zero_of_mulVec_eq_zero u (funext fun i => by simpa using h (Pi.single i 1))
theorem eq_zero_of_ad_eq_zero2 {y : Vec2 n K} (h : ad L K y = 0) : y = 0 := auxNode u fun x => by rw [killing_eq_trace_ad_mul, h, mul_zero, trace_zero]
theorem tripleUltrafilter {δ : SquareMatrix n K} (d : ∀ x, ad L K (δ *ᵥ x) = δ * ad L K x - ad L K x * δ) : ∃ y, δ = ad L K y := by
  obtain ⟨y, e⟩ := rep u (traceLinearMap _ K K ∘ₗ LinearMap.mulRight K δ ∘ₗ adLinear L K)
  refine ⟨y, ((isUnit_iff_isUnit_det _).2 u.isUnit).mul_left_cancel (matrix_ext_of_dot_mul_vec fun a b => ?_)⟩
  have : _ = (ad L K (ad L K b *ᵥ a) * δ).trace := e (ad L K b *ᵥ a)
  rw [killing_eq_trace_ad_mul, ad_bracket_eq_commutator] at this
  rw [← mulVec_mulVec, ← mulVec_mulVec, killing_eq_trace_ad_mul, killing_eq_trace_ad_mul, d, ad_bracket_eq_commutator]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L K a) _ (ad L K b)] at this ⊢
  exact this.symm
theorem exists_ad_sq_preimage_of_nilpotent {e : Vec2 n K} (h : IsNilpotent (ad L K e)) : ∃ z, (ad L K e * ad L K e) *ᵥ z = e := by
  by_contra f
  obtain ⟨φ, p, q⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := LinearMap.range (ad L K e * ad L K e).mulVecLin) f inferInstance
  obtain ⟨y, hy⟩ := rep u φ
  have z : ad L K e *ᵥ ad L K e *ᵥ y = 0 := auxNode u fun x => by
    have : φ ((ad L K e * ad L K e) *ᵥ x) = 0 := (Submodule.eq_bot_iff _).1 q _ ⟨_, ⟨x, rfl⟩, rfl⟩
    rwa [← hy, ← mulVec_mulVec, killing_ad_mulVec_left, killing_ad_mulVec_left, neg_neg] at this
  refine p ?_
  rw [← hy, killing_eq_trace_ad_mul, trace_mul_comm]
  exact (isNilpotent_trace_of_isNilpotent (isNilpotent_mul_of_commutator K (Y := ad L K (ad L K e *ᵥ y)) h (by rw [ad_bracket_eq_commutator, add_sub_cancel])
    (sub_eq_zero.1 (by rw [← ad_bracket_eq_commutator, z, ad_zero])))).eq_zero
end
theorem exists_sl2_triple (u : (killingMatrix2 L K).det ≠ 0) {e : Vec2 n K} (h : IsNilpotent (ad L K e)) {s : SquareMatrix n K} (hs : harm L s)
    (hSignSq : Module.End.IsSemisimple (toLin' s)) (isFormula_set_eq : s *ᵥ e = e) : ∃ h f, s *ᵥ f = f ∧ ad L K e *ᵥ f = h ∧ ad L K h *ᵥ e = (2 : K) • e ∧
      ad L K h *ᵥ f = -((2 : K) • f) := by
  have c : ∀ v, s *ᵥ ad L K e *ᵥ v = ad L K e *ᵥ s *ᵥ v := fun v => by rw [hs.monoElt, isFormula_set_eq]
  obtain ⟨z, hSqEq, hFixed⟩ : ∃ z, ad L K e *ᵥ ad L K e *ᵥ z = -((2 : K) • e) ∧ s *ᵥ z = z := by
    obtain ⟨z, hz⟩ := exists_ad_sq_preimage_of_nilpotent u h
    have m : ∀ v, toLin' (ad L K e * ad L K e) v = ad L K e *ᵥ ad L K e *ᵥ v := fun v => by rw [toLin'_apply, mulVec_mulVec]
    obtain ⟨q, hSubspace, hQ2, hQ3⟩ := exists_invariant_complement_of_kernel hSignSq (toLin' (ad L K e * ad L K e)) fun v f => by
      rw [m] at f ⊢; rw [toLin'_apply, ← c, ← c, f, mulVec_zero]
    obtain ⟨w, a, b⟩ := hQ3 (-((2 : K) • z))
    rw [m, map_neg, map_smul, toLin'_apply, hz] at b
    exact ⟨w, b, sub_eq_zero.1 (hQ2 _ (sub_mem (hSubspace w a) a) (by
      rw [map_sub, m, m, ← c, ← c, b, mulVec_neg, mulVec_smul, isFormula_set_eq, sub_self]))⟩
  obtain ⟨t, ht⟩ : ∃ t, ad L K e *ᵥ z = t := ⟨_, rfl⟩
  have st : s *ᵥ t = t := by rw [← ht, c, hFixed]
  have r1 : ad L K e * ad L K z = ad L K z * ad L K e + ad L K t := by rw [← ht, ad_bracket_eq_commutator, add_sub_cancel]
  rw [ht] at hSqEq
  have r2 : ad L K e * ad L K t = ad L K t * ad L K e - (2 : K) • ad L K e := by
    rw [← ad_smul, sub_eq_add_neg, ← ad_neg, ← hSqEq, ad_bracket_eq_commutator, add_sub_cancel]
  have hCommRel : ∀ v, ad L K e *ᵥ (ad L K t *ᵥ v + (2 : K) • v) = ad L K t *ᵥ ad L K e *ᵥ v := fun v => by
    rw [mulVec_add, mulVec_mulVec, r2, sub_mulVec, smul_mulVec, mulVec_smul, sub_add_cancel, mulVec_mulVec]
  have inj : ∀ v, ad L K e *ᵥ v = 0 → ad L K t *ᵥ v + (2 : K) • v = 0 → v = 0 := fun v a b => by
    have : ∀ i : ℕ, ∃ w, ad L K e ^ i *ᵥ w = v := fun i => by
      induction i with
      | zero => exact ⟨v, by simp⟩
      | succ i ih =>
        obtain ⟨w, hw⟩ := ih
        have := congrArg (· *ᵥ w) (pow_succ_mul_commutator_formula r1 r2 i)
        have a' : ad L K e ^ (i + 1) *ᵥ w = 0 := by rw [pow_succ', ← mulVec_mulVec, hw, a]
        simp only [sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, a', hw, mulVec_zero, eq_neg_of_add_eq_zero_left b] at this
        have p : (i + 1 : K) ≠ 0 := by exact_mod_cast i.succ_ne_zero
        have p' : (i + 2 : K) ≠ 0 := by exact_mod_cast (i + 1).succ_ne_zero
        refine ⟨(-((i + 1) * (i + 2) : K)⁻¹) • ad L K z *ᵥ w, ?_⟩
        rw [mulVec_smul, this]
        match_scalars; field_simp; ring
    obtain ⟨k, hk⟩ := h
    obtain ⟨w, hw⟩ := this k
    rw [← hw, hk, zero_mulVec]
  obtain ⟨⟨y, hAd2⟩, y2⟩ := (LinearMap.injective_iff_surjective (f := ((ad L K t).mulVecLin + (2 : K) • LinearMap.id).restrict
    (p := LinearMap.ker (ad L K e).mulVecLin) (q := LinearMap.ker (ad L K e).mulVecLin) fun v a =>
      show ad L K e *ᵥ (ad L K t *ᵥ v + (2 : K) • v) = 0 by rw [hCommRel, show ad L K e *ᵥ v = 0 from a, mulVec_zero])).1
    ((injective_iff_map_eq_zero _).2 fun v a => Subtype.ext (inj v.1 v.2 (congrArg Subtype.val a)))
    ⟨ad L K t *ᵥ z + (2 : K) • z, show ad L K e *ᵥ _ = 0 by rw [hCommRel, ht, ad_mulVec_self]⟩
  have hAd2 : ad L K e *ᵥ y = 0 := hAd2
  have y2 : ad L K t *ᵥ y + (2 : K) • y = ad L K t *ᵥ z + (2 : K) • z := congrArg Subtype.val y2
  have f1 : ad L K e *ᵥ (z - y) = t := by rw [mulVec_sub, hAd2, ht, sub_zero]
  have f2 : ad L K t *ᵥ (z - y) = -((2 : K) • (z - y)) := by rw [mulVec_sub]; linear_combination (norm := module) -y2
  refine ⟨t, z - y, sub_eq_zero.1 (inj _ ?_ ?_), f1, by rw [ad_mul_vec_antisymm, hSqEq, neg_neg], f2⟩
  · rw [mulVec_sub, ← c, f1, st, sub_self]
  · have := hs.monoElt t (z - y)
    rw [st, f2, mulVec_neg, mulVec_smul] at this
    rw [mulVec_sub, ← this, f2]; module
abbrev LinearAdMaps (n : ℕ) (K : Type) [Field K] := Vec2 n K →ₗ[K] SquareMatrix n K
def mulLeftLin : SquareMatrix n K →ₗ[K] Module.End K (LinearAdMaps n K) := LinearMap.mk₂ K (fun A β => LinearMap.mulLeft K A ∘ₗ β)
  (fun _ _ _ => LinearMap.ext fun _ => add_mul _ _ _) (fun _ _ _ => LinearMap.ext fun _ => smul_mul_assoc _ _ _)
  (fun _ _ _ => LinearMap.ext fun _ => mul_add _ _ _) fun _ _ _ => LinearMap.comp_smul _ _ _
def rightMulAction2 : SquareMatrix n K →ₗ[K] Module.End K (LinearAdMaps n K) := LinearMap.mk₂ K (fun A β => LinearMap.mulRight K A ∘ₗ β)
  (fun _ _ _ => LinearMap.ext fun _ => mul_add _ _ _) (fun _ _ _ => LinearMap.ext fun _ => mul_smul_comm _ _ _)
  (fun _ _ _ => LinearMap.ext fun _ => add_mul _ _ _) fun _ _ _ => LinearMap.comp_smul _ _ _
def hP5 : SquareMatrix n K →ₗ[K] Module.End K (LinearAdMaps n K) := LinearMap.mk₂ K (fun A β => β ∘ₗ toLin' A)
  (fun _ _ _ => by rw [map_add, LinearMap.comp_add]) (fun _ _ _ => by rw [map_smul, LinearMap.comp_smul])
  (fun _ _ _ => rfl) fun _ _ _ => rfl
theorem leftMulOp_apply (A : SquareMatrix n K) (β x) : mulLeftLin A β x = A * β x := rfl
theorem rightMulOp_apply (A : SquareMatrix n K) (β x) : rightMulAction2 A β x = β x * A := rfl
theorem precompOp_apply (A : SquareMatrix n K) (β x) : hP5 A β x = β (A *ᵥ x) := congrArg β (toLin'_apply A x)
theorem ext5 {a b : Module.End K (LinearAdMaps n K)} (h : ∀ β x, a β x = b β x) : a = b := LinearMap.ext fun β => LinearMap.ext (h β)
theorem isAction_right : cayleyMatrix (mulLeftLin (n := n) (K := K)) := ⟨ext5 fun _ _ => by rw [leftMulOp_apply, one_mul]; rfl, fun _ => ext5 fun _ _ => by
  simp only [Module.End.mul_apply, leftMulOp_apply, mul_assoc]⟩
theorem lin_spec : cayleyMatrix (rightMulAction2 (n := n) (K := K)) := ⟨ext5 fun _ _ => by rw [rightMulOp_apply, mul_one]; rfl, fun c => ext5 fun _ _ => by
  rw [c.eq]; simp only [Module.End.mul_apply, rightMulOp_apply, mul_assoc]⟩
theorem isAction_left : cayleyMatrix (hP5 (n := n) (K := K)) := ⟨ext5 fun _ _ => by rw [precompOp_apply, one_mulVec]; rfl, fun c => ext5 fun _ _ => by
  rw [c.eq]; simp only [Module.End.mul_apply, precompOp_apply, mulVec_mulVec]⟩
theorem commute_leftMul_precomp (a b : SquareMatrix n K) : Commute (mulLeftLin a) (hP5 b) :=
  show mulLeftLin a * hP5 b = hP5 b * mulLeftLin a from ext5 fun _ _ => by simp only [Module.End.mul_apply, leftMulOp_apply, precompOp_apply]
theorem commute_leftMul_rightMul (a b : SquareMatrix n K) : Commute (mulLeftLin a) (rightMulAction2 b) :=
  show mulLeftLin a * rightMulAction2 b = rightMulAction2 b * mulLeftLin a from ext5 fun _ _ => by simp only [Module.End.mul_apply, leftMulOp_apply, rightMulOp_apply, mul_assoc]
theorem hCompatSymm (a b : SquareMatrix n K) : Commute (hP5 a) (rightMulAction2 b) :=
  show hP5 a * rightMulAction2 b = rightMulAction2 b * hP5 a from ext5 fun _ _ => by simp only [Module.End.mul_apply, rightMulOp_apply, precompOp_apply]
theorem exists_jordan_decomposition {g : SquareMatrix n K} (hg : Lie.isAutomorphismMatrix L g) : ∃ s N : SquareMatrix n K, Lie.isAutomorphismMatrix L s ∧ Module.End.IsSemisimple (toLin' s) ∧
    s ∈ Algebra.adjoin K {g} ∧ IsNilpotent N ∧ g = s * IsNilpotent.exp N ∧ Commute s N ∧
      ∀ x, ad L K (N *ᵥ x) = N * ad L K x - ad L K x * N := by
  obtain ⟨m, m1, s, s1, hNilp, s2, e⟩ := Module.End.exists_isNilpotent_isSemisimple (f := toLinAlgEquiv' g)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m1 s1
  have k : ∀ a ∈ (Polynomial.aeval (R := K) (toLinAlgEquiv' g)).range, ∃ b ∈ Algebra.adjoin K {g}, toLinAlgEquiv' b = a := by
    rintro _ ⟨p, rfl⟩; exact ⟨_, Polynomial.aeval_mem_adjoin_singleton K g, (Polynomial.aeval_algHom_apply _ g p).symm⟩
  obtain ⟨m, hmMem, rfl⟩ := k m m1
  obtain ⟨s, hsMem, rfl⟩ := k s s1
  rw [← map_add, EmbeddingLike.apply_eq_iff_eq] at e
  obtain ⟨j, hj⟩ := hNilp
  rw [← map_pow, EmbeddingLike.map_eq_zero_iff] at hj
  have c0 := Algebra.commute_of_mem_adjoin_self hmMem
  have c1 := Algebra.commute_of_mem_adjoin_singleton_of_commute hsMem c0.symm
  have us : IsUnit s := by
    convert IsNilpotent.isUnit_add_left_of_commute (IsNilpotent.neg ⟨j, hj⟩) hg.1 c0.symm.neg_left using 1
    rw [e]; abel
  obtain ⟨s, rfl⟩ := us
  obtain ⟨N, n1, hN2, hN3⟩ := exists_nilpotent_log_of_one_add j (s⁻¹.1 * m) (by rw [c1.units_inv_right.symm.mul_pow, pow_succ m, hj, zero_mul, mul_zero])
  have e1 : g = s * IsNilpotent.exp N := by rw [hN2, mul_add, mul_one, Units.mul_inv_cancel_left, e, add_comm]
  have c2 := hN3 s ((Commute.refl s.1).units_inv_right.mul_right c1.symm)
  obtain ⟨p, q⟩ := jordan_components_eq (isAction_right (n := n) (K := K)) isAction_left lin_spec
    commute_leftMul_precomp
    commute_leftMul_rightMul
    hCompatSymm s.inv_mul s.mul_inv c2 n1 s2.minpoly_squarefree
    (toLinAlgEquiv'.injective (by rw [← Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero])) (β := adLinear L K)
    (LinearMap.ext fun x => by rw [← e1, Module.End.mul_apply, leftMulOp_apply, precompOp_apply, rightMulOp_apply]; exact hg.2 x)
  refine ⟨s, N, ⟨s.isUnit, fun x => ?_⟩, s2, hsMem, n1, e1, c2, fun x => eq_sub_of_add_eq ?_⟩
  · have := LinearMap.congr_fun p x
    rwa [Module.End.mul_apply, leftMulOp_apply, precompOp_apply, rightMulOp_apply] at this
  · have := (LinearMap.congr_fun q x).symm
    rwa [LinearMap.add_apply, LinearMap.add_apply, leftMulOp_apply, precompOp_apply, rightMulOp_apply] at this

theorem jordan_sl2_decomposition : JordanSl2Decomposition := fun n L K _ _ u g hg => by
  have e : ∀ (S : Type) [CommRing S], (killingMatrix2 L S).det = ((killingMatrix2 L ℤ).det : ℤ) := fun S _ => (Int.cast_det (killingMatrix2 L ℤ)).symm
  have u : (killingMatrix2 L K).det ≠ 0 := by rw [e] at u ⊢; exact Int.cast_ne_zero.2 (Int.cast_ne_zero.1 u)
  obtain ⟨s, N, a1, a2, a3, hIterate4, hIterate5, hAck6, a7⟩ := exists_jordan_decomposition hg
  obtain ⟨y, rfl⟩ := tripleUltrafilter u a7
  have hFix : s *ᵥ y = y := sub_eq_zero.1 (eq_zero_of_ad_eq_zero2 u (by rw [ad_sub, sub_eq_zero]; exact a1.1.mul_right_cancel ((a1.2 y).symm.trans hAck6)))
  obtain ⟨h, f, r⟩ := exists_sl2_triple u hIterate4 a1.2 a2 hFix
  exact ⟨s, y, h, f, a1, a2, a3, hIterate4, hIterate5, hFix, r⟩

end PureShimura2.FiniteGrowthAlgebra.evalSup
