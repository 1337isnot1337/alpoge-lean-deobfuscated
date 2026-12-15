/- Reading edition
Uses Galois-twisted matrix representations and their fixed parts to recover period-point
membership and to build type A Cartan frames with nonzero weights in a rational model.
-/

import P.PureShimura.T.ToolkitAndPeriodRepresentations
import P.PureShimura.C.CompatibleLiftComposition
import P.PureShimura.C.CayleyParametrizationOfDomain

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LT.M
open Matrix Complex PureShimura2.Lie PureShimura2.L PureShimura2.Top PureShimura2.Top.U
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n r : ℕ} {L : LieLattice2 n} {J : Vec2 n ℝ} {E : TriBits} {ι : Type} [Fintype ι] [DecidableEq ι] {x y : Vec2 n ℂ}

theorem trace_mul_neg {Q A B : SquareMatrix n ℝ} (h : Q.PosDef) (e : Aᵀ * Q = -(Q * B)) (z : A ≠ 0) : (A * B).trace < 0 := by
  obtain ⟨P, P', -, i, rfl, -⟩ := exists_simultaneous_diagonalization4 h (T := 1) (by simp)
  have i' := mul_eq_one_comm.1 i
  have t : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, i', transpose_one]
  have b : P' * B * P = -(P' * A * P)ᵀ := by
    rw [transpose_mul, transpose_mul, ← mul_one (Aᵀ * _), ← i', ← mul_assoc _ P', mul_assoc Aᵀ, e, neg_mul, mul_neg, neg_neg,
      ← mul_assoc, ← mul_assoc, ← mul_assoc, t, one_mul]
  have m0 : P' * A * P ≠ 0 := fun e => z (by
    rw [← one_mul A, ← mul_one A, ← i, mul_assoc, ← mul_assoc A, ← mul_assoc P', ← mul_assoc P', e, zero_mul, mul_zero])
  rw [← mul_one (A * B), ← mul_one A, ← i, ← mul_assoc _ P P', trace_mul_comm,
    show P' * (A * (P * P') * B * P) = P' * A * P * (P' * B * P) by simp only [mul_assoc], b, mul_neg, trace_neg, neg_lt_zero]
  exact (posSemidef_self_mul_conjTranspose _).trace_nonneg.lt_of_ne' fun e =>
    m0 (trace_mul_conjTranspose_self_eq_zero_iff.1 e)
theorem bilin_reduction (c : ad L ℝ J ^ 3 = -ad L ℝ J) (β : LinearMap.BilinForm ℝ (Vec2 n ℝ)) (s : ∀ u v, β u v = β v u)
    (i : ∀ x u v, β (ad L ℝ x *ᵥ u) v = -β u (ad L ℝ x *ᵥ v)) (p : ∀ u ≠ 0, 0 < -β u (twistMatrix L J *ᵥ u))
    (z : ∀ x, ad L ℝ x = 0 → x = 0) : J ∈ periodPoints2 L := by
  obtain ⟨B, rfl⟩ := toBilin'.surjective β
  simp only [toBilin'_apply'] at s i p
  have a : ∀ x, (ad L ℝ x)ᵀ * B = -(B * ad L ℝ x) := fun x => matrix_ext_of_dot_mul_vec fun u v => by
    rw [← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, i, neg_mulVec, dotProduct_neg, mulVec_mulVec]
  have k : ∀ B : SquareMatrix n ℝ, Bᵀ = B → (ad L ℝ J)ᵀ * B = -(B * ad L ℝ J) → (-(B * twistMatrix L J)).IsHermitian := fun B s a => by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_neg, transpose_mul, s, twistMatrix, two_smul, pow_two]
    simp only [transpose_add, transpose_mul, transpose_one]
    linear_combination (norm := noncomm_ring) a * ad L ℝ J + a * ad L ℝ J - (ad L ℝ J)ᵀ * a - (ad L ℝ J)ᵀ * a
  have q : (-(B * twistMatrix L J)).PosDef := .of_dotProduct_mulVec_pos (k B (matrix_ext_of_dot_mul_vec fun u v => by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, s]) (a J)) fun u d => by
      rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec]; exact p u d
  refine ⟨c, .of_dotProduct_mulVec_pos (k _ killing_matrix_transpose (ad_transpose_killing J)) fun u d => ?_⟩
  rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, killing_eq_trace_ad_mul, neg_pos]
  refine trace_mul_neg (B := ad L ℝ (twistMatrix L J *ᵥ u)) q ?_ (mt (z u) d)
  rw [mul_neg, ← mul_assoc, a, neg_mul, neg_mul, mul_assoc, mul_assoc, isAut_involution c, mulVec_mulVec, involution_mul_self c, one_mulVec]

namespace DegreeCompatible
variable (R : DegreeCompatible L J E ι) (σ : ℂ ≃+* ℂ)
def bracket2 : Vec2 n ℂ →ₗ[ℂ] Matrix ι ι ℂ := Fintype.linearCombination ℂ fun k => (R.ρ (Pi.single k 1)).map σ
theorem digitCombo_eq (x) : R.bracket2 σ x = (R.ρ (σ.symm ∘ x)).map σ := by
  simp only [map_eq_sum_single R.ρ σ (_ ∘ _), Function.comp_apply, RingEquiv.apply_symm_apply]; rfl
theorem twistedRep_bracket (x y) : R.bracket2 σ (ad L ℂ x *ᵥ y) = R.bracket2 σ x * R.bracket2 σ y - R.bracket2 σ y * R.bracket2 σ x := by
  simp only [digitCombo_eq, comp_ad_mulVec, R.lie, Matrix.map_sub _ (map_sub σ), Matrix.map_mul]
theorem eq_zero_of_twisted_reps_vanish (K : GaloisTraceDual E) (z : ∀ t, R.bracket2 (K.s t) x = 0) : x = 0 := R.inj x fun σ => Matrix.ext fun p q => by
  obtain ⟨t, a⟩ := K.cast_val_of_dvd σ.symm
  have : R.bracket2 σ.symm = R.bracket2 (K.s t) := by
    rw [bracket2, bracket2]; congr; ext k p q; exact a _ (R.partitionEntropy k p q)
  exact σ.symm.map_eq_zero_iff.1 (congrFun₂ ((R.digitCombo_eq σ.symm x).symm.trans ((LinearMap.congr_fun this x).trans (z t))) p q)
theorem hermitian_relation (x p q) : R.h p * R.ρ (star x) p q = -star (R.ρ x q p) * R.h q := by
  have := congrFun₂ (R.fiberPerm x) p q
  rw [Matrix.add_apply, mul_diagonal, diagonal_mul, conjTranspose_apply, Matrix.zero_apply] at this
  linear_combination this
theorem twisted_rep_hermitian_relation (cm : IsSpecialPoint E) (u : Vec2 n ℝ) (p q) : σ (R.h p) * R.bracket2 σ (permutationTags u) p q = -star (R.bracket2 σ (permutationTags u) q p) * σ (R.h q) := by
  have a := fun k => congrArg σ (R.hermitian_relation (Pi.single k 1) p q)
  simp only [Pi.star_single, star_one, map_mul, map_neg, (cm.2.2 σ _ (R.partitionEntropy _ _ _)).2] at a
  simp only [bracket2, Fintype.linearCombination_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, star_sum, star_mul',
    Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul, show ∀ k, star (permutationTags u k) = permutationTags u k from congrFun (star_ofReal u)]
  exact Finset.sum_congr rfl fun k _ => by linear_combination permutationTags u k * a k
variable {σ} in
theorem twisted_diagonal {d : ι → ℂ} (a : (2 : ℂ) • (R.ρ (σ.symm ∘ permutationTags J)).map σ = diagonal d) : R.bracket2 σ (permutationTags J) = diagonal (fun p => d p / 2) ∧
    R.ρ (σ.symm ∘ permutationTags J) = diagonal fun p => σ.symm (d p / 2) := by
  have : (R.ρ (σ.symm ∘ permutationTags J)).map σ = diagonal fun p => d p / 2 := by
    rw [← inv_smul_smul₀ (two_ne_zero' ℂ) (Matrix.map _ _), a, ← diagonal_smul]
    exact congrArg _ (funext fun p => (div_eq_inv_mul _ _).symm)
  exact ⟨(R.digitCombo_eq σ _).trans this, by
    rw [← diagonal_map (map_zero σ.symm), ← this]; exact Matrix.ext fun p q => (σ.symm_apply_apply _).symm⟩
theorem projective_height_properties (p) : R.h p ≠ 0 := fun z => by
  obtain ⟨_, _, _, -, a, -⟩ := R.third_joint_of_generation_and_bounds (RingEquiv.refl ℂ)
  simpa [z] using (a p).2
include R in
theorem point2 (cm : IsSpecialPoint E) (z : ∀ x, ad L ℝ x = 0 → x = 0) : J ∈ periodPoints2 L := by
  have := cm.1
  obtain ⟨K⟩ := closureToolkit_nonempty E
  choose a η ε _ b c using fun t => R.third_joint_of_generation_and_bounds (K.s t)
  obtain ⟨T, hT⟩ : ∃ T : Fin K.d → Vec2 n ℝ →ₗ[ℝ] Matrix ι ι ℂ, ∀ t u, T t u = R.bracket2 (K.s t) (permutationTags u) :=
    ⟨fun t => (R.bracket2 (K.s t)).restrictScalars ℝ ∘ₗ ofRealAm.toLinearMap.compLeft _, fun _ _ => rfl⟩
  have l : ∀ t u v, T t (ad L ℝ u *ᵥ v) = T t u * T t v - T t v * T t u := fun t u v => by
    rw [hT, hT, hT, complexify_mulVec2, ← ad_complexify, twistedRep_bracket]
  have j : ∀ t u p q, T t (ad L ℝ J *ᵥ u) p q = I * (ε t p - ε t q) / 2 * T t u p q := fun t u p q => by
    rw [l, hT t J, (R.twisted_diagonal (c t)).1, Matrix.sub_apply, diagonal_mul, mul_diagonal]; ring
  have i : ∀ u, (∀ t, T t u = 0) → u = 0 := fun u k => funext fun l =>
    ofReal_eq_zero.1 (congrFun (R.eq_zero_of_twisted_reps_vanish K fun t => (hT t u).symm.trans (k t)) l)
  have s : ∀ t p, (ε t p : ℂ) ^ 2 = 1 := fun t p => by rcases (b t p).1 with q | q <;> simp [q]
  refine bilin_reduction (ext_iff_mulVec.2 fun u => sub_eq_zero.1 (i _ fun t => Matrix.ext fun p q => ?_))
    (∑ t, ((LinearMap.mul ℝ _).compl₁₂ (T t) (T t)).compr₂ (reLm ∘ₗ traceLinearMap ι ℝ ℂ)) ?_ ?_ (fun u d => ?_) z
  · simp only [pow_three, ← mulVec_mulVec, neg_mulVec, sub_neg_eq_add, map_add, Matrix.add_apply, j, Matrix.zero_apply]
    linear_combination T t u p q * I * ((ε t p - ε t q : ℂ) ^ 3 * I_mul_I - (ε t p - 3 * ε t q : ℂ) * s t p +
      (ε t q - 3 * ε t p : ℂ) * s t q) / 8
  all_goals simp only [LinearMap.sum_apply, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    LinearMap.comp_apply, traceLinearMap_apply, reLm_coe, ← Finset.sum_neg_distrib]
  · exact fun u v => Finset.sum_congr rfl fun t _ => by rw [trace_mul_comm]
  · exact fun w u v => Finset.sum_congr rfl fun t _ => by
      rw [l, l, ← neg_re, sub_mul, mul_sub, trace_sub, trace_sub, neg_sub, mul_assoc, trace_mul_comm, mul_assoc, mul_assoc]
  have k := fun t => neg_trace_mul_nonneg_of_weighted_adjoint (X := T t u) (Y := T t (twistMatrix L J *ᵥ u)) (fun p => (b t p).2) fun p q => by
    have w := R.twisted_rep_hermitian_relation (K.s t) cm u p q
    have v : ∀ p, ((K.s t (R.h p)).re : ℂ) = K.s t (R.h p) := fun p =>
      conj_eq_iff_re.1 ((cm.2.2 _ _ (R.hm p).1).2.symm.trans (congrArg _ (R.hm p).2))
    simp only [twistMatrix, two_smul, pow_two, add_mulVec, one_mulVec, ← mulVec_mulVec, map_add, Matrix.add_apply, j, ofReal_mul, v]
    rw [← hT] at w
    linear_combination η t * ε t q * w + η t * K.s t (R.h p) * T t u p q * (ε t p * (ε t p - ε t q : ℂ) ^ 2 * I_mul_I -
      (ε t p - 2 * ε t q : ℂ) * s t p - ε t p * s t q) / 2
  obtain ⟨t, m⟩ := not_forall.1 (mt (i u) d)
  exact Finset.sum_pos' (fun t _ => (k t).1) ⟨t, Finset.mem_univ t, (k t).2 m⟩

def On2 : Submodule ℂ (Vec2 n ℂ) where
  carrier := {x | ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ E, star a = a → σ a = a) ∨ R.ρ (σ ∘ x) = 0}
  add_mem' {x y} a b σ := (a σ).elim .inl fun u => (b σ).imp_right fun v => by
    rw [show σ ∘ (x + y) = σ ∘ x + σ ∘ y from funext fun _ => map_add σ _ _, map_add, u, v, add_zero]
  zero_mem' σ := .inr (by rw [comp_zero2, map_zero])
  smul_mem' c x a σ := (a σ).imp_right fun u => by rw [comp_smul2, map_smul, u, smul_zero]
variable {R}
theorem ad_mem_fixedPart (a : x ∈ R.On2) (y) : ad L ℂ y *ᵥ x ∈ R.On2 := fun σ => (a σ).imp_right fun u => by
  rw [comp_ad_mulVec, R.lie, u, mul_zero, zero_mul, sub_zero]
theorem star_mem_fixedPart (a : x ∈ R.On2) : star x ∈ R.On2 := fun σ => (a (starRingAut.trans σ)).imp_left fun u b m s =>
  (congrArg σ s).symm.trans (u b m s)
theorem injective_on_fixedPart (cm : IsSpecialPoint E) (a : x ∈ R.On2) (b : y ∈ R.On2) (e : R.ρ x = R.ρ y) : x = y := by
  have k : ∀ (σ : ℂ ≃+* ℂ) w, (∀ a ∈ E, σ a = a) → R.ρ w = 0 → R.ρ (σ ∘ w) = 0 := fun σ w f z => by
    rw [← Matrix.map_zero σ (map_zero σ), ← z, map_eq_sum_single, eq_sum_single]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (Matrix.ext fun p q => (f _ (R.partitionEntropy k p q)).symm)
  have s := fun a m => (cm.2.2 starRingAut a m).1
  rw [← sub_eq_zero, ← map_sub] at e
  refine sub_eq_zero.1 (R.inj _ fun σ => (sub_mem a b σ).elim (fun f => (dichotomy2 s f).elim (fun f => k σ _ f e) fun f => ?_) id)
  refine (congrArg R.ρ (funext fun _ => congrArg σ (star_star _).symm)).trans (k (starRingAut.trans σ) (star (x - y))
    (fun a m => (f _ (s a m)).trans (star_star a)) (Matrix.ext fun p q => mul_left_cancel₀ (R.projective_height_properties p) ?_))
  rw [R.hermitian_relation, e]; simp
theorem galois_trichotomy_fixedPart (cm : IsSpecialPoint E) (a : x ∈ R.On2) (m : ∀ k, x k ∈ E) : σ ∘ x = x ∨ σ ∘ x = star x ∨ R.ρ (σ ∘ x) = 0 :=
  or_assoc.1 ((a σ).imp_left fun f => (dichotomy2 (fun a m => (cm.2.2 starRingAut a m).1) f).imp (fun f => funext fun k => f _ (m k))
    fun f => funext fun k => f _ (m k))
end DegreeCompatible
open PureShimura2.LT.M.DegreeCompatible

theorem ad_mulVec_coord_mem (a : ∀ k, x k ∈ E) (b : ∀ k, y k ∈ E) (i) : (ad L ℂ x *ᵥ y) i ∈ E :=
  show ∑ k, ad L ℂ x i k * y k ∈ E from sum_mem fun l _ => mul_mem (by
    rw [ad, Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (a k) (intCast_mem E _)) (b l)
theorem cartan_A_isCartan : eligible (CartanMatrix.A r) := ⟨fun i => by simp [CartanMatrix.A], fun i j d => by
  simp only [CartanMatrix.A, of_apply, if_neg d]; split_ifs <;> omega, ⟨1, fun _ => one_pos, by simpa using hAPos2⟩, eq_univ_of_cartan_closed⟩
theorem DegreeCompatible.fix_advice (R : DegreeCompatible L J E (Fin (r + 1))) (cm : IsSpecialPoint E) (hRankPos2 : 0 < r)
    (hElemExists : ∀ p q, p ≠ q → ∃ x : Vec2 n ℂ, (∀ k, x k ∈ E) ∧ R.ρ x = single p q 1 ∧ x ∈ R.On2)
    (height_bound_of_growth_and_placement : ∀ W : Submodule ℂ (Vec2 n ℂ), (∀ σ : ℂ ≃+* ℂ, ∀ x ∈ R.On2, σ ∘ x ∈ W) → ∀ x, x ∈ W) :
    ∃ P : RationalSlTwoFrame L J E (CartanMatrix.A r) ⊤, P.IsGaloisCompatible2 ∧ ∀ i, R.ρ (P.e i) = single i.castSucc i.succ 1 ∧ P.e i ∈ R.On2 := by
  choose e e1 e2 hRoot16 using fun i : Fin r => hElemExists _ _ i.castSucc_lt_succ.ne
  choose f f1 f2 hCombined3 using fun i : Fin r => hElemExists _ _ i.castSucc_lt_succ.ne'
  choose a η ε _ b c using R.third_joint_of_generation_and_bounds
  have : ∀ σ (i : Fin r), ∃ m : ℤ, (ε σ i.castSucc - ε σ i.succ : ℂ) = 2 * m := fun σ i => by
    rcases (b σ i.castSucc).1 with u | u <;> rcases (b σ i.succ).1 with v | v <;> rw [u, v]
    exacts [⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨-1, by norm_num⟩, ⟨0, by norm_num⟩]
  choose μ hμ using this
  have h : ∀ i, R.ρ (ad L ℂ (e i) *ᵥ f i) = _ := fun i => by rw [R.lie, e2, f2, simple_commutator_eq_diagonal]
  have s : ∀ i, star (e i) = (-R.h i.castSucc / R.h i.succ) • f i := fun i => injective_on_fixedPart cm (star_mem_fixedPart (hRoot16 i)) (R.On2.smul_mem _ (hCombined3 i))
    (Matrix.ext fun p q => mul_left_cancel₀ (R.projective_height_properties p) (by
      rw [R.hermitian_relation, map_smul, e2, f2, Matrix.smul_apply, single_apply, single_apply, if_congr and_comm rfl rfl]
      split_ifs with d
      · rw [← d.1, ← d.2, smul_eq_mul, mul_one, mul_div_cancel₀ _ (R.projective_height_properties _), star_one, neg_one_mul]
      · simp))
  have z : ∀ {w y}, R.ρ w = 0 → y ∈ R.On2 → ad L ℂ w *ᵥ y = 0 := fun u v =>
    injective_on_fixedPart cm (ad_mem_fixedPart v _) (zero_mem _) (by rw [R.lie, u, mul_zero, zero_mul, sub_zero, map_zero])
  refine ⟨⟨e, f, _, μ, ⟨cartan_A_isCartan, hRankPos2⟩, fun i => ⟨fun q => ?_, fun k => ⟨e1 i k, f1 i k⟩, s i⟩, fun i j => ⟨injective_on_fixedPart cm (ad_mem_fixedPart (hRoot16 i) _)
    (zsmul_mem (hRoot16 i) _) ?_, fun d => injective_on_fixedPart cm (ad_mem_fixedPart (hCombined3 j) _) (zero_mem _) ?_⟩, fun σ i => ?_, fun σ i j =>
    injective_on_fixedPart cm (ad_mem_fixedPart (ad_mem_fixedPart (hCombined3 j) _) _) (zero_mem _) ?_, ⟨⟨fun _ _ _ _ => mem_span_iff_functionals.2 fun _ => trivial, fun _ _ =>
    mem_span_iff_functionals.2 fun _ => trivial⟩, fun W ⟨w, w'⟩ x _ => height_bound_of_growth_and_placement W (fun σ x m => ?_) x⟩, fun W w w' σ i j => ?_⟩, fun σ =>
    or_iff_not_imp_left.2 fun q i j => ⟨z ((hRoot16 i σ).resolve_left q) (hRoot16 j), z ((hRoot16 i σ).resolve_left q) (hCombined3 j)⟩,
    fun i => ⟨e2 i, hRoot16 i⟩⟩
  · simpa [q] using congrFun₂ (e2 i) i.castSucc i.succ
  · rw [monoElt, monoElt, R.lie, h, map_zsmul, e2, diagonal_commutator_single, ← Int.cast_sub, simpleRoot_diff_eq_cartan, Int.cast_smul_eq_zsmul]
  · rw [monoElt, R.lie, e2, f2, single_mul_single_of_ne _ _ _ _ ((Fin.succ_injective _).ne d),
      single_mul_single_of_ne _ _ _ _ ((Fin.castSucc_injective _).ne d.symm), sub_zero, map_zero]
  · have := injective_on_fixedPart cm (ad_mem_fixedPart (hRoot16 i) (σ.symm ∘ permutationTags J)) (R.On2.smul_mem (σ.symm (I * μ σ i)) (hRoot16 i)) (by
      rw [R.lie, (R.twisted_diagonal (c σ)).2, map_smul, e2, diagonal_commutator_single, ← map_sub]
      congr 2; linear_combination I / 2 * hμ σ i)
    simpa only [comp_ad_mulVec, comp_symm_comp, comp_smul2, RingEquiv.apply_symm_apply, monoElt] using congrArg (σ ∘ ·) this
  · rw [monoElt, monoElt, monoElt, R.lie, h, map_zero]
    ext p q
    rw [Matrix.sub_apply, mul_diagonal, diagonal_mul, mul_comm, ← sub_mul, Matrix.zero_apply]
    refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun d => ?_)
    replace d : p ≠ q := fun u => d (by rw [u, sub_self])
    rcases galois_trichotomy_fixedPart σ cm (ad_mem_fixedPart (hCombined3 i) (e i)) (ad_mulVec_coord_mem (e1 i) (f1 i)) with u | u | u
    · rw [u, h, diagonal_apply_ne _ d]
    · exact mul_left_cancel₀ (R.projective_height_properties p) (by rw [u, R.hermitian_relation, h, diagonal_apply_ne _ d.symm, star_zero, neg_zero, zero_mul, mul_zero])
    · rw [u, Matrix.zero_apply]
  · let V : Submodule ℂ (Vec2 n ℂ) := ⟨⟨⟨{x | σ ∘ x ∈ W}, fun u v => (congrArg (· ∈ W) (funext fun _ => map_add σ _ _)).mpr
      (add_mem u v)⟩, (congrArg (· ∈ W) (comp_zero2 σ)).mpr (zero_mem W)⟩, fun c x u => (congrArg (· ∈ W) (comp_smul2 σ x c)).mpr (W.smul_mem _ u)⟩
    obtain ⟨y, u, v⟩ := mem_of_trace_zero_of_root_generators ((V ⊓ R.On2).map R.ρ) (by
      rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
      exact ⟨_, ⟨(congrArg (· ∈ W) (comp_ad_mulVec σ x y)).mpr (w _ u.1 _ v.1), ad_mem_fixedPart v.2 x⟩, R.lie x y⟩) (fun i => ⟨⟨_, ⟨w' σ i, hRoot16 i⟩, e2 i⟩,
      _, ⟨(V.smul_mem_iff (div_ne_zero (neg_ne_zero.2 (R.projective_height_properties _)) (R.projective_height_properties _))).1 ((congrArg (· ∈ V) (s i)).mp
        (w' (starRingAut.trans σ) i)), hCombined3 i⟩, f2 i⟩) (R.tr x)
    exact injective_on_fixedPart cm u.2 m v ▸ u.1
  · rcases galois_trichotomy_fixedPart σ cm (hRoot16 i) (e1 i) with u | u | u
    exacts [u.symm ▸ w _ (w' i).1 _ (w' j).1, (u.trans (s i)).symm ▸ w _ (W.smul_mem _ (w' i).2) _ (w' j).1,
      (congrArg (· ∈ W) (z u (hRoot16 j))).mpr (zero_mem W)]

theorem DegreeCompatible.ofProd (R : DegreeCompatible L J E ι) {κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Nonempty κ]
    (o : τ ≃ ι × κ) : Nonempty (DegreeCompatible L J E τ) := by
  obtain ⟨Φ, a, b, c⟩ := exists_block_embedding (E := E) o
  refine ⟨⟨Φ.toLinearMap ∘ₗ R.ρ, fun j => R.h (o j).1, fun x y => (congrArg Φ (R.lie x y)).trans (by
    rw [map_sub, map_mul, map_mul]; rfl), fun x => (c _).1 (R.tr x), fun k => (c _).2.2.2 (R.partitionEntropy k), fun p => R.hm _, fun x => ?_,
    fun x z => R.inj x fun σ => a _ (z σ), fun σ => ?_⟩⟩
  · have := congrArg Φ (R.fiberPerm x)
    rwa [map_add, map_mul, map_mul, map_zero, b, (c _).2.1] at this
  · obtain ⟨a, η, ε, u, v, w⟩ := R.third_joint_of_generation_and_bounds σ
    have := congrArg Φ w
    rw [map_smul, b, (c _).2.2.1] at this
    exact ⟨a, η, fun j => ε (o j).1, u, fun j => v _, this⟩

theorem DegreeCompatible.unitaryLieAlgebra {D : Datum2} (R : DegreeCompatible D.L D.y₀ E (Fin (r + 1))) (cm : IsSpecialPoint E) (hRankPos2 : 0 < r) (z : D.y₀ ≠ 0) :
    ∃ (D' : Datum2) (α : Matrix (Fin D'.n) (Fin D.n) ℚ), HasCompatibleGaloisLift D D' α 0 ∧ D'.y₀ = realMatrix α *ᵥ D.y₀ ∧ Function.Injective α.mulVec ∧
      ∃ P : RationalSlTwoFrame D'.L D'.y₀ E (CartanMatrix.A r) ⊤, (P.IsGaloisCompatible2 ∧ ∃ σ, P.μ σ ≠ 0) ∧ ∃ R' : DegreeCompatible D'.L D'.y₀ E (Fin (r + 1)),
        R'.h = R.h ∧ (∀ x, R'.ρ (hqMem3 ℂ α *ᵥ x) = R.ρ x) ∧ (∀ N ∈ M.unitaryLieAlgebra E R.h, ∃ x, R'.ρ (padicVal ℂ x) = N) ∧
          ∀ i, R'.ρ (P.e i) = single i.castSucc i.succ 1 ∧ P.e i ∈ R'.On2 := by
  have := cm.1
  obtain ⟨K⟩ := closureToolkit_nonempty E
  obtain ⟨n, L, e, he⟩ := localShiftPoint (M.unitaryLieAlgebra E R.h)
  have v1 : ∀ {n} (k : Fin n), padicVal ℂ (Pi.single k 1) = Pi.single k 1 := fun k => funext fun j => by
    simp [padicVal, Pi.single_apply, apply_ite]
  let g : Vec2 D.n ℚ →ₗ[ℚ] M.unitaryLieAlgebra E R.h := (R.ρ.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℂ).compLeft _).codRestrict
    (M.unitaryLieAlgebra E R.h).toSubmodule fun x => show R.ρ (padicVal ℂ x) ∈ M.unitaryLieAlgebra E R.h from ⟨fun p q => by
      rw [eq_sum_single, Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (SubfieldClass.ratCast_mem E _) (R.partitionEntropy k p q), R.tr _,
      (congrArg (fun w => _ + _ * R.ρ w) (funext fun k => (star_ratCast (x k)).symm)).trans (R.fiberPerm (padicVal ℂ x))⟩
  have g1 : ∀ x, (g x).1 = R.ρ (padicVal ℂ x) := fun _ => rfl
  obtain ⟨α, a⟩ : ∃ α : Matrix (Fin n) (Fin D.n) ℚ, ∀ x, α *ᵥ x = e (g x) :=
    ⟨LinearMap.toMatrix' (e.toLinearMap ∘ₗ g), LinearMap.toMatrix'_mulVec _⟩
  have hEquiv : IsAdjointIntertwiner D.L L α := fun x => ext_iff_mulVec.2 fun y => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, a, a, a, ← he]
    refine congrArg e (Subtype.ext ?_)
    rw [LieSubalgebra.coe_bracket, g1, g1, g1, ← ratCastMatrix_mulVec, ← ad_ratCast_eq_ratCastMatrix_ad, R.lie, Ring.lie_def]
  have k : ∀ x, basisLinearCombination e (hqMem3 ℂ α *ᵥ x) = R.ρ x := fun x => by
    rw [eq_sum_single R.ρ]
    refine (eq_sum_single (basisLinearCombination e ∘ₗ (hqMem3 ℂ α).mulVecLin) x).trans (Finset.sum_congr rfl fun k _ => congrArg _ ?_)
    rw [← v1, LinearMap.comp_apply, mulVecLin_apply, ratCastMatrix_mulVec, a]
    exact (coordMap_ratCast e _).trans (congrArg _ (e.symm_apply_apply _))
  have j : permutationTags (realMatrix α *ᵥ D.y₀) = hqMem3 ℂ α *ᵥ permutationTags D.y₀ := (complexify_mulVec2 _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => ofReal_ratCast _))
  let R' : DegreeCompatible L (realMatrix α *ᵥ D.y₀) E (Fin (r + 1)) := ⟨basisLinearCombination e, R.h, sum_ad_smul_eq_commutator _ fun i j => by
      have := coordMap_ratCast e (e ⁅e.symm (Pi.single i 1), e.symm (Pi.single j 1)⁆)
      rw [e.symm_apply_apply, he, e.apply_symm_apply, e.apply_symm_apply] at this
      exact this.symm.trans ((Fintype.linearCombination_apply _ _ _).trans (Finset.sum_congr rfl fun k _ => by
        rw [Function.comp, ad_single_single, Rat.cast_intCast])),
    fun x => (coordMap_trace_and_adjoint e x).1, fun l p q => by
      rw [basisLinearCombination, Fintype.linearCombination_apply_single, one_smul]; exact (e.symm _).2.1 p q, R.hm, fun x => (coordMap_trace_and_adjoint e x).2,
    eq_zero_of_galois_coordMap_vanish e K, fun σ => by rw [j, signMatrix, k]; exact R.third_joint_of_generation_and_bounds σ⟩
  have s := fun M => exists_galois_coordinates e K cm.2.1 (fun a m => (cm.2.2 starRingAut a m).1) R.hm R.projective_height_properties (M := M)
  have hElemExists : ∀ p q, p ≠ q → ∃ x : Vec2 n ℂ, (∀ k, x k ∈ E) ∧ R'.ρ x = single p q 1 ∧ x ∈ R'.On2 := fun p q d =>
    (s _ (fun a b => by rw [single_apply]; split_ifs; exacts [one_mem _, zero_mem _]) (trace_single_eq_of_ne _ _ _ d)).imp
      fun x h => ⟨h.1, h.2.1, h.2.2.1⟩
  have pt := R'.point2 cm fun x u => funext fun l => ofReal_eq_zero.1 (congrFun (R'.inj (permutationTags x) fun σ => eq_zero_of_commutes_single (R'.tr _) fun p q d => by
    obtain ⟨w, -, b, -⟩ := hElemExists p q d
    rw [← b, ← R'.lie, ← comp_symm_comp σ w, ← comp_ad_mulVec, ad_complexify, u, Matrix.map_zero _ ofReal_zero, zero_mulVec, comp_zero2, map_zero]) l)
  obtain ⟨P, hP⟩ := R'.fix_advice cm hRankPos2 hElemExists fun W w x => by
    rw [pi_eq_sum_univ' x]
    refine sum_mem fun l _ => W.smul_mem _ ((W.smul_mem_iff (two_ne_zero' ℂ)).1 ?_)
    obtain ⟨y, -, -, b, c⟩ := s _ (e.symm (Pi.single l 1)).2.1 (e.symm (Pi.single l 1)).2.2.1
    have := c (e.symm _).2
    rw [Subtype.coe_eta, e.apply_symm_apply] at this
    exact (congrArg (· ∈ W) (this.trans (congrArg _ (v1 l)))).mp (sum_mem fun t _ => w _ _ b)
  have i : Function.Injective α.mulVec := (injective_iff_map_eq_zero α.mulVecLin).2 fun x u =>
    R.eq_zero_of_rep_rat_cast ((g1 x).symm.trans (congrArg _ (e.map_eq_zero_iff.1 ((a x).symm.trans u))))
  refine ⟨⟨n, L, _, pt⟩, α, compatibleLift_of_injective cayley_param_bijection hEquiv i (mem_connectedComponentIn D.mem) pt (mem_connectedComponentIn pt), rfl, i, P,
    ⟨hP.1, exists_weight_coord_ne_zero P pt fun u => z (funext fun l => ofReal_eq_zero.1 (congrFun (R.inj (permutationTags D.y₀) fun σ => ?_) l))⟩, R', rfl, k,
    fun M m => ⟨e ⟨M, m⟩, (coordMap_ratCast e _).trans (congrArg _ (e.symm_apply_apply _))⟩, hP.2⟩
  rw [← k, ← signMatrix, ← j, u, show permutationTags (0 : Vec2 n ℝ) = 0 from funext fun _ => ofReal_zero, comp_zero2, map_zero]

def TypeAFrameExists : Prop := ∀ (D : Datum2) E r A (P : RationalSlTwoFrame D.L D.y₀ E (r := r) A ⊤), IsSpecialPoint E → D.y₀ ≠ 0 → Ab A (Set.range P.μ) →
  ∃ (D' : Datum2) (α : Matrix (Fin D'.n) (Fin D.n) ℚ), HasCompatibleGaloisLift D D' α 0 ∧ D'.y₀ = realMatrix α *ᵥ D.y₀ ∧ Function.Injective α.mulVec ∧
    ∃ r', 2 ≤ r' ∧ ∃ P' : RationalSlTwoFrame D'.L D'.y₀ E (CartanMatrix.A r') ⊤, P'.IsGaloisCompatible2 ∧ ∃ σ, P'.μ σ ≠ 0
theorem trivial_case : TypeAFrameExists := fun D E _ _ P cm z exists_fourth_roots => by
  obtain ⟨s, a, ⟨R⟩⟩ := rep P D.mem cm exists_fourth_roots
  have := a.card_pos
  obtain ⟨R⟩ := R.ofProd (Fintype.equivFinOfCardEq (α := s × Fin 3) (n := s.card * 3 - 1 + 1) (by simp; omega)).symm
  obtain ⟨D', α, b, c, d, P', e, -⟩ := R.unitaryLieAlgebra cm (by omega) z
  exact ⟨D', α, b, c, d, _, by omega, P', e⟩
theorem framework_result_of_typeA : boundedAbelianFrameLift := fun D E r A P cm _ z exists_fourth_roots => by
  obtain ⟨D', α, a, -, -, r', b, P', c, d⟩ := trivial_case D E r A P cm z exists_fourth_roots
  exact ⟨D', α, 0, a, ⟨⟨1, fun _ => r', fun _ => _, fun _ => ⊤, fun _ => P', cm, ⟨iSup_const, fun i j d =>
    (d (Subsingleton.elim i j)).elim⟩, fun _ => ⟨c, hAPos2.1, b, d⟩⟩⟩⟩
end PureShimura2.LT.M
