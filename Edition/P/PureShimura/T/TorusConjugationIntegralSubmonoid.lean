/- Reading edition
Defines the submonoid of integral group elements whose conjugate by a torus power of a
uniformizer stays integral, proves closure, inverse and containment lemmas, and derives
factorization consequences from Cartan and Iwahori statements.
-/

import P.PureShimura.W.WeylTransportAndBruhatResidueSplitting
import P.PureShimura.F.FrobeniusAndCartanCoreStatements
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R]
open SecondAuxIndex (WittMultiIndex IntLatticeAut AdmissibleRing IsRegularCoweight)
open PadicFrobeniusLift (isPrimrecApproximation InDoubleCoset)
variable {ν μ : Fin l → ℤ} {Λ : AuxVar2 l} {g g' : SquareMatrix n R} {A : Subring R} {ϖ : Rˣ}

theorem torusElt_neg_mul (ν) (ϖ : Rˣ) : H.scale2 (-ν) ϖ * H.scale2 ν ϖ = 1 := mul_eq_one_comm.1 (SecondAuxIndex.tensorPow_mul_neg ν ϖ)
theorem isConjIntegral_iff : isPrimrecApproximation H Λ A ϖ ν g ↔ g ∈ G H Λ A ∧ ∃ y ∈ G H Λ A, g * H.scale2 ν ϖ = H.scale2 ν ϖ * y := and_congr_right fun _ =>
  ⟨fun h => ⟨_, h, by rw [← mul_assoc, ← mul_assoc, SecondAuxIndex.tensorPow_mul_neg, one_mul]⟩, fun ⟨y, a, b⟩ => by rwa [mul_assoc, b, ← mul_assoc, torusElt_neg_mul, one_mul]⟩
variable (H Λ A ϖ ν) in
def stabilizerMonoid : Submonoid (SquareMatrix n R) where
  carrier := {g | isPrimrecApproximation H Λ A ϖ ν g}
  one_mem' := isConjIntegral_iff.2 ⟨one_mem _, 1, one_mem _, by simp⟩
  mul_mem' := fun a b => let ⟨a1, _, a2, a3⟩ := isConjIntegral_iff.1 a; let ⟨b1, _, b2, first_index_card_le_two_pow_T⟩ := isConjIntegral_iff.1 b
    isConjIntegral_iff.2 ⟨mul_mem a1 b1, _, mul_mem a2 b2, by rw [mul_assoc, first_index_card_le_two_pow_T, ← mul_assoc, a3, mul_assoc]⟩
theorem rootElt_mem_conjIntegral {i} (hi : H.wt i ≠ 0) (h : H.wt i ∈ Λ) {a : R} (ha : a ∈ A) (hb : (ϖ ^ (-(H.wt i ⬝ᵥ ν)) : Rˣ) * a ∈ A) :
    x H i a ∈ stabilizerMonoid H ν Λ A ϖ := ⟨rootElt_mem_G hi h ha, by rw [torusElt_mul_rootElt, mul_assoc, torusElt_neg_mul, mul_one, dotProduct_neg]; exact rootElt_mem_G hi h hb⟩
theorem G_kernel_le_conjIntegral : G H (hPrimeCase Λ ν) A ≤ stabilizerMonoid H ν Λ A ϖ := fun _ h =>
  isConjIntegral_iff.2 ⟨G_mono inf_le_left h, _, G_mono inf_le_left h, SecondAuxIndex.commute_torusElt_of_orthogonal h (fun _ a => a.2) ϖ⟩
theorem upper_le_conjIntegral (h : ϖ.1 ∈ A) {ρ} (r : ∀ a, 0 < H.wt a ⬝ᵥ ρ → 0 ≤ H.wt a ⬝ᵥ -ν) : Upper H Λ A ρ ≤ stabilizerMonoid H ν Λ A ϖ :=
  unipotentSubmonoid_le fun i a b _ c => rootElt_mem_conjIntegral a b.1 c (mul_mem (SecondAuxIndex.uniformizer_zpow_mem h (dotProduct_neg (H.wt i) ν ▸ r i b.2)) c)
theorem TaggedIndex.conjIntegral_exists_inv (γ : TaggedIndex H R) (h : g ∈ stabilizerMonoid H ν Λ A ϖ) : ∃ g' ∈ stabilizerMonoid H ν Λ A ϖ, g * g' = 1 ∧ g' * g = 1 := by
  obtain ⟨a1, y, a2, a3⟩ := isConjIntegral_iff.1 h
  obtain ⟨g', b1, b2, first_index_card_le_two_pow_T⟩ := γ.G_le_units a1
  obtain ⟨y', c1, c2, -⟩ := γ.G_le_units a2
  exact ⟨g', isConjIntegral_iff.2 ⟨b1, y', c1, by rw [← mul_one (g' * _), ← c2, mul_assoc, ← mul_assoc _ y, ← a3, mul_assoc, ← mul_assoc, first_index_card_le_two_pow_T, one_mul]⟩, b2, first_index_card_le_two_pow_T⟩
theorem IsGoodRing.mul_le_scaled_pow_add_comm [IsLocalRing A] (γ : IsGoodRing H A) (δ : AdmissibleRing H A) (h : ϖ.1 ∈ A) (hm : ∀ a ∈ IsLocalRing.maximalIdeal A, ϖ⁻¹.1 * a.1 ∈ A)
    (m : ∀ i, H.wt i ⬝ᵥ μ ≤ 1) (ν) (hg : InDoubleCoset H Λ A ϖ μ g) :
    ∃ μ', HasBoundedDuplicationModel H Λ μ μ' ∧ ∃ k ∈ stabilizerMonoid H ν Λ A ϖ, ∃ k' ∈ G H Λ A, g = k * H.scale2 μ' ϖ * k' := by
  obtain ⟨_, hK6, k', k2, rfl⟩ := hg
  obtain ⟨k, k1_2, rfl⟩ := SecondAuxIndex.group_le_map γ.two hK6
  obtain ⟨ρ, r1, r2, -⟩ := γ.standard_statement.refine (-ν)
  obtain ⟨η, e1, e2, -⟩ := γ.standard_statement.refine (-μ)
  obtain ⟨u, u1, s, ⟨s1, w, s2, mulVec_eq_zero_of_det_ne_zero⟩, y, theta_mem_projective_cone, v, v1, y2, rfl⟩ := γ.exists_bruhat_residue_decomposition δ (fun a b _ => r1 a b) (fun a b _ => e1 a b) k1_2
  obtain ⟨μ', hμ⟩ := SecondAuxIndex.exists_dual_of_addEquiv w μ
  obtain ⟨-, z, hTraceBounds, hTopGram⟩ := isConjIntegral_iff.1 (mul_mem (Submonoid.mem_comap.1 (γ.nsmul_eq_zero_of_mem_kernel δ (IsLocalRing.residue A) (M := (stabilizerMonoid H μ Λ A ϖ).comap A.subtype.mapMatrix)
    (fun i a b c d => Submonoid.mem_comap.2 (mapMatrix_root A.subtype γ.two i c ▸ rootElt_mem_conjIntegral a b c.2 (by
      have := mul_mem (SecondAuxIndex.uniformizer_zpow_mem h (sub_nonneg.2 (m i))) (hm c ((IsLocalRing.residue_eq_zero_iff c).1 d))
      rwa [← mul_assoc, ← Units.val_mul, ← _root_.zpow_sub_one, sub_sub_cancel_left] at this)))
    (fun t a _ => G_kernel_le_conjIntegral (SecondAuxIndex.map_mem_G2 γ.two (T_le_G a))) theta_mem_projective_cone y2)) (upper_le_conjIntegral h e2 (SecondAuxIndex.upper_subtype_map_mem γ.two v1)))
  refine ⟨μ', ⟨_, mulVec_eq_zero_of_det_ne_zero, hμ⟩, _, upper_le_conjIntegral h r2 (SecondAuxIndex.upper_subtype_map_mem γ.two u1), _, mul_mem (mul_mem (SecondAuxIndex.map_mem_G2 γ.two s1) hTraceBounds) k2, ?_⟩
  rw [mul_assoc (u * s), map_mul, map_mul, map_mul, mul_assoc (_ * A.subtype.mapMatrix s), hTopGram, ← mul_assoc, mul_assoc _ _ (H.scale2 μ ϖ),
    (monomial_map A.subtype s2).scale2 hμ]
  simp only [mul_assoc]

theorem withinBounds.le {c c' : ℕ} (h : withinBounds c' A) (e : c ≤ c') : withinBounds c A := by
  obtain ⟨b, h1, h2⟩ := h
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial e
  exact ⟨b * d, mul_mem h1 (natCast_mem A d), by rw [← h2, hd]; push_cast; ring⟩
theorem rank_factorization_of_cartan (isActiveSlot : orbitTransitivityUpToScale) : PadicFrobeniusLift.CartanDoubleCosetRefinement := fun n l H σ => by
  obtain ⟨c, c0, h1⟩ := σ.std_properties
  obtain ⟨c', -, h2⟩ := isActiveSlot n l H σ
  refine ⟨c + c', by omega, fun Λ F _ O ϖ hVarpi ok μ ν b m hWidthBound hNuBound => ?_⟩
  obtain ⟨γ, δ⟩ := h1 _ le_self_add _ ok.scaleParameter
  have γ' := γ.map O.toSubring.subtype
  have u : ∀ {ν ν'}, InDoubleCoset H Λ O.toSubring ϖ ν (H.scale2 ν' ϖ) → HasBoundedDuplicationModel H Λ ν ν' := fun {ν ν'} h => by
    have k : ∀ {ν g}, InDoubleCoset H Λ O.toSubring ϖ ν g → ∃ η, HasBoundedDuplicationModel H Λ η ν ∧ (∀ i, H.wt i ∈ Λ → 0 ≤ H.wt i → 0 ≤ H.wt i ⬝ᵥ η) ∧
        InDoubleCoset H Λ O.toSubring ϖ η g := by
      rintro ν _ ⟨k, k1_2, k', k2, rfl⟩
      obtain ⟨η, a, d⟩ := σ.hermitianDomain2 Λ 1 ν
      obtain ⟨s, s1, s2⟩ := γ.exists_weyl_rep_conj_torusElt a
      obtain ⟨s', mulVec_eq_zero_of_det_ne_zero, hMapEq54, -⟩ := γ'.G_le_units s1
      exact ⟨η, a, fun i p q => (em (H.wt i = 0)).elim (fun z => by simp [z]) fun z => d _ ⟨⟨i, rfl⟩, p, SecondAuxIndex.dotProduct_one_pos q z⟩, _, mul_mem k1_2 s1, _,
        mul_mem mulVec_eq_zero_of_det_ne_zero k2, by rw [mul_assoc k s, s2]; simp only [mul_assoc, ← mul_assoc s, hMapEq54, one_mul]⟩
    obtain ⟨η, a, p⟩ := k h
    obtain ⟨η', a', p'⟩ := k (ν := ν') ⟨1, one_mem _, 1, one_mem _, (by simp : H.scale2 ν' ϖ = _)⟩
    obtain rfl := (h2 Λ F O ϖ hVarpi (ok.le le_add_self) _ (T_le_G (SecondAuxIndex.torusElt_mem_torus2 ν' ϖ))).unique p p'
    exact a.symm.trans a'
  obtain ⟨-, h, hm⟩ := hVarpi
  have : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  have m1 := fun i => (abs_le.1 (m i)).2
  have nb := fun ν g => γ.mul_le_scaled_pow_add_comm (Λ := Λ) (g := g) δ h (fun a p => by
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.1 (hm.le p)
    exact (Units.inv_mul_cancel_left ϖ z.1).symm ▸ z.2) m1 ν
  obtain ⟨μ', a1, k, a2, y, a3, hYSpec⟩ := nb (-ν) _ hNuBound
  have hK6 : H.scale2 ν ϖ * k * H.scale2 (-ν) ϖ ∈ stabilizerMonoid H ν Λ O.toSubring ϖ :=
    isConjIntegral_iff.2 ⟨by simpa only [neg_neg] using a2.2, k, a2.1, by rw [mul_assoc, torusElt_neg_mul, mul_one]⟩
  obtain ⟨r, r1, r2, hRSpec⟩ := γ'.conjIntegral_exists_inv hK6
  have hRbEq : r * b * H.scale2 ν ϖ = H.scale2 (ν + μ') ϖ * y := by
    rw [← tensorPow_add, ← one_mul (_ * y), ← hRSpec, mul_assoc r, mul_assoc r, mul_assoc (_ * k), ← mul_assoc (H.scale2 (-ν) ϖ), ← mul_assoc (H.scale2 (-ν) ϖ),
      torusElt_neg_mul, one_mul, mul_assoc _ k, ← mul_assoc k, ← hYSpec, ← mul_assoc (H.scale2 ν ϖ), ← mul_assoc (H.scale2 ν ϖ), SecondAuxIndex.tensorPow_mul_neg, one_mul]
  obtain ⟨μ'', b1, t, b2, z, first_index_card_le_two_pow_T, hDegBound27⟩ := nb (ν + μ') (r * b) (by
    obtain ⟨k, k1_2, k', k2, rfl⟩ := hWidthBound
    exact ⟨_, mul_mem r1.1 k1_2, k', k2, by simp only [mul_assoc]⟩)
  have q : ∀ {η t z}, t ∈ stabilizerMonoid H (ν + μ') Λ O.toSubring ϖ → r * b = t * H.scale2 η ϖ * z →
      ∃ y ∈ G H Λ O.toSubring, z * H.scale2 ν ϖ = H.scale2 (ν + μ' - η) ϖ * y := fun {η t z} p e => by
    obtain ⟨t', t1, -, t2⟩ := γ'.conjIntegral_exists_inv p
    obtain ⟨-, y', theta_mem_projective_cone, y2⟩ := isConjIntegral_iff.1 t1
    refine ⟨_, mul_mem theta_mem_projective_cone a3, ?_⟩
    rw [sub_eq_neg_add, ← tensorPow_add, mul_assoc, ← mul_assoc _ y', ← y2, mul_assoc t', ← hRbEq, e]
    simp only [← mul_assoc t', ← mul_assoc (H.scale2 (-η) ϖ), t2, torusElt_neg_mul, one_mul]
  obtain ⟨y', theta_mem_projective_cone, y2⟩ := q b2 hDegBound27
  obtain ⟨y'', hY2Spec, hY2Mem, -⟩ := γ'.G_le_units theta_mem_projective_cone
  obtain ⟨s, s1, s2⟩ := γ.exists_weyl_rep_conj_torusElt (σ.weylConjugate_restrict (Λ := Λ) (ν := ν + μ') (σ.weight_pairing_transfer (p := (· ≤ 1)) a1.symm m1) (σ.weight_pairing_transfer (p := (· ≤ 1)) b1.symm m1)
    ((add_sub_cancel_right ν μ').symm ▸ u ⟨z, first_index_card_le_two_pow_T, y'', hY2Spec, by rw [y2, mul_assoc, hY2Mem, mul_one]⟩))
  obtain ⟨s', mulVec_eq_zero_of_det_ne_zero, hMapEq54, -⟩ := γ'.G_le_units (G_mono inf_le_left s1)
  have hRbFactor : r * b = t * s * H.scale2 μ' ϖ * (s' * z) := by rw [hDegBound27, mul_assoc t s, s2]; simp only [mul_assoc, ← mul_assoc s, hMapEq54, one_mul]
  have hProdMem := mul_mem b2 (G_kernel_le_conjIntegral s1)
  exact ⟨μ', _, _, _, γ.exists_weyl_rep_conj_torusElt a1, hK6, hProdMem, isConjIntegral_iff.2 ⟨mul_mem mulVec_eq_zero_of_det_ne_zero first_index_card_le_two_pow_T, by simpa only [add_sub_cancel_right] using q hProdMem hRbFactor⟩, by
    rw [mul_assoc _ (t * s), mul_assoc, ← hRbFactor, ← mul_assoc, r2, one_mul]⟩

open Polynomial in
theorem polynomial_lift_of_factorization (rank_four_ingredient_bound : IwahoriFactorization) : PadicFrobeniusLift.PolynomialDeformationToTorus := fun n l H σ => by
  obtain ⟨c, c0, h1⟩ := σ.std_properties
  obtain ⟨c', -, h2⟩ := rank_four_ingredient_bound n l H σ
  refine ⟨c + 2 * c', by omega, fun Λ F _ O ϖ h ok ν k kl => ?_⟩
  have γ := (h1 _ le_self_add _ ok.unit').1
  have t2 := (γ.map (C : F →+* F[X])).two
  obtain ⟨s, s1, s2, t, t1, rfl⟩ := h2 Λ F O ϖ h (ok.le (by omega)) ν k kl.1 kl.2
  clear kl
  have cm : ∀ a ∈ O, C a ∈ (mapRingHom O.subtype).range := fun a p => ⟨C ⟨a, p⟩, map_C _⟩
  have hOneSubX : 1 - X ∈ (mapRingHom O.subtype).range := sub_mem (one_mem _) ⟨X, map_X _⟩
  suffices ∃ B : SquareMatrix n F[X], (∀ i j, (B i j).natDegree ≤ 2 * s.length) ∧ (evalRingHom 0).mapMatrix B = (s.map fun p => x H p.1 p.2).prod * t ∧
      (evalRingHom 1).mapMatrix B = t ∧ B ∈ stabilizerMonoid H ν Λ (mapRingHom O.subtype).range (Units.map (C : F →+* F[X]).toMonoidHom ϖ) from
    let ⟨B, a, b, d, e⟩ := this; ⟨B, fun i j => (a i j).trans (by omega), b, (show B.map (eval 1) = t from d).symm ▸ t1, e⟩
  clear s1
  induction s with
  | nil =>
    refine ⟨(C : F →+* F[X]).mapMatrix t, by simp, by ext; simp, by ext; simp, G_kernel_le_conjIntegral (T_le_G ?_)⟩
    exact (add_bound_le_pow fun ν u a b => Submonoid.mem_comap.2 (mapMatrix_tensorPow C ν u ▸ torusElt_mem_T ν (cm _ a) (cm _ b)) : _ ≤ (T H _).comap (C : F →+* F[X]).mapMatrix) t1
  | cons p s ih =>
    obtain ⟨⟨p1, p2, hPMem, hPHom⟩, s2⟩ := List.forall_mem_cons.1 s2
    obtain ⟨B, b1, b2, first_index_card_le_two_pow_T, hDegBound27⟩ := ih s2
    refine ⟨x H p.1 (C p.2 * (1 - X)) * B, fun i j => (congrArg natDegree Matrix.mul_apply).trans_le
      (natDegree_sum_le_of_forall_le _ _ fun a _ => natDegree_mul_le.trans ?_),
      by rw [map_mul, mapMatrix_root _ t2, b2]; simp [mul_assoc], by rw [map_mul, mapMatrix_root _ t2, first_index_card_le_two_pow_T]; simp [rootElt_zero],
      mul_mem (rootElt_mem_conjIntegral p1 p2 (mul_mem (cm _ hPMem) hOneSubX) (by rw [← mul_assoc, ← map_zpow]; exact mul_mem (C_mul (R := F) ▸ cm _ hPHom) hOneSubX)) hDegBound27⟩
    have e : x H p.1 (C p.2 * (1 - X)) i a = C ((1 : SquareMatrix n F) i a) + C (p.2 * (ad H.L F (Pi.single p.1 1)) i a) * (1 - X) +
        C (Ring.inverse 2 * p.2 ^ 2 * ((ad H.L F (Pi.single p.1 1)) ^ 2) i a) * (1 - X) ^ 2 := by
      have : (Ring.inverse 2 : F[X]) = C (Ring.inverse 2) := t2.mul_left_cancel (by
        rw [Ring.mul_inverse_cancel _ t2, ← map_ofNat C 2, ← map_mul, Ring.mul_inverse_cancel _ γ.two, map_one])
      simp only [x, coeff_operator_eigen_eq, pow_two (Matrix.map _ _), Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, map_apply, smul_eq_mul, this, map_mul, map_sum,
        map_intCast, map_pow, one_apply, apply_ite C, map_one, map_zero]
      ring
    have : (x H p.1 (C p.2 * (1 - X)) i a).natDegree ≤ 2 := by rw [e]; compute_degree
    have := b1 a j
    rw [List.length_cons]; omega

end PureShimura2.FiniteGrowthAlgebra
