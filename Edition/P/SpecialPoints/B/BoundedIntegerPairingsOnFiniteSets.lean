/- Reading edition
Defines explicit constants bounding Galois-invariant integer pairings on finite additive
configurations in ℂ, and uses them to bound multiplicative characters and denominators for
lattice data.
-/

import P.PureShimura.A.AdjointSeparabilityAndDenominators
import P.SpecialPoints.S.SmallIntegerModelsOfAdditiveRelations

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.QuantitativeReduction
open PureShimura2 PureShimura2.LatticeModel PureShimura2.LatticeModel.H Polynomial Finset

def hE5 (k : ℕ) : ℕ := (2 * Params.K k + 1) ^ k * (Params.K k * Params.K k)
def hCompat7 (k : ℕ) : ℕ := (3 * (k * k * (k * (hE5 k + hE5 k))) + 1 + 1) * hE5 k * k
def quadraticDimensionBound (n C : ℕ) : ℕ := (C + 1 + 1) * (2 * (n + 1) * (n + 1) + hCompat7 (n + 1))
theorem exists_bounded_additive_pairing (k : ℕ) : ∀ S : Finset ℂ, S.card ≤ k → HasLocalProductExpansion S → 0 ∈ S → ∃ e : ℂ → ℂ → ℤ, (∀ a b, |e a b| ≤ hE5 k) ∧
    (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S → ∀ c, e (a + b) c = e a c + e b c) ∧ (∀ (σ : ℂ ≃+* ℂ) a b, e (σ a) (σ b) = e a b) ∧
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ c ∈ S, c ≠ 0 ∧ e a c ≠ e b c := by
  classical
  have hK := Params.exists_small_separating_additive_map k
  rw [hE5]
  generalize Params.K k = K at hK ⊢
  intro S c st z
  let V := (Fintype.piFinset fun _ : S => Icc (-K : ℤ) K).filter (PreservesSums Subtype.val)
  have hVMem : ∀ v, v ∈ V ↔ (∀ a, |v a| ≤ K) ∧ PreservesSums Subtype.val v := fun v => by
    simp only [V, mem_filter, Fintype.mem_piFinset, mem_Icc, abs_le]
  let u : (S → ℤ) → ℂ → ℤ := fun v a => if h : a ∈ S then v ⟨a, h⟩ else 0
  have hu : ∀ v a (h : a ∈ S), u v a = v ⟨a, h⟩ := fun v a h => dite_eq_left h
  have ub : ∀ v ∈ V, ∀ a, |u v a| ≤ K := fun v m a => by
    by_cases h : a ∈ S
    · rw [hu v a h]; exact ((hVMem v).1 m).1 _
    · simp [u, h]
  refine ⟨fun a b => ∑ v ∈ V, u v a * u v b, fun a b => ?_, fun a hAMem13 b hMem57 m c => ?_, fun σ a b => ?_, fun a hAMem13 b hMem57 ne => ?_⟩
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ ((K : ℤ) * K) fun v m => ?_).trans ?_)
    · rw [abs_mul]; exact mul_le_mul (ub v m a) (ub v m b) (abs_nonneg _) K.cast_nonneg
    · have : V.card ≤ (2 * K + 1) ^ k := (card_filter_le _ _).trans (by
        rw [Fintype.card_piFinset, prod_const, Int.card_Icc, card_univ, Fintype.card_coe]
        exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) c))
      rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul K]
      exact mul_le_mul_of_nonneg_right (Int.ofNat_le.2 this) (mul_self_nonneg _)
  · rw [← sum_add_distrib]
    exact sum_congr rfl fun v mv => by rw [← add_mul, hu v a hAMem13, hu v b hMem57, hu v _ m, ((hVMem v).1 mv).2 _ _ ⟨_, m⟩ rfl]
  · let g : S ≃ S := σ.toEquiv.subtypeEquiv (st σ)
    have e : ∀ v a, u v (σ a) = u (v ∘ g) a := fun v a => by
      by_cases h : a ∈ S
      · rw [hu _ _ h, hu _ _ ((st σ a).1 h)]; rfl
      · simp only [u, dite_eq_right h, dite_eq_right (mt (st σ a).2 h)]
    refine sum_bijective (· ∘ g) g.bijective.comp_right (fun v => ?_) fun v _ => by rw [e, e]
    rw [hVMem, hVMem, g.surjective.forall, PreservesSums, g.surjective.forall₃]
    exact and_congr_right fun _ => forall₃_congr fun a b c => imp_congr_left
      (show σ a + σ b = σ c ↔ _ by rw [← map_add, σ.injective.eq_iff])
  · by_contra! h
    have h0 : ∀ c ∈ S, ∑ v ∈ V, u v a * u v c = ∑ v ∈ V, u v b * u v c := fun c m => by
      by_cases c0 : c = 0
      · refine sum_congr rfl fun v mv => ?_
        have := ((hVMem v).1 mv).2 ⟨c, m⟩ ⟨c, m⟩ ⟨c, m⟩ (by simp [c0])
        rw [hu v c m, show v ⟨c, m⟩ = 0 by omega, mul_zero, mul_zero]
      · exact h c m c0
    obtain ⟨v, h1, h2, h3⟩ := hK S (by simpa using c) Subtype.val ⟨a, hAMem13⟩ ⟨b, hMem57⟩ ne
    have : ∑ v ∈ V, (u v a - u v b) * (u v a - u v b) = 0 := by
      simp only [mul_sub, sub_mul, sum_sub_distrib, h0 a hAMem13, h0 b hMem57, sub_self]
    have := (sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 this v ((hVMem v).2 ⟨h1, h2⟩)
    rw [mul_self_eq_zero, sub_eq_zero, hu _ _ hAMem13, hu _ _ hMem57] at this
    exact h3 this
theorem exists_equivariant_partial_character_bounded_denom (fx : IsTrivialOn) (k : ℕ) : ∀ (S : Finset ℂ) (R : ℕ), S.card ≤ k → HasLocalProductExpansion S → 0 ∈ S → (∀ b ∈ S, IsAlgInt b ∧ ‖b‖ ≤ R) →
    ∃ (F : ℂ → ℂ) (W : ℕ), 0 < W ∧ W ≤ (R + 2) ^ hCompat7 k ∧ (∀ (σ : ℂ ≃+* ℂ) b, σ (F b) = F (σ b)) ∧
      (∀ b, F b ≠ 0 ∧ IsAlgInt (W * F b) ∧ IsAlgInt (W * (F b)⁻¹)) ∧ (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S → F (a + b) = F a * F b) ∧
      ∀ m, 0 < m → Set.InjOn (F · ^ m) S := by
  classical
  have hE := exists_bounded_additive_pairing k
  rw [hCompat7]
  generalize hE5 k = E at hE ⊢
  intro S R c st z hS
  generalize hM : k * k * (k * (E + E)) = M
  obtain ⟨e, e1, e2, hDualPairing, hESpec⟩ := hE S c st z
  let Q : ℂ[X] := ∏ x ∈ S.offDiag, (up S (e x.1 - e x.2) - up S (e x.2 - e x.1))
  have dg : ∀ a b, (up S (e a - e b)).natDegree ≤ k * (E + E) := fun a b => (natDegree_up_le (E := E + E) fun c => by
    have := abs_le.1 (e1 a c); have := abs_le.1 (e1 b c); simp only [Pi.sub_apply]; omega).trans (Nat.mul_le_mul_right _ c)
  have hQNe : Q ≠ 0 := prod_ne_zero_iff.2 fun x m => sub_ne_zero.2 (by
    obtain ⟨c, m, c0, ne⟩ := hESpec _ (mem_offDiag.1 m).1 _ (mem_offDiag.1 m).2.1 (mem_offDiag.1 m).2.2
    rcases ne.lt_or_gt with l | l
    · exact (up_ne_of_exponent_sign m c0 (sub_pos.2 l) (sub_nonpos.2 l.le)).symm
    · exact up_ne_of_exponent_sign m c0 (sub_pos.2 l) (sub_nonpos.2 l.le))
  have hQDeg : Q.natDegree ≤ M := (natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ _ fun x _ =>
    (natDegree_sub_le _ _).trans (max_le (dg _ _) (dg _ _))).trans (hM ▸ Nat.mul_le_mul_right _
      (by rw [offDiag_card]; exact (Nat.sub_le _ _).trans (Nat.mul_le_mul c c))))
  obtain ⟨s, sl, hs⟩ : ∃ s ≤ M, Q.eval ↑(3 * s) ≠ 0 := by
    by_contra! h
    refine hQNe (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q ((range (M + 1)).image fun s => (3 * s : ℕ))
      (forall_mem_image.2 fun s m => h s (Nat.lt_succ_iff.1 (mem_range.1 m))) ?_)
    rw [card_image_of_injective _ fun a b h => by simpa using h, card_range]; omega
  let u : ℂ → ℂ := fun c => 1 + c * (3 * s : ℕ)
  have hUMem : ∀ c ∈ S, u c ∈ congruentOneMod3 := fun c m => by
    have := (hS c m).1.mul (integral_natCast s)
    change IsAlgInt _; convert this using 1; simp only [u]; push_cast; ring
  have u0 := fun c m => ne_zero_of_mem_oneModThree (hUMem c m)
  have us : ∀ (σ : ℂ ≃+* ℂ) c, σ (u c) = u (σ c) := fun σ c => by simp only [u, map_add, map_one, map_mul, map_natCast]
  have ev : ∀ d, (up S d).eval ↑(3 * s) = ∏ c ∈ S, u c ^ (d c).toNat := fun d => by
    simp only [u, up, eval_prod, eval_pow, eval_add, eval_one, eval_mul, eval_C, eval_X]
  have hProdMem : ∀ d : ℂ → ℕ, ∏ c ∈ S, u c ^ d c ∈ congruentOneMod3 := fun d => prod_mem fun c m => pow_mem (hUMem c m) _
  obtain ⟨W, hWSpec16, hW, hWProp⟩ := nat_norm_of_fixed_integral fx (fun σ => st.map_prod2 σ fun b _ => by rw [map_pow, us]) (integral_of_mem_oneModThree (hProdMem fun _ => E)) (ne_zero_of_mem_oneModThree (hProdMem _))
  have it : ∀ d : ℂ → ℤ, (∀ c, |d c| ≤ E) → IsAlgInt (W * ∏ c ∈ S, u c ^ d c) := fun d h => hWProp _ (by
    convert integral_of_mem_oneModThree (hProdMem fun c => (E + d c).toNat) using 1
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun c m => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (u0 c m), Int.toNat_of_nonneg (by have := abs_le.1 (h c); omega)])
  have hFirstFamily : ∀ a, ∏ c ∈ S, u c ^ e a c ≠ 0 := fun a => prod_ne_zero_iff.2 fun c m => zpow_ne_zero _ (u0 c m)
  refine ⟨fun a => ∏ c ∈ S, u c ^ e a c, W, hWSpec16, ?_, fun σ b => st.map_prod2 σ fun c _ => by rw [map_zpow₀, us, hDualPairing],
    fun b => ⟨hFirstFamily b, it _ (e1 b), ?_⟩, fun a hAMem13 b hMem57 m => ?_, fun m m0 a hAMem13 b hMem57 h => by_contra fun ne => ?_⟩
  · have b : 1 + R * (3 * s) ≤ (R + 2) ^ (3 * M + 1 + 1) := by
      rw [pow_succ]; exact le_trans (by nlinarith) (Nat.mul_le_mul_right _ (le_pow_self _ R))
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ c))
    rw [← Nat.cast_le (α := ℝ), hW, norm_prod, pow_mul, ← prod_const, Nat.cast_prod]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun c m => ?_
    rw [norm_pow, pow_mul, Nat.cast_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (le_trans ?_ (Nat.cast_le.2 b))) _
    rw [norm_one, norm_mul, Complex.norm_natCast, Nat.cast_add, Nat.cast_one, Nat.cast_mul R]
    gcongr; exact (hS c m).2
  · simpa only [zpow_neg, prod_inv_distrib] using it (fun c => -e b c) fun c => (abs_neg _).trans_le (e1 b c)
  · rw [← prod_mul_distrib]
    exact prod_congr rfl fun c hMem8 => by rw [e2 a hAMem13 b hMem57 m, zpow_add₀ (u0 c hMem8)]
  · refine hs ((eval_prod _ _ _).trans (prod_eq_zero (i := (a, b)) (mem_offDiag.2 ⟨hAMem13, hMem57, ne⟩) ?_))
    rw [eval_sub, ev, ev, sub_eq_zero]
    refine eq_of_root_of_unity_mul fx (hProdMem _) (hProdMem _) m0 ((div_pow _ _ _).trans ((div_eq_one_iff_eq (pow_ne_zero _ (hFirstFamily b))).2 h)) ?_
    rw [← prod_div_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun c hMem8 => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (u0 c hMem8), ← zpow_add₀ (u0 c hMem8)]
    congr 1; simp only [Pi.sub_apply]; omega
open Matrix Datum2 PureShimura2.L
theorem doubleLowerThreshold (idealUnit : hasTranslationInvariantSize.FixingEndomorphismProperties) (D : Datum2) {C : ℕ} (hC : ∀ i, ∑ j, ∑ k, (D.L.c k i j).natAbs ≤ C) : ∀ y ∈ D.X, ∀ (t : Vec2 D.n ℤ) (B : ℕ),
    (∀ i, |t i| ≤ B) → ad D.L ℝ y *ᵥ countable_algebraicClosure_rat (matrixCentralizer t) = 0 → ∃ θ, ∃ N ≤ (B + 2) ^ quadraticDimensionBound D.n C, LatticeModel.thetaChar D t θ N := by
  classical
  have hc := exists_equivariant_partial_character_bounded_denom smul_up_eq_self (D.n + 1)
  rw [quadraticDimensionBound]
  generalize hCompat7 (D.n + 1) = c at hc ⊢
  intro y hy t B hB e
  have eT : ad D.L ℚ (matrixCentralizer t) = Transfer4.queryKey (ad D.L ℤ t) := by
    ext; simp only [ad, Transfer4.queryKey, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply]; simp [matrixCentralizer]
  have hEigenZero : matrixCastHom ℝ (ad D.L ℚ (matrixCentralizer t)) *ᵥ y = (0 : ℝ) • y := by
    rw [show matrixCastHom ℝ (ad D.L ℚ (matrixCentralizer t)) = ad D.L ℝ (countable_algebraicClosure_rat (matrixCentralizer t)) from cast_ad_eq_ad_cast ℝ _, ad_mul_vec_antisymm, e, neg_zero, zero_smul]
  have h := (annihilates_of_separable (ad_minpoly_separable_of_period (connectedComponentIn_subset _ _ hy) e)).mono (subset_insert 0 _)
  have st : HasLocalProductExpansion (insert 0 (exists_finite_fiber_values (ad D.L ℚ (matrixCentralizer t)))) := fun σ b => by rw [mem_insert, mem_insert, minpolyRoots_galois_stable σ b, map_eq_zero]
  have cd := (card_insert_le 0 _).trans (Nat.succ_le_succ (minpolyRoots_card_le (A := ad D.L ℚ (matrixCentralizer t))))
  have z := mem_insert_self 0 (exists_finite_fiber_values (ad D.L ℚ (matrixCentralizer t)))
  have hS : ∀ b ∈ insert 0 (exists_finite_fiber_values (ad D.L ℚ (matrixCentralizer t))), IsAlgInt b ∧ ‖b‖ ≤ (C * B : ℕ) := fun b m => by
    rcases mem_insert.1 m with rfl | m
    · exact ⟨isIntegral_zero, norm_zero.trans_le (Nat.cast_nonneg _)⟩
    obtain ⟨v, v0, ev⟩ := exists_eigenvector_of_mem_roots m
    refine ⟨isIntegral_eigenvalue (eT ▸ isIntegral_castIntMatrix _) ev v0, norm_eigenvalue_le_row_sum (fun i => ?_) (Nat.cast_nonneg _) ev v0⟩
    refine le_trans ?_ (Nat.cast_le.2 (Nat.mul_le_mul_right B (hC i)))
    rw [sum_mul, Nat.cast_sum, cast_ad_eq_ad_cast]
    refine sum_le_sum fun j _ => ?_
    rw [sum_mul, Nat.cast_sum, ad, Matrix.sum_apply]
    refine norm_sum_le_of_le _ fun k _ => ?_
    have : |(t k : ℝ)| ≤ B := by exact_mod_cast hB k
    simpa [matrixCentralizer, Nat.cast_natAbs, mul_comm] using mul_le_mul_of_nonneg_left this (abs_nonneg (D.L.c k i j : ℝ))
  generalize insert 0 (exists_finite_fiber_values (ad D.L ℚ (matrixCentralizer t))) = S at h st cd z hS
  obtain ⟨F, W, hWSpec16, hFProp, hPairedRow, hBinaryField, hIntegralScaling, hDegreeCutoff⟩ := hc S _ cd st z hS
  obtain ⟨d, d0, dl, hd⟩ := h.den smul_up_eq_self st (R := C * B) cd one_pos (fun i j => by simpa [eT, Transfer4.queryKey] using integral_intCast _) (by simpa using hS)
  have hFirstFamily : F 0 = 1 := mul_left_cancel₀ (hBinaryField 0).1 (by rw [← hIntegralScaling 0 z 0 z (by rwa [add_zero]), add_zero, mul_one])
  obtain ⟨P, hP⟩ := lagrangeInterpolant smul_up_eq_self st (Set.injOn_id _) (fun _ _ _ => rfl) fun σ b _ => hPairedRow σ b
  obtain ⟨Q, hQ⟩ := lagrangeInterpolant smul_up_eq_self st (F := fun b => (F b)⁻¹) (Set.injOn_id _) (fun _ _ _ => rfl) fun σ b _ => by rw [map_inv₀, hPairedRow]
  simp only [id] at hP hQ
  have hQPInv : aeval (ad D.L ℚ (matrixCentralizer t)) Q * aeval (ad D.L ℚ (matrixCentralizer t)) P = 1 := (map_mul _ _ _).symm.trans
    ((h.eq fun b m => by rw [map_mul, map_one, hP b m, hQ b m, inv_mul_cancel₀ (hBinaryField b).1]).trans (map_one _))
  have hPQInv := mul_eq_one_comm.1 hQPInv
  have hm := homogeneous_trans h fun a hAMem13 b hMem57 m => by rw [hP a hAMem13, hP b hMem57, hP _ m, hIntegralScaling a hAMem13 b hMem57 m]
  have hAevalFix : ∀ P : ℚ[X], aeval (0 : ℂ) P = 1 → realMatrix (aeval (ad D.L ℚ (matrixCentralizer t)) P) *ᵥ y = y := fun P h =>
    (cast_aeval_mulVec_eigenvector hEigenZero P).trans (by rw [down2 (r := 1) (by rwa [map_zero, map_one]), one_smul])
  have hDenOne : ∀ P : ℚ[X], (∀ b ∈ S, IsAlgInt (W * aeval b P)) → ∀ i j, ((d * W : ℕ) * aeval (ad D.L ℚ (matrixCentralizer t)) P i j).den = 1 := fun P h i j => by
    obtain ⟨z, hz⟩ := hd ((W : ℚ) • aeval (ad D.L ℚ (matrixCentralizer t)) P) (fun b m => ⟨_, h b m, fun v e => by
      rw [map_smul, smul_mulVec, cast_aeval_mulVec_eigenvector e, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]⟩) i j
    rw [Nat.cast_mul, mul_assoc, ← show (z : ℚ) = d * (W * _) from hz, Rat.den_intCast]
  refine ⟨_, d * W, ?_, ⟨mul_pos d0 hWSpec16, (idealUnit D y hy _ hm (det_ne_zero_of_left_inverse hQPInv) (hAevalFix P ((hP 0 z).trans hFirstFamily))).1.2.2, _,
    (idealUnit D y hy _ (hm.inv2 hPQInv) (det_ne_zero_of_left_inverse hPQInv) (hAevalFix Q (by rw [hQ 0 z, hFirstFamily, inv_one]))).1.2.2, hQPInv, hPQInv, fun i j =>
    ⟨hDenOne P (fun b m => hP b m ▸ (hBinaryField b).2.1) i j, hDenOne Q (fun b m => hQ b m ▸ (hBinaryField b).2.2) j i⟩⟩, aeval_mem_adjoin_singleton ℚ _,
    fun m m0 => ?_⟩
  · rw [pow_mul]
    refine ((Nat.mul_le_mul dl hFProp).trans_eq (pow_add _ _ _).symm).trans (Nat.pow_le_pow_left ?_ _)
    rw [pow_succ]; exact le_trans (by nlinarith) (Nat.mul_le_mul_right _ (le_pow_self _ B))
  obtain ⟨G, hG⟩ := lagrangeInterpolant smul_up_eq_self st (F := id) (hDegreeCutoff m m0) (fun σ b _ => by rw [map_pow, hPairedRow]) fun _ _ _ => rfl
  have hAevalPow : aeval (aeval (ad D.L ℚ (matrixCentralizer t)) P ^ m) G = ad D.L ℚ (matrixCentralizer t) := by
    rw [← map_pow, aeval_algHom_apply]
    exact (h.eq fun b hMem57 => by rw [← aeval_algHom_apply, map_pow, hP b hMem57, aeval_X]; exact hG b hMem57).trans (aeval_X _)
  refine ⟨Set.mem_of_eq_of_mem hAevalPow.symm (aeval_mem_adjoin_singleton ℚ _), fun a => ⟨fun e => ?_, fun e => ?_⟩⟩
  · rw [← hAevalPow, aeval_mulVec_eigenvector2 (e.trans (one_smul ℚ a).symm), down2 (r := 0) (by simpa [hFirstFamily] using hG 0 z), zero_smul]
  · rw [← map_pow, aeval_mulVec_eigenvector2 (e.trans (zero_smul ℚ a).symm), down2 (r := 1) (by simp [hP 0 z, hFirstFamily]), one_smul]

end PureShimuraBounds2.QuantitativeReduction
