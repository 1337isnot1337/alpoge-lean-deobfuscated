/- Reading edition
Shows base change commutes with the adjoint representation and that the adjoint of a
rational element annihilated by a periodic real element has separable minimal polynomial,
feeding denominator and threshold bounds.
-/

import P.PureShimura.S.SemisimpleRationalMatrixSpectralProjectors
import P.PureShimura.T.TorusCentralizerAndCoreReduction
import P.PureShimura.F.FrobeniusWeightHypothesisStatements
import P.PureShimura.E.EmbeddingExtensionAndPadicValuations
import P.PureShimura.C.CartanInvolutionSl2Decomposition
import P.PureShimura.R.RationalSubspaceRealSpans

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.H
open Polynomial Finset Matrix Datum2 PureShimura2.L

theorem smul_up_eq_self : IsTrivialOn := fun _ h => IntermediateField.mem_bot.1 (hasTranslationInvariantSize.mem_of_fixed_by_stabilizer ⊥ fun σ _ => h σ)
variable {n : ℕ} {L : LieLattice2 n} {S : Finset ℂ} {P : ℚ[X]}
theorem cast_ad_eq_ad_cast (K : Type) [Field K] [CharZero K] (x : Vec2 n ℚ) : matrixCastHom K (ad L ℚ x) = ad L K (algebraMap ℚ K ∘ x) := by
  ext; simp [ad, Matrix.sum_apply, Rat.smul_def]
theorem isIntegral_castIntMatrix (A : SquareMatrix n ℤ) : IsIntegral ℤ (Transfer4.queryKey A) :=
  map_isIntegral_int (Int.castRingHom ℚ).mapMatrix (Algebra.IsIntegral.isIntegral A)
theorem down2 {K : Type} [Field K] [Algebra ℚ K] [Algebra K ℂ] {x r : K} (h : aeval (algebraMap K ℂ x) P = algebraMap K ℂ r) :
    aeval x P = r := (algebraMap K ℂ).injective ((aeval_algebraMap_apply ℂ x P).symm.trans h)
theorem homogeneous_trans {t : Vec2 n ℚ} (h : AnnihilatedByRoots S (ad L ℚ t)) (m : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S → aeval (a + b) P = aeval a P * aeval b P) :
    harm L (aeval (ad L ℚ t) P) := fun x => mapMatrix_injective (K := ℂ) (by
  have E := fun {v b} e => cast_aeval_mulVec_eigenvector (K := ℂ) (A := ad L ℚ t) (v := v) (b := b) e P
  rw [map_mul, map_mul, cast_ad_eq_ad_cast ℂ x, cast_ad_eq_ad_cast ℂ (_ *ᵥ x), ← cast_mulVec_cast2]
  generalize matrixCastHom ℂ (aeval (ad L ℚ t) P) = g at E
  refine h.ext (f := LinearMap.mulLeft ℂ g ∘ₗ adLinear L ℂ) (f' := LinearMap.mulRight ℂ g ∘ₗ adLinear L ℂ ∘ₗ toLin' g) (fun a hAMem13 u hu => ?_) _
  refine Matrix.ext_of_mulVec_single fun i => h.ext (f := toLin' (g * ad L ℂ u)) (f' := toLin' (ad L ℂ (g *ᵥ u) * g))
    (fun b hMem57 v ev => ?_) _
  have e : matrixCastHom ℂ (ad L ℚ t) *ᵥ ad L ℂ u *ᵥ v = (a + b) • ad L ℂ u *ᵥ v := by
    rw [cast_ad_eq_ad_cast] at hu ev ⊢
    rw [base_scale_input, hu, ev, ad_smul, smul_mulVec, mulVec_smul, add_smul]
  rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec, ← mulVec_mulVec, E e, E hu, E ev, ad_smul, smul_mulVec, mulVec_smul, smul_smul]
  by_cases z : ad L ℂ u *ᵥ v = 0
  · rw [z, smul_zero, smul_zero]
  · rw [m a hAMem13 b hMem57 (h.mem_hom_iff_intertwines e z)])
theorem ad_minpoly_separable_of_period {y : Vec2 n ℝ} (h : y ∈ periodPoints2 L) {t : Vec2 n ℚ} (e : ad L ℝ y *ᵥ countable_algebraicClosure_rat t = 0) : (minpoly ℚ (ad L ℚ t)).Separable := by
  refine twisted_wronskian_coset_rigidity (hodgeMetric_posDef2 h) ?_ (Commute.refl _).neg_right
  have c := ad_bracket_eq_commutator (L := L) y (countable_algebraicClosure_rat t)
  rw [e, ad_zero] at c
  rw [show matrixCastHom ℝ (ad L ℚ t) = ad L ℝ (countable_algebraicClosure_rat t) from cast_ad_eq_ad_cast ℝ t, extendModuli, mul_neg, ← mul_assoc, ad_transpose_killing, twistMatrix, two_smul]
  linear_combination (norm := noncomm_ring) 2 * (killingMatrix2 L ℝ * (ad L ℝ y * c + c * ad L ℝ y))

theorem doubleLowerThreshold (idealUnit : hasTranslationInvariantSize.FixingEndomorphismProperties) : ThetaWithPolyHeightExists := fun D => by
  classical
  obtain ⟨c, hc⟩ := exists_equivariant_add_to_mul_map smul_up_eq_self (D.n + 1)
  obtain ⟨C, hC⟩ := (Set.finite_range fun i => ∑ j, ∑ k, (D.L.c k i j).natAbs).bddAbove
  refine ⟨(C + 1 + 1) * (2 * (D.n + 1) * (D.n + 1) + c), fun y hy t B hB e => ?_⟩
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
    refine le_trans ?_ (Nat.cast_le.2 (Nat.mul_le_mul_right B (hC ⟨i, rfl⟩)))
    rw [sum_mul, Nat.cast_sum, cast_ad_eq_ad_cast]
    refine sum_le_sum fun j _ => ?_
    rw [sum_mul, Nat.cast_sum, ad, Matrix.sum_apply]
    refine norm_sum_le_of_le _ fun k _ => ?_
    have : |(t k : ℝ)| ≤ B := by exact_mod_cast hB k
    simpa [matrixCentralizer, Nat.cast_natAbs, mul_comm] using mul_le_mul_of_nonneg_left this (abs_nonneg (D.L.c k i j : ℝ))
  generalize insert 0 (exists_finite_fiber_values (ad D.L ℚ (matrixCentralizer t))) = S at h st cd z hS
  obtain ⟨F, W, hFSpec, hFProp, hPairedRow, hBinaryField, hIntegralScaling, hDegreeCutoff⟩ := hc S _ cd st z hS
  obtain ⟨d, d0, dl, hd⟩ := h.den smul_up_eq_self st (R := C * B) cd one_pos (fun i j => by simpa [eT, Transfer4.queryKey] using integral_intCast _) (by simpa using hS)
  have hFZeroOne : F 0 = 1 := mul_left_cancel₀ (hBinaryField 0).1 (by rw [← hIntegralScaling 0 z 0 z (by rwa [add_zero]), add_zero, mul_one])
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
  refine ⟨_, d * W, ?_, ⟨mul_pos d0 hFSpec, (idealUnit D y hy _ hm (det_ne_zero_of_left_inverse hQPInv) (hAevalFix P ((hP 0 z).trans hFZeroOne))).1.2.2, _,
    (idealUnit D y hy _ (hm.inv2 hPQInv) (det_ne_zero_of_left_inverse hPQInv) (hAevalFix Q (by rw [hQ 0 z, hFZeroOne, inv_one]))).1.2.2, hQPInv, hPQInv, fun i j =>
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
  · rw [← hAevalPow, aeval_mulVec_eigenvector2 (e.trans (one_smul ℚ a).symm), down2 (r := 0) (by simpa [hFZeroOne] using hG 0 z), zero_smul]
  · rw [← map_pow, aeval_mulVec_eigenvector2 (e.trans (zero_smul ℚ a).symm), down2 (r := 1) (by simp [hP 0 z, hFZeroOne]), one_smul]

theorem den (sp : hasTranslationInvariantSize.TorsionReductionRigidity) (idealUnit : hasTranslationInvariantSize.FixingEndomorphismProperties) : ThetaHeightBoundOfGeneratingSet := fun D => ⟨2 * D.n * D.n, fun 𝔱 x δ₀ δ N N' hNLe h₀ h ⟨hWitness, _, A, _, hA, _⟩ l => by
  have a : ∀ δ, isFixedTorusConjugate D 𝔱 δ → (minpoly ℚ δ).Separable ∧ ∀ b ∈ exists_finite_fiber_values δ, ‖b‖ = 1 := fun δ h =>
    have := idealUnit D x hNLe.1.1 δ h.1.1 h.2.1 ((realSpan_le_iff (W := LinearMap.eqLocus (toLin' (realMatrix δ)) LinearMap.id)).2
      (fun a m => (realMatrix_mulVec_cast δ a).trans (congrArg countable_algebraicClosure_rat (h.2.2 a m))) hNLe.1.2.2)
    ⟨this.2.1, fun b m => this.2.2.1 b (mem_rootSet.2 ⟨minpoly_ne_zero _, mem_minpolyRoots_iff.1 m⟩)⟩
  have hScaleEigen : ∀ {g : SquareMatrix D.n ℚ} {v : Vec2 D.n ℂ} {b : ℂ} (N : ℕ), matrixCastHom ℂ g *ᵥ v = b • v → matrixCastHom ℂ ((N : ℚ) • g) *ᵥ v = (N * b) • v :=
    fun N e => by rw [map_smul, smul_mulVec, e, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  obtain ⟨s, u⟩ := a _ h₀
  obtain ⟨l1, hLSpec⟩ := eigenvalue_of_commute_fix s h₀.2.2 l
  refine ⟨s, fun a => ⟨l1 a, h₀.2.2 a⟩, fun pt i => ?_⟩
  obtain ⟨d, d0, dl, hd⟩ := (annihilates_of_separable s).den smul_up_eq_self minpolyRoots_galois_stable (R := N) minpolyRoots_card_le hWitness (fun i j => by
    have := congrArg (fun B : SquareMatrix D.n ℚ => (B i j : ℂ)) hA
    simp only [Transfer4.queryKey, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
    exact this ▸ integral_intCast _) fun b m => by
      obtain ⟨v, v0, e⟩ := exists_eigenvector_of_mem_roots m
      exact ⟨isIntegral_eigenvalue (hA ▸ isIntegral_castIntMatrix A) (hScaleEigen N e) v0, by rw [norm_mul, u b m, mul_one, Complex.norm_natCast]⟩
  obtain ⟨δ₁, -, pl, -⟩ := sp D 𝔱 x hNLe
  have c : δ * δ₀ = δ₀ * δ := by
    obtain ⟨P, rfl⟩ := pl δ h
    obtain ⟨Q, rfl⟩ := pl δ₀ h₀
    rw [← map_mul, ← map_mul, mul_comm]
  have k : ∀ b ∈ exists_finite_fiber_values δ₀, ∃ a : ℂ, IsAlgInt (N' * a) ∧ ‖a‖ = 1 ∧ ∀ v, matrixCastHom ℂ δ₀ *ᵥ v = b • v → matrixCastHom ℂ δ *ᵥ v = a • v := fun b m => by
    obtain ⟨r, hr⟩ := hLSpec δ c h.2.2 b m
    obtain ⟨v, v0, e⟩ := exists_eigenvector_of_mem_roots m
    exact ⟨r, isIntegral_eigenvalue i (hScaleEigen N' (hr v e)) v0, (a δ h).2 r ((annihilates_of_separable (a δ h).1).mem_hom_iff_intertwines (hr v e) v0), hr⟩
  choose Z hDataZ using hd ((N' : ℚ) • δ) fun b m => (k b m).elim fun r hr => ⟨_, hr.1, fun v e => hScaleEigen N' (hr.2.2 v e)⟩
  choose Z' hZ' using hd ((N' : ℚ) • δ⁻¹) fun b m => (k b m).elim fun r hr => ⟨N' * r⁻¹, by
    rw [Complex.inv_eq_conj hr.2.1, ← map_natCast (starRingEnd ℂ), ← map_mul]
    exact map_isIntegral_int _ hr.1, fun v e => hScaleEigen N' (by
      rw [eq_inv_smul_iff₀ (norm_ne_zero_iff.1 (hr.2.1.trans_ne one_ne_zero)), ← mulVec_smul, ← hr.2.2 v e, mulVec_mulVec, ← map_mul,
        nonsing_inv_mul _ h.2.1.isUnit, map_one, one_mulVec])⟩
  refine ⟨d, dl, mul_pos d0 pt, h.2.1, of Z, of Z', Matrix.ext fun i j => (hDataZ i j).trans ?_, Matrix.ext fun i j => (hZ' i j).trans ?_⟩ <;>
  simp [mul_assoc]⟩

end PureShimura2.LatticeModel.H
