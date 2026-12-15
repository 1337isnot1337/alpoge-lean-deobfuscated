/- Reading edition
Combines matched-pair transfer, integral lifting of matched transition matrices and the
separate unit thresholds into one tower-bounded c making all four structural conditions
hold when c! is invertible.
-/

import P.PureShimura.C.ChevalleyIntegralModelsAndEstimates
import P.SpecialPoints.W.WeightInductionAndMatchedBases

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.FiniteGrowthAlgebra
open Matrix PureShimura2 PureShimura2.L PureShimura2.FiniteGrowthAlgebra
open Transfer4 (WeightedLieData)
open SecondAuxIndex (AdmissibleRing WittMultiIndex IntLatticeAut)
variable {N l R : ℕ} {H : WeightedLieData N l}

theorem plane_norm_of_matched {K : Type} [Field K] {w : IntLatticeAut l} {g g' : SquareMatrix N K} (s : MatchedBasic H w g g') (δ : AdmissibleRing H K) {r : Fin N → Fin N}
    (e : ∀ a, H.wt (r a) = w (H.wt a)) : IntertwiningCompatibility H H r g' :=
  have m := s.mon.inv2 s.inv
  have i : g' * g = 1 := mul_eq_one_comm.1 s.inv
  ⟨δ, s.hm.inv2 s.inv, fun a p =>
    have z : H.wt (r a) ≠ 0 := fun z => p (w.map_eq_zero_iff.1 ((e a).symm.trans z))
    have c := m.mapVector z (i := a) (by rw [e, w.symm_apply_apply])
    ⟨z, let ⟨b, f⟩ := SecondAuxIndex.exists_ne_zero_of_mul_eq_one i (r a); not_not.1 (mt (c b) f) ▸ f, c, fun j f => m a j fun u =>
      f (H.one _ _ (by rw [e, u, w.apply_symm_apply]) z).symm⟩,
  fun a j p q => m a j fun u => q (w.symm.map_eq_zero_iff.1 (u.symm.trans p)), fun a k p => by
    have := congrFun₂ i a a
    rwa [mul_apply, Finset.sum_eq_single_of_mem (r a) (Finset.mem_univ _) fun c _ u => by rw [s.mon.mapVector (by simp [p]) (e a) c u, mul_zero],
      s.norm2 _ a k p (e a), mul_one, one_apply_eq] at this⟩
theorem exists_integral_matched_of_surj (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R) {w : IntLatticeAut l} (d : ∀ b, ∃ a, H.wt a = w (H.wt b)) (c : ℕ) (e : AuxiliaryBounds R 6 ≤ c) : ∃ δ δ' : SquareMatrix N ℤ,
    (∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧ ∃ g g' : SquareMatrix N k, MatchedBasic H w g g') →
      ∀ (A : Type) [CommRing A] (r : A), c.factorial * r = 1 → MatchedBasic H w (smulIntCast r δ) (smulIntCast r δ') := by
  choose r hr using d
  obtain ⟨D', δ', hDenominatorSpec, hDeltaSpec, hDenominatorAux⟩ := den σ s s h r
  have hLinearLeFifth : 5 * R + 9 ≤ R ^ 5 := le_trans (by nlinarith) (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 5))
  obtain ⟨D, hD⟩ : ∃ D, D = (killingMatrix2 H.L ℤ).det * D' := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (killingMatrix2 H.L ℤ).adjugate * (δ'ᵀ * killingMatrix2 H.L ℤ) := ⟨_, rfl⟩
  have a1 : AbsLePow R (2 * R ^ 5) D := hD ▸ ((bounded_det4 h s.1 s.killingMatrix2).mul hDenominatorSpec).le h
  have a2 : ∀ a b, AbsLePow R (2 * R ^ 5) (δ a b) := fun a b => hδ ▸ (bounded_matrix_mul_entry2 s.1 (fun i j => by
    rw [adjugate_apply]
    refine bounded_det4 (d := 4) h s.1 fun a b => ?_
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [bounded_one7 h, bounded_zero6, s.killingMatrix2 a b]) (bounded_matrix_mul_entry2 (A := δ'ᵀ) s.1 (fun i j => hDeltaSpec j i) s.killingMatrix2) a b).le h
  replace hDenominatorSpec : AbsLePow R (2 * R ^ 5) D' := hDenominatorSpec.le h
  refine ⟨((c.factorial : ℤ) / D) • δ, ((c.factorial : ℤ) / D') • δ', fun ⟨k, _, u, g, g', q⟩ A _ x hx => ?_⟩
  have γ := (structure_of_factorial_unit σ s h ((fieldConstruction_mono h (by omega)).trans e) k u).2.1
  obtain ⟨hKSpec, hGAux⟩ := hDenominatorAux k g' (plane_norm_of_matched q γ hr)
  have c1 : (D : k) ≠ 0 := by rw [hD, Int.cast_mul, ← killing_det_cast]; exact mul_ne_zero γ.killingMatrix2.ne_zero hKSpec
  have c2 : δ.map (Int.cast : ℤ → k) = (D : k) • g := by
    have t : g'ᵀ * killingMatrix2 H.L k = killingMatrix2 H.L k * g := by
      conv_lhs => rw [← q.hm.killingMatrix2 q.inv, ← mul_assoc, ← mul_assoc, ← transpose_mul, q.inv, transpose_one, one_mul]
    change (Int.castRingHom k).mapMatrix δ = _
    rw [hδ, hD, map_mul, map_mul, RingHom.map_adjugate, show (Int.castRingHom k).mapMatrix (killingMatrix2 H.L ℤ) = killingMatrix2 H.L k from
      Matrix.ext fun _ _ => by simp [killingMatrix2], show (Int.castRingHom k).mapMatrix δ'ᵀ = (D' : k) • g'ᵀ from congrArg transpose hGAux,
      smul_mul_assoc, t, mul_smul_comm, ← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul, smul_smul, Int.cast_mul, killing_det_cast, mul_comm]
  have hFifthComboLeSixth : 4 * R ^ 5 + 9 ≤ R ^ 6 := by have := Nat.le_self_pow (n := 5) (by omega) R; rw [pow_succ R 5]; nlinarith
  have z : ∀ {x y : ℤ}, AbsLePow R (4 * R ^ 5 + 8) x → AbsLePow R (4 * R ^ 5 + 8) y → (x : k) = y → x = y := fun a b f => sub_eq_zero.1 (by_contra fun o =>
    (det_unit_and_eq_inv_mul_vec u o (((a.sub2 h b).slotDegree h hFifthComboLeSixth).trans e)).ne_zero (by rw [Int.cast_sub, f, sub_self]))
  have i : ∀ D : ℤ, AbsLePow R (2 * R ^ 5) D → (D : k) ≠ 0 → ∀ δ : SquareMatrix N ℤ, ∃ y : A, y * D = 1 ∧ smulIntCast x (((c.factorial : ℤ) / D) • δ) = smulIntCast y δ := fun D a b δ =>
    ⟨x * ((c.factorial : ℤ) / D : ℤ), by
      rw [mul_assoc, ← Int.cast_mul, Int.ediv_mul_cancel (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial
        (Int.natAbs_pos.2 fun o => b (by rw [o, Int.cast_zero])) ((a.slotDegree h (by omega)).trans e)))), Int.cast_natCast, mul_comm, hx],
      Matrix.ext fun i j => by simp only [smulIntCast, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_mul, mul_assoc]⟩
  obtain ⟨y, hYSpec, y2⟩ := i D a1 c1 δ
  obtain ⟨y', hCubeAux, deltaFourthValue⟩ := i D' hDenominatorSpec hKSpec δ'
  have en : ∀ a b, (δ a b : k) = D * g a b := congrFun₂ c2
  have en' : ∀ a b, (δ' a b : k) = D' * g' a b := congrFun₂ hGAux
  rw [y2, deltaFourthValue]
  refine ⟨Matrix.ext fun a b => ?_, homogeneous_trans fun j => Matrix.ext fun a b => ?_, fun a b f => ?_, fun a b j p f => ?_⟩
  · have := congrArg (Int.cast : ℤ → A) (z ((bounded_matrix_mul_entry2 s.1 a2 hDeltaSpec a b).le h) (((a1.mul hDenominatorSpec).mul (e := 0) (y := if a = b then 1 else 0) (by
      split_ifs; exacts [bounded_one7 h, bounded_zero6])).le h) (by
        have := congrFun₂ q.inv a b
        simp only [mul_apply, one_apply] at this ⊢
        push_cast
        rw [← this, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [en, en', mul_mul_mul_comm]))
    rw [smulIntCast, smulIntCast, smul_mul_smul_comm]
    simp only [Matrix.smul_apply, mul_apply, map_apply, one_apply, smul_eq_mul] at this ⊢
    push_cast at this
    rw [this, ← mul_assoc, mul_mul_mul_comm, hYSpec, hCubeAux, one_mul, one_mul]
  · have := congrArg (Int.cast : ℤ → A) (z ((a1.mul (bounded_matrix_mul_entry2 s.1 a2 (s.c j) a b)).le h) ((bounded_matrix_mul_entry2 (A := of fun a i => ∑ t, δ t j * H.L.c t a i) s.1
      (fun a i => bounded_sum22 (by simpa using s.1) fun t => (a2 t j).mul (s.c t a i)) a2 a b).le h) (by
        have := congrFun₂ (q.hm (Pi.single j 1)) a b
        rw [coeff_operator_eigen_eq] at this
        simp only [ad, mul_apply, map_apply, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec_single_one, col_apply] at this ⊢
        push_cast
        simp only [en, mul_assoc, mul_left_comm _ (D : k), ← Finset.mul_sum, this]))
    rw [coeff_operator_eigen_eq]
    simp only [smulIntCast, ad, mul_apply, map_apply, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec_single_one, col_apply] at this ⊢
    push_cast at this
    simp only [mul_assoc, mul_left_comm _ y, ← Finset.mul_sum, ← this]
    rw [← mul_assoc y D, hYSpec, one_mul]
  · simp [smulIntCast, z ((a2 a b).le h) bounded_zero6 (by rw [en, q.mon a b f, mul_zero, Int.cast_zero])]
  · simpa [smulIntCast, z ((a2 a b).le h) (a1.le h) (by rw [en, q.norm2 a b j p f, mul_one])] using hYSpec
theorem exists_uniform_factorial_bound (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R) : ∃ c ≤ AuxiliaryBounds R 7, 0 < c ∧ ∀ (A : Type) [CommRing A], IsUnit (c.factorial : A) →
    IsGoodRing H A ∧ AdmissibleRing H A ∧ ControlAssignment H A ∧ MatchedBasicDescends H A := ⟨_, le_rfl, Nat.pow_pos (by omega), fun A _ u =>
  let ⟨a, b, c⟩ := structure_of_factorial_unit σ s h (fieldConstruction_mono h (by omega)) A u
  ⟨a, b, c, fun k i φ _ t t' q => let ⟨_, _, e⟩ := exists_integral_matched_of_surj σ s h (exists_weight_preimage q.mon q.inv) _ (fieldConstruction_mono h (by omega : 6 ≤ 7))
    ⟨_, _, e ⟨k, i, map_natCast φ _ ▸ u.map φ, t, t', q⟩ A _ u.exists_right_inv.choose_spec⟩⟩⟩

end PureShimuraBounds2.FiniteGrowthAlgebra
