/- Reading edition
Combines Galois transport of torsion pairings with congruences for integral matrix lifts
to establish cyclotomic compatibility of polarized period forms.
-/

import P.Periods.G.GaloisTransportOfTorsionPairings
import P.Periods.P.PolarizedEndomorphismTraceLemmas
import P.Periods.P.PolarizedPeriodMatrixNormalForm

namespace PeriodLatticeRealization

open Matrix AbelianVarietyArithmetic ThetaArithmetic ThetaArithmetic.T Transcendence.K Jacobian2 diagonalEqualizer.stepFiber
open scoped ComplexOrder

variable {K : ComplexSubfield} {A : AbelianVarietyGalois.AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {g : ℕ} {F : UniformizationData A e g} {χ : AbelianVarietyGalois.absoluteGaloisGroup K →* ProfiniteIntegers2}
  {s : AbelianVarietyGalois.absoluteGaloisGroup K} {σ : RingAut ℂ} {E D : Matrix (symplecticIndex g) (symplecticIndex g) ℤ}

private theorem IsCyclotomicCharacter.apply_root_of_unity_eq_pow_character (h : IsCyclotomicCharacter χ) (hσ : ∀ z, σ (e z) = e (s.1 z)) (N : ℕ+) {w : ℂ}
    (hw : w ^ (N : ℕ) = 1) : σ w = w ^ (χ s N).val := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot AlgNumbers N
  obtain ⟨i, -, rfl⟩ := (hζ.map_of_injective e.injective).eq_pow_of_pow_eq_one hw
  rw [map_pow, hσ, h s N ζ hζ.pow_eq_one, map_pow, pow_right_comm]

theorem pairing_transport_matrix_congruence (h : IsCyclotomicCharacter χ) (hσ : ∀ z, σ (e z) = e (s.1 z)) {j : V (Fin g) →+ KernelTestBounds (model5 A) e}
    {T : (symplecticIndex g → ℝ) →ₗ[ℝ] V (Fin g)} (hj : ∀ x, j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ)))
    (hE : ∀ x y, sym (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y) {B} (hD : ∀ x y, B (T x) (T y) = x ⬝ᵥ D.map (↑) *ᵥ y)
    (pair : TransportsTorsionPairing (A := model5 A) j ⟨s.1, s.2⟩ σ B) (N : ℕ+) : ∃ R : Matrix (symplecticIndex g) (symplecticIndex g) ℤ,
      R.map (↑) = (F.law s).map (· (16 * N)) ∧ R.map (↑) = (F.law s).map (· N) ∧
        ∀ i k, (16 * N : ℤ) ∣ (Rᵀ * D * R) i k - 16 * ((χ s N).val * E i k) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ+, n = 16 * N := ⟨_, rfl⟩
  have cast : (n : ℕ) = 16 * N := by rw [hn]; rfl
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  obtain ⟨R, hR⟩ : ∃ R : Matrix (symplecticIndex g) (symplecticIndex g) ℤ, R.map (↑) = (F.law s).map (· n) :=
    ⟨of fun i k => (F.law s i k n).val, by ext; simp⟩
  have col (M : ℕ+) : R.map (↑) = (F.law s).map (· M) ↔ ∀ k, s • F.torsion (fun i => (1 : Matrix _ _ ℤ) i k / M) =
      F.torsion fun i => R i k / M := by
    simp only [F.torsionSmulIff, ← ext_iff, funext_iff]
    exact forall_comm.trans (forall₂_congr fun k i => by simp [mulVec, dotProduct, one_apply, eq_comm])
  have law := (col n).1 hR
  have pt (m : symplecticIndex g → ℤ) : Hypotheses.CoordinateFamily.map (model5 A) e rfl (F.torsion fun i => m i / n) =
      j (T ((n : ℝ)⁻¹ • fun i => (m i : ℝ))) :=
    (F.map_torsion _).trans ((hj _).trans (congrArg (fun v => F.exp (F.period *ᵥ v)) (funext fun i => by
      simp [div_eq_inv_mul]))).symm
  have kill (m : symplecticIndex g → ℤ) : (n : ℕ) • F.torsion (fun i => m i / n) = 0 :=
    Hypotheses.map_injective_of_field (model5 A) e rfl (((congrArg _ (map_nsmul F.torsion _ _).symm).trans
      ((F.map_torsion _).trans ((F.kernel _).2 ⟨m, congrArg _ (funext fun i => by
        simp [mul_div_cancel₀])⟩))).trans (map_zero _).symm)
  refine ⟨R, hn ▸ hR, (col N).2 fun k => ?_, fun i k => ?_⟩
  · have up (m : symplecticIndex g → ℤ) : (fun i => (m i / N : ℚ)) = 16 • fun i => (m i / n : ℚ) := funext fun i => by
      simp only [cast, Pi.smul_apply, nsmul_eq_mul]
      push_cast
      field_simp
    rw [up fun i => R i k, up fun i => (1 : Matrix _ _ ℤ) i k, map_nsmul, map_nsmul, smul_comm, law]
  have root := Complex.isPrimitiveRoot_exp n n.ne_zero
  have value (c z : ℤ) : ex (c * ((n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * z) : ℝ)) ^ (2 * n : ℕ) =
      (Complex.exp (2 * Real.pi * Complex.I / n) ^ c) ^ z := by
    rw [ex, ← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← Complex.exp_int_mul, cast]
    congr 1
    push_cast
    field_simp
  have := pair n _ _ _ _ _ _ n.ne_zero (kill _) (kill _) (pt _) (pt _) ((congrArg _ (law i)).trans (pt _))
    ((congrArg _ (law k)).trans (pt _))
  have entry (X Y : Matrix (symplecticIndex g) (symplecticIndex g) ℤ) : (fun a => (X a i : ℝ)) ⬝ᵥ Y.map (↑) *ᵥ (fun a => (X a k : ℝ)) =
      (Xᵀ * Y * X) i k := by
    rw [Matrix.mul_assoc]
    simp only [mul_apply, dotProduct, mulVec, map_apply, transpose_apply, Int.cast_sum, Int.cast_mul]
  simp only [hE, hD, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, entry, transpose_one, Matrix.one_mul,
    Matrix.mul_one] at this
  replace this := ((congrArg σ (value 16 _)).symm.trans this).trans ((congrArg (ex · ^ _) (by simp)).trans
    (value 1 ((Rᵀ * D * R) i k)))
  generalize Complex.exp _ = ζ at root this
  rw [map_zpow₀, h.apply_root_of_unity_eq_pow_character hσ N (by rw [← root.pow_eq_one, cast, pow_mul]; rfl), ← zpow_natCast, ← _root_.zpow_mul,
    ← _root_.zpow_mul, zpow_one] at this
  have := (root.zpow_eq_one_iff_dvd _).1 ((zpow_sub₀ (root.ne_zero n.ne_zero) _ _).trans
    ((div_eq_one_iff_eq (zpow_ne_zero _ (root.ne_zero n.ne_zero))).2 this.symm))
  rwa [cast] at this

private theorem cyclotomic_compat_of_lift_congruences (h : ∀ N : ℕ+, ∃ R : Matrix (symplecticIndex g) (symplecticIndex g) ℤ,
    R.map (↑) = (F.law s).map (· N) ∧ ∀ i k, (16 * N : ℤ) ∣ (Rᵀ * (16 • D) * R) i k - 16 * ((χ s N).val * E i k)) :
    ScalesPolarization (F.law s) (χ s) E D := by
  ext i k N
  obtain ⟨R, hR, h⟩ := h N
  have := h i k
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, ← mul_sub,
    mul_dvd_mul_iff_left (by norm_num), ← ZMod.intCast_eq_intCast_iff_dvd_sub] at this
  replace hR (a b) : F.law s a b N = R a b := (congrFun₂ hR a b).symm
  simpa [mul_apply, hR] using this.symm

theorem polarized_period_galois_compat : PolarizationGaloisCompatible := fun K _ A e g F χ hχ E k hE => by
  obtain ⟨Ω, N, C, hOmegaPos, hN, hP, hC⟩ := exists_polarized_period_normal_form F.periodLattice4 hE.alternating hE.positive
  have det := hE.positive.det_pos.ne'
  have cast (X : Matrix (symplecticIndex g) (symplecticIndex g) ℤ) (R : Type) [CommRing R] : (X.map ((↑) : ℤ → R)).det = X.det :=
    ((Int.castRingHom R).map_det X).symm
  rw [det_mul, cast, mul_ne_zero_iff, Int.cast_ne_zero] at det
  have hDetNe : C.det ≠ 0 := fun z => det.2 (by rw [← hC, det_mul, z, mul_zero])
  obtain ⟨P, hper⟩ := hOmegaPos.exists_differential_equiv_rat
  let T : (symplecticIndex g → ℝ) →ₗ[ℝ] V (Fin g) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (C.map (↑)).mulVecLin
  have hT (x) : N *ᵥ remaining_condition Ω (T x) = F.period *ᵥ fun i => (x i : ℂ) := by
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, remaining_condition]
    congr 3 <;> exact funext fun i => by simp [T, hcLe2, mulVec, dotProduct]
  have hTEq (m : symplecticIndex g → ℤ) : T (fun i => m i) = localShiftPoint ((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr) := by
    ext <;> simp [T, localShiftPoint, mulVec, dotProduct]
  have inj : Function.Injective N.mulVec := mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 hN.isUnit)
  let j : V (Fin g) →+ KernelTestBounds (model5 A) e := (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ remaining_condition Ω a) := by rw [← hper]; rfl
  have hjT (x) : j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ)) := by rw [hj, hT]
  have zero (m : symplecticIndex g → ℤ) : j (T fun i => m i) = 0 := (hjT _).trans ((F.kernel _).2 ⟨m, by simp⟩)
  have t : ExplicitRepresentation (model5 A) Ω j := ⟨F.dim_eq, hOmegaPos, ⟨fun a z => by
      obtain ⟨m, hm⟩ := (F.kernel _).1 ((hj a).symm.trans z)
      exact mem_lattice_iff_eq_integral_shift.2 ⟨_, (P.injective (by rw [hper]; exact inj (by rw [hT, hm]; simp))).trans (hTEq m)⟩,
    C.det.natAbs, Int.natAbs_ne_zero.2 hDetNe, fun l hl => by
      obtain ⟨l, rfl⟩ := mem_lattice_iff_eq_integral_shift.1 hl
      have := zero (C.adjugate *ᵥ Sum.elim l.1 l.2)
      rw [hTEq, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, show localShiftPoint _ = C.det • localShiftPoint l by
        ext <;> simp [localShiftPoint], map_zsmul] at this
      rwa [map_nsmul, natAbs_nsmul_eq_zero]⟩, _, F.parameter, F.exp, N,
    ⟨F.uniformization2.1, F.uniformization2.2, F.uniformization2.3, F.uniformization2.4⟩, hN, hj⟩
  have hsym (x y) : sym (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y := by
    have : E.map ((↑) : ℤ → ℝ) = (C.map (↑))ᵀ * -J (Fin g) ℝ * C.map (↑) := by
      rw [← hC, ← map_J _ (Int.castRingHom ℝ)]
      ext
      simp only [mul_apply, map_apply, transpose_apply, Matrix.neg_apply, Int.cast_sum, Int.cast_mul, Int.cast_neg,
        eq_intCast]
    rw [this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, J, fromBlocks_mulVec]
    simp [T, sym, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]
  have scale (X : Matrix (symplecticIndex g) (symplecticIndex g) ℤ) : (16 • X).map ((↑) : ℤ → ℝ) = (16 : ℝ) • X.map (↑) :=
    ext fun a b => Int.cast_mul 16 (X a b)
  refine ⟨fun s => ?_, fun s h₁ h₂ => ?_⟩
  · obtain ⟨σ, hσ, ⟨H, B, hHSpec, hB, int, pair⟩, -⟩ := exists_galois_pairing_transport t ⟨s.1, s.2⟩
    choose D hD using fun a b => int _ (zero (Pi.single a 1)) _ (zero (Pi.single b 1))
    replace hD (x y) : B (T x) (T y) = x ⬝ᵥ (of D).map (↑) *ᵥ y := by
      rw [← toBilin'_apply', show (of D).map _ = LinearMap.BilinForm.toMatrix' (B.comp T T) from ?_, toBilin'_toMatrix']
      · rfl
      ext a b
      have u (a : symplecticIndex g) : (fun i => ((Pi.single a 1 : _ → ℤ) i : ℝ)) = Pi.single a 1 :=
        funext fun i => by simp [Pi.single_apply]
      simp [← hD, u]
    have lift := pairing_transport_matrix_congruence hχ hσ hjT hsym hD pair
    obtain ⟨E', hE2⟩ : ∃ E', of D = 16 • E' := by
      obtain ⟨R, hR, -, h⟩ := lift 1
      have unit : IsUnit (R.map ((↑) : ℤ → ZMod 16)) :=
        (show _ = _ from hR) ▸ ((Group.isUnit s).map F.law).map (Pi.evalRingHom _ (16 * 1)).mapMatrix
      have : (R.map (↑))ᵀ * (of D).map ((↑) : ℤ → ZMod 16) * R.map (↑) = 0 := by
        ext a b
        simpa [mul_apply] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).2
          ((dvd_sub_left (dvd_mul_right _ _)).1 (h a b))
      rw [unit.mul_left_eq_zero, ((isUnit_transpose _).2 unit).mul_right_eq_zero] at this
      choose E' hE2 using fun a b => (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).1 (congrFun₂ this a b)
      exact ⟨of E', ext fun a b => (hE2 a b).trans (nsmul_eq_mul _ _).symm⟩
    rw [hE2] at lift hD
    have conj := cyclotomic_compat_of_lift_congruences (s := s) fun N => (lift N).imp fun _ h => h.2
    replace hD (x y) : 16 * (x ⬝ᵥ E'.map (↑) *ᵥ y) = (hermitianForm H (remaining_condition Ω (T x)) (remaining_condition Ω (T y))).im := by
      rw [← hB, hD, scale, smul_mulVec,
        dotProduct_smul, smul_eq_mul]
    have re (x y) : 16 * (x ⬝ᵥ (F.complexᵀ * E'.map (↑)) *ᵥ y) = (hermitianForm H (remaining_condition Ω (T x)) (remaining_condition Ω (T y))).re := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hD, show remaining_condition Ω (T (F.complex *ᵥ x)) =
        Complex.I • remaining_condition Ω (T x) from inj (by
          rw [mulVec_smul, hT, hT, ← smul_mulVec, ← F.periodLattice4.1, ← mulVec_mulVec]
          exact congrArg _ (funext fun i => by simp [mulVec, dotProduct]))]
      simp [hermitianForm, mulVec_smul]
    have single (X : Matrix (symplecticIndex g) (symplecticIndex g) ℝ) (a b) : X a b = Pi.single a 1 ⬝ᵥ X *ᵥ Pi.single b 1 := by simp
    refine ⟨E', ext fun a b => Int.cast_injective (α := ℝ) (mul_left_cancel₀ (by norm_num : (16 : ℝ) ≠ 0) ?_),
      (PosSemidef.of_dotProduct_mulVec_nonneg (ext fun a b => mul_left_cancel₀ (by norm_num : (16 : ℝ) ≠ 0) ?_)
        fun x => nonneg_of_mul_nonneg_right ((Complex.nonneg_iff.1 (hHSpec.dotProduct_mulVec_nonneg _)).1.trans_eq
          (re x x).symm) (by norm_num)).posDef_iff_det_ne_zero.2 ?_, conj⟩
    · have := (congrArg (16 * ·) (single (E'.map (↑)) b a)).trans (hD _ _)
      rw [ThetaMultiplierCorrection.hermitian_pair_swap hHSpec.1, Complex.conj_im, ← hD, ← single] at this
      simpa using this
    · rw [conjTranspose_apply, star_trivial, single (_ * _) a b, single (_ * _) b a, re, re,
        ThetaMultiplierCorrection.hermitian_pair_swap hHSpec.1, Complex.conj_re]
    rw [det_mul, cast]
    refine mul_ne_zero det.1 (Int.cast_ne_zero.2 fun z => det.2 (zero_dvd_iff.1 (ProfiniteIntegers2.int_dvd_of_coe_dvd ?_)))
    have := congrArg Matrix.det conj
    rw [det_mul, det_mul, det_smul, cast, cast, z, Int.cast_zero, mul_zero, zero_mul, eq_comm,
      (((Group.isUnit s).map χ).pow _).mul_right_eq_zero] at this
    simp [this]
  obtain ⟨σ, hσ, -, pair⟩ := exists_galois_pairing_transport t ⟨s.1, s.2⟩
  refine cyclotomic_compat_of_lift_congruences fun N => (pairing_transport_matrix_congruence hχ hσ hjT hsym (fun x y => ?_)
    (pair (fun Q hQ => ?_) ?_) N).imp fun _ h => h.2
  · rw [hsym, scale, smul_mulVec, dotProduct_smul,
      smul_eq_mul]
  · obtain ⟨z, hz⟩ := F.uniformization2.surj (Hypotheses.CoordinateFamily.map (model5 A) e rfl Q)
    obtain ⟨m, hm⟩ := (F.kernel (16 • z)).1 ((map_nsmul _ _ _).trans ((congrArg _ hz).trans
      (((map_nsmul (Hypotheses.CoordinateFamily.map (model5 A) e rfl) 16 Q).symm.trans (by
        rw [show 16 = 2 * 8 from rfl, mul_smul, hQ, smul_zero, map_zero]
        rfl)))))
    obtain rfl : F.torsion (fun i => m i / (16 : ℕ+)) = Q := Hypotheses.map_injective_of_field (model5 A) e rfl
      ((F.map_torsion _).trans ((congrArg _ (nsmul_right_injective (show 16 ≠ 0 by norm_num) (by
        beta_reduce
        rw [hm, ← mulVec_smul]
        exact congrArg _ (funext fun i => by simp [mul_div_cancel₀])))).trans hz))
    exact (F.torsionSmulIff s 16 m m).2 (by rw [h₁, one_mulVec])
  · rw [hχ.apply_root_of_unity_eq_pow_character (s := s) hσ 16 (by
      rw [show ((16 : ℕ+) : ℕ) = 4 * 4 from rfl, pow_mul, Complex.I_pow_four, one_pow]), h₂]
    exact pow_one _

end PeriodLatticeRealization
