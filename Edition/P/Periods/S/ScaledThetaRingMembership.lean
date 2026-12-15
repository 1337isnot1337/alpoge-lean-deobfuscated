/- Reading edition
Proves that exponential phases of rational symplectic pairings and scaled theta values lie
in the subring given by a generator basis. Includes elementary exponential and lattice
scaling identities that feed the small-relation calculus.
-/

import P.Periods.R.RationalSymplecticLabelsAndThetaSections
import P.Periods.T.ThetaSectionValuesAtRationalPoints
import P.Periods.S.SymplecticAdjointsOfIntegralPeriodMaps

section

open ArithBounds.CoordinateBoundParameters
namespace PeriodLatticeRealization

open Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ}
    {x z : RealCoordinatePair (Fin h)}
  {B B' : RealCoordinatePair (Fin h) → RealCoordinatePair (Fin h) → ℝ} {F G : RealCoordinatePair (Fin h) →
    ℂ} {v w : RealCoordinatePair (Fin h) →ₗ[ℝ] RealCoordinatePair (Fin h)}

namespace hasControlledLatticePair

theorem mono {R' : Subring ℂ} (b : hasControlledLatticePair r W κ R) (le : R ≤ R') : hasControlledLatticePair r W κ R' :=
  ⟨le b.1, fun t => le (b.2.1 t), fun a => have ⟨h₀, h₁, j, h₂, h₃⟩ := b.2.2 a
    ⟨h₀, fun i => le (h₁ i), j, h₂, le h₃⟩⟩

theorem expPi_sym_rational_mem (b : hasControlledLatticePair r W κ R) (hx : isTorsionPair x)
    (hz : isTorsionPair z) (t : ℤ) : expPiI (t * symplecticPairing3 x z) ∈ R := by
  obtain ⟨q, e⟩ := exists_rat_eq_sym_of_rational hx hz
  simpa [e] using b.2.1 (t * q)

theorem value_mem_filtration (b : hasControlledLatticePair r W κ R) (hx : isTorsionPair x) : κ * theta7 W x ∈ R := by
  obtain ⟨a, rfl⟩ := exists_rat_preimage_of_is_rat hx
  obtain ⟨-, -, c, -⟩ := b.2.2 a
  simpa using (b.2.2 (a - boundedToRationalPair c)).2.1 c

theorem exists_scalar_eq (b : hasControlledLatticePair r W κ R) (hx : isTorsionPair x) :
    ∃ l, ∃ u ∈ R, u * (κ * theta7 W (x + torsion_of_smooth_case r l)) = 1 := by
  obtain ⟨a, rfl⟩ := exists_rat_preimage_of_is_rat hx
  obtain ⟨-, -, c, h₀, h₁⟩ := b.2.2 a
  refine ⟨integerRepresentatives c, _, h₁, ?_⟩
  rw [torsion_of_smooth_case, ← torsion_point_eq_inv_smul_lattice, ← rat_to_real_bounded_pair,
    ← rat_to_real_add]
  exact div_mul_cancel₀ _ h₀

theorem scaledTheta_mem (b : hasControlledLatticePair r W κ R) (k₀ : k ≠ 0) (hx : isTorsionPair x) (l) :
    scaledThetaTranslate W κ k x l ∈ R := by
  have u : isTorsionPair (torsion_of_smooth_case k l) := isRat_inv_nat_smul (lattice_cast_is_torsion l) k₀
  rw [scaledThetaTranslate, twisted_translate, mul_left_comm]
  exact R.mul_mem (by
    simpa using b.expPi_sym_rational_mem u hx 1) (b.value_mem_filtration (torsion_add hx u))

theorem exists_pointFactor_quotient (b : hasControlledLatticePair r W κ R) (hW : IsPeriodMatrix W) (k₀ : k ≠ 0) (l) :
    ∃ u ∈ R, ∃ c : BoundedCoordinatePair (Fin h) k,
    ∀ z, scaledThetaTranslate W κ k z l = u * scaledThetaTranslate W κ k z (integerRepresentatives c) := by
  have := NeZero.mk k₀
  obtain ⟨c, hc⟩ := exists_residue_translation (m := k) l
  obtain ⟨m, hm⟩ := hc 0
  rw [show integerRepresentatives (0 : BoundedCoordinatePair (Fin h) k) = 0 by
    ext <;> simp [integerRepresentatives], zero_add, zero_add] at hm
  have e₁ : torsion_of_smooth_case k l = boundedToRealPair c + integerToRealPair m := by
    rw [torsion_of_smooth_case, hm, lattice_cast_add, lattice_cast_zsmul, smul_add,
      torsion_point_eq_inv_smul_lattice, Int.cast_natCast,
      inv_smul_smul₀ (Nat.cast_ne_zero.2 k₀)]
  have e₂ := twisted_translate_comp 1 (boundedToRealPair c) (integerToRealPair m) (theta7 W)
  rw [hW.theta_lattice_translation, twisted_translate_smul, ← exp_pi_i_int,
    ← inv_smul_eq_iff₀ (exp_pi_i_ne_zero _)] at e₂
  refine ⟨_, R.mul_mem (b.expPi_sym_rational_mem (lattice_cast_is_torsion m)
    (torsion_point_is_torsion c) (-1)) (b.2.1 (m.1 ⬝ᵥ m.2 : ℤ)), c, fun z => ?_⟩
  rw [scaledThetaTranslate, scaledThetaTranslate, e₁, ← e₂, torsion_of_smooth_case,
    ← torsion_point_eq_inv_smul_lattice]
  simp only [Pi.smul_apply, smul_eq_mul, expPiI, ← Complex.exp_neg]
  push_cast
  ring_nf

end hasControlledLatticePair

end PeriodLatticeRealization

end

section

open ArithBounds.CoordinateBoundParameters
namespace PeriodLatticeRealization

open Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ}
    {x z : RealCoordinatePair (Fin h)}
  {B B' : RealCoordinatePair (Fin h) → RealCoordinatePair (Fin h) → ℝ} {F G : RealCoordinatePair (Fin h) →
    ℂ} {v w : RealCoordinatePair (Fin h) →ₗ[ℝ] RealCoordinatePair (Fin h)}
  {Γ : Subgroup (RingAut ℂ)} {X : ArithmeticThetaSystem g k Γ} {N Q' : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair
    (Fin h)} {Q : RealCoordinatePair (Fin h) →ₗ[ℝ] RealCoordinatePair (Fin g)}
  {q : ℕ}

private theorem expPi_nat_mul_eq_pow (n : ℕ) (s : ℂ) : expPiI (n * s) = expPiI s ^ n := by
  rw [expPiI, mul_left_comm, Complex.exp_nat_mul, expPiI]

private theorem latticePoint_nsmul2 (k : ℕ) (m : (Fin h → ℤ) × (Fin h → ℤ)) :
    integerToRealPair (k • m) = k • integerToRealPair m := by
  ext <;> simp [integerToRealPair]

private theorem holomorphic_mul {d d' : ℝ} (hF : IsThetaForm W d F)
    (hG : IsThetaForm W d' G) : IsThetaForm W (d + d') (F * G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨f', hf', e'⟩ := hG
  refine ⟨f * f', hf.mul hf', fun a => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, e, e', Complex.ofReal_add, add_mul, exp_pi_i_add]
  ring

private theorem holomorphic_pow (hF : IsThetaForm W 1 F) (n : ℕ) :
    IsThetaForm W n (F ^ n) := by
  obtain ⟨f, hf, e⟩ := hF
  refine ⟨f ^ n, hf.pow n, fun a => ?_⟩
  rw [Pi.pow_apply, Pi.pow_apply, e, mul_pow, Complex.ofReal_natCast, expPi_nat_mul_eq_pow,
    Complex.ofReal_one, one_mul]

private theorem holomorphic_scaledTheta (hW : IsPeriodMatrix W) (κ : ℂ) (k : ℕ) (l) :
    IsThetaForm W 1 (scaledThetaTranslate W κ k · l) :=
  (hW.theta_is_theta_form.twisted_translate hW _).smul κ

private theorem exists_symplectic_factorization {Ω : Matrix (Fin g) (Fin g) ℂ} (hOmegaPos : IsPeriodMatrix Ω) {d : ℝ}
    {H : RealCoordinatePair (Fin g) → ℂ} (hH : IsThetaForm Ω d H)
    {T : RealCoordinatePair (Fin h) → RealCoordinatePair (Fin g)} {M : Matrix (Fin g) (Fin h) ℂ} (hM : ∀ a,
      periodMap Ω (T a) = M *ᵥ periodMap W a)
    (hB : ∀ a b, B a b = d * symplecticPairing3 (T a) (T b)) :
      ∃ (v : RealCoordinatePair (Fin h) → Fin h → ℂ) (f : (Fin h → ℂ) → ℂ),
      Differentiable ℂ f ∧ (∀ a, H (T a) = expPiI (v a ⬝ᵥ periodMap W a) * f (periodMap W a)) ∧
        ∀ a b, v a ⬝ᵥ periodMap W b = v b ⬝ᵥ periodMap W a + B a b := by
  obtain ⟨f, hf, e⟩ := hH
  refine ⟨fun a => (d : ℂ) • (complexifyVector (T a).1 ᵥ* M), fun z => f (M *ᵥ z),
    hf.comp (differentiable_pi.2 fun j => ?_),
    fun a => ?_, fun a b => ?_⟩
  · simp only [mulVec, dotProduct]
    fun_prop
  · simp only [e, smul_dotProduct, ← dotProduct_mulVec, ← hM, smul_eq_mul]
  · simp only [smul_dotProduct, ← dotProduct_mulVec, ← hM, smul_eq_mul, hB]
    rw [period_dot_swap_of_symm hOmegaPos.1 (T a), Complex.ofReal_mul, mul_add]

private theorem scaledTheta_lattice_shift (hW : IsPeriodMatrix W) (k₀ : k ≠ 0) (z : RealCoordinatePair (Fin h))
    (l m) :
    expPiI (symplecticPairing3 (k • integerToRealPair m) z) * scaledThetaTranslate W κ k
      (z + k • integerToRealPair m) l =
      (-1) ^ (k ^ 2 * (m.1 ⬝ᵥ m.2) : ℤ) * scaledThetaTranslate W κ k z l := by
  have e₁ : expPiI ((2 * symplecticPairing3 (torsion_of_smooth_case k l) (integerToRealPair (k • m)) : ℝ) : ℂ) = 1 := by
    rw [torsion_of_smooth_case, latticePoint_nsmul2, ← Nat.cast_smul_eq_nsmul ℝ, symplectic_smul_left,
      symplectic_smul_right,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 k₀), symplectic_lattice_pair,
        ← exp_pi_i_two_mul_int (l.1 ⬝ᵥ m.2 - l.2 ⬝ᵥ m.1)]
    norm_cast
  have e₂ : (k • m).1 ⬝ᵥ (k • m).2 = k ^ 2 * (m.1 ⬝ᵥ m.2) := by
    rw [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, nsmul_eq_mul, nsmul_eq_mul,
      sq, mul_assoc]
  have e₃ : expPiI (symplecticPairing3 (integerToRealPair (k • m)) z) * expPiI
    (-(symplecticPairing3 (integerToRealPair (k • m)) z : ℝ)) = 1 := by
      rw [← exp_pi_i_add, add_neg_cancel, exp_pi_i_zero]
  rw [← latticePoint_nsmul2, scaledThetaTranslate, scaledThetaTranslate, translated_theta_add_lattice hW,
    e₁, e₂]
  linear_combination (κ * (-1) ^ (k ^ 2 * (m.1 ⬝ᵥ m.2) : ℤ) * twisted_translate 1 (torsion_of_smooth_case k l)
    (theta7 W) z) * e₃

private theorem IsIntegralPeriodEndomorphism.isRat_map_rationalPoint (hWitness : IsIntegralPeriodEndomorphism W v) (k₀ : k ≠ 0) (l) :
    isTorsionPair (v (torsion_of_smooth_case k l)) := by
  obtain ⟨m, hm⟩ := hWitness.integral l
  exact ⟨k, m, k₀, by rw [← map_smul, torsion_of_smooth_case, smul_inv_smul₀ (Nat.cast_ne_zero.2 k₀), hm]⟩

theorem hasSmallHomogeneousRelation.mul (hF : hasSmallHomogeneousRelation W R r t B F) (hG : hasSmallHomogeneousRelation W R r t' B' G) :
    hasSmallHomogeneousRelation W R r (t + t') (B + B') (F * G) := by
  obtain ⟨v, f, hf, e, s⟩ := hF.holomorphic
  obtain ⟨v', f', hf', e', s'⟩ := hG.holomorphic
  refine ⟨⟨v + v', f * f', hf.mul hf', fun a => ?_, fun a b => ?_⟩, fun l x => ?_,
    fun i l => R.mul_mem (hF.value i l) (hG.value i l)⟩
  · rw [Pi.mul_apply, Pi.mul_apply, Pi.add_apply, add_dotProduct, exp_pi_i_add, e, e']
    ring
  · simp only [Pi.add_apply, add_dotProduct, s a b, s' a b, Complex.ofReal_add]
    ring
  · simp only [Pi.add_apply, Pi.mul_apply, Complex.ofReal_add, exp_pi_i_add, pow_add]
    rw [mul_mul_mul_comm, hF.period, hG.period, mul_mul_mul_comm]

theorem hasSmallHomogeneousRelation.pow (hF : hasSmallHomogeneousRelation W R r t B F) (n : ℕ) : hasSmallHomogeneousRelation W R r (n * t) (n • B) (F ^ n) := by
  induction n with
  | zero =>
    exact ⟨⟨0, 1, differentiable_const _, by simp [exp_pi_i_zero], by simp⟩, by
      simp [exp_pi_i_zero], by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul, succ_nsmul, pow_succ]
    exact ih.mul hF

theorem hasSmallHomogeneousRelation.holomorphic_of_form_multiple (hF : hasSmallHomogeneousRelation W R r t B F) (hW : IsPeriodMatrix W) (hB : ∀ a b,
    B a b = n * symplecticPairing3 a b) : IsThetaForm W n F := by
  obtain ⟨v, f, hf, e, s⟩ := hF.holomorphic
  obtain ⟨P, hP⟩ := hW.exists_period_map_equiv
  let u : RealCoordinatePair (Fin h) → Fin h → ℂ := fun a => v a - (n : ℂ) • complexifyVector a.1
  have symm (a b) : u a ⬝ᵥ periodMap W b = u b ⬝ᵥ periodMap W a := by
    simp only [u, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [s a b, hB, period_dot_swap_of_symm hW.1 a b]
    push_cast
    ring
  let c : (Fin h → ℂ) → ℂ := fun z => ∑ j, (u (P.symm (Pi.single j 1)) ⬝ᵥ z) * z j
  have hc (a) : c (periodMap W a) = u a ⬝ᵥ periodMap W a := Finset.sum_congr rfl fun j _ => by
    rw [← symm, ← hP, P.apply_symm_apply, dotProduct_single, mul_one]
  refine ⟨fun z => expPiI (c z) * f z, (differentiable_exp_pi_i.comp ?_).mul hf, fun a => ?_⟩
  · simp only [c, dotProduct]
    fun_prop
  · rw [e, ← mul_assoc, ← exp_pi_i_add, hc, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      Complex.ofReal_natCast,
      add_sub_cancel]

theorem IsIntegralPeriodEndomorphism.smallRelation_adjoint_scaledTheta (hWitness : IsIntegralPeriodEndomorphism W v) (hW : IsPeriodMatrix W)
    (b : hasControlledLatticePair r W κ R) (r₀ : r ≠ 0) (n : ℕ)
    (l) : hasSmallHomogeneousRelation W R r (r * n) (fun a c => symplecticPairing3 (n • a - 2 • v a) (n • c - 2 • v c))
      fun a => scaledThetaTranslate W κ (r ^ 2) (n • a - 2 • v a) l := by
  obtain ⟨M, hM⟩ := hWitness.complex
  let u : RealCoordinatePair (Fin h) →ₗ[ℝ] RealCoordinatePair (Fin h) := n • LinearMap.id - 2 • v
  have lin (m m') (e : v (integerToRealPair m) = integerToRealPair m') :
    u (integerToRealPair m) = integerToRealPair (n • m - 2 • m') := by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, e]
    ext <;> simp [integerToRealPair]
  have hu : IsIntegralPeriodEndomorphism W u := by
    refine ⟨⟨n • 1 - 2 • M, fun a => ?_⟩, fun m => (hWitness.integral m).elim fun m' e => ⟨_, lin m m' e⟩⟩
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, sub_mulVec, smul_mulVec,
      smul_mulVec,
      one_mulVec, ← hM, sub_eq_add_neg, period_map_add, period_map_neg, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Nat.cast_smul_eq_nsmul ℝ, period_map_smul, period_map_smul, Complex.ofReal_natCast,
        Complex.ofReal_natCast,
      Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← sub_eq_add_neg, LinearMap.id_apply]
  change hasSmallHomogeneousRelation W R r (r * n) (fun a c => symplecticPairing3 (u a) (u c)) fun a =>
    scaledThetaTranslate W κ (r ^ 2) (u a) l
  clear_value u
  obtain ⟨M', hM'⟩ := hu.complex
  refine ⟨exists_symplectic_factorization hW (holomorphic_scaledTheta hW κ _ l) hM' fun a c => (one_mul _).symm,
    fun m x => ?_,
    fun i m => b.scaledTheta_mem (pow_ne_zero 2 r₀) (hu.isRat_map_rationalPoint (pow_ne_zero i r₀) m) l⟩
  obtain ⟨m', e⟩ := hWitness.integral m
  obtain ⟨c, hc⟩ : Even ((r : ℤ) ^ 4 * n ^ 2 - r * n) := by
    simp only [Int.even_sub, Int.even_mul, Int.even_pow]
    tauto
  rw [map_add, map_nsmul, lin m m' e, scaledTheta_lattice_shift hW (pow_ne_zero 2 r₀), ← zpow_natCast,
    ← _root_.zpow_mul,
    ← exp_pi_i_int, ← exp_pi_i_int]
  congr 1
  refine exp_pi_i_eq_of_add_two_int (c * (m.1 ⬝ᵥ m.2) + r ^ 4 * (2 * (m'.1 ⬝ᵥ m'.2) - n *
    (m.1 ⬝ᵥ m'.2 + m'.1 ⬝ᵥ m.2))) ?_
  norm_cast
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, sub_dotProduct,
    dotProduct_sub,
    smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  push_cast
  linear_combination (m.1 ⬝ᵥ m.2) * hc

theorem IsIntegralPeriodEndomorphism.smallRelation_sq_scaledTheta (hWitness : IsIntegralPeriodEndomorphism W v) (hW : IsPeriodMatrix W)
    (b : hasControlledLatticePair r W κ R) (r₀ : r ≠ 0) (l) :
    hasSmallHomogeneousRelation W R r 0 (fun a c => 2 * symplecticPairing3 (v a) (v c)) fun a =>
      scaledThetaTranslate W κ (r ^ 2) (v a) l ^ 2 := by
  obtain ⟨M, hM⟩ := hWitness.complex
  refine ⟨exists_symplectic_factorization hW (holomorphic_pow (holomorphic_scaledTheta hW κ _ l) 2) hM fun a c => by
    norm_num, fun m x => ?_,
    fun i m => R.pow_mem (b.scaledTheta_mem (pow_ne_zero 2 r₀) (hWitness.isRat_map_rationalPoint (pow_ne_zero i r₀) m)
      l) 2⟩
  obtain ⟨m', e⟩ := hWitness.integral m
  rw [map_add, map_nsmul, e, Complex.ofReal_mul, Complex.ofReal_ofNat, ← Nat.cast_ofNat (R := ℂ),
    expPi_nat_mul_eq_pow, ← mul_pow,
    scaledTheta_lattice_shift hW (pow_ne_zero 2 r₀), mul_pow, ← zpow_natCast, ← _root_.zpow_mul,
      mul_comm _ ((2 : ℕ) : ℤ),
    _root_.zpow_mul]
  simp

theorem ArithmeticThetaSystem.IsogenyEmbeddingData.smallRelation_of_latticeSection (e : X.IsogenyEmbeddingData W N Q' Q q n) (r₀ : r ≠ 0) {d : ℕ}
    {F : RealCoordinatePair (Fin g) → ℂ}
    (hF : IsLatticeSection X.Ω X.lattice (r ^ 4 * q * d) F) (int : X.IntegralAt2 r R F) :
    hasSmallHomogeneousRelation W R r 0 (fun a c => d * symplecticPairing3 (N (Q a)) (N (Q c))) fun a =>
      F (((r ^ 2 : ℕ) : ℝ)⁻¹ • Q a) := by
  obtain ⟨M, hM⟩ := e.independence.2.2.1
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  refine ⟨exists_symplectic_factorization X.siegelProof hF.1 (M := (((r ^ 2 : ℕ) : ℝ)⁻¹ : ℝ) • M) (fun a =>
    ?_) fun a c => ?_,
    fun m x => ?_, fun i m => ?_⟩
  · rw [period_map_smul, hM, smul_mulVec, Complex.coe_smul]
  · rw [e.pullback, symplectic_smul_left, symplectic_smul_right]
    push_cast
    field_simp
  · obtain ⟨l, hl, el⟩ := e.jet_block_map_eq_top m
    rw [pow_zero, one_mul, ← congrFun (hF.2 l hl) (_ • Q x), twisted_translate, e.pullback, map_add,
      map_nsmul, el, smul_add,
      ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (pow_ne_zero 2 r₀)),
        symplectic_smul_left,
      symplectic_smul_right]
    congr 2
    norm_cast
    push_cast
    field_simp
  · obtain ⟨l, hl, el⟩ := e.jet_block_map_eq_top m
    have r₂ : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 r₀
    have := int (2 + i) (((r ^ (2 + i) : ℕ) : ℚ)⁻¹ • l) (by
      rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 (pow_ne_zero _ r₀))])
    rw [rat_to_real_smul, ← el, pow_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_mul, mul_inv,
      mul_smul] at this
    rwa [torsion_of_smooth_case, map_smul]

theorem ArithmeticThetaSystem.IsogenyEmbeddingData.latticeSection_product_integral (e : X.IsogenyEmbeddingData W N Q' Q q n) (b : hasControlledLatticePair r W κ R)
    (r₀ : r ≠ 0) (l l')
    {d : ℕ} (odd : Odd d) {F : RealCoordinatePair (Fin g) → ℂ} (hF : F = fun a =>
      scaledThetaTranslate W κ (r ^ 2) (N (r ^ 2 • a)) l * scaledThetaTranslate W κ (r ^ 2)
        (N (r ^ 2 • a)) l' ^ d) :
    IsLatticeSection X.Ω X.lattice (r ^ 4 * q * (d + 1)) F ∧ X.IntegralAt2 r R F := by
  obtain ⟨M, hM⟩ := e.independence.1.1
  have k₀ := pow_ne_zero 2 r₀
  have form (a c) :
    symplecticPairing3 (r ^ 2 • N a) (N (r ^ 2 • c)) = (r ^ 4 * q : ℕ) * symplecticPairing3 a c := by
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, symplectic_smul_left,
      symplectic_smul_right, e.pullback]
    push_cast
    ring
  subst hF
  refine ⟨⟨?_, fun m hm => funext fun a => ?_⟩, fun i a ha => ?_⟩
  · have := IsThetaForm.abelianProd (k := (r ^ 4 * q * (d + 1) : ℕ)) X.siegelProof (α := Unit)
      (fun _ => e.siegelProof)
      (fun _ => holomorphic_mul (holomorphic_scaledTheta e.siegelProof κ (r ^ 2) l)
        (holomorphic_pow (holomorphic_scaledTheta e.siegelProof κ (r ^ 2) l') d))
      (fun _ => r ^ 2 • N) (fun _ => r ^ 2 • M) (fun _ a => by
        rw [LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℝ, period_map_smul, hM,
          Complex.ofReal_natCast,
          Nat.cast_smul_eq_nsmul, smul_mulVec]) fun a c => by
        rw [Fintype.sum_unique, LinearMap.smul_apply, LinearMap.smul_apply, ← map_nsmul N _ c, form]
        push_cast
        ring
    simpa only [Fintype.prod_unique, Pi.mul_apply, Pi.pow_apply, LinearMap.smul_apply,
      map_nsmul] using this
  · obtain ⟨u, hu⟩ := e.polysMappingInto m hm
    have s : ((r ^ 4 * q * (d + 1) : ℕ) : ℝ) * (symplecticPairing3 (rationalToRealPair m) a : ℂ) =
        symplecticPairing3 (r ^ 2 • integerToRealPair u) (N (r ^ 2 • a)) + d * symplecticPairing3
          (r ^ 2 • integerToRealPair u) (N (r ^ 2 • a)) := by
      rw [← hu, form]
      push_cast
      ring
    have sign : ((-1 : ℂ) ^ ((r ^ 2 : ℕ) ^ 2 * (u.1 ⬝ᵥ u.2) : ℤ)) ^ (d + 1) = 1 := by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast,
        odd.add_one.neg_one_pow,
        _root_.one_zpow]
    rw [twisted_translate, s, exp_pi_i_add, expPi_nat_mul_eq_pow, smul_add, map_add,
      map_nsmul N _ (rationalToRealPair m), hu, mul_mul_mul_comm, ← mul_pow,
      scaledTheta_lattice_shift e.siegelProof k₀, scaledTheta_lattice_shift e.siegelProof k₀, mul_pow, mul_mul_mul_comm,
        ← pow_succ', sign,
      one_mul]
  · obtain ⟨u, hu⟩ := e.polysMappingInto _ ha
    have rat : isTorsionPair (N (r ^ 2 • rationalToRealPair a)) :=
      ⟨r ^ i, r ^ 2 • u, pow_ne_zero i r₀, by
      rw [latticePoint_nsmul2, ← hu, ← Nat.cast_smul_eq_nsmul ℚ _ a, rat_to_real_smul, Rat.cast_natCast,
        map_nsmul, map_smul, smul_comm]⟩
    exact R.mul_mem (b.scaledTheta_mem k₀ rat l) (R.pow_mem (b.scaledTheta_mem k₀ rat l') d)

end PeriodLatticeRealization

end
