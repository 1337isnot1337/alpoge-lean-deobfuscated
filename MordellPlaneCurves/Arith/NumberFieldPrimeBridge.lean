import MordellPlaneCurves.Arith.NumberFieldWittLift

/-!
# Number-Field Norm Polynomials, Coordinate Relations, and Prime Selection Bridge

Reading edition of project 11:
- `P.M07420` (lines 1–217): integer norm polynomial `Nf` representing `Algebra.norm ℤ` on the
  power basis of `ℤ[θ]` (`exists_normPoly_of_integralBasisModel` / `w739084`).
- `P.M28220` (lines 1–218): lifting algebraic-integer polynomial relations `ρ` to integer
  polynomial relations `ρ'` with explicit coefficient height bounds
  (`exists_intRelations_of_integralBasisModel` / `w968937`).
- `P.M13774` (lines 1–252): deriving `IntWittNullVanishing` at a prime not dividing `M * Δ` from
  `PrimeSelection terminalVanishing` at cutoff `nfBridgeCutoff k`
  (`exists_prime_intWittNullVanishing_of_primeSelection` / `w499050`).
- `P.M78569` (lines 1–39): proof of `number_field_bridge : NumberFieldBridgeProp nfBridgeCutoff`
  (`w631426`).
-/

noncomputable section

namespace MordellPlaneCurvesReading.Arith

open NumberField
open RationalAbcReading
open RationalAbcReading.WeightedPoint

/-! ### Integer Norm Polynomial on the Power Basis of `ℤ[θ]` (`P.M07420`) -/

section NormPolynomial

open Polynomial

-- Project 11 · P.M07420 · lines 15–68
section ModByMonicBounds

variable {f : ℤ[X]} {d : ℕ}

private theorem modByMonic_natDegree_lt (hf : f.Monic) (hd : f.natDegree = d)
    (hdPos : 1 ≤ d) (p : ℤ[X]) : (p %ₘ f).natDegree < d :=
  hd ▸ natDegree_modByMonic_lt p hf (by rintro rfl; simp at hd; omega)

private theorem X_mul_modByMonic_eq (hf : f.Monic) (hd : f.natDegree = d)
    {r : ℤ[X]} (hr : r.natDegree < d) : (X * r) %ₘ f = X * r - C (r.coeff (d - 1)) * f := by
  rw [modByMonic_eq_of_dvd_sub hf (p₂ := X * r - C (r.coeff (d - 1)) * f) ⟨C (r.coeff (d - 1)),
    by ring⟩, modByMonic_eq_self_iff hf, degree_eq_natDegree hf.ne_zero, hd,
    degree_lt_iff_coeff_zero]
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [coeff_sub, coeff_C_mul, coeff_X_mul]
  rcases Nat.lt_or_ge k d with h | h
  · rw [show k = d - 1 by omega, show d - 1 + 1 = f.natDegree by omega, hf.coeff_natDegree,
      mul_one, sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < k),
      coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < k + 1), mul_zero, sub_zero]

private theorem abs_coeff_X_pow_modByMonic_le (hf : f.Monic) (hd : f.natDegree = d)
    (hdPos : 1 ≤ d) {E : ℝ} (_hE0 : 0 ≤ E) (hE : ∀ i, |(f.coeff i : ℝ)| ≤ E) (n b : ℕ) :
    |(((X ^ n : ℤ[X]) %ₘ f).coeff b : ℝ)| ≤ (1 + E) ^ (n + 1 - d) := by
  have h1E : (1 : ℝ) ≤ 1 + E := by linarith
  have hsmall (n : ℕ) (hn : n < d) (b : ℕ) :
      |(((X ^ n : ℤ[X]) %ₘ f).coeff b : ℝ)| ≤ (1 + E) ^ (n + 1 - d) := by
    rw [(modByMonic_eq_self_iff hf).2
      (by rw [degree_X_pow, degree_eq_natDegree hf.ne_zero, hd]; exact_mod_cast hn), coeff_X_pow]
    split_ifs <;> simp [one_le_pow₀ h1E, pow_nonneg (zero_le_one.trans h1E)]
  induction n generalizing b with
  | zero => exact hsmall 0 (by omega) b
  | succ n ih =>
    by_cases hn : n + 1 < d
    · exact hsmall _ hn b
    have hmod : (X ^ (n + 1) : ℤ[X]) %ₘ f = (X * ((X ^ n : ℤ[X]) %ₘ f)) %ₘ f := by
      refine modByMonic_eq_of_dvd_sub hf ⟨X * ((X ^ n : ℤ[X]) /ₘ f), ?_⟩
      linear_combination (-X) * modByMonic_add_div (X ^ n : ℤ[X]) f
    have hX : |((X * ((X ^ n : ℤ[X]) %ₘ f)).coeff b : ℝ)| ≤ (1 + E) ^ (n + 1 - d) := by
      rcases b with _ | b
      · simp [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + E)]
      · rw [coeff_X_mul]; exact ih b
    rw [hmod,
      X_mul_modByMonic_eq hf hd (modByMonic_natDegree_lt hf hd hdPos _),
      coeff_sub, coeff_C_mul, show n + 1 + 1 - d = n + 1 - d + 1 by omega, pow_succ, mul_one_add]
    push_cast
    refine (abs_sub _ _).trans (add_le_add hX ?_)
    rw [abs_mul]
    exact mul_le_mul (ih _) (hE _) (abs_nonneg _) (by positivity)

private theorem pow_eq_sum_modByMonic {A : Type} [CommRing A] {θ : A} (hf : f.Monic)
    (hd : f.natDegree = d) (hdPos : 1 ≤ d) (hθ : aeval θ f = 0) (n : ℕ) :
    θ ^ n = ∑ i : Fin d, ((X ^ n : ℤ[X]) %ₘ f).coeff i • θ ^ (i : ℕ) := by
  have h := congrArg (aeval θ) (modByMonic_add_div (X ^ n : ℤ[X]) f)
  rw [map_add, map_mul, hθ, zero_mul, add_zero, map_pow, aeval_X] at h
  rw [← h, aeval_eq_sum_range' (modByMonic_natDegree_lt hf hd hdPos _), Finset.sum_range]

end ModByMonicBounds

-- Project 11 · P.M07420 · lines 71–215
private def powModCoeff (f : ℤ[X]) (d : ℕ) (i j a : Fin d) : ℤ :=
  ((X ^ ((a : ℕ) + j) : ℤ[X]) %ₘ f).coeff i

private def normMatrix (f : ℤ[X]) (d : ℕ) (m : Fin d → ℤ) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => ∑ a, m a * powModCoeff f d i j a

private def normPoly (f : ℤ[X]) (d : ℕ) : MvPolynomial (Fin d) ℤ :=
  ∑ σ : Equiv.Perm (Fin d), ∑ φ ∈ Fintype.piFinset fun _ : Fin d => Finset.univ,
    MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) * ∏ i, powModCoeff f d (σ i) i (φ i)) *
      ∏ i, MvPolynomial.X (φ i)

private theorem eval_normPoly (f : ℤ[X]) (d : ℕ) (m : Fin d → ℤ) :
    MvPolynomial.eval m (normPoly f d) = (normMatrix f d m).det := by
  simp only [Matrix.det_apply, normPoly, normMatrix, map_sum, map_mul,
    MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X, Matrix.of_apply, Finset.prod_univ_sum,
    Units.smul_def, smul_eq_mul, Finset.mul_sum, Finset.prod_mul_distrib]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun φ _ => ?_
  ring

private theorem totalDegree_normPoly_le (f : ℤ[X]) (d : ℕ) :
    (normPoly f d).totalDegree ≤ d := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun φ _ => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  simp [MvPolynomial.totalDegree_X]

private theorem abs_coeff_normPoly_le (f : ℤ[X]) (d : ℕ) {T : ℝ} (hT0 : 0 ≤ T)
    (hT : ∀ i j a, |(powModCoeff f d i j a : ℝ)| ≤ T) (e : Fin d →₀ ℕ) :
    |((normPoly f d).coeff e : ℝ)| ≤ (d.factorial * d ^ d : ℕ) * T ^ d := by
  have hterm (σ : Equiv.Perm (Fin d)) (φ : Fin d → Fin d) :
      |((MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) * ∏ i, powModCoeff f d (σ i) i (φ i)) *
        ∏ i, MvPolynomial.X (φ i) : MvPolynomial (Fin d) ℤ).coeff e : ℝ)| ≤ T ^ d := by
    have hX : (∏ i, MvPolynomial.X (φ i) : MvPolynomial (Fin d) ℤ) =
        MvPolynomial.monomial (∑ i, Finsupp.single (φ i) 1) 1 := by
      rw [MvPolynomial.monomial_sum_one]; rfl
    rw [hX, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    split_ifs
    · have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      push_cast
      rw [abs_mul, hsign, one_mul, Finset.abs_prod]
      calc ∏ i, |(powModCoeff f d (σ i) i (φ i) : ℝ)| ≤ ∏ _i : Fin d, T := by
            gcongr; exact hT _ _ _
        _ = T ^ d := by simp
    · simp [pow_nonneg hT0]
  simp only [normPoly, MvPolynomial.coeff_sum, Int.cast_sum]
  calc _ ≤ ∑ σ : Equiv.Perm (Fin d), ∑ φ ∈ Fintype.piFinset fun _ : Fin d => Finset.univ,
        T ^ d := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun φ _ => hterm σ φ)
    _ = _ := by simp [Fintype.card_perm, mul_assoc]

private theorem sum_smul_mul_pow {A : Type} [CommRing A] {θ : A} {f : ℤ[X]} {d : ℕ} (hf : f.Monic)
    (hd : f.natDegree = d) (hdPos : 1 ≤ d) (hθ : aeval θ f = 0) (m : Fin d → ℤ) (j : Fin d) :
    (∑ a : Fin d, m a • θ ^ (a : ℕ)) * θ ^ (j : ℕ) =
      ∑ i : Fin d, normMatrix f d m i j • θ ^ (i : ℕ) := by
  calc (∑ a : Fin d, m a • θ ^ (a : ℕ)) * θ ^ (j : ℕ)
      = ∑ a : Fin d, ∑ i : Fin d, (m a * powModCoeff f d i j a) • θ ^ (i : ℕ) := by
        refine Finset.sum_mul .. |>.trans (Finset.sum_congr rfl fun a _ => ?_)
        rw [smul_mul_assoc, ← pow_add, pow_eq_sum_modByMonic hf hd hdPos hθ, Finset.smul_sum]
        simp_rw [smul_smul, powModCoeff]
    _ = ∑ i : Fin d, normMatrix f d m i j • θ ^ (i : ℕ) := by
        rw [Finset.sum_comm]
        simp only [normMatrix, Matrix.of_apply, Finset.sum_smul]

private theorem algebraNorm_eq_det_normMatrix {F : Type} [Field F] [NumberField F] {d : ℕ}
    {θ : 𝓞 F} {f : ℤ[X]} (hf : f.Monic) (hd : f.natDegree = d) (hdPos : 1 ≤ d)
    (hθ : aeval θ f = 0) (hrank : Module.finrank ℚ F = d)
    (hind : LinearIndependent ℤ fun a : Fin d => θ ^ (a : ℕ)) (m : Fin d → ℤ) :
    Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)) = (normMatrix f d m).det := by
  have hQ : LinearIndependent ℚ fun a : Fin d => (θ : F) ^ (a : ℕ) := by
    refine (LinearIndependent.iff_fractionRing ℤ ℚ).1 ?_
    convert hind.map' (algebraMap (𝓞 F) F).toAddMonoidHom.toIntLinearMap
      (LinearMap.ker_eq_bot.2 (FaithfulSMul.algebraMap_injective (𝓞 F) F)) using 1
    ext a
    simp
  have : Nonempty (Fin d) := ⟨⟨0, hdPos⟩⟩
  let B : Module.Basis (Fin d) ℚ F :=
    basisOfLinearIndependentOfCardEqFinrank hQ (by simp [hrank])
  have hB (a : Fin d) : B a = (θ : F) ^ (a : ℕ) := by simp [B]
  have hM : Algebra.leftMulMatrix B (algebraMap (𝓞 F) F (∑ a : Fin d, m a • θ ^ (a : ℕ))) =
      (normMatrix f d m).map (Int.cast : ℤ → ℚ) := by
    ext i j
    have hx : algebraMap (𝓞 F) F (∑ a : Fin d, m a • θ ^ (a : ℕ)) * B j =
        ∑ i : Fin d, ((normMatrix f d m i j : ℤ) : ℚ) • B i := by
      simp_rw [hB, ← map_pow, ← map_mul, sum_smul_mul_pow hf hd hdPos hθ m j, map_sum, map_zsmul,
        Int.cast_smul_eq_zsmul]
    rw [Algebra.leftMulMatrix_eq_repr_mul, hx, B.repr_sum_self]
    simp
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int, Algebra.norm_eq_matrix_det B, hM]
  simpa using (RingHom.map_det (Int.castRingHom ℚ) (normMatrix f d m)).symm

private theorem logHeight_coeff_normPoly_le {F : Type} [Field F] [NumberField F] {d : ℕ}
    {f : ℤ[X]} (hf : f.Monic) (hd : f.natDegree = d) (hdPos : 1 ≤ d)
    (hcoeff : ∀ i, integerLogHeight (f.coeff i) ≤ nfBridgeBaseBound d * discrLogParam F)
    (e : Fin d →₀ ℕ) :
    integerLogHeight ((normPoly f d).coeff e) ≤ nfBridgePolyBound d * discrLogParam F := by
  have hL := one_le_discrLogParam F
  set c : ℝ := nfBridgeBaseBound d * discrLogParam F
  have hc0 : 0 ≤ c := by positivity
  have hE (i : ℕ) : |(f.coeff i : ℝ)| ≤ Real.exp c :=
    (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).1 (hcoeff i))
  have hentry (i j a : Fin d) : |(powModCoeff f d i j a : ℝ)| ≤ Real.exp (1 + c) ^ d := by
    refine (abs_coeff_X_pow_modByMonic_le hf hd hdPos (Real.exp_pos c).le hE _ _).trans ?_
    have h2 : 1 + Real.exp c ≤ Real.exp (1 + c) := by
      rw [Real.exp_add]; nlinarith [Real.add_one_le_exp (1 : ℝ), Real.one_le_exp hc0]
    calc (1 + Real.exp c) ^ ((a : ℕ) + j + 1 - d) ≤ (1 + Real.exp c) ^ d :=
          pow_le_pow_right₀ (by linarith [Real.exp_pos c]) (by omega)
      _ ≤ Real.exp (1 + c) ^ d := by gcongr
  have hK : ((d.factorial * d ^ d : ℕ) : ℝ) ≤ Real.exp (2 * d ^ 2) := by
    calc ((d.factorial * d ^ d : ℕ) : ℝ) ≤ ((d ^ d * d ^ d : ℕ) : ℝ) := by
          gcongr; exact Nat.factorial_le_pow d
      _ ≤ Real.exp d ^ d * Real.exp d ^ d := by
          push_cast; gcongr <;> linarith [Real.add_one_le_exp (d : ℝ)]
      _ = Real.exp (2 * d ^ 2) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
  have hbound := (abs_coeff_normPoly_le f d (by positivity) hentry e).trans
    (mul_le_mul_of_nonneg_right hK (by positivity))
  rw [← pow_mul, ← Real.exp_nat_mul, ← Real.exp_add] at hbound
  refine (Real.log_le_iff_le_exp (by positivity)).2 (max_le (Real.one_le_exp (by positivity))
    (hbound.trans (Real.exp_le_exp.2 ?_)))
  have hpoly : (3 * d ^ 2 + 16 * d ^ 2 * (d + 1) ^ 3 : ℝ) ≤ 16 * (d + 2) ^ 5 := by
    nlinarith [pow_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) 4,
      pow_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) 3, sq_nonneg (d : ℝ)]
  simp only [c, nfBridgeBaseBound, nfBridgePolyBound]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hpoly (zero_le_one.trans hL), sq_nonneg (d : ℝ)]

/-- Construct an integer polynomial `Nf : MvPolynomial (Fin d) ℤ` of degree `≤ d` with bounded
coefficients representing `Algebra.norm ℤ` on the power basis `θ^0, ..., θ^(d-1)` of `ℤ[θ]`.
(`w739084`) -/
theorem exists_normPoly_of_integralBasisModel {F : Type} [Field F] [NumberField F] {d : ℕ}
    {θ : 𝓞 F} {f : Polynomial ℤ} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)}
    (hT : IntegralBasisModel F d θ f Δ co) :
    ∃ Nf : MvPolynomial (Fin d) ℤ, Nf.totalDegree ≤ d ∧
      (∀ a, integerLogHeight (Nf.coeff a) ≤ nfBridgePolyBound d * discrLogParam F) ∧
      ∀ m : Fin d → ℤ,
        MvPolynomial.eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)) := by
  have hdPos : 1 ≤ d := hT.finrank_eq ▸ Module.finrank_pos
  refine ⟨normPoly f d, totalDegree_normPoly_le f d,
    logHeight_coeff_normPoly_le hT.monic hT.natDegree_eq hdPos hT.logHeight_coeff_le,
    fun m => ?_⟩
  rw [eval_normPoly, algebraNorm_eq_det_normMatrix hT.monic hT.natDegree_eq hdPos hT.aeval_eq_zero
    hT.finrank_eq hT.linearIndependent]

end NormPolynomial

/-! ### Lifting `𝓞 F` Polynomial Relations to Integer Polynomial Relations (`P.M28220`) -/

section IntegerRelationLift

open MvPolynomial

-- Project 11 · P.M28220 · lines 13–159
section Substitution

variable {F : Type} [Field F] {d : ℕ} {ι : Type}

private def basisLinCombo (θ : 𝓞 F) (d : ℕ) (l : ι) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)

private def slotProjWeight (ι : Type) (d : ℕ) (q : ι × Fin d) : ι →₀ ℕ := Finsupp.single q.1 1

private theorem isWeightedHomogeneous_basisLinCombo (θ : 𝓞 F) (l : ι) :
    IsWeightedHomogeneous (slotProjWeight ι d) (basisLinCombo θ d l) (Finsupp.single l 1) :=
  IsWeightedHomogeneous.sum _ _ _ fun a _ =>
    (isWeightedHomogeneous_X (𝓞 F) _ (l, a)).C_mul _

private theorem isWeightedHomogeneous_aeval_monomial (θ : 𝓞 F) (m : ι →₀ ℕ) :
    IsWeightedHomogeneous (slotProjWeight ι d)
      (aeval (basisLinCombo θ d) (monomial m (1 : 𝓞 F))) m := by
  classical
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod]
  convert IsWeightedHomogeneous.prod m.support _ (fun l => m l • Finsupp.single l 1)
    fun l _ => (isWeightedHomogeneous_basisLinCombo θ l).pow (m l)
  simp_rw [Finsupp.smul_single_one]
  exact (Finsupp.sum_single m).symm

private theorem homogenizeMvPoly_succ (Δ : 𝓞 F) {k : ℕ} {P : MvPolynomial ι (𝓞 F)}
    (hP : P.totalDegree ≤ k) : homogenizeMvPoly Δ (k + 1) P = C Δ * homogenizeMvPoly Δ k P := by
  unfold homogenizeMvPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [C_mul_monomial, Nat.sub_add_comm ((le_totalDegree hm).trans hP), pow_succ]
  ring_nf

private theorem coeff_aeval_homogenizeMvPoly (θ Δ : 𝓞 F) (e : ℕ) (P : MvPolynomial ι (𝓞 F))
    (n : ι × Fin d →₀ ℕ) :
    (aeval (basisLinCombo θ d) (homogenizeMvPoly Δ e P)).coeff n =
      P.coeff (n.weight (slotProjWeight ι d)) *
        Δ ^ (e - (n.weight (slotProjWeight ι d)).degree) *
        (aeval (basisLinCombo θ d)
          (monomial (n.weight (slotProjWeight ι d)) (1 : 𝓞 F))).coeff n := by
  classical
  have hmono (m : ι →₀ ℕ) (c : 𝓞 F) : aeval (basisLinCombo θ d) (monomial m c) =
      C c * aeval (basisLinCombo θ d) (monomial m (1 : 𝓞 F)) := by
    rw [aeval_monomial, aeval_monomial, map_one, one_mul, algebraMap_eq]
  unfold homogenizeMvPoly
  rw [map_sum, coeff_sum, Finset.sum_eq_single (n.weight (slotProjWeight ι d))]
  · rw [hmono, coeff_C_mul]
    rfl
  · intro m _ hm
    rw [hmono, coeff_C_mul]
    exact mul_eq_zero_of_right _
      ((isWeightedHomogeneous_aeval_monomial θ m).coeff_eq_zero n (Ne.symm hm))
  · intro hm
    rw [hmono, coeff_C_mul, notMem_support_iff.1 hm, zero_mul, zero_mul]

private theorem degree_weight_slotProj (n : ι × Fin d →₀ ℕ) :
    (n.weight (slotProjWeight ι d)).degree = n.degree := by
  induction n using Finsupp.induction_linear with
  | zero => simp
  | add => simp_all
  | single => simp [Finsupp.weight_apply, slotProjWeight]

variable [NumberField F]

private def substScale (θ : 𝓞 F) (d : ℕ) : ℝ := (d + 1) * max 1 (house (θ : F)) ^ d

private theorem one_le_substScale (θ : 𝓞 F) : 1 ≤ substScale θ d :=
  one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (le_max_left _ _))

private theorem house_coeff_mul_basisLinCombo_le (θ : 𝓞 F) {P : MvPolynomial (ι × Fin d) (𝓞 F)}
    {H : ℝ} (hP : ∀ n, house ((P.coeff n : 𝓞 F) : F) ≤ H) (l : ι) (n : ι × Fin d →₀ ℕ) :
    house (((P * basisLinCombo θ d l).coeff n : 𝓞 F) : F) ≤ substScale θ d * H := by
  classical
  have hH : 0 ≤ H := (house_nonneg _).trans (hP 0)
  have hterm (a : Fin d) : house ((((P * (C (θ ^ (a : ℕ)) * X (l, a))).coeff n : 𝓞 F) : F)) ≤
      max 1 (house (θ : F)) ^ d * H := by
    rw [mul_left_comm, coeff_C_mul, coeff_mul_X']
    split_ifs
    · push_cast
      refine (house_mul_le _ _).trans (mul_le_mul ?_ (hP _) (house_nonneg _) (by positivity))
      rw [house_pow]
      exact (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) a.isLt.le)
    · simpa [house] using by positivity
  unfold basisLinCombo substScale
  rw [Finset.mul_sum, coeff_sum]
  push_cast
  refine (house_sum_le_sum_house _ _).trans ((Finset.sum_le_sum fun a _ => hterm a).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (0 : ℝ) ≤ max 1 (house (θ : F)) ^ d * H := by positivity
  nlinarith

private theorem house_coeff_pow_mul_le (θ : 𝓞 F) {P : MvPolynomial (ι × Fin d) (𝓞 F)}
    {H : ℝ} (hP : ∀ n, house ((P.coeff n : 𝓞 F) : F) ≤ H) (l : ι) (b : ℕ) (n : ι × Fin d →₀ ℕ) :
    house (((basisLinCombo θ d l ^ b * P).coeff n : 𝓞 F) : F) ≤ substScale θ d ^ b * H := by
  induction b generalizing n with
  | zero => simpa using hP n
  | succ b ih =>
    rw [pow_succ, mul_right_comm, pow_succ', mul_assoc (substScale θ d)]
    exact house_coeff_mul_basisLinCombo_le θ ih l n

private theorem house_coeff_aeval_monomial_le (θ : 𝓞 F) (m : ι →₀ ℕ) (n : ι × Fin d →₀ ℕ) :
    house (((aeval (basisLinCombo θ d) (monomial m (1 : 𝓞 F))).coeff n : 𝓞 F) : F) ≤
      substScale θ d ^ m.degree := by
  classical
  induction m using Finsupp.induction generalizing n with
  | zero => simpa [coeff_one, house] using by split_ifs <;> simp
  | single_add l b m _ _ ih =>
    rw [← one_mul (1 : 𝓞 F), ← monomial_mul_monomial, ← X_pow_eq_monomial, map_mul, map_pow,
      aeval_X, map_add, Finsupp.degree_single, pow_add]
    exact house_coeff_pow_mul_le θ ih l b n

private theorem logHouse_coeff_aeval_homogenize_le (θ : 𝓞 F) (Δ : ℤ) {k : ℕ}
    {P : MvPolynomial ι (𝓞 F)} {B : ℝ} (hdeg : P.totalDegree ≤ k)
    (hB : ∀ a, Real.log (max 1 (house ((P.coeff a : 𝓞 F) : F))) ≤ B) (n : ι × Fin d →₀ ℕ) :
    Real.log (max 1 (house
        (((aeval (basisLinCombo θ d) (homogenizeMvPoly (Δ : 𝓞 F) k P)).coeff n : 𝓞 F) : F))) ≤
      B + k * (integerLogHeight Δ + Real.log (substScale θ d)) := by
  obtain ⟨m, hm⟩ : ∃ m, n.weight (slotProjWeight ι d) = m := ⟨_, rfl⟩
  set A := max 1 (house ((P.coeff m : 𝓞 F) : F))
  set D := max 1 |(Δ : ℝ)|
  have hA : 1 ≤ A := le_max_left _ _
  have hD : 1 ≤ D := le_max_left _ _
  have hE : 1 ≤ substScale θ d := one_le_substScale θ
  have hbound : house (((aeval (basisLinCombo θ d) (homogenizeMvPoly (Δ : 𝓞 F) k P)).coeff n :
      𝓞 F) : F) ≤ A * D ^ k * substScale θ d ^ k := by
    rw [coeff_aeval_homogenizeMvPoly, hm]
    rcases eq_or_ne (P.coeff m) 0 with h | h
    · simp only [h, zero_mul]
      simpa [house] using by positivity
    have hmDeg : m.degree ≤ k := (le_totalDegree (mem_support_iff.2 h)).trans hdeg
    push_cast
    refine (house_mul_le _ _).trans (mul_le_mul ((house_mul_le _ _).trans
      (mul_le_mul (le_max_right _ _) ?_ (house_nonneg _) (by positivity)))
      ((house_coeff_aeval_monomial_le θ m n).trans (pow_le_pow_right₀ hE hmDeg))
      (house_nonneg _) (by positivity))
    rw [house_pow]
    exact (pow_le_pow_left₀ (house_nonneg _) (by simp [D]) _).trans
      (pow_le_pow_right₀ hD (Nat.sub_le _ _))
  calc Real.log (max 1 _) ≤ Real.log (A * D ^ k * substScale θ d ^ k) :=
        Real.log_le_log (by positivity) (max_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hD)) (one_le_pow₀ hE)) hbound)
    _ = Real.log A + k * integerLogHeight Δ + k * Real.log (substScale θ d) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
          (by positivity), Real.log_pow, Real.log_pow, integerLogHeight]
    _ ≤ B + k * (integerLogHeight Δ + Real.log (substScale θ d)) := by linarith [hB m]

end Substitution

-- Project 11 · P.M28220 · lines 161–216
/-- Lift `𝓞 F`-valued polynomial relations `ρ` of total degree `≤ k` to `ℤ`-valued relations
`ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ` with bounded coefficients. (`w968937`) -/
theorem exists_intRelations_of_integralBasisModel {F : Type} [Field F] [NumberField F] {d : ℕ}
    {θ : 𝓞 F} {f : Polynomial ℤ} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)}
    (hT : IntegralBasisModel F d θ f Δ co) (k : ℕ) {ι κ : Type} (ρ : κ → MvPolynomial ι (𝓞 F))
    (B : ℝ) (hdeg : ∀ i, (ρ i).totalDegree ≤ k)
    (hcoeff : ∀ i a, Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ B) :
    ∃ ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ, (∀ q, (ρ' q).totalDegree ≤ k) ∧
      (∀ q a, integerLogHeight ((ρ' q).coeff a) ≤ B + nfBridgeScaleBound d k * discrLogParam F) ∧
      ∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))
          (homogenizeMvPoly (Δ : 𝓞 F) (k + 1) (ρ i)) := by
  classical
  have hL := one_le_discrLogParam F
  have hC : (k * nfBridgeBaseBound d + k * d + k * d * nfBridgeBaseBound d +
      nfBridgeBaseBound d : ℝ) ≤ nfBridgeScaleBound d k := by
    unfold nfBridgeBaseBound nfBridgeScaleBound
    exact_mod_cast (by ring_nf; omega)
  have hE : Real.log (substScale θ d) ≤ d + d * (nfBridgeBaseBound d * discrLogParam F) := by
    unfold substScale
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < d + 1 by positivity),
      mul_le_mul_of_nonneg_left hT.logHouse_gen_le (Nat.cast_nonneg d)]
  let T (i : κ) := aeval (basisLinCombo θ d) (homogenizeMvPoly (Δ : 𝓞 F) k (ρ i))
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ,
      ∀ q n, (ρ' q).coeff n = co ((T q.1).coeff n) q.2 :=
    ⟨fun q => ∑ n ∈ (T q.1).support, monomial n (co ((T q.1).coeff n) q.2), fun q n => by
      by_cases h : (T q.1).coeff n = 0 <;> simp [coeff_monomial, h]⟩
  refine ⟨ρ', fun q => ?_, fun q n => ?_, fun i => ?_⟩
  · refine Finset.sup_le fun n hn => ?_
    have hnz : (T q.1).coeff n ≠ 0 := fun h => mem_support_iff.1 hn (by simp [hρ', h])
    rw [coeff_aeval_homogenizeMvPoly] at hnz
    change n.degree ≤ k
    rw [← degree_weight_slotProj]
    exact (le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul (left_ne_zero_of_mul hnz)))).trans
      (hdeg q.1)
  · rw [hρ']
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    calc integerLogHeight (co ((T q.1).coeff n) q.2)
        ≤ B + k * (integerLogHeight Δ + Real.log (substScale θ d)) +
            nfBridgeBaseBound d * discrLogParam F :=
          by linarith [hT.logHeight_coord_le ((T q.1).coeff n) q.2,
            logHouse_coeff_aeval_homogenize_le θ Δ (hdeg q.1) (hcoeff q.1) n]
      _ ≤ B + (k * nfBridgeBaseBound d + k * d + k * d * nfBridgeBaseBound d +
          nfBridgeBaseBound d) * discrLogParam F := by
          nlinarith [mul_le_mul_of_nonneg_left (add_le_add hT.logHeight_discr_le hE) hk,
            mul_le_mul_of_nonneg_left hL (mul_nonneg hk (Nat.cast_nonneg d))]
      _ ≤ B + nfBridgeScaleBound d k * discrLogParam F := by gcongr
  · change _ = aeval (basisLinCombo θ d) _
    rw [homogenizeMvPoly_succ _ (hdeg i), map_mul, aeval_C, algebraMap_eq]
    refine MvPolynomial.ext _ _ fun n => ?_
    rw [coeff_C_mul, hT.mul_discr_eq, coeff_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [coeff_C_mul, coeff_map, hρ', eq_intCast, zsmul_eq_mul, mul_comm]

end IntegerRelationLift

/-! ### Deriving `IntWittNullVanishing` from Prime Selection (`P.M13774`) -/

section PrimeSelectionReduction

open MvPolynomial

-- Project 11 · P.M13774 · lines 11–92
private theorem integerLogHeight_zero : integerLogHeight 0 = 0 := by simp [integerLogHeight]

private theorem integerLogHeight_le_of_abs_le {x y : ℤ} (h : |x| ≤ |y|) :
    integerLogHeight x ≤ integerLogHeight y := by
  unfold integerLogHeight
  refine Real.log_le_log (by positivity) (max_le_max le_rfl ?_)
  exact_mod_cast h

private theorem integerLogHeight_abs (x : ℤ) : integerLogHeight |x| = integerLogHeight x := by
  simp [integerLogHeight]

private theorem integerLogHeight_sign_mul (b : Prop) [Decidable b] (x : ℤ) :
    integerLogHeight ((if b then 1 else -1) * x) = integerLogHeight x := by
  split_ifs <;> simp [integerLogHeight]

private theorem nfBridgeCutoff_inequalities {d k : ℕ} (hdk : d ≤ k) :
    20 * k ^ 2 * nfBridgeBaseBound d ≤ nfBridgeCutoff k ∧
      nfBridgeScaleBound d k + 1 ≤ nfBridgeCutoff k ∧
      nfBridgePolyBound d ≤ nfBridgeCutoff k ∧
      20 * d * nfBridgeBaseBound d ≤ nfBridgeCutoff k ∧
      2 * k + 2 ≤ nfBridgeCutoff k ∧
      nfBridgeBaseBound d ≤ nfBridgeCutoff k := by
  have hP : nfBridgeBaseBound d ≤ nfBridgeBaseBound k := by
    unfold nfBridgeBaseBound; gcongr
  have hN : nfBridgePolyBound d ≤ nfBridgePolyBound k := by unfold nfBridgePolyBound; gcongr
  have hB : nfBridgeScaleBound d k ≤ nfBridgeScaleBound k k := by
    unfold nfBridgeScaleBound; gcongr
  have h1 : 0 < nfBridgeBaseBound k := by unfold nfBridgeBaseBound; positivity
  have hS : nfBridgeScaleBound k k + nfBridgePolyBound k + nfBridgeBaseBound k ≤
      nfBridgeCutoff k := Nat.le_mul_of_pos_left _ (by positivity)
  have hk : 20 * k ^ 2 * nfBridgeBaseBound d ≤ nfBridgeCutoff k :=
    Nat.mul_le_mul (by nlinarith) (by omega)
  have hd : 20 * d * nfBridgeBaseBound d ≤ 20 * k ^ 2 * nfBridgeBaseBound d := by
    gcongr; exact hdk.trans (Nat.le_self_pow two_ne_zero k)
  have h2 : 2 * k + 2 ≤ 32 * (k + 1) ^ 2 * 1 := by nlinarith
  have h2' : 32 * (k + 1) ^ 2 * 1 ≤ nfBridgeCutoff k := Nat.mul_le_mul_left _ (by omega)
  exact ⟨hk, by omega, by omega, hd.trans hk, h2.trans h2', by omega⟩

private theorem intCast_eval_mvPoly {σ R : Type} [CommRing R] (x : σ → ℤ)
    (P : MvPolynomial σ ℤ) :
    ((eval x P : ℤ) : R) = eval (fun s => (x s : R)) (map (Int.castRingHom R) P) :=
  (eval₂_comp (Int.castRingHom R) x P).trans (eval_map _ _ P).symm

private theorem eval_aeval_mvPoly {σ τ R : Type} [CommRing R] (x : τ → R)
    (h : σ → MvPolynomial τ R) (P : MvPolynomial σ R) :
    eval x (aeval h P) = eval (fun l => eval x (h l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all

private theorem eval_mul_homogenizeMvPoly {σ R : Type} [CommRing R] (Δ : R) (e : ℕ)
    (P : MvPolynomial σ R) (x : σ → R) (hP : P.totalDegree ≤ e) :
    eval (fun l => Δ * x l) (homogenizeMvPoly Δ e P) = Δ ^ e * eval x P := by
  unfold homogenizeMvPoly
  rw [map_sum, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval_monomial]
  have hmDeg : ∑ i ∈ m.support, m i ≤ e := (le_totalDegree hm).trans hP
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  have : Δ ^ e = Δ ^ (e - ∑ i ∈ m.support, m i) * Δ ^ (∑ i ∈ m.support, m i) := by
    rw [← pow_add, Nat.sub_add_cancel hmDeg]
  rw [this]
  ring

private theorem algebraNorm_intCast_eq {F : Type} [Field F] [NumberField F] (Δ : ℤ) :
    Algebra.norm ℤ (Δ : 𝓞 F) = Δ ^ Module.finrank ℚ F := by
  rw [← RingOfIntegers.rank, ← Algebra.norm_algebraMap, algebraMap_int_eq, eq_intCast]

-- Project 11 · P.M13774 · lines 94–250
/-- Extract a prime `p > nfBridgeCutoff k` not dividing `M * Δ` satisfying `IntWittNullVanishing`
from `PrimeSelection terminalVanishing` at cutoff `nfBridgeCutoff k`. (`w499050`) -/
theorem exists_prime_intWittNullVanishing_of_primeSelection (F : Type) [Field F] [NumberField F]
    (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (n s k J₀ Q : ℕ) (θ : 𝓞 F)
    (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ)
    (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ) (J : ℝ) (z : ι → 𝓞 F)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ)
    (hT : IntegralBasisModel F d θ f Δ co) (hdk : d ≤ k) (hnPos : 0 < n) (hnk : n ≤ k)
    (hNfDeg : Nf.totalDegree ≤ d)
    (hNfCoeff : ∀ a, integerLogHeight (Nf.coeff a) ≤ nfBridgePolyBound d * discrLogParam F)
    (hNfEval : ∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)))
    (hρ'Deg : ∀ q, (ρ' q).totalDegree ≤ k)
    (hρ'Coeff : ∀ q a, integerLogHeight ((ρ' q).coeff a) ≤
      J / (((Q + 1) * nfBridgeCutoff k : ℕ) : ℝ) + nfBridgeScaleBound d k * discrLogParam F)
    (hrel : ∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
      aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))
        (homogenizeMvPoly (Δ : 𝓞 F) (k + 1) (ρ i)))
    (hC : PrimeSelection terminalVanishing (ι × Fin d) (κ × Fin d) Unit n s (nfBridgeCutoff k)
      J₀ Q)
    (hJ₀ : J₀ ≤ J) (hJQ : (((Q + 1) * nfBridgeCutoff k : ℕ) : ℝ) * discrLogParam F ≤ J)
    (hz : ∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ 1 / 5)
    (hρ : ∀ i, (ρ i).totalDegree ≤ k ∧
      (∀ a, (((Q + 1) * nfBridgeCutoff k : ℕ) : ℝ) *
        Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧
      eval z (ρ i) = 0)
    (hu : ∀ j < s, g j ≤ k ∧ integerLogHeight (Algebra.norm ℤ (z (u j))) ≤ J / 5 ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (integerLogHeight (Algebra.norm ℤ (z (u j))) / J))
    (hM : M ≠ 0) (hMJ : integerLogHeight M ≤ k * J) :
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M * Δ ∧ nfBridgeCutoff k < p ∧
      IntWittNullVanishing p n s (nfBridgeCutoff k) ρ' (fun q => τ q.1 + nfBridgeSlack k)
        (fun j => γ j + nfBridgeSlack k * k) (signedNormFactor co Nf z u) g
        (fun q => co (z q.1) q.2) := by
  have hk : 1 ≤ k := by omega
  obtain ⟨hkBase, hScale1, hPoly, hdBase, hk2, hBase⟩ := nfBridgeCutoff_inequalities hdk
  set B := nfBridgeCutoff k
  set z' : ι × Fin d → ℤ := fun q => co (z q.1) q.2
  have hD := one_le_discrLogParam F
  have hW : (0 : ℝ) < (((Q + 1) * B : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos Q.succ_pos (by omega))
  set x := J / (((Q + 1) * B : ℕ) : ℝ) with hx
  have hDx : discrLogParam F ≤ x := by rw [hx, le_div_iff₀ hW]; linarith
  have hJx : Q * (B * x) + B * x = J := by
    have : (((Q + 1) * B : ℕ) : ℝ) * x = J := mul_div_cancel₀ J hW.ne'
    push_cast at this
    linear_combination this
  have hBx0 : 0 ≤ (B : ℝ) * x := mul_nonneg B.cast_nonneg (by linarith)
  have hQBx : (Q : ℝ) * (B * x) ≤ J := by linarith
  have hBxJ : (B : ℝ) * x ≤ J := by linarith [mul_nonneg Q.cast_nonneg hBx0]
  have hc : ∀ c : ℕ, c ≤ B → (c : ℝ) * discrLogParam F ≤ B * x := fun c hc =>
    mul_le_mul (by exact_mod_cast hc) hDx (by linarith) (by positivity)
  have hJ0 : 0 ≤ J := by linarith
  have hQ : ∀ y : ℝ, y ≤ B * x → (Q : ℝ) * y ≤ J := fun y hy =>
    (mul_le_mul_of_nonneg_left hy Q.cast_nonneg).trans hQBx
  have hws : nfBridgeSlack k * (20 * k ^ 2) = 1 := by unfold nfBridgeSlack; field_simp
  have hws0 : 0 ≤ nfBridgeSlack k := by unfold nfBridgeSlack; positivity
  have hwsLe : nfBridgeSlack k ≤ 1 / 20 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith only [this])
  have hMD : integerLogHeight (M * Δ) ≤ B * J := by
    have := hc _ hBase
    have hk1 : ((k : ℝ) + 1) * J ≤ B * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ B)) hJ0
    linarith [integerLogHeight_mul_le M Δ, hT.logHeight_discr_le]
  have hevalU : ∀ j, eval z' (signedNormFactor co Nf z u j) =
      |Δ ^ d * Algebra.norm ℤ (z (u j))| := by
    intro j
    have hNfVal : eval (co (z (u j))) Nf = Δ ^ d * Algebra.norm ℤ (z (u j)) := by
      rw [hNfEval, ← hT.mul_discr_eq, map_mul, algebraNorm_intCast_eq, hT.finrank_eq]
    rw [signedNormFactor, map_mul, eval_C, eval_rename]
    change _ * eval (co (z (u j))) Nf = _
    rw [hNfVal]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h), neg_one_mul]
  refine hC J z' ρ' (fun j _ => signedNormFactor co Nf z u j) (fun j _ => g j)
    (fun q => τ q.1 + nfBridgeSlack k) (fun j => γ j + nfBridgeSlack k * k) (M * Δ) hJ₀ ?_ ?_ ?_
    (mul_ne_zero hM hT.ne_zero) hMD
  · intro q
    have h1 : (nfBridgeBaseBound d : ℝ) * discrLogParam F ≤ nfBridgeSlack k * J := by
      have := hc _ hkBase
      push_cast at this
      have e : (nfBridgeBaseBound d : ℝ) * discrLogParam F =
          nfBridgeSlack k * (20 * k ^ 2 * nfBridgeBaseBound d * discrLogParam F) := by
        linear_combination (-(nfBridgeBaseBound d * discrLogParam F)) * hws
      rw [e]
      exact mul_le_mul_of_nonneg_left (this.trans hBxJ) hws0
    exact ⟨by linarith [hT.logHeight_coord_le (z q.1) q.2, (hz q.1).1],
      by linarith [(hz q.1).2]⟩
  · intro q
    refine ⟨⟨(hρ'Deg q).trans (by omega), fun m => hQ _ ?_⟩, ?_⟩
    · have h1 : (nfBridgeScaleBound d k : ℝ) * discrLogParam F ≤ nfBridgeScaleBound d k * x := by
        gcongr
      have h2 : ((nfBridgeScaleBound d k + 1 : ℕ) : ℝ) * x ≤ B * x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hScale1) (by linarith)
      push_cast at h2
      linarith [hρ'Coeff q m]
    · obtain ⟨i, b⟩ := q
      have H := congrArg (eval fun q => (z' q : 𝓞 F)) (hrel i)
      have hl : (fun l => eval (fun q => (z' q : 𝓞 F)) (∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))) =
          fun l => (Δ : 𝓞 F) * z l := by
        funext l
        simp [z', hT.mul_discr_eq, mul_comm]
      rw [eval_aeval_mvPoly, hl, eval_mul_homogenizeMvPoly _ _ _ _ ((hρ i).1.trans k.le_succ),
        (hρ i).2.2, mul_zero, map_sum] at H
      refine Fintype.linearIndependent_iff.1 hT.linearIndependent
        (fun c => eval z' (ρ' (i, c))) (Eq.trans ?_ H) b
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, eval_C, zsmul_eq_mul, intCast_eval_mvPoly, mul_comm]
  · intro j hj
    obtain ⟨hgk, hnormJ, hγ0, hγ⟩ := hu j hj
    have hnormNe : Algebra.norm ℤ (z (u j)) ≠ 0 := by
      intro h0
      rw [h0, integerLogHeight_zero, zero_div, mul_zero] at hγ
      have : (0 : ℝ) < 1 / k := by positivity
      linarith
    have hnormLe : integerLogHeight (Algebra.norm ℤ (z (u j))) ≤
        integerLogHeight (Δ ^ d * Algebra.norm ℤ (z (u j))) := by
      apply integerLogHeight_le_of_abs_le
      rw [abs_mul, abs_pow]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (Int.one_le_abs hT.ne_zero))
    have hprodLe : integerLogHeight (Δ ^ d * Algebra.norm ℤ (z (u j))) ≤ J / 4 := by
      have e1 : (d : ℝ) * integerLogHeight Δ ≤ d * (nfBridgeBaseBound d * discrLogParam F) := by
        gcongr; exact hT.logHeight_discr_le
      have e2 := hc _ hdBase
      push_cast at e2
      linarith [integerLogHeight_mul_le (Δ ^ d) (Algebra.norm ℤ (z (u j))),
        integerLogHeight_pow_le Δ d]
    refine ⟨fun _ => ⟨⟨?_, fun m => hQ _ ?_⟩, by omega, ?_, ?_⟩,
      fun a b h => (h (Subsingleton.elim a b)).elim, by positivity, ?_⟩
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_rename_le _ _).trans (by omega)
    · unfold signedNormFactor
      rw [coeff_C_mul, integerLogHeight_sign_mul]
      have hinj : Function.Injective fun a : Fin d => (u j, a) := fun a b h => congrArg Prod.snd h
      have hb : integerLogHeight ((rename (fun a => (u j, a)) Nf).coeff m) ≤
          nfBridgePolyBound d * discrLogParam F := by
        by_cases h : ∃ b : Fin d →₀ ℕ, b.mapDomain (fun a => (u j, a)) = m
        · obtain ⟨b, rfl⟩ := h
          rw [coeff_rename_mapDomain _ hinj]
          exact hNfCoeff b
        · rw [coeff_rename_eq_zero _ Nf m fun b hb => (h ⟨b, hb⟩).elim, integerLogHeight_zero]
          exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
      exact hb.trans (hc _ hPoly)
    · rw [hevalU]
      exact abs_pos.2 (mul_ne_zero (pow_ne_zero _ hT.ne_zero) hnormNe)
    · rw [hevalU, integerLogHeight_abs]
      exact hprodLe
    · rw [Fintype.sum_unique, hevalU, integerLogHeight_abs]
      have e1 : nfBridgeSlack k * k = 1 / 20 * (1 / k) := by unfold nfBridgeSlack; field_simp
      have e2 : 1 / (B : ℝ) ≤ 1 / (2 * k) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : 2 * k ≤ B))
      have ehalf : 1 / (2 * (k : ℝ)) = 1 / 2 * (1 / k) := by ring
      have hmono : (g j : ℝ) * (integerLogHeight (Algebra.norm ℤ (z (u j))) / J) ≤
          g j * (integerLogHeight (Δ ^ d * Algebra.norm ℤ (z (u j))) / J) := by
        gcongr
      have : (0 : ℝ) < 1 / k := by positivity
      linarith

end PrimeSelectionReduction

/-! ### Proof of `NumberFieldBridgeProp nfBridgeCutoff` (`P.M78569`) -/

section NumberFieldBridge

-- Project 11 · P.M78569 · lines 16–37
/-- Unconditional proof of `NumberFieldBridgeProp nfBridgeCutoff`: transferring
`PrimeSelection terminalVanishing` at cutoff `nfBridgeCutoff k` to
`NumberFieldPrimeSelectionBound` at cutoff `k`. (`w631426`) -/
theorem number_field_bridge : NumberFieldBridgeProp nfBridgeCutoff := by
  refine ⟨sq_le_nfBridgeCutoff, ?_⟩
  intro d ι κ _ _ n s k J₀ Q _ _ hdk hnPos hnk _ hC F _ _ hF J z ρ u g τ γ M hJ₀ hJQ hz hρ hu hM
    hMJ
  classical
  obtain ⟨θ, f, Δ, co, hT⟩ := exists_integralBasisModel F d hF
  obtain ⟨Nf, hNfDeg, hNfCoeff, hNfEval⟩ := exists_normPoly_of_integralBasisModel hT
  have hQ : (0 : ℝ) < ((Q + 1) * nfBridgeCutoff k : ℕ) := by
    have : 0 < nfBridgeCutoff k := by
      unfold nfBridgeCutoff nfBridgeBaseBound; positivity
    positivity
  obtain ⟨ρ', hρ'Deg, hρ'Coeff, hrel⟩ :=
    exists_intRelations_of_integralBasisModel hT k ρ (J / ((Q + 1) * nfBridgeCutoff k : ℕ))
      (fun i => (hρ i).1) (fun i a => (le_div_iff₀' hQ).2 ((hρ i).2.1 a))
  obtain ⟨p, hp, hMD, hkp, hint⟩ := exists_prime_intWittNullVanishing_of_primeSelection F d ι κ n s
    k J₀ Q θ f Δ co Nf ρ' J z ρ u g τ γ M hT hdk hnPos hnk hNfDeg hNfCoeff hNfEval hρ'Deg hρ'Coeff
    hrel hC hJ₀ hJQ hz hρ hu hM hMJ
  have hpΔ : ¬ (p : ℤ) ∣ Δ := fun h => hMD (dvd_mul_of_dvd_right h M)
  obtain ⟨σ, hσ⟩ := exists_wittEmbeddings_prod_eq_norm hT p hpΔ
  refine ⟨p, hp, σ, fun h => hMD (dvd_mul_of_dvd_left h Δ), ?_, hσ,
    nfWittNullVanishing_of_intWittNullVanishing hT hNfEval (fun i => (hρ i).1) hrel hpΔ hσ hint⟩
  exact (Nat.le_self_pow two_ne_zero k).trans (sq_le_nfBridgeCutoff k) |>.trans_lt hkp

end NumberFieldBridge

end MordellPlaneCurvesReading.Arith
