/- Reading edition
Shows theta constants with characteristics and their period derivatives admit Fourier
expansions in the Siegel variable with algebraic coefficients, indexed by semidefinite
symmetric forms with finite fibers.
-/

module
public import P.AbelianHeights.S.SiegelFourierExpansionAlgebra

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex MvPolynomial Filter Topology

namespace SiegelFourier

variable {g : ℕ}

def imQuadForm (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℝ) : ℝ :=
  ∑ j, ∑ k, u j * (τ j k).im * u k

theorem imQuadForm_eq_dotProduct (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℝ) :
    imQuadForm τ u = star u ⬝ᵥ ((τ.map Complex.im) *ᵥ u) := by
  simp only [imQuadForm, dotProduct, mulVec, Matrix.map_apply, star_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem imQuadForm_smul (τ : Matrix (Fin g) (Fin g) ℂ) (r : ℝ) (u : Fin g → ℝ) :
    imQuadForm τ (r • u) = r ^ 2 * imQuadForm τ u := by
  simp only [imQuadForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem sum_sq_le_card_mul_norm_sq2 (u : Fin g → ℝ) : ∑ j, u j ^ 2 ≤ g * ‖u‖ ^ 2 := by
  have h : ∀ j ∈ (Finset.univ : Finset (Fin g)), u j ^ 2 ≤ ‖u‖ ^ 2 := by
    intro j _
    have h1 : ‖u j‖ ≤ ‖u‖ := norm_le_pi_norm u j
    rw [Real.norm_eq_abs] at h1
    rw [← sq_abs (u j)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc ∑ j, u j ^ 2 ≤ ∑ _j : Fin g, ‖u‖ ^ 2 := Finset.sum_le_sum h
    _ = g * ‖u‖ ^ 2 := by simp

theorem exists_imQuadForm_lower_bound {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) :
    ∃ l : ℝ, 0 < l ∧ ∀ u : Fin g → ℝ,
      l * ∑ j, u j ^ 2 ≤ ∑ j, ∑ k, u j * (τ j k).im * u k := by
  rcases Nat.eq_zero_or_pos g with hg | hg
  · subst hg
    exact ⟨1, one_pos, fun u => by simp⟩
  have hpos : ∀ u : Fin g → ℝ, u ≠ 0 → 0 < imQuadForm τ u := by
    intro u hu
    rw [imQuadForm_eq_dotProduct]
    exact hτ.2.dotProduct_mulVec_pos hu
  have hcont : Continuous (imQuadForm τ) := by
    unfold imQuadForm
    fun_prop
  have hSphereNonempty : (Metric.sphere (0 : Fin g → ℝ) 1).Nonempty := by
    refine ⟨fun _ => 1, ?_⟩
    have : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
    simp [pi_norm_const]
  obtain ⟨u₀, hu0Mem, hu0Min⟩ :=
    (isCompact_sphere (0 : Fin g → ℝ) 1).exists_isMinOn hSphereNonempty hcont.continuousOn
  have huZeroNe : u₀ ≠ 0 := by
    rintro rfl
    simp at hu0Mem
  set m := imQuadForm τ u₀ with hm
  have hmPos : 0 < m := hpos u₀ huZeroNe
  have hgPos : (0 : ℝ) < g := by exact_mod_cast hg
  refine ⟨m / g, div_pos hmPos hgPos, fun u => ?_⟩
  change m / g * ∑ j, u j ^ 2 ≤ imQuadForm τ u
  by_cases hu : u = 0
  · subst hu
    simp [imQuadForm]
  have hr : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hNormalizedMem : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  have h1 : m ≤ imQuadForm τ (‖u‖⁻¹ • u) := hu0Min hNormalizedMem
  have h2 : imQuadForm τ u = ‖u‖ ^ 2 * imQuadForm τ (‖u‖⁻¹ • u) := by
    rw [imQuadForm_smul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul]
  have h3 := sum_sq_le_card_mul_norm_sq2 u
  rw [h2]
  calc m / g * ∑ j, u j ^ 2 ≤ m / g * (g * ‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (div_pos hmPos hgPos).le
    _ = ‖u‖ ^ 2 * m := by field_simp
    _ ≤ ‖u‖ ^ 2 * imQuadForm τ (‖u‖⁻¹ • u) := mul_le_mul_of_nonneg_left h1 (by positivity)

theorem summable_pi_prod4 {g : ℕ} (h : Fin g → ℤ → ℝ) (h0 : ∀ j n, 0 ≤ h j n)
    (hs : ∀ j, Summable (h j)) : Summable (fun n : Fin g → ℤ => ∏ j, h j (n j)) := by
  induction g with
  | zero => exact (hasSum_fintype _).summable
  | succ g ih =>
    have hIH := ih (fun j => h j.succ) (fun j n => h0 _ n) (fun j => hs _)
    have hTerm10 := Summable.mul_of_nonneg (hs 0) hIH (fun n => h0 0 n)
      (fun n => Finset.prod_nonneg fun j _ => h0 _ _)
    rw [← (Fin.consEquiv fun _ : Fin (g + 1) => ℤ).summable_iff]
    refine hTerm10.congr fun x => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

theorem summable_gaussian_shift2 {c : ℝ} (hc : 0 < c) (a : ℝ) :
    Summable (fun n : ℤ => Real.exp (-(c * ((n : ℝ) + a) ^ 2))) := by
  have hT : 0 < c / Real.pi := div_pos hc Real.pi_pos
  refine (summable_pow_mul_jacobiTheta₂_term_bound (|a| * c / Real.pi) hT 0).of_nonneg_of_le
    (fun n => (Real.exp_pos _).le) fun n => ?_
  simp only [pow_zero, one_mul]
  rw [Real.exp_le_exp, Int.cast_abs]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have key : -Real.pi * (c / Real.pi * (n : ℝ) ^ 2 - 2 * (|a| * c / Real.pi) * |(n : ℝ)|) =
      -(c * ((n : ℝ) ^ 2 - 2 * |a| * |(n : ℝ)|)) := by
    field_simp
  rw [key, neg_le_neg_iff]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  have h1 : -(|a| * |(n : ℝ)|) ≤ a * n := by
    rw [← abs_mul]
    exact neg_abs_le _
  nlinarith [sq_nonneg a]

theorem summable_poly_gaussian2 {l : ℝ} (hl : 0 < l) (α : Fin g → ℝ) :
    Summable (fun n : Fin g → ℤ => (1 + ∑ j, ((n j : ℝ) + α j) ^ 2) *
      Real.exp (-(l * ∑ j, ((n j : ℝ) + α j) ^ 2))) := by
  have hbase : Summable (fun n : Fin g → ℤ => ∏ j, Real.exp (-(l / 2 * ((n j : ℝ) + α j) ^ 2))) :=
    summable_pi_prod4 (fun j n => Real.exp (-(l / 2 * ((n : ℝ) + α j) ^ 2)))
      (fun _ _ => (Real.exp_pos _).le) fun j => summable_gaussian_shift2 (half_pos hl) (α j)
  refine (hbase.mul_left (1 + 2 / l)).of_nonneg_of_le (fun n => ?_) fun n => ?_
  · have : 0 ≤ ∑ j, ((n j : ℝ) + α j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  · rw [← Real.exp_sum]
    set s := ∑ j, ((n j : ℝ) + α j) ^ 2 with hs
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum : ∑ j, -(l / 2 * ((n j : ℝ) + α j) ^ 2) = -(l / 2 * s) := by
      rw [hs, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [hsum]
    have e1 : Real.exp (-(l * s)) = Real.exp (-(l / 2 * s)) * Real.exp (-(l / 2 * s)) := by
      rw [← Real.exp_add]
      ring_nf
    have e2 : l / 2 * s ≤ Real.exp (l / 2 * s) := by
      have := Real.add_one_le_exp (l / 2 * s)
      linarith
    have hExpBound : s * Real.exp (-(l / 2 * s)) ≤ 2 / l := by
      have hx : Real.exp (l / 2 * s) * Real.exp (-(l / 2 * s)) = 1 := by
        rw [← Real.exp_add]; simp
      have : l / 2 * s * Real.exp (-(l / 2 * s)) ≤ 1 := by
        calc l / 2 * s * Real.exp (-(l / 2 * s))
            ≤ Real.exp (l / 2 * s) * Real.exp (-(l / 2 * s)) :=
              mul_le_mul_of_nonneg_right e2 (Real.exp_pos _).le
          _ = 1 := hx
      rw [le_div_iff₀ hl]
      nlinarith
    have hExpLeOne : Real.exp (-(l / 2 * s)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ l / 2 * s := by positivity
      linarith
    rw [e1]
    have hE := Real.exp_pos (-(l / 2 * s))
    nlinarith [mul_le_mul_of_nonneg_right hExpBound hE.le, mul_le_mul_of_nonneg_right hExpLeOne hE.le]

def symmetricMultiplicity (p : SymmetricIndex g) : ℤ := if p.1.1 = p.1.2 then 1 else 2

theorem sum_symmetric_index_eq {R : Type*} [CommRing R] (f : Fin g → Fin g → R)
    (hf : ∀ j k, f j k = f k j) :
    ∑ p : SymmetricIndex g, (symmetricMultiplicity p : R) * f p.1.1 p.1.2 = ∑ j, ∑ k, f j k := by
  rw [← Fintype.sum_prod_type']
  have h1 : ∑ p : SymmetricIndex g, (symmetricMultiplicity p : R) * f p.1.1 p.1.2 =
      ∑ q ∈ Finset.univ.filter (fun q : Fin g × Fin g => q.1 ≤ q.2),
        ((if q.1 = q.2 then 1 else 2 : ℤ) : R) * f q.1 q.2 := by
    rw [Finset.sum_subtype (Finset.univ.filter (fun q : Fin g × Fin g => q.1 ≤ q.2))
      (p := fun q => q.1 ≤ q.2) (by simp)]
    rfl
  rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin g × Fin g => q.1 ≤ q.2)]
  have h2 : ∑ q ∈ Finset.univ.filter (fun q : Fin g × Fin g => ¬ q.1 ≤ q.2), f q.1 q.2 =
      ∑ q ∈ Finset.univ.filter (fun q : Fin g × Fin g => q.1 < q.2), f q.1 q.2 := by
    refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_ <;> simp [hf]
  have h3 : ∑ q ∈ Finset.univ.filter (fun q : Fin g × Fin g => q.1 < q.2), f q.1 q.2 =
      ∑ q ∈ Finset.univ.filter (fun q : Fin g × Fin g => q.1 ≤ q.2),
        (if q.1 = q.2 then 0 else f q.1 q.2) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : q.1 = q.2
    · simp [h]
    · simp [h, lt_iff_le_and_ne]
  rw [h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> push_cast <;> ring

def scaledIndex {M : ℕ} (c : ThetaCharacteristic g M) (n : Fin g → ℤ) (j : Fin g) : ℤ :=
  M * n j + ((c.1 j : ℕ) : ℤ)

def fourierIndex {M : ℕ} (c : ThetaCharacteristic g M) (n : Fin g → ℤ) : SymmetricIndex g → ℤ :=
  fun p => symmetricMultiplicity p * scaledIndex c n p.1.1 * scaledIndex c n p.1.2

theorem fourierIndex_semidefinite {M : ℕ} (c : ThetaCharacteristic g M) (n : Fin g → ℤ) :
    IsSemidefiniteIndex (fourierIndex c n) := by
  intro x
  have h := sum_symmetric_index_eq (R := ℝ)
    (fun j k => (scaledIndex c n j : ℝ) * x j * ((scaledIndex c n k : ℝ) * x k))
    (fun j k => by ring)
  have h2 : ∑ p : SymmetricIndex g, (fourierIndex c n p : ℝ) * x p.1.1 * x p.1.2 =
      (∑ j, (scaledIndex c n j : ℝ) * x j) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, ← h]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [fourierIndex]
    push_cast
    ring
  rw [h2]
  positivity

def shiftedLatticePoint2 {M : ℕ} (c : ThetaCharacteristic g M) (n : Fin g → ℤ) (j : Fin g) : ℝ :=
  n j + ((c.1 j : ℕ) : ℝ) / M

theorem dualJoint_eq_coe {M : ℕ} (c : ThetaCharacteristic g M) (n : Fin g → ℤ) :
    dual_joint_imported c n = fun j => ((shiftedLatticePoint2 c n j : ℝ) : ℂ) := by
  funext j
  simp [dual_joint_imported, shiftedLatticePoint2]

theorem scaledIndex_eq_mul {M : ℕ} (hM : 0 < M) (c : ThetaCharacteristic g M) (n : Fin g → ℤ)
    (j : Fin g) : ((scaledIndex c n j : ℤ) : ℂ) = M * dual_joint_imported c n j := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [scaledIndex, dual_joint_imported]
  push_cast
  field_simp

theorem siegelFourierTerm_fourierIndex {M : ℕ} (hM : 0 < M) (c : ThetaCharacteristic g M)
    (n : Fin g → ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    siegelFourierTerm (2 * M ^ 2) (fourierIndex c n) τ =
      exp (Real.pi * I * (dual_joint_imported c n ⬝ᵥ τ *ᵥ dual_joint_imported c n)) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h := sum_symmetric_index_eq (R := ℂ)
    (fun j k => (scaledIndex c n j : ℂ) * τ j k * scaledIndex c n k)
    (fun j k => by rw [hτ.apply j k]; ring)
  have hsum : ∑ p : SymmetricIndex g, (fourierIndex c n p : ℂ) * τ p.1.1 p.1.2 =
      (M : ℂ) ^ 2 * (dual_joint_imported c n ⬝ᵥ τ *ᵥ dual_joint_imported c n) := by
    calc ∑ p : SymmetricIndex g, (fourierIndex c n p : ℂ) * τ p.1.1 p.1.2
        = ∑ p : SymmetricIndex g, (symmetricMultiplicity p : ℂ) * ((scaledIndex c n p.1.1 : ℂ) *
            τ p.1.1 p.1.2 * scaledIndex c n p.1.2) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [fourierIndex]
          push_cast
          ring
      _ = ∑ j, ∑ k, (scaledIndex c n j : ℂ) * τ j k * scaledIndex c n k := h
      _ = (M : ℂ) ^ 2 * (dual_joint_imported c n ⬝ᵥ τ *ᵥ dual_joint_imported c n) := by
          simp only [scaledIndex_eq_mul hM, dotProduct, mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          ring
  unfold siegelFourierTerm
  rw [hsum]
  congr 1
  push_cast
  field_simp

def characterPhase {M : ℕ} (c : ThetaCharacteristic g M) (n : Fin g → ℤ) : ℂ :=
  exp (2 * Real.pi * I * (dual_joint_imported c n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M))

theorem characterPhase_isAlgebraic {M : ℕ} (hM : 0 < M) (c : ThetaCharacteristic g M)
    (n : Fin g → ℤ) : IsAlgebraic ℚ (characterPhase c n) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have key : ((M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I *
      (dual_joint_imported c n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M)) =
      ((∑ j, scaledIndex c n j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I) := by
    simp only [dotProduct, scaledIndex, dual_joint_imported, Finset.mul_sum]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have hRootPow : characterPhase c n ^ (M ^ 2) = 1 := by
    rw [characterPhase, ← Complex.exp_nat_mul, key, Complex.exp_int_mul_two_pi_mul_I]
  refine ⟨Polynomial.X ^ (M ^ 2) - Polynomial.C 1,
    Polynomial.X_pow_sub_C_ne_zero (by positivity) 1, ?_⟩
  simp [hRootPow]

theorem norm_characterPhase {M : ℕ} (c : ThetaCharacteristic g M) (n : Fin g → ℤ) :
    ‖characterPhase c n‖ = 1 := by
  have h : (dual_joint_imported c n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M) =
      ((∑ j, shiftedLatticePoint2 c n j * (((c.2 j : ℕ) : ℝ) / M) : ℝ) : ℂ) := by
    rw [dualJoint_eq_coe]
    simp [dotProduct]
  rw [characterPhase, h, Complex.norm_exp]
  simp

theorem im_quadratic_form_eq_double_sum (τ : Matrix (Fin g) (Fin g) ℂ) (r : Fin g → ℝ) :
    ((fun j => (r j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (r j : ℂ)).im =
      ∑ j, ∑ k, r j * (τ j k).im * r k := by
  simp only [dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp [Complex.mul_im]
  ring

theorem theta_constant_eq_tsum_exp_mul_phase {M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (c : ThetaCharacteristic g M) :
    thetaConstant M τ c = ∑' n : Fin g → ℤ,
      exp (Real.pi * I * (dual_joint_imported c n ⬝ᵥ τ *ᵥ dual_joint_imported c n)) * characterPhase c n := by
  simp only [thetaConstant, thetaSeries, characterPhase, Pi.zero_apply, zero_add,
    ← Complex.exp_add]
  rfl

theorem isAlgebraic_tsum_finite {N : Type*} (hN : Finite N) (d : N → ℂ)
    (hd : ∀ n, IsAlgebraic ℚ (d n)) : IsAlgebraic ℚ (∑' n, d n) := by
  have := Fintype.ofFinite N
  rw [tsum_fintype, algebraic_iff_mem_integral_closure]
  exact Subalgebra.sum_mem _ fun n _ => algebraic_iff_mem_integral_closure.mp (hd n)

theorem fourierIndex_fiber_finite {M : ℕ} (hM : 0 < M) (c : ThetaCharacteristic g M)
    (T : SymmetricIndex g → ℤ) : Set.Finite {n : Fin g → ℤ | fourierIndex c n = T} := by
  let B : Fin g → ℤ := fun j => T ⟨(j, j), le_rfl⟩
  refine (Fintype.piFinset fun j => Finset.Icc (-B j) (B j)).finite_toSet.subset ?_
  intro n hn
  change fourierIndex c n = T at hn
  simp only [Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_coe]
  intro j
  have hdiag : scaledIndex c n j * scaledIndex c n j = B j := by
    simp [B, ← hn, fourierIndex, symmetricMultiplicity]
  have ha0 : (0 : ℤ) ≤ ((c.1 j : ℕ) : ℤ) := by positivity
  have haM : ((c.1 j : ℕ) : ℤ) < M := by exact_mod_cast (c.1 j).isLt
  have hM1 : (1 : ℤ) ≤ M := by exact_mod_cast hM
  have hsq : n j * n j ≤ B j := by
    rw [← hdiag]
    simp only [scaledIndex]
    rcases le_or_gt 0 (n j) with h | h
    · nlinarith [mul_nonneg (sub_nonneg.mpr hM1) h]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hM1) (show (0 : ℤ) ≤ -n j - 1 by omega)]
  have h1 := Int.le_self_sq (n j)
  have h2 := Int.le_self_sq (-n j)
  constructor <;> nlinarith

theorem norm_gaussian_term_le {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {l : ℝ}
    (hl : ∀ u : Fin g → ℝ, l * ∑ j, u j ^ 2 ≤ ∑ j, ∑ k, u j * (τ j k).im * u k)
    (c : ThetaCharacteristic g M) (n : Fin g → ℤ) :
    ‖exp (Real.pi * I * (dual_joint_imported c n ⬝ᵥ τ *ᵥ dual_joint_imported c n))‖ ≤
      Real.exp (-(Real.pi * l * ∑ j, shiftedLatticePoint2 c n j ^ 2)) := by
  rw [Complex.norm_exp, dualJoint_eq_coe]
  refine Real.exp_le_exp.mpr ?_
  have h := hl (shiftedLatticePoint2 c n)
  have hRe : (Real.pi * I * ((fun j => (shiftedLatticePoint2 c n j : ℂ)) ⬝ᵥ
      τ *ᵥ fun j => (shiftedLatticePoint2 c n j : ℂ))).re =
      -(Real.pi * ∑ j, ∑ k, shiftedLatticePoint2 c n j * (τ j k).im * shiftedLatticePoint2 c n k) := by
    rw [← im_quadratic_form_eq_double_sum]
    simp [Complex.mul_re]
  rw [hRe]
  nlinarith [Real.pi_pos]

theorem summable_weighted_gaussian {M : ℕ} {l : ℝ} (hl : 0 < l) (c : ThetaCharacteristic g M) :
    Summable fun n : Fin g → ℤ => (1 + ∑ j, shiftedLatticePoint2 c n j ^ 2) *
      Real.exp (-(Real.pi * l * ∑ j, shiftedLatticePoint2 c n j ^ 2)) :=
  summable_poly_gaussian2 (mul_pos Real.pi_pos hl) (fun j => ((c.1 j : ℕ) : ℝ) / M)

theorem thetaConstant_hasFourierExpansion2 {M : ℕ} (hM : 0 < M) (c : ThetaCharacteristic g M) :
    ∃ e, HasAlgebraicFourierExpansion (2 * M ^ 2) e (fun τ => thetaConstant M τ c) := by
  refine ⟨fun T => ∑' n : {n // fourierIndex c n = T}, characterPhase c n, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨⟨n, hn⟩⟩ : Nonempty {n // fourierIndex c n = T} := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hT tsum_empty
    rw [← hn]
    exact fourierIndex_semidefinite c n
  · intro T
    exact isAlgebraic_tsum_finite (fourierIndex_fiber_finite hM c T).to_subtype _
      fun n => characterPhase_isAlgebraic hM c n
  · intro τ hτ
    obtain ⟨l, hl2, hl⟩ := exists_imQuadForm_lower_bound hτ
    have hValLe7 : ∀ n, characterPhase c n * siegelFourierTerm (2 * M ^ 2) (fourierIndex c n) τ =
        exp (Real.pi * I * (dual_joint_imported c n ⬝ᵥ τ *ᵥ dual_joint_imported c n)) * characterPhase c n := by
      intro n
      rw [siegelFourierTerm_fourierIndex hM c n hτ.1, mul_comm]
    have hs : Summable fun n => ‖characterPhase c n * siegelFourierTerm (2 * M ^ 2)
        (fourierIndex c n) τ‖ := by
      refine (summable_weighted_gaussian hl2 c).of_nonneg_of_le (fun _ => norm_nonneg _)
        fun n => ?_
      rw [hValLe7, norm_mul, norm_characterPhase, mul_one]
      refine (norm_gaussian_term_le hl c n).trans ?_
      have h0 : 0 ≤ ∑ j, shiftedLatticePoint2 c n j ^ 2 := by positivity
      nlinarith [Real.exp_pos (-(Real.pi * l * ∑ j, shiftedLatticePoint2 c n j ^ 2))]
    refine regroup_fourier_sum_by_index _ _ τ hs ?_
    show HasSum _ (thetaConstant M τ c)
    rw [theta_constant_eq_tsum_exp_mul_phase]
    simp only [hValLe7] at hs ⊢
    exact hs.of_norm.hasSum

theorem dot_symDir_mulVec (p : SymmetricIndex g) (u : Fin g → ℂ) :
    u ⬝ᵥ symmetricDirection p *ᵥ u = 2 * u p.1.1 * u p.1.2 := by
  simp only [symmetricDirection, add_mulVec, dotProduct_add]
  simp [dotProduct, mulVec, Matrix.single_apply, ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq]
  ring

theorem quadForm_add_smul (τ D : Matrix (Fin g) (Fin g) ℂ) (t : ℂ) (u : Fin g → ℂ) :
    u ⬝ᵥ (τ + t • D) *ᵥ u = u ⬝ᵥ τ *ᵥ u + t * (u ⬝ᵥ D *ᵥ u) := by
  rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem abs_mul_le_sum_sq (r : Fin g → ℝ) (j k : Fin g) : |r j * r k| ≤ ∑ i, r i ^ 2 := by
  have hj : r j ^ 2 ≤ ∑ i, r i ^ 2 :=
    Finset.single_le_sum (f := fun i => r i ^ 2) (fun i _ => sq_nonneg (r i)) (Finset.mem_univ j)
  have hk : r k ^ 2 ≤ ∑ i, r i ^ 2 :=
    Finset.single_le_sum (f := fun i => r i ^ 2) (fun i _ => sq_nonneg (r i)) (Finset.mem_univ k)
  rw [abs_mul]
  nlinarith [sq_nonneg (|r j| - |r k|), sq_abs (r j), sq_abs (r k)]

theorem dualJoint_mul_isAlgebraic {M : ℕ} (hM : 0 < M) (c : ThetaCharacteristic g M)
    (n : Fin g → ℤ) (j k : Fin g) : IsAlgebraic ℚ (dual_joint_imported c n j * dual_joint_imported c n k) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hq : algebraMap ℚ ℂ ((M : ℚ) ^ 2)⁻¹ = ((M : ℂ) ^ 2)⁻¹ := by simp
  have h : dual_joint_imported c n j * dual_joint_imported c n k = ((scaledIndex c n j * scaledIndex c n k : ℤ) :
      ℂ) * algebraMap ℚ ℂ ((M : ℚ) ^ 2)⁻¹ := by
    rw [hq]
    push_cast
    rw [scaledIndex_eq_mul hM, scaledIndex_eq_mul hM]
    field_simp
  rw [h, algebraic_iff_mem_integral_closure]
  exact Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (Subalgebra.algebraMap_mem _ _)

theorem hasSum_thetaDerivative {M : ℕ} (c : ThetaCharacteristic g M) (p : SymmetricIndex g)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) :
    HasSum (fun n : Fin g → ℤ => dual_joint_imported c n p.1.1 * dual_joint_imported c n p.1.2 *
      (exp (Real.pi * I * (dual_joint_imported c n ⬝ᵥ τ *ᵥ dual_joint_imported c n)) * characterPhase c n))
      (normalizedThetaDerivative M τ c p) := by
  obtain ⟨l, hl2, hl⟩ := exists_imQuadForm_lower_bound hτ
  set D := symmetricDirection p
  let F : (Fin g → ℤ) → ℂ → ℂ := fun n t =>
    exp (Real.pi * I * (dual_joint_imported c n ⬝ᵥ (τ + t • D) *ᵥ dual_joint_imported c n)) * characterPhase c n
  have hF : ∀ n, F n = fun t => exp (Real.pi * I * ((dual_joint_imported c n ⬝ᵥ τ *ᵥ dual_joint_imported c n) +
      t * (2 * dual_joint_imported c n p.1.1 * dual_joint_imported c n p.1.2))) * characterPhase c n := by
    intro n
    funext t
    simp only [F, quadForm_add_smul, D, dot_symDir_mulVec]
  have hderiv : ∀ n, HasDerivAt (F n) (exp (Real.pi * I * (dual_joint_imported c n ⬝ᵥ τ *ᵥ
      dual_joint_imported c n)) * (Real.pi * I * (2 * dual_joint_imported c n p.1.1 * dual_joint_imported c n p.1.2)) *
      characterPhase c n) 0 := by
    intro n
    rw [hF n]
    have hG := (((hasDerivAt_id (0 : ℂ)).mul_const
      (2 * dual_joint_imported c n p.1.1 * dual_joint_imported c n p.1.2)).const_add
      (dual_joint_imported c n ⬝ᵥ τ *ᵥ dual_joint_imported c n)).const_mul ((Real.pi : ℂ) * I)
    have := (hG.cexp).mul_const (characterPhase c n)
    simpa using this
  have hbound : ∀ n, ∀ t ∈ Metric.ball (0 : ℂ) (l / 4), ‖F n t‖ ≤
      (1 + ∑ j, shiftedLatticePoint2 c n j ^ 2) *
        Real.exp (-(Real.pi * (l / 2) * ∑ j, shiftedLatticePoint2 c n j ^ 2)) := by
    intro n t ht
    rw [mem_ball_zero_iff] at ht
    have hS : 0 ≤ ∑ j, shiftedLatticePoint2 c n j ^ 2 := by positivity
    have hB := abs_mul_le_sum_sq (shiftedLatticePoint2 c n) p.1.1 p.1.2
    have hq := hl (shiftedLatticePoint2 c n)
    have hti : |t.im| ≤ ‖t‖ := Complex.abs_im_le_norm t
    have hRe : (Real.pi * I * ((dual_joint_imported c n ⬝ᵥ τ *ᵥ dual_joint_imported c n) +
        t * (2 * dual_joint_imported c n p.1.1 * dual_joint_imported c n p.1.2))).re =
        -(Real.pi * ((∑ j, ∑ k, shiftedLatticePoint2 c n j * (τ j k).im * shiftedLatticePoint2 c n k) +
          t.im * (2 * (shiftedLatticePoint2 c n p.1.1 * shiftedLatticePoint2 c n p.1.2)))) := by
      rw [dualJoint_eq_coe, ← im_quadratic_form_eq_double_sum]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im, Complex.re_ofNat,
        Complex.im_ofNat]
      ring
    rw [hF n, norm_mul, norm_characterPhase, mul_one, Complex.norm_exp, hRe]
    have hTerm10 : -(‖t‖ * (2 * |shiftedLatticePoint2 c n p.1.1 * shiftedLatticePoint2 c n p.1.2|)) ≤
        t.im * (2 * (shiftedLatticePoint2 c n p.1.1 * shiftedLatticePoint2 c n p.1.2)) := by
      have := abs_mul t.im (2 * (shiftedLatticePoint2 c n p.1.1 * shiftedLatticePoint2 c n p.1.2))
      have h2 := neg_abs_le (t.im * (2 * (shiftedLatticePoint2 c n p.1.1 * shiftedLatticePoint2 c n p.1.2)))
      rw [this, abs_mul, abs_two] at h2
      nlinarith [abs_nonneg (shiftedLatticePoint2 c n p.1.1 * shiftedLatticePoint2 c n p.1.2)]
    have hExpEq : Real.exp (-(Real.pi * ((∑ j, ∑ k, shiftedLatticePoint2 c n j * (τ j k).im *
        shiftedLatticePoint2 c n k) + t.im * (2 * (shiftedLatticePoint2 c n p.1.1 * shiftedLatticePoint2 c n p.1.2))))) ≤
        Real.exp (-(Real.pi * (l / 2) * ∑ j, shiftedLatticePoint2 c n j ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have hnorm : ‖t‖ * (2 * |shiftedLatticePoint2 c n p.1.1 * shiftedLatticePoint2 c n p.1.2|) ≤
          l / 2 * ∑ j, shiftedLatticePoint2 c n j ^ 2 := by
        have := norm_nonneg t
        nlinarith [abs_nonneg (shiftedLatticePoint2 c n p.1.1 * shiftedLatticePoint2 c n p.1.2)]
      nlinarith [Real.pi_pos]
    refine hExpEq.trans ?_
    nlinarith [Real.exp_pos (-(Real.pi * (l / 2) * ∑ j, shiftedLatticePoint2 c n j ^ 2))]
  have hdiff : ∀ n, Differentiable ℂ (F n) := by
    intro n
    rw [hF n]
    fun_prop
  have hsum := hasSum_deriv_of_summable_norm (summable_weighted_gaussian (half_pos hl2) c)
    (fun n => (hdiff n).differentiableOn) Metric.isOpen_ball hbound
    (Metric.mem_ball_self (by positivity : (0 : ℝ) < l / 4))
  have hFunEq : (fun w => ∑' n, F n w) = fun t => thetaConstant M (τ + t • D) c := by
    funext t
    rw [theta_constant_eq_tsum_exp_mul_phase]
  rw [hFunEq] at hsum
  have h2 := hsum.div_const (2 * Real.pi * I)
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  convert h2 using 1
  all_goals first
    | rfl
    | (funext n
       rw [(hderiv n).deriv]
       field_simp)

theorem thetaDerivative_hasFourierExpansion {M : ℕ} (hM : 0 < M) (c : ThetaCharacteristic g M)
    (p : SymmetricIndex g) :
    ∃ e, HasAlgebraicFourierExpansion (2 * M ^ 2) e (fun τ => normalizedThetaDerivative M τ c p) := by
  refine ⟨fun T => ∑' n : {n // fourierIndex c n = T},
    dual_joint_imported c n p.1.1 * dual_joint_imported c n p.1.2 * characterPhase c n, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨⟨n, hn⟩⟩ : Nonempty {n // fourierIndex c n = T} := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hT tsum_empty
    rw [← hn]
    exact fourierIndex_semidefinite c n
  · intro T
    refine isAlgebraic_tsum_finite (fourierIndex_fiber_finite hM c T).to_subtype _
      fun n => ?_
    rw [algebraic_iff_mem_integral_closure]
    exact Subalgebra.mul_mem _
      (algebraic_iff_mem_integral_closure.mp (dualJoint_mul_isAlgebraic hM c n _ _))
      (algebraic_iff_mem_integral_closure.mp (characterPhase_isAlgebraic hM c n))
  · intro τ hτ
    obtain ⟨l, hl2, hl⟩ := exists_imQuadForm_lower_bound hτ
    have hValLe7 : ∀ n, dual_joint_imported c n p.1.1 * dual_joint_imported c n p.1.2 * characterPhase c n *
        siegelFourierTerm (2 * M ^ 2) (fourierIndex c n) τ =
        dual_joint_imported c n p.1.1 * dual_joint_imported c n p.1.2 *
          (exp (Real.pi * I * (dual_joint_imported c n ⬝ᵥ τ *ᵥ dual_joint_imported c n)) * characterPhase c n) := by
      intro n
      rw [siegelFourierTerm_fourierIndex hM c n hτ.1]
      ring
    have hs : Summable fun n => ‖dual_joint_imported c n p.1.1 * dual_joint_imported c n p.1.2 * characterPhase c n *
        siegelFourierTerm (2 * M ^ 2) (fourierIndex c n) τ‖ := by
      refine (summable_weighted_gaussian hl2 c).of_nonneg_of_le (fun _ => norm_nonneg _)
        fun n => ?_
      have hw : ‖dual_joint_imported c n p.1.1 * dual_joint_imported c n p.1.2‖ =
          |shiftedLatticePoint2 c n p.1.1 * shiftedLatticePoint2 c n p.1.2| := by
        rw [dualJoint_eq_coe]
        simp [abs_mul]
      rw [hValLe7, norm_mul _ (exp _ * characterPhase c n), hw, norm_mul, norm_characterPhase, mul_one]
      have hB := abs_mul_le_sum_sq (shiftedLatticePoint2 c n) p.1.1 p.1.2
      have hE := norm_gaussian_term_le hl c n
      have hS : 0 ≤ ∑ j, shiftedLatticePoint2 c n j ^ 2 := by positivity
      have hN := norm_nonneg (exp (Real.pi * I * (dual_joint_imported c n ⬝ᵥ τ *ᵥ dual_joint_imported c n)))
      calc |shiftedLatticePoint2 c n p.1.1 * shiftedLatticePoint2 c n p.1.2| *
            ‖exp (Real.pi * I * (dual_joint_imported c n ⬝ᵥ τ *ᵥ dual_joint_imported c n))‖
          ≤ (1 + ∑ j, shiftedLatticePoint2 c n j ^ 2) *
            ‖exp (Real.pi * I * (dual_joint_imported c n ⬝ᵥ τ *ᵥ dual_joint_imported c n))‖ := by
            exact mul_le_mul_of_nonneg_right (by linarith) hN
        _ ≤ _ := mul_le_mul_of_nonneg_left hE (by linarith)
    refine regroup_fourier_sum_by_index (L := 2 * M ^ 2)
      (fun n => dual_joint_imported c n p.1.1 * dual_joint_imported c n p.1.2 * characterPhase c n)
      (fourierIndex c) τ hs ?_
    show HasSum _ (normalizedThetaDerivative M τ c p)
    simp only [hValLe7]
    exact hasSum_thetaDerivative c p hτ

end SiegelFourier

end ArithmeticCore.AbelianHeights2
