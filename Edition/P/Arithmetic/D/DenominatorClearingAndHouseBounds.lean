/- Reading edition
Combines coefficient norms, degree bounds and rational heights to clear denominators
uniformly and bound the house of polynomial values at roots of monic equations.
-/

module
public import P.Arithmetic.S.SchemeClassParameterChoices

@[expose] public section

namespace ArithmeticCore.UniformSelection.Loc

open NumberField ArithmeticCore.UniformSelection.Core

def sumNatAbsCoeffs {σ : Type} (F : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ F.support, (F.coeff a).natAbs

theorem map_eq_sum_support_monomials {σ T : Type} [CommRing T] (f : MvPolynomial σ ℤ →+* T) (F : MvPolynomial σ ℤ) :
    f F = ∑ a ∈ F.support, (F.coeff a : T) * ∏ i ∈ a.support, f (MvPolynomial.X i) ^ a i := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.monomial_eq, map_mul, eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ), map_intCast,
    Finsupp.prod, map_prod]
  simp only [map_pow]

theorem is_integral_int_cast {L : Type} [Field L] (n : ℤ) : IsIntegral ℤ (n : L) := by
  simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ L n))

theorem isIntegral_pow_mul_eval {σ L : Type} [Field L] (f : MvPolynomial σ ℤ →+* L) (δ : L) (g : ℕ)
    (F : MvPolynomial σ ℤ) (hF : F.totalDegree ≤ g) (hδ : IsIntegral ℤ δ)
    (hX : ∀ i, IsIntegral ℤ (δ * f (MvPolynomial.X i))) : IsIntegral ℤ (δ ^ g * f F) := by
  rw [map_eq_sum_support_monomials, Finset.mul_sum]
  refine IsIntegral.sum _ fun a ha => ?_
  have hIndexWeightEq : (∑ i ∈ a.support, a i) ≤ g := (MvPolynomial.le_totalDegree ha).trans hF
  have key : δ ^ g * ((F.coeff a : L) * ∏ i ∈ a.support, f (MvPolynomial.X i) ^ a i) =
      (F.coeff a : L) * δ ^ (g - ∑ i ∈ a.support, a i) *
        ∏ i ∈ a.support, (δ * f (MvPolynomial.X i)) ^ a i := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    conv_lhs => rw [← Nat.sub_add_cancel hIndexWeightEq, pow_add]
    ring
  rw [key]
  exact ((is_integral_int_cast _).mul (hδ.pow _)).mul (IsIntegral.prod _ fun i _ => (hX i).pow _)

theorem is_integral_mul_root_of_monic {σ L : Type} [Field L] [NumberField L] (f : MvPolynomial σ ℤ →+* L)
    (m : Polynomial (MvPolynomial σ ℤ)) (hm : m.Monic) (s x : L) (hs : IsIntegral ℤ s)
    (hc : ∀ i, IsIntegral ℤ (s * f (m.coeff i))) (hx : m.eval₂ f x = 0) : IsIntegral ℤ (s * x) := by
  have hMapMonic : (m.map f).Monic := hm.map f
  have hPdeg : (m.map f).natDegree = m.natDegree := hm.natDegree_map f
  have hRootEval12 : Polynomial.eval₂ (RingHom.id L) (s * x) ((m.map f).scaleRoots s) = 0 := by
    have h := Polynomial.scaleRoots_eval₂_mul (p := m.map f) (RingHom.id L) x s
    rw [RingHom.id_apply] at h
    rw [h, Polynomial.eval₂_map, RingHom.id_comp, hx, mul_zero]
  have hcoeff : ∀ i, IsIntegral ℤ (((m.map f).scaleRoots s).coeff i) := by
    intro i
    rw [Polynomial.coeff_scaleRoots, hPdeg]
    rcases lt_or_ge i m.natDegree with h | h
    · obtain ⟨j, hj⟩ : ∃ j, m.natDegree - i = j + 1 := ⟨m.natDegree - i - 1, by omega⟩
      rw [hj, pow_succ', Polynomial.coeff_map, ← mul_assoc, mul_comm (f _) s]
      exact (hc i).mul (hs.pow j)
    · rw [Nat.sub_eq_zero_of_le h, pow_zero, mul_one]
      rcases h.eq_or_lt with h | h
      · rw [← h, ← hPdeg, hMapMonic.coeff_natDegree]; exact isIntegral_one
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; exact isIntegral_zero
  have hScaleMonic : ((m.map f).scaleRoots s).Monic := (Polynomial.monic_scaleRoots_iff s).2 hMapMonic
  have hlift : ((m.map f).scaleRoots s) ∈ Polynomial.lifts (algebraMap (𝓞 L) L) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    exact ⟨⟨_, hcoeff i⟩, rfl⟩
  obtain ⟨Q, hQLifts, -, hQMonic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hScaleMonic
  have h1 : IsIntegral (𝓞 L) (s * x) := ⟨Q, hQMonic, by rw [← Polynomial.eval_map, hQLifts]; exact hRootEval12⟩
  exact isIntegral_trans (R := ℤ) (A := 𝓞 L) _ h1

theorem norm_eval_le_coeffNorm_mul_pow {σ : Type} (f : MvPolynomial σ ℤ →+* ℂ) (F : MvPolynomial σ ℤ) (g : ℕ) (R : ℝ)
    (hF : F.totalDegree ≤ g) (hR : 1 ≤ R) (hX : ∀ i, ‖f (MvPolynomial.X i)‖ ≤ R) :
    ‖f F‖ ≤ sumNatAbsCoeffs F * R ^ g := by
  have hsum : (sumNatAbsCoeffs F : ℝ) = ∑ a ∈ F.support, |((F.coeff a : ℤ) : ℝ)| := by
    simp [sumNatAbsCoeffs, Nat.cast_natAbs, Int.cast_abs]
  rw [map_eq_sum_support_monomials, hsum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  have hIndexWeightEq : (∑ i ∈ a.support, a i) ≤ g := (MvPolynomial.le_totalDegree ha).trans hF
  rw [norm_mul, norm_prod]
  have h1 : ‖((F.coeff a : ℤ) : ℂ)‖ = |((F.coeff a : ℤ) : ℝ)| := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc ∏ i ∈ a.support, ‖f (MvPolynomial.X i) ^ a i‖ ≤ ∏ i ∈ a.support, R ^ a i := by
        gcongr with i hi
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hX i) _
    _ = R ^ (∑ i ∈ a.support, a i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ R ^ g := pow_le_pow_right₀ hR hIndexWeightEq

theorem norm_root_le_one_add_degree_mul (z : ℂ) (r : ℕ) (μ : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hμ : ∀ i < r, ‖μ i‖ ≤ M) (h : z ^ r + ∑ i ∈ Finset.range r, μ i * z ^ i = 0) :
    ‖z‖ ≤ 1 + r * M := by
  by_cases hz : ‖z‖ ≤ 1
  · have : (0 : ℝ) ≤ r * M := by positivity
    linarith
  push_neg at hz
  have hsum : ‖z‖ ^ r ≤ ∑ i ∈ Finset.range r, M * ‖z‖ ^ i := by
    have h2 : z ^ r = -∑ i ∈ Finset.range r, μ i * z ^ i := eq_neg_of_add_eq_zero_left h
    rw [← norm_pow, h2, norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hμ i (Finset.mem_range.1 hi)) (by positivity)
  cases r with
  | zero => exact absurd hsum (by simp)
  | succ r =>
    have hle : ∑ i ∈ Finset.range (r + 1), M * ‖z‖ ^ i ≤ ((r : ℝ) + 1) * (M * ‖z‖ ^ r) := by
      calc ∑ i ∈ Finset.range (r + 1), M * ‖z‖ ^ i ≤ ∑ _i ∈ Finset.range (r + 1), M * ‖z‖ ^ r :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hz.le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) hM
        _ = ((r : ℝ) + 1) * (M * ‖z‖ ^ r) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hpos : 0 < ‖z‖ ^ r := by positivity
    have h3 : ‖z‖ ^ r * ‖z‖ ≤ ‖z‖ ^ r * (((r : ℝ) + 1) * M) := by
      rw [← pow_succ]
      calc ‖z‖ ^ (r + 1) ≤ _ := hsum
        _ ≤ _ := hle
        _ = ‖z‖ ^ r * (((r : ℝ) + 1) * M) := by ring
    have h4 := le_of_mul_le_mul_left h3 hpos
    push_cast
    linarith

theorem norm_sum_mul_pow_le (s : ℕ) (b : ℕ → ℂ) (z : ℂ) (A X : ℝ) (hA : ∀ j, ‖b j‖ ≤ A) (hX : 1 ≤ X)
    (hz : ‖z‖ ≤ X) : ‖∑ j ∈ Finset.range (s + 1), b j * z ^ j‖ ≤ ((s : ℝ) + 1) * (A * X ^ s) := by
  have hANonneg : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ Finset.range (s + 1), ‖b j * z ^ j‖ ≤ ∑ _j ∈ Finset.range (s + 1), A * X ^ s := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [norm_mul, norm_pow]
        have hj' : j ≤ s := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        calc ‖b j‖ * ‖z‖ ^ j ≤ A * X ^ j := by gcongr; exact hA j
          _ ≤ A * X ^ s := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX hj') hANonneg
    _ = ((s : ℝ) + 1) * (A * X ^ s) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

theorem house_le_of_forall_norm_le {L : Type} [Field L] [NumberField L] {α : L} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ φ : L →+* ℂ, ‖φ α‖ ≤ B) : house α ≤ B := by
  rw [house_eq_sup']
  have hs : (Finset.univ.sup' Finset.univ_nonempty fun φ : L →+* ℂ => ‖φ α‖₊) ≤ ⟨B, hB⟩ :=
    Finset.sup'_le _ _ fun φ _ => NNReal.coe_le_coe.1 (by rw [coe_nnnorm]; exact h φ)
  calc _ ≤ ((⟨B, hB⟩ : NNReal) : ℝ) := NNReal.coe_le_coe.2 hs
    _ = B := rfl

theorem nat_cast_le_exp_pow (n : ℕ) {J : ℝ} (hIndexJ : 1 ≤ J) : (n : ℝ) ≤ Real.exp J ^ n := by
  rw [← Real.exp_nat_mul]
  have h1 : (n : ℝ) + 1 ≤ Real.exp n := Real.add_one_le_exp _
  have h2 : Real.exp n ≤ Real.exp (n * J) :=
    Real.exp_le_exp.2 (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  linarith

theorem num_den_le_exp_of_logHeight_le (t : ℚ) (H : ℝ) (h : Height.logHeight₁ t ≤ H) :
    ((t.num.natAbs : ℕ) : ℝ) ≤ Real.exp H ∧ ((t.den : ℕ) : ℝ) ≤ Real.exp H := by
  rw [Rat.logHeight₁_eq_log_max] at h
  have hpos : (0 : ℝ) < ((max t.num.natAbs t.den : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le t.den_pos (le_max_right _ _)
  have hmax := (Real.log_le_iff_le_exp hpos).1 h
  exact ⟨le_trans (by exact_mod_cast le_max_left _ _) hmax, le_trans (by exact_mod_cast le_max_right _ _) hmax⟩

theorem abs_ratCast_le_natAbs_num (q : ℚ) : |(q : ℝ)| ≤ ((q.num.natAbs : ℕ) : ℝ) := by
  have h : (q : ℝ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
  have hd : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  rw [Nat.cast_natAbs, Int.cast_abs, ← h, abs_mul, Nat.abs_cast]
  nlinarith [abs_nonneg (q : ℝ)]

theorem isIntegral_mul_ratCast_of_den_dvd {L : Type} [Field L] [CharZero L] (t : ℚ) (D : ℕ) (hD : t.den ∣ D) :
    IsIntegral ℤ ((D : L) * (t : L)) := by
  obtain ⟨e, he⟩ := hD
  have hL : (t.num : L) = (t : L) * (t.den : L) := by
    have h := congrArg (fun u : ℚ => (u : L)) (Rat.mul_den_eq_num t)
    push_cast at h
    exact h.symm
  have h2 : (D : L) * (t : L) = (((e : ℤ) * t.num : ℤ) : L) := by
    rw [he]; push_cast; rw [hL]; ring
  rw [h2]
  exact is_integral_int_cast _

theorem prod_den_le_exp_pow {ι : Type} [Fintype ι] (t : ι → ℚ) (k : ℕ) (J : ℝ)
    (ht : ∀ l, Height.logHeight₁ (t l) ≤ k * J) :
    ((∏ l, (t l).den : ℕ) : ℝ) ≤ Real.exp J ^ (k * Fintype.card ι) := by
  have hden : ∀ l, ((t l).den : ℝ) ≤ Real.exp J ^ k := fun l => by
    rw [← Real.exp_nat_mul]; exact (num_den_le_exp_of_logHeight_le (t l) _ (ht l)).2
  rw [Nat.cast_prod, pow_mul]
  calc ∏ l, ((t l).den : ℝ) ≤ ∏ _l : ι, Real.exp J ^ k := by
        gcongr with l; exact hden l
    _ = (Real.exp J ^ k) ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]

theorem isIntegral_cleared_constraint_eval {γ ι L : Type} [Fintype ι] [Field L] [NumberField L]
    (m a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (g : ℕ) (hm : m.Monic)
    (hgm : ∀ i, (m.coeff i).totalDegree ≤ g) (hga : ∀ i, (a.coeff i).totalDegree ≤ g)
    (c : γ → ℤ) (t : ι → ℚ) (x : L) (hx : evalConstraintExpr c (fun l => (t l : L)) x m = 0) :
    IsIntegral ℤ ((((∏ l, (t l).den) ^ (g * (a.natDegree + 1)) : ℕ) : L) *
      evalConstraintExpr c (fun l => (t l : L)) x a) := by
  have hδ : IsIntegral ℤ (((∏ l, (t l).den : ℕ) : L)) := by
    simpa using is_integral_int_cast (L := L) ((∏ l, (t l).den : ℕ) : ℤ)
  have hX : ∀ i, IsIntegral ℤ (((∏ l, (t l).den : ℕ) : L) *
      evalParameters c (fun l => (t l : L)) (MvPolynomial.X i)) := by
    intro i
    cases i with
    | inl j =>
        simp only [evalParameters, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Sum.elim_inl]
        simpa using is_integral_int_cast (L := L) (((∏ l, (t l).den : ℕ) : ℤ) * c j)
    | inr l =>
        simp only [evalParameters, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Sum.elim_inr]
        exact isIntegral_mul_ratCast_of_den_dvd _ _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ l))
  have hm' := fun i => isIntegral_pow_mul_eval (evalParameters c (fun l => (t l : L))) _ g (m.coeff i) (hgm i) hδ hX
  have ha' := fun j => isIntegral_pow_mul_eval (evalParameters c (fun l => (t l : L))) _ g (a.coeff j) (hga j) hδ hX
  have hz := is_integral_mul_root_of_monic (evalParameters c (fun l => (t l : L))) m hm _ x (hδ.pow g) hm' hx
  unfold evalConstraintExpr
  rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine IsIntegral.sum _ fun j hj => ?_
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  have key : ((((∏ l, (t l).den) ^ (g * (a.natDegree + 1)) : ℕ) : L) *
      (evalParameters c (fun l => (t l : L)) (a.coeff j) * x ^ j)) =
      ((((∏ l, (t l).den : ℕ) : L) ^ g * evalParameters c (fun l => (t l : L)) (a.coeff j)) *
        (((∏ l, (t l).den : ℕ) : L) ^ g * x) ^ j * ((∏ l, (t l).den : ℕ) : L) ^ (g * q)) := by
    rw [hq, Nat.cast_pow, show g * (j + q + 1) = g + g * j + g * q by ring, pow_add, pow_add, pow_mul,
      mul_pow]
    ring
  rw [key]
  exact ((ha' j).mul (hz.pow j)).mul (hδ.pow _)

def denominatorClearingExponent (n k g r s mBound aBound3 : ℕ) : ℕ :=
  k * n * g * (s + 1) + (s + 1 + aBound3 + (k + 1) * g + (1 + r * mBound + (k + 1) * g) * s)

theorem pow_prod_den_le_exp_pow {ι : Type} [Fintype ι] (t : ι → ℚ) (k g s : ℕ) (J : ℝ)
    (ht : ∀ l, Height.logHeight₁ (t l) ≤ k * J) :
    (((∏ l, (t l).den) ^ (g * (s + 1)) : ℕ) : ℝ) ≤ Real.exp J ^ (k * Fintype.card ι * g * (s + 1)) := by
  rw [Nat.cast_pow, show k * Fintype.card ι * g * (s + 1) = k * Fintype.card ι * (g * (s + 1)) by ring,
    pow_mul (Real.exp J)]
  exact pow_le_pow_left₀ (by positivity) (prod_den_le_exp_pow t k J ht) _

theorem norm_scaled_eval_constraint_expr_le_exp_pow {γ ι L : Type} [Fintype ι] [Field L] [NumberField L]
    (m a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (k g mBound aBound3 : ℕ) (hm : m.Monic)
    (hgm : ∀ i, (m.coeff i).totalDegree ≤ g) (hga : ∀ i, (a.coeff i).totalDegree ≤ g)
    (hCoeffM : ∀ i, sumNatAbsCoeffs (m.coeff i) ≤ mBound) (hCoeffA : ∀ i, sumNatAbsCoeffs (a.coeff i) ≤ aBound3)
    (J : ℝ) (c : γ → ℤ) (t : ι → ℚ) (hIndexJ : 1 ≤ J) (hc : ∀ j, integerLogHeight (c j) ≤ J)
    (ht : ∀ l, Height.logHeight₁ (t l) ≤ k * J) (x : L) (hx : evalConstraintExpr c (fun l => (t l : L)) x m = 0)
    (φ : L →+* ℂ) :
    ‖φ ((((∏ l, (t l).den) ^ (g * (a.natDegree + 1)) : ℕ) : L) * evalConstraintExpr c (fun l => (t l : L)) x a)‖ ≤
      Real.exp J ^ denominatorClearingExponent (Fintype.card ι) k g m.natDegree a.natDegree mBound aBound3 := by
  have hOneLeExp3 : 1 ≤ Real.exp J := Real.one_le_exp (by linarith)
  have hR1 : 1 ≤ Real.exp J ^ (k + 1) := one_le_pow₀ hOneLeExp3
  have hXBound : ∀ i, ‖(φ.comp (evalParameters c (fun l => (t l : L)))) (MvPolynomial.X i)‖ ≤ Real.exp J ^ (k + 1) := by
    intro i
    rw [RingHom.comp_apply]
    cases i with
    | inl j =>
      simp only [evalParameters, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Sum.elim_inl, map_intCast]
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
      have hpos : 0 < max 1 |((c j : ℤ) : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
      calc |((c j : ℤ) : ℝ)| ≤ Real.exp J :=
            (le_max_right _ _).trans ((Real.log_le_iff_le_exp hpos).1 (hc j))
        _ ≤ Real.exp J ^ (k + 1) := le_self_pow₀ hOneLeExp3 (by omega)
    | inr l =>
      simp only [evalParameters, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Sum.elim_inr, map_ratCast]
      rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
      calc |((t l : ℚ) : ℝ)| ≤ (((t l).num.natAbs : ℕ) : ℝ) := abs_ratCast_le_natAbs_num _
        _ ≤ Real.exp (k * J) := (num_den_le_exp_of_logHeight_le _ _ (ht l)).1
        _ = Real.exp J ^ k := Real.exp_nat_mul J k
        _ ≤ Real.exp J ^ (k + 1) := pow_le_pow_right₀ hOneLeExp3 (by omega)
  have hMb : ∀ i, ‖φ (evalParameters c (fun l => (t l : L)) (m.coeff i))‖ ≤ mBound * (Real.exp J ^ (k + 1)) ^ g := fun i =>
    (norm_eval_le_coeffNorm_mul_pow _ (m.coeff i) g _ (hgm i) hR1 hXBound).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hCoeffM i) (by positivity))
  have hCoeffBound : ∀ j, ‖φ (evalParameters c (fun l => (t l : L)) (a.coeff j))‖ ≤ aBound3 * (Real.exp J ^ (k + 1)) ^ g := fun j =>
    (norm_eval_le_coeffNorm_mul_pow _ (a.coeff j) g _ (hga j) hR1 hXBound).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hCoeffA j) (by positivity))
  have h0 : φ x ^ m.natDegree + ∑ i ∈ Finset.range m.natDegree,
      φ (evalParameters c (fun l => (t l : L)) (m.coeff i)) * φ x ^ i = 0 := by
    have h := congrArg φ (show m.eval₂ (evalParameters c (fun l => (t l : L))) x = 0 from hx)
    rw [Polynomial.eval₂_eq_sum_range, map_sum, Finset.sum_range_succ, hm.coeff_natDegree, map_zero] at h
    simp only [map_mul, map_pow, map_one, one_mul] at h
    linear_combination h
  have hRootEval12 := norm_root_le_one_add_degree_mul (φ x) m.natDegree (fun i => φ (evalParameters c (fun l => (t l : L)) (m.coeff i)))
    (mBound * (Real.exp J ^ (k + 1)) ^ g) (by positivity) (fun i _ => hMb i) h0
  have hOneLeBound4 : 1 ≤ 1 + (m.natDegree : ℝ) * (mBound * (Real.exp J ^ (k + 1)) ^ g) := by
    have : 0 ≤ (m.natDegree : ℝ) * (mBound * (Real.exp J ^ (k + 1)) ^ g) := by positivity
    linarith
  have hDenBound : ‖φ ((((∏ l, (t l).den) ^ (g * (a.natDegree + 1)) : ℕ) : L) *
      evalConstraintExpr c (fun l => (t l : L)) x a)‖ ≤ (((∏ l, (t l).den) ^ (g * (a.natDegree + 1)) : ℕ) : ℝ) *
        (((a.natDegree : ℝ) + 1) * ((aBound3 * (Real.exp J ^ (k + 1)) ^ g) *
          (1 + (m.natDegree : ℝ) * (mBound * (Real.exp J ^ (k + 1)) ^ g)) ^ a.natDegree)) := by
    unfold evalConstraintExpr
    rw [map_mul, map_natCast, Polynomial.eval₂_eq_sum_range, map_sum, norm_mul, Complex.norm_natCast]
    simp only [map_mul, map_pow]
    exact mul_le_mul_of_nonneg_left (norm_sum_mul_pow_le _ _ _ _ _ hCoeffBound hOneLeBound4 hRootEval12) (by positivity)
  have hV := pow_prod_den_le_exp_pow t k g a.natDegree J ht
  have hs1 : (a.natDegree : ℝ) + 1 ≤ Real.exp J ^ (a.natDegree + 1) := by
    have h := nat_cast_le_exp_pow (a.natDegree + 1) hIndexJ
    push_cast at h
    exact h
  have hExpLe19 : (aBound3 : ℝ) ≤ Real.exp J ^ aBound3 := nat_cast_le_exp_pow aBound3 hIndexJ
  have hPowMulLe : (Real.exp J ^ (k + 1)) ^ g ≤ Real.exp J ^ ((k + 1) * g) := (pow_mul _ _ _).symm.le
  have hSumBound : 1 + (m.natDegree : ℝ) * (mBound * (Real.exp J ^ (k + 1)) ^ g) ≤
      Real.exp J ^ (1 + m.natDegree * mBound + (k + 1) * g) := by
    have h1 := nat_cast_le_exp_pow (1 + m.natDegree * mBound) hIndexJ
    push_cast at h1
    have hOneLePow14 : 1 ≤ (Real.exp J ^ (k + 1)) ^ g := one_le_pow₀ hR1
    calc 1 + (m.natDegree : ℝ) * (mBound * (Real.exp J ^ (k + 1)) ^ g)
        ≤ (1 + (m.natDegree : ℝ) * mBound) * (Real.exp J ^ (k + 1)) ^ g := by nlinarith
      _ ≤ Real.exp J ^ (1 + m.natDegree * mBound) * Real.exp J ^ ((k + 1) * g) := by gcongr
      _ = Real.exp J ^ (1 + m.natDegree * mBound + (k + 1) * g) := by rw [← pow_add]
  calc _ ≤ _ := hDenBound
    _ ≤ Real.exp J ^ (k * Fintype.card ι * g * (a.natDegree + 1)) * (Real.exp J ^ (a.natDegree + 1) *
          ((Real.exp J ^ aBound3 * Real.exp J ^ ((k + 1) * g)) *
            (Real.exp J ^ (1 + m.natDegree * mBound + (k + 1) * g)) ^ a.natDegree)) := by gcongr
    _ = Real.exp J ^ denominatorClearingExponent (Fintype.card ι) k g m.natDegree a.natDegree mBound aBound3 := by
        unfold denominatorClearingExponent; ring

theorem exists_bounded_clearing_factor (γ ι : Type) [Fintype γ] [Fintype ι] (m a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ))
    (k g mBound aBound3 : ℕ) (hm : m.Monic) (hgm : ∀ i, (m.coeff i).totalDegree ≤ g)
    (hga : ∀ i, (a.coeff i).totalDegree ≤ g) (hCoeffM : ∀ i, sumNatAbsCoeffs (m.coeff i) ≤ mBound)
    (hCoeffA : ∀ i, sumNatAbsCoeffs (a.coeff i) ≤ aBound3) (J : ℝ) (c : γ → ℤ) (t : ι → ℚ) (hIndexJ : 1 ≤ J)
    (hc : ∀ j, integerLogHeight (c j) ≤ J) (ht : ∀ l, Height.logHeight₁ (t l) ≤ k * J) :
    ∃ V : ℕ, 0 < V ∧ Real.log V ≤ denominatorClearingExponent (Fintype.card ι) k g m.natDegree a.natDegree mBound aBound3 * J ∧
      ∀ (L : Type) [Field L] [NumberField L] (x : L), evalConstraintExpr c (fun l => (t l : L)) x m = 0 →
        IsIntegral ℤ (V * evalConstraintExpr c (fun l => (t l : L)) x a) ∧
        house (V * evalConstraintExpr c (fun l => (t l : L)) x a) ≤
          Real.exp (denominatorClearingExponent (Fintype.card ι) k g m.natDegree a.natDegree mBound aBound3 * J) := by
  have hD : 0 < (∏ l, (t l).den) ^ (g * (a.natDegree + 1)) :=
    pow_pos (Finset.prod_pos fun l _ => (t l).den_pos) _
  refine ⟨(∏ l, (t l).den) ^ (g * (a.natDegree + 1)), hD, ?_, fun L _ _ x hx => ?_⟩
  · have hOneLeExp3 : 1 ≤ Real.exp J := Real.one_le_exp (by linarith)
    have hpos : (0 : ℝ) < (((∏ l, (t l).den) ^ (g * (a.natDegree + 1)) : ℕ) : ℝ) := by exact_mod_cast hD
    have hV : (((∏ l, (t l).den) ^ (g * (a.natDegree + 1)) : ℕ) : ℝ) ≤
        Real.exp J ^ denominatorClearingExponent (Fintype.card ι) k g m.natDegree a.natDegree mBound aBound3 :=
      (pow_prod_den_le_exp_pow t k g a.natDegree J ht).trans (pow_le_pow_right₀ hOneLeExp3 (Nat.le_add_right _ _))
    calc Real.log _ ≤ Real.log (Real.exp J ^ denominatorClearingExponent (Fintype.card ι) k g m.natDegree a.natDegree mBound aBound3) :=
          Real.log_le_log hpos hV
      _ = _ := by rw [Real.log_pow, Real.log_exp]
  · refine ⟨isIntegral_cleared_constraint_eval m a g hm hgm hga c t x hx, ?_⟩
    rw [Real.exp_nat_mul]
    exact house_le_of_forall_norm_le (by positivity)
      fun φ => norm_scaled_eval_constraint_expr_le_exp_pow m a k g mBound aBound3 hm hgm hga hCoeffM hCoeffA J c t hIndexJ hc ht x hx φ

theorem coeff_totalDegree_le_sup {σ : Type} (p : Polynomial (MvPolynomial σ ℤ)) (i : ℕ) :
    (p.coeff i).totalDegree ≤ (Finset.range (p.natDegree + 1)).sup fun j => (p.coeff j).totalDegree := by
  by_cases h : i ≤ p.natDegree
  · exact Finset.le_sup (f := fun j => (p.coeff j).totalDegree) (Finset.mem_range.2 (Nat.lt_succ_of_le h))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _

theorem coeffNorm_le_sum_coeffNorm {σ : Type} (p : Polynomial (MvPolynomial σ ℤ)) (i : ℕ) :
    sumNatAbsCoeffs (p.coeff i) ≤ ∑ j ∈ Finset.range (p.natDegree + 1), sumNatAbsCoeffs (p.coeff j) := by
  by_cases h : i ≤ p.natDegree
  · exact Finset.single_le_sum (f := fun j => sumNatAbsCoeffs (p.coeff j)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le h))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [sumNatAbsCoeffs]

theorem denominator_clearing_bound2 : denominatorClearingBound := by
  intro γ ι _ _ m a k hm
  exact ⟨denominatorClearingExponent (Fintype.card ι) k
      (((Finset.range (m.natDegree + 1)).sup fun j => (m.coeff j).totalDegree) ⊔
        (Finset.range (a.natDegree + 1)).sup fun j => (a.coeff j).totalDegree)
      m.natDegree a.natDegree (∑ j ∈ Finset.range (m.natDegree + 1), sumNatAbsCoeffs (m.coeff j))
      (∑ j ∈ Finset.range (a.natDegree + 1), sumNatAbsCoeffs (a.coeff j)),
    fun J c t hIndexJ hc ht => exists_bounded_clearing_factor γ ι m a k _ _ _ hm
      (fun i => (coeff_totalDegree_le_sup m i).trans le_sup_left)
      (fun i => (coeff_totalDegree_le_sup a i).trans le_sup_right)
      (coeffNorm_le_sum_coeffNorm m) (coeffNorm_le_sum_coeffNorm a) J c t hIndexJ hc ht⟩

end ArithmeticCore.UniformSelection.Loc
