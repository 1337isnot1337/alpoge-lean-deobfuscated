/- Reading edition
Defines theta series with complex characteristics, derives their translation laws,
establishes conditional uniqueness up to scalar, and proves differentiability for rational
characteristics.
-/

module
public import P.AbelianHeights.T.ThetaProductSurjectivityStatements
public import P.AbelianHeights.T.ThetaSeriesMeasureTheory

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

def thetaWithComplexCharacteristic (τ : Matrix (Fin g) (Fin g) ℂ) (α β z : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, exp (Real.pi * I * ((intVecToComplex2 n + α) ⬝ᵥ τ *ᵥ (intVecToComplex2 n + α)) +
    2 * Real.pi * I * ((intVecToComplex2 n + α) ⬝ᵥ (z + β)))

def characteristicFraction (M : ℕ) (a : Fin g → Fin M) : Fin g → ℂ := fun j => ((a j : ℕ) : ℂ) / M

theorem theta_series_eq_complex_characteristic (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : ThetaCharacteristic g M) :
    thetaSeries M τ z c = thetaWithComplexCharacteristic τ (characteristicFraction M c.1) (characteristicFraction M c.2) z := by
  unfold thetaSeries thetaWithComplexCharacteristic
  rfl

theorem theta_add_int_alpha (τ : Matrix (Fin g) (Fin g) ℂ) (α β z : Fin g → ℂ)
    (k : Fin g → ℤ) : thetaWithComplexCharacteristic τ (α + intVecToComplex2 k) β z = thetaWithComplexCharacteristic τ α β z := by
  unfold thetaWithComplexCharacteristic
  have key := (Equiv.addRight k).tsum_eq (fun n : Fin g → ℤ =>
    exp (Real.pi * I * ((intVecToComplex2 n + α) ⬝ᵥ τ *ᵥ (intVecToComplex2 n + α)) +
      2 * Real.pi * I * ((intVecToComplex2 n + α) ⬝ᵥ (z + β))))
  simp only [Equiv.coe_addRight] at key
  rw [← key]
  congr 1
  ext n
  have : intVecToComplex2 (n + k) + α = intVecToComplex2 n + (α + intVecToComplex2 k) := by
    ext j; simp [intVecToComplex2]; ring
  rw [this]

theorem theta_add_int_beta (τ : Matrix (Fin g) (Fin g) ℂ) (α β z : Fin g → ℂ)
    (l : Fin g → ℤ) : thetaWithComplexCharacteristic τ α (β + intVecToComplex2 l) z =
      exp (2 * Real.pi * I * (α ⬝ᵥ intVecToComplex2 l)) * thetaWithComplexCharacteristic τ α β z := by
  unfold thetaWithComplexCharacteristic
  rw [← tsum_mul_left]
  congr 1
  ext n
  rw [← Complex.exp_add]
  have hint : exp (2 * Real.pi * I * (intVecToComplex2 n ⬝ᵥ intVecToComplex2 l)) = 1 := by
    rw [Complex.exp_eq_one_iff]
    refine ⟨∑ j, n j * l j, ?_⟩
    simp only [intVecToComplex2, dotProduct]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  calc _ = exp (Real.pi * I * ((intVecToComplex2 n + α) ⬝ᵥ τ *ᵥ (intVecToComplex2 n + α)) +
        2 * Real.pi * I * ((intVecToComplex2 n + α) ⬝ᵥ (z + β)) +
        2 * Real.pi * I * (α ⬝ᵥ intVecToComplex2 l)) *
        exp (2 * Real.pi * I * (intVecToComplex2 n ⬝ᵥ intVecToComplex2 l)) := by
          rw [← Complex.exp_add]; congr 1
          simp only [dotProduct_add, add_dotProduct]; ring
    _ = _ := by rw [hint, mul_one]; congr 1; ring

theorem dot_product_mul_vec_comm_of_is_symm {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (v w : Fin g → ℂ) : v ⬝ᵥ τ *ᵥ w = w ⬝ᵥ τ *ᵥ v := by
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hτ.eq]

theorem theta_eq_exp_mul_zero_characteristic {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (α β z : Fin g → ℂ) : thetaWithComplexCharacteristic τ α β z =
      exp (Real.pi * I * (α ⬝ᵥ τ *ᵥ α) + 2 * Real.pi * I * (α ⬝ᵥ (z + β))) *
        thetaWithComplexCharacteristic τ 0 0 (z + τ *ᵥ α + β) := by
  unfold thetaWithComplexCharacteristic
  rw [← tsum_mul_left]
  congr 1
  ext n
  rw [← Complex.exp_add]
  congr 1
  have h := dot_product_mul_vec_comm_of_is_symm hτ α (intVecToComplex2 n)
  simp only [add_zero, dotProduct_add, add_dotProduct, mulVec_add] at h ⊢
  rw [h]
  ring

theorem theta_translate_int (τ : Matrix (Fin g) (Fin g) ℂ) (α β z : Fin g → ℂ)
    (n : Fin g → ℤ) : thetaWithComplexCharacteristic τ α β (z + intVecToComplex2 n) =
      exp (2 * Real.pi * I * (α ⬝ᵥ intVecToComplex2 n)) * thetaWithComplexCharacteristic τ α β z := by
  rw [← theta_add_int_beta]
  have hz : z + intVecToComplex2 n + β = z + (β + intVecToComplex2 n) := by abel
  unfold thetaWithComplexCharacteristic
  rw [hz]

theorem theta_translate_period {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (α β z : Fin g → ℂ) (n : Fin g → ℤ) : thetaWithComplexCharacteristic τ α β (z + τ *ᵥ intVecToComplex2 n) =
      exp (-(Real.pi * I * (intVecToComplex2 n ⬝ᵥ τ *ᵥ intVecToComplex2 n)) -
        2 * Real.pi * I * (intVecToComplex2 n ⬝ᵥ (z + β))) * thetaWithComplexCharacteristic τ α β z := by
  unfold thetaWithComplexCharacteristic
  rw [← tsum_mul_left]
  have key := (Equiv.addRight n).tsum_eq (fun m : Fin g → ℤ =>
    exp (-(Real.pi * I * (intVecToComplex2 n ⬝ᵥ τ *ᵥ intVecToComplex2 n)) -
        2 * Real.pi * I * (intVecToComplex2 n ⬝ᵥ (z + β))) *
      exp (Real.pi * I * ((intVecToComplex2 m + α) ⬝ᵥ τ *ᵥ (intVecToComplex2 m + α)) +
        2 * Real.pi * I * ((intVecToComplex2 m + α) ⬝ᵥ (z + β))))
  rw [← key]
  congr 1
  ext m
  simp only [Equiv.coe_addRight]
  rw [← Complex.exp_add]
  congr 1
  have hMapAdd : intVecToComplex2 (m + n) = intVecToComplex2 m + intVecToComplex2 n := by
    ext j; simp [intVecToComplex2]
  have h1 := dot_product_mul_vec_comm_of_is_symm hτ (intVecToComplex2 m) (intVecToComplex2 n)
  have h2 := dot_product_mul_vec_comm_of_is_symm hτ α (intVecToComplex2 n)
  rw [hMapAdd]
  simp only [dotProduct_add, add_dotProduct, mulVec_add]
  rw [h1, h2]
  ring

private lemma theta_level_one_eq_zero_characteristic (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℤ) :
    thetaWithCharacteristic 1 τ u = thetaWithComplexCharacteristic τ 0 0 := by
  ext z
  unfold thetaWithCharacteristic thetaWithComplexCharacteristic
  have key := (Equiv.addRight u).tsum_eq (fun m : Fin g → ℤ =>
    exp (Real.pi * I * ((intVecToComplex2 m + 0) ⬝ᵥ τ *ᵥ (intVecToComplex2 m + 0)) +
      2 * Real.pi * I * ((intVecToComplex2 m + 0) ⬝ᵥ (z + 0))))
  rw [← key]
  congr 1
  ext m
  have hw : (fun j => ((m j : ℤ) : ℂ) + ((u j : ℤ) : ℂ) / ((1 : ℕ) : ℂ)) = intVecToComplex2 (m + u) := by
    ext j; simp [intVecToComplex2]
  dsimp only
  rw [hw]
  simp only [Equiv.coe_addRight, Nat.cast_one, mul_one, add_zero]

private lemma theta_level_one_range_singleton (τ : Matrix (Fin g) (Fin g) ℂ) :
    Set.range (thetaWithCharacteristic 1 τ) = {thetaWithComplexCharacteristic τ 0 0} := by
  ext f
  simp only [Set.mem_range, Set.mem_singleton_iff, theta_level_one_eq_zero_characteristic]
  exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩

theorem exists_scalar_mul_theta_of_periods (hTheta21 : thetaFunctionsSpannedByBasis2) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ) (α β : Fin g → ℂ) {f : (Fin g → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (h₁ : ∀ (n : Fin g → ℤ) (z : Fin g → ℂ),
      f (z + intVecToComplex2 n) = exp (2 * Real.pi * I * (α ⬝ᵥ intVecToComplex2 n)) * f z)
    (h₂ : ∀ (n : Fin g → ℤ) (z : Fin g → ℂ), f (z + τ *ᵥ intVecToComplex2 n) =
      exp (-(Real.pi * I * (intVecToComplex2 n ⬝ᵥ τ *ᵥ intVecToComplex2 n)) -
        2 * Real.pi * I * (intVecToComplex2 n ⬝ᵥ (z + β))) * f z) :
    ∃ s : ℂ, ∀ z, f z = s * thetaWithComplexCharacteristic τ α β z := by
  set e : Fin g → ℂ := τ *ᵥ α with he
  set h : (Fin g → ℂ) → ℂ := fun w =>
    exp (-(Real.pi * I * (α ⬝ᵥ e) + 2 * Real.pi * I * (α ⬝ᵥ (w - e)))) * f (w - e - β) with hh
  have hdiff : Differentiable ℂ h := by
    have hDotSubDifferentiable : Differentiable ℂ fun w : Fin g → ℂ => α ⬝ᵥ (w - e) := by
      unfold dotProduct; fun_prop
    have hf' : Differentiable ℂ fun w : Fin g → ℂ => f (w - e - β) :=
      hf.comp ((differentiable_id.sub_const e).sub_const β)
    exact ((hDotSubDifferentiable.const_mul _).const_add _).neg.cexp.mul hf'
  have hThetaSpec : isThetaFunctionOfLevel 1 τ h := by
    refine ⟨hdiff, fun m w => ⟨?_, ?_⟩⟩
    · have hw : w + intVecToComplex2 m - e - β = (w - e - β) + intVecToComplex2 m := by abel
      simp only [hh, hw, h₁, ← mul_assoc, ← Complex.exp_add]
      congr 2
      simp only [dotProduct_add, dotProduct_sub]
      ring_nf
    · have hw : w + τ *ᵥ intVecToComplex2 m - e - β = (w - e - β) + τ *ᵥ intVecToComplex2 m := by abel
      have hs := dot_product_mul_vec_comm_of_is_symm hτ.1 α (intVecToComplex2 m)
      simp only [hh, hw, h₂, ← mul_assoc, ← Complex.exp_add]
      congr 1
      simp only [he, dotProduct_add, dotProduct_sub, sub_add_cancel, Nat.cast_one, mul_one]
      rw [hs]
      ring_nf
  have hmem := hTheta21 g 1 τ one_pos hτ h hThetaSpec
  rw [theta_level_one_range_singleton, Submodule.mem_span_singleton] at hmem
  obtain ⟨s, hs⟩ := hmem
  refine ⟨s, fun z => ?_⟩
  have hz := congrFun hs (z + e + β)
  have hz' : z + e + β - e - β = z := by abel
  simp only [Pi.smul_apply, smul_eq_mul, hh, hz'] at hz
  rw [theta_eq_exp_mul_zero_characteristic hτ.1, ← he, mul_left_comm, hz, ← mul_assoc,
    ← Complex.exp_add]
  have : z + e + β - e = z + β := by abel
  rw [this]
  simp


def residueVector3 (M : ℕ) (hM : 0 < M) (u : Fin g → ℤ) : Fin g → Fin M := fun j =>
  ⟨(u j % (M : ℤ)).toNat, by
    have h1 := Int.emod_nonneg (u j) (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (u j) (by exact_mod_cast hM : (0 : ℤ) < M)
    omega⟩

private lemma cast_residue_vector_eq_emod (M : ℕ) (hM : 0 < M) (u : Fin g → ℤ) (j : Fin g) :
    (((residueVector3 M hM u j : ℕ)) : ℂ) = ((u j % (M : ℤ) : ℤ) : ℂ) := by
  have h1 := Int.emod_nonneg (u j) (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
  have h : (((u j % (M : ℤ)).toNat : ℕ) : ℤ) = u j % (M : ℤ) := Int.toNat_of_nonneg h1
  simp only [residueVector3]
  exact_mod_cast congrArg (Int.cast : ℤ → ℂ) h

private lemma div_eq_residue_fraction_add_quotient (M : ℕ) (hM : 0 < M) (u : Fin g → ℤ) :
    (fun j => (u j : ℂ) / M) =
      characteristicFraction M (residueVector3 M hM u) + intVecToComplex2 (fun j => u j / (M : ℤ)) := by
  ext j
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hu : ((u j : ℤ) : ℂ) = ((u j % (M : ℤ) : ℤ) : ℂ) + (M : ℂ) * ((u j / (M : ℤ) : ℤ) : ℂ) := by
    exact_mod_cast (Int.emod_add_mul_ediv (u j) (M : ℤ)).symm
  rw [Pi.add_apply]
  simp only [characteristicFraction, intVecToComplex2, cast_residue_vector_eq_emod]
  rw [hu]
  field_simp

theorem theta_rational_eq_phase_mul_series (M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (u v : Fin g → ℤ)
    (z : Fin g → ℂ) :
    thetaWithComplexCharacteristic τ (fun j => (u j : ℂ) / M) (fun j => (v j : ℂ) / M) z =
      exp (2 * Real.pi * I *
        (characteristicFraction M (residueVector3 M hM u) ⬝ᵥ intVecToComplex2 (fun j => v j / (M : ℤ)))) *
        thetaSeries M τ z (residueVector3 M hM u, residueVector3 M hM v) := by
  rw [div_eq_residue_fraction_add_quotient M hM u, div_eq_residue_fraction_add_quotient M hM v,
    theta_add_int_alpha, theta_add_int_beta, theta_series_eq_complex_characteristic]

theorem differentiable_theta_rational (M : ℕ) (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ) (u v : Fin g → ℤ) :
    Differentiable ℂ (thetaWithComplexCharacteristic τ (fun j => (u j : ℂ) / M) (fun j => (v j : ℂ) / M)) := by
  have h : thetaWithComplexCharacteristic τ (fun j => (u j : ℂ) / M) (fun j => (v j : ℂ) / M) = fun z =>
      exp (2 * Real.pi * I *
        (characteristicFraction M (residueVector3 M hM u) ⬝ᵥ intVecToComplex2 (fun j => v j / (M : ℤ)))) *
        thetaSeries M τ z (residueVector3 M hM u, residueVector3 M hM v) := by
    ext z; exact theta_rational_eq_phase_mul_series M hM τ u v z
  rw [h]
  exact (ThetaAnalysis.differentiable_theta_series hτ.2 _).const_mul _

theorem differentiable_theta_rational_mulVec (M : ℕ) (hM : 0 < M)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) (u v : Fin g → ℤ)
    (P : Matrix (Fin g) (Fin g) ℂ) :
    Differentiable ℂ fun z =>
      thetaWithComplexCharacteristic τ (fun j => (u j : ℂ) / M) (fun j => (v j : ℂ) / M) (P *ᵥ z) :=
  (differentiable_theta_rational M hM hτ u v).comp (P.mulVecLin.toContinuousLinearMap.differentiable)

end ArithmeticCore.AbelianHeights2
