/- Reading edition
Combines a Hecke eigenvalue identity from the coefficient recurrence with slash linearity
and reduction of shear exponents modulo h to establish a conditional projection result.
-/

module
public import P.Consequences.H.HeckeShearRecurrenceHypotheses

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup Matrix.GeneralLinearGroup
open scoped MatrixGroups ModularForm

private lemma sigma_upper_triangular_of_nonneg (a b d : ℝ) (hDep2 : 0 ≤ a * d) (c : ℂ) :
    σ (upperTriangularGL a b d) c = c := by
  unfold upperTriangularGL
  split_ifs with h
  · simp [σ]
  · have hpos : 0 < a * d := lt_of_le_of_ne hDep2 (Ne.symm h)
    simp [σ, Matrix.det_fin_two, hpos]

private lemma sigma_sl2_int (g : SL(2, ℤ)) (c : ℂ) : σ (g : GL (Fin 2) ℝ) c = c := by
  simp [σ]

private lemma hecke_slash_sum_add (M h l : ℕ) (g : SL(2, ℤ)) (G H : ℍ → ℂ) :
    heckeSlashSum M h l g (G + H) = heckeSlashSum M h l g G + heckeSlashSum M h l g H := by
  unfold heckeSlashSum
  simp only [SlashAction.add_slash, Finset.sum_add_distrib]
  split_ifs <;> abel

private lemma hecke_slash_sum_zero (M h l : ℕ) (g : SL(2, ℤ)) : heckeSlashSum M h l g 0 = 0 := by
  unfold heckeSlashSum
  simp [SlashAction.zero_slash]

private lemma hecke_slash_sum_smul (M h l : ℕ) (g : SL(2, ℤ)) (c : ℂ) (G : ℍ → ℂ) :
    heckeSlashSum M h l g (c • G) = c • heckeSlashSum M h l g G := by
  unfold heckeSlashSum
  have h1 : ∀ j : ℕ, σ (upperTriangularGL 1 ((h * j : ℕ) : ℝ) l) c = c := fun j ↦
    sigma_upper_triangular_of_nonneg _ _ _ (by positivity) c
  have h2 : σ ((g : GL (Fin 2) ℝ) * upperTriangularGL l 0 1) c = c := by
    rw [σ_mul, sigma_upper_triangular_of_nonneg _ _ _ (by positivity), sigma_sl2_int]
  simp only [ModularForm.smul_slash, h1, h2, Finset.smul_sum, smul_add]
  split_ifs <;> simp

private lemma hecke_slash_sum_finset_sum {ι : Type*} (M h l : ℕ) (g : SL(2, ℤ)) (s : Finset ι)
    (G : ι → ℍ → ℂ) :
    heckeSlashSum M h l g (∑ i ∈ s, G i) = ∑ i ∈ s, heckeSlashSum M h l g (G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hecke_slash_sum_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hecke_slash_sum_add, ih]

private lemma hecke_slash_sum_eq_of_gamma_zero {M h l : ℕ} {g : SL(2, ℤ)} (hg : g ∈ Gamma0 M) {F : ℍ → ℂ}
    (hF : ∀ γ ∈ Gamma0 M, F ∣[(2 : ℤ)] γ = F) :
    heckeSlashSum M h l g F = heckeSlashSum M h l 1 F := by
  unfold heckeSlashSum
  congr 1
  split_ifs
  · rfl
  · rw [SlashAction.slash_mul, ← ModularForm.SL_slash, hF g hg]
    simp

private lemma cusp_form_slash_gamma_zero2 {M : ℕ} (f : CuspForm (Gamma0 M) 2) :
    ∀ γ ∈ Gamma0 M, (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f := by
  intro γ hγ
  rw [ModularForm.SL_slash]
  exact SlashInvariantForm.slash_action_eqn f _ ⟨γ, hγ, rfl⟩

private lemma has_sum_cusp_form_q_expansion3 {N : ℕ} (f : CuspForm (Gamma0 N) 2) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (qExpansion 1 f).coeff m * Function.Periodic.qParam 1 (τ : ℂ) ^ m)
      (f τ) := by
  have h1 : (1 : ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have : Fact (IsCusp OnePoint.infty (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  exact ModularForm.hasSum_qExpansion f one_pos h1 τ

private lemma hecke_eigenvalue_of_recurrence (hComp9 : HeckeQExpansionFormula) {M h l : ℕ} {e : ℤ} (a : ℕ → ℤ)
    (f : CuspForm (Gamma0 M) 2) (hf : hasIntegralQCoefficients f a) (hl : l.Prime) (hlh : ¬ l ∣ h)
    (hrec : ∀ n, a (l * n) = e * a n - if l ∣ n ∧ ¬ l ∣ M then l * a (n / l) else 0) :
    heckeSlashSum M h l 1 f = (e : ℂ) • (f : ℍ → ℂ) := by
  have hf' : ∀ n : ℕ, (qExpansion 1 f).coeff n = (a n : ℂ) := hf
  have hsum : ∀ τ : ℍ,
      HasSum (fun n : ℕ ↦ (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (f τ) := by
    intro τ
    simpa [hf'] using has_sum_cusp_form_q_expansion3 f τ
  funext τ
  refine (hComp9.1 M h l f (fun n ↦ (a n : ℂ)) hl hlh hsum τ).unique ?_
  convert (hsum τ).mul_left (e : ℂ) using 1
  funext n
  rw [hrec n]
  split_ifs <;> push_cast <;> ring

private lemma sl2_int_coe_real_apply (g : SL(2, ℤ)) (i j : Fin 2) :
    (g : GL (Fin 2) ℝ) i j = (g i j : ℝ) := by
  simp

private lemma sl2_int_coe_real_pow (g : SL(2, ℤ)) (k : ℕ) :
    ((g ^ k : SL(2, ℤ)) : GL (Fin 2) ℝ) = (g : GL (Fin 2) ℝ) ^ k :=
  map_pow (Matrix.SpecialLinearGroup.mapGL ℝ) g k

private lemma translation_matrix_pow (n k : ℕ) : lowerUnipotent3 n ^ k = lowerUnipotent3 (n * k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lowerUnipotent3]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;> simp [lowerUnipotent3, Matrix.mul_apply, Fin.sum_univ_two]
    ring

private lemma exists_gamma_zero_unit_translation (M : ℕ) :
    ∃ γ ∈ Gamma0 M, (γ : GL (Fin 2) ℝ) = upperRightHom (1 : ℝ) := by
  have h1 : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  rw [Subgroup.mem_strictPeriods_iff] at h1
  exact Subgroup.mem_map.1 h1

private lemma exists_gamma_zero_shear_conjugate {M h r : ℕ} (hh : h ≠ 0) (hM : M = h ^ 2 * r) (N : ℕ) :
    ∃ γ ∈ Gamma0 M, (γ : GL (Fin 2) ℝ) * upperRightHom ((h : ℝ)⁻¹) ^ N =
      upperRightHom ((h : ℝ)⁻¹) ^ N * ((lowerUnipotent3 M : SL(2, ℤ)) : GL (Fin 2) ℝ) := by
  have hDetAux4 : Matrix.det !![1 + (N : ℤ) * h * r, -((N : ℤ) ^ 2 * r); (M : ℤ), 1 - N * h * r] =
      1 := by
    simp [Matrix.det_fin_two, hM]
    ring
  obtain ⟨γ, hγ⟩ : ∃ γ : SL(2, ℤ),
      (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![1 + (N : ℤ) * h * r, -((N : ℤ) ^ 2 * r); (M : ℤ),
        1 - N * h * r] := ⟨⟨_, hDetAux4⟩, rfl⟩
  refine ⟨γ, Gamma0_mem.2 (by simp [hγ]), ?_⟩
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh
  ext i j
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, sl2_int_coe_real_apply, upperRightHom_apply]
  fin_cases i <;> fin_cases j <;> simp [lowerUnipotent3, hM, hγ] <;> field_simp <;> ring

private lemma slash_gamma_zero_mul {M : ℕ} {F : ℍ → ℂ} (hF : ∀ γ ∈ Gamma0 M, F ∣[(2 : ℤ)] γ = F)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 M) (X : GL (Fin 2) ℝ) :
    F ∣[(2 : ℤ)] ((γ : GL (Fin 2) ℝ) * X) = F ∣[(2 : ℤ)] X := by
  rw [SlashAction.slash_mul, ← ModularForm.SL_slash, hF γ hγ]

private lemma slash_shear_powers_mod {M h : ℕ} (hh : h ≠ 0) (hM : h ^ 2 ∣ M) {F : ℍ → ℂ}
    (hF : ∀ γ ∈ Gamma0 M, F ∣[(2 : ℤ)] γ = F) (N K : ℕ) :
    F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ N * (lowerUnipotent3 (M / h) : GL (Fin 2) ℝ) ^ K) =
      F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ (N % h) *
        (lowerUnipotent3 (M / h) : GL (Fin 2) ℝ) ^ (K % h)) := by
  obtain ⟨r, hr⟩ := hM
  have hFormula : (lowerUnipotent3 (M / h) : GL (Fin 2) ℝ) ^ h =
      ((lowerUnipotent3 M : SL(2, ℤ)) : GL (Fin 2) ℝ) := by
    rw [← sl2_int_coe_real_pow, translation_matrix_pow]
    congr 2
    rw [hr, pow_two, mul_assoc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hh)]
    ring_nf
  have hhOne : upperRightHom ((h : ℝ)⁻¹) ^ h = upperRightHom (1 : ℝ) := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast hh)]
  obtain ⟨gamma11, hGammaBound18, hGammaSpec11⟩ := exists_gamma_zero_unit_translation M
  have hN : ∀ N q K : ℕ, F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ (N + h * q) *
      (lowerUnipotent3 (M / h) : GL (Fin 2) ℝ) ^ K) = F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ N *
      (lowerUnipotent3 (M / h) : GL (Fin 2) ℝ) ^ K) := by
    intro N q K
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show N + h * (q + 1) = h + (N + h * q) by ring, pow_add, mul_assoc, hhOne, ← hGammaSpec11,
        slash_gamma_zero_mul hF hGammaBound18, ih]
  have hK : ∀ N K q : ℕ, F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ N *
      (lowerUnipotent3 (M / h) : GL (Fin 2) ℝ) ^ (K + h * q)) = F ∣[(2 : ℤ)]
      (upperRightHom ((h : ℝ)⁻¹) ^ N * (lowerUnipotent3 (M / h) : GL (Fin 2) ℝ) ^ K) := by
    intro N K q
    induction q with
    | zero => simp
    | succ q ih =>
      obtain ⟨γ, hγ, hGammaEq3⟩ := exists_gamma_zero_shear_conjugate hh hr N
      rw [show K + h * (q + 1) = h + (K + h * q) by ring, pow_add, ← mul_assoc, hFormula, ← hGammaEq3,
        mul_assoc, slash_gamma_zero_mul hF hγ, ih]
  conv_lhs => rw [← Nat.mod_add_div N h, ← Nat.mod_add_div K h]
  rw [hN, hK]

private lemma slash_shear_powers_congr {M h : ℕ} (hh : h ≠ 0) (hM : h ^ 2 ∣ M) {F : ℍ → ℂ}
    (hF : ∀ γ ∈ Gamma0 M, F ∣[(2 : ℤ)] γ = F) {N N' K K' : ℕ} (hN : (N : ZMod h) = N')
    (hK : (K : ZMod h) = K') :
    F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ N * (lowerUnipotent3 (M / h) : GL (Fin 2) ℝ) ^ K) =
      F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ N' *
        (lowerUnipotent3 (M / h) : GL (Fin 2) ℝ) ^ K') := by
  rw [slash_shear_powers_mod hh hM hF N K, slash_shear_powers_mod hh hM hF N' K',
    (ZMod.natCast_eq_natCast_iff' N N' h).1 hN, (ZMod.natCast_eq_natCast_iff' K K' h).1 hK]

private lemma upper_right_inv_pow (h N : ℕ) :
    upperRightHom ((h : ℝ)⁻¹) ^ N = upperRightHom ((N : ℝ) / h) := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, div_eq_mul_inv]

private lemma sigma_shear_product (h M N K : ℕ) (c : ℂ) :
    σ (upperRightHom ((h : ℝ)⁻¹) ^ N * (lowerUnipotent3 (M / h) : GL (Fin 2) ℝ) ^ K) c = c := by
  rw [← AddChar.map_nsmul_eq_pow, ← sl2_int_coe_real_pow, σ_mul, sigma_sl2_int]
  simp [σ, Matrix.det_fin_two]

theorem hecke_shear_projection_reduction : HeckeInputsImplyRecurrence := by
  intro hComp9 hInput2 hSumAux formHeight2 a M h l _ e t hM hhAux2 hComp2 hl hlh hrec n
  obtain ⟨f, hf⟩ := hComp2
  have hh : h ≠ 0 := NeZero.ne h
  have hhAux : h ^ 2 ∣ M := (pow_dvd_pow h (by norm_num)).trans hhAux2
  have hcop : Nat.Coprime l h := (Nat.Prime.coprime_iff_not_dvd hl).2 hlh
  set hLabelCoord : (ZMod h)ˣ := ZMod.unitOfCoprime l hcop
  have hUnitCast : (hLabelCoord : ZMod h) = (l : ZMod h) := ZMod.coe_unitOfCoprime l hcop
  set l' : ℕ := ((hLabelCoord⁻¹ : (ZMod h)ˣ) : ZMod h).val
  have hInvCast : (l' : ZMod h) = ((hLabelCoord⁻¹ : (ZMod h)ˣ) : ZMod h) := ZMod.natCast_zmod_val _
  have hll' : l * l' ≡ 1 [MOD h] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [hInvCast, ← hUnitCast, Units.mul_inv]
  obtain ⟨g, hg, hDegreeEstimate⟩ := hInput2 M h l l' hM hhAux2 hl hlh hll'
  have hF := cusp_form_slash_gamma_zero2 f
  have hEigen5 : heckeSlashSum M h l g f = (e : ℂ) • (f : ℍ → ℂ) :=
    (hecke_slash_sum_eq_of_gamma_zero hg hF).trans (hecke_eigenvalue_of_recurrence hComp9 a f hf hl hlh hrec)
  have hStep17 : ∀ j k : ZMod h, heckeSlashSum M h l g ((f : ℍ → ℂ) ∣[(2 : ℤ)]
      (upperRightHom ((h : ℝ)⁻¹) ^ j.val * (lowerUnipotent3 (M / h) : GL (Fin 2) ℝ) ^ k.val)) =
      (e : ℂ) • ((f : ℍ → ℂ) ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ (j * hLabelCoord).val *
        (lowerUnipotent3 (M / h) : GL (Fin 2) ℝ) ^ (k * ((hLabelCoord⁻¹ : (ZMod h)ˣ) : ZMod h)).val)) := by
    intro j k
    rw [hDegreeEstimate f hF, hEigen5, ModularForm.smul_slash, sigma_shear_product]
    congr 1
    refine slash_shear_powers_congr hh hhAux hF ?_ ?_
    · push_cast
      simp [hUnitCast]
    · push_cast
      simp [hInvCast]
  have htp : shearFourierProjection a M h t = ∑ x : (ZMod h)ˣ, ∑ k : ZMod h, ∑ j : ZMod h,
      (((h : ℂ)⁻¹ * ZMod.stdAddChar (-(t * ((x⁻¹ : (ZMod h)ˣ) : ZMod h) * k))) *
        ((h : ℂ)⁻¹ * ZMod.stdAddChar (-(j * (x : ZMod h))))) •
      ((f : ℍ → ℂ) ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ j.val *
        (lowerUnipotent3 (M / h) : GL (Fin 2) ℝ) ^ k.val)) := by
    unfold shearFourierProjection
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hSumAux M h f a x hM hf]
    simp only [ModularForm.SL_smul_slash, SlashAction.sum_slash, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [ModularForm.SL_slash, sl2_int_coe_real_pow, SlashAction.slash_mul, upper_right_inv_pow]
  have hT : heckeSlashSum M h l g (shearFourierProjection a M h t) = (e : ℂ) • shearFourierProjection a M h t := by
    rw [htp]
    simp only [hecke_slash_sum_finset_sum, hecke_slash_sum_smul, hStep17, Finset.smul_sum, smul_smul]
    refine Fintype.sum_equiv (Equiv.mulLeft hLabelCoord⁻¹) _ _ fun x ↦ ?_
    refine Fintype.sum_equiv (Units.mulRight hLabelCoord⁻¹) _ _ fun k ↦ ?_
    refine Fintype.sum_equiv (Units.mulRight hLabelCoord) _ _ fun j ↦ ?_
    simp only [Equiv.coe_mulLeft, Units.mulRight_apply]
    congr 1
    have e1 : -(t * (((hLabelCoord⁻¹ * x)⁻¹ : (ZMod h)ˣ) : ZMod h) * (k * ((hLabelCoord⁻¹ : (ZMod h)ˣ) : ZMod h))) =
        -(t * ((x⁻¹ : (ZMod h)ˣ) : ZMod h) * k) := by
      rw [mul_inv_rev, inv_inv, Units.val_mul]
      linear_combination (-(t * ((x⁻¹ : (ZMod h)ˣ) : ZMod h) * k)) * hLabelCoord.mul_inv
    have e2 : -(j * (hLabelCoord : ZMod h) * ((hLabelCoord⁻¹ * x : (ZMod h)ˣ) : ZMod h)) = -(j * (x : ZMod h)) := by
      rw [Units.val_mul]
      linear_combination (-(j * (x : ZMod h))) * hLabelCoord.mul_inv
    rw [e1, e2]
    ring
  obtain ⟨G, hG⟩ := (formHeight2 a M h hM hhAux2 ⟨f, hf⟩).2 t
  have hInv15 : ∀ γ ∈ Gamma0 M, shearFourierProjection a M h t ∣[(2 : ℤ)] γ = shearFourierProjection a M h t := by
    rw [← hG]
    exact cusp_form_slash_gamma_zero2 G
  have hT1 : heckeSlashSum M h l 1 (shearFourierProjection a M h t) = (e : ℂ) • shearFourierProjection a M h t :=
    (hecke_slash_sum_eq_of_gamma_zero hg hInv15).symm.trans hT
  have hSumEq5 : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ (qExpansion 1 (shearFourierProjection a M h t)).coeff m *
      Function.Periodic.qParam 1 (τ : ℂ) ^ m) (shearFourierProjection a M h t τ) := by
    intro τ
    have := has_sum_cusp_form_q_expansion3 G τ
    rwa [hG] at this
  have h1 := hComp9.1 M h l _ (fun m ↦ (qExpansion 1 (shearFourierProjection a M h t)).coeff m) hl hlh hSumEq5
  have h2 : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ ((e : ℂ) * (qExpansion 1 (shearFourierProjection a M h t)).coeff m) *
      Function.Periodic.qParam 1 (τ : ℂ) ^ m) (heckeSlashSum M h l 1 (shearFourierProjection a M h t) τ) := by
    intro τ
    rw [hT1]
    simpa [mul_assoc] using (hSumEq5 τ).mul_left (e : ℂ)
  have hcd := congrFun (hComp9.2 _ _ _ h1 h2) n
  linear_combination hcd

end ArithmeticResults
