/- Reading edition
Uses q-expansion identities for f((τ+j)/p) and f(pτ), together with a Hecke recurrence for
coefficients, to show the cusp form is invariant under a lower unipotent matrix, lowering
its level.
-/

module

public import P.Consequences.M.ModularLevelAndPeriodBoundReductions

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane CongruenceSubgroup Complex
open scoped MatrixGroups ModularForm

private lemma has_sum_cusp_form_q_expansion {M : ℕ} (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (hf : hasIntegralQCoefficients f a)
    (τ : ℍ) : HasSum (fun n : ℕ ↦ (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (f τ) := by
  have h1 : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have : Fact (IsCusp OnePoint.infty (Gamma0 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  have hs := ModularForm.hasSum_qExpansion (f := f) one_pos h1 τ
  convert hs using 3 with n
  exact (hf n).symm

private noncomputable def shiftDivTau (p : ℕ) (hp : 0 < p) (τ : ℍ) (j : ℕ) : ℍ :=
  UpperHalfPlane.mk ((τ + j) / p) (by
    have : (((τ : ℂ) + j) / p).im = τ.im / p := by simp [Complex.div_natCast_im]
    rw [this]; exact div_pos τ.im_pos (by exact_mod_cast hp))

private noncomputable def scaleUpperHalfPlane (p : ℕ) (hp : 0 < p) (τ : ℍ) : ℍ :=
  UpperHalfPlane.mk (p * τ) (by
    have : ((p : ℂ) * τ).im = p * τ.im := by simp
    rw [this]; exact mul_pos (by exact_mod_cast hp) τ.im_pos)

private lemma qParam_shiftDiv_pow (p : ℕ) (hp : 0 < p) (τ : ℍ) (j n : ℕ) :
    Function.Periodic.qParam 1 (shiftDivTau p hp τ j) ^ n =
      Function.Periodic.qParam p τ ^ n * (cexp (2 * Real.pi * Complex.I / p) ^ n) ^ j := by
  simp only [Function.Periodic.qParam, shiftDivTau, coe_mk, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp

private lemma qParam_pow_mul_eq_qParam_one (p : ℕ) (hp : 0 < p) (τ : ℍ) (m : ℕ) :
    Function.Periodic.qParam p τ ^ (p * m) = Function.Periodic.qParam 1 τ ^ m := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private lemma qParam_scaled_pow (p : ℕ) (hp : 0 < p) (τ : ℍ) (k : ℕ) :
    Function.Periodic.qParam 1 (scaleUpperHalfPlane p hp τ) ^ k = Function.Periodic.qParam 1 τ ^ (p * k) := by
  simp only [Function.Periodic.qParam, scaleUpperHalfPlane, coe_mk, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma sum_root_of_unity_pow_eq_ite (p : ℕ) (hp : 0 < p) (n : ℕ) :
    ∑ j ∈ Finset.range p, (cexp (2 * Real.pi * Complex.I / p) ^ n) ^ j =
      if p ∣ n then (p : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp p hp.ne'
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd n).mpr h]
    simp
  · have h1 : cexp (2 * Real.pi * Complex.I / p) ^ n ≠ 1 :=
      fun h' ↦ h ((hζ.pow_eq_one_iff_dvd n).mp h')
    rw [geom_sum_eq h1, ← pow_mul, mul_comm n p, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
      zero_div]

private lemma mul_left_injective_of_pos (p : ℕ) (hp : 0 < p) :
    Function.Injective (fun m : ℕ ↦ p * m) :=
  fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp h

private lemma ite_dvd_eq_zero_off_range (p : ℕ) (F : ℕ → ℂ) (x : ℕ)
    (hx : x ∉ Set.range (fun m : ℕ ↦ p * m)) :
    (if p ∣ x then F x else 0) = 0 := by
  rw [ite_eq_right_iff]
  rintro ⟨c, rfl⟩
  exact absurd ⟨c, rfl⟩ hx

private lemma hasSum_sum_shifted_forms {M p : ℕ} (hp : 0 < p) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (hf : hasIntegralQCoefficients f a) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (p : ℂ) * a (p * m) * Function.Periodic.qParam 1 τ ^ m)
      (∑ j ∈ Finset.range p, f (shiftDivTau p hp τ j)) := by
  have hj : ∀ j ∈ Finset.range p, HasSum (fun n : ℕ ↦ (a n : ℂ) *
      (Function.Periodic.qParam p τ ^ n * (cexp (2 * Real.pi * Complex.I / p) ^ n) ^ j))
      (f (shiftDivTau p hp τ j)) := fun j _ ↦ by
    simpa [qParam_shiftDiv_pow] using has_sum_cusp_form_q_expansion f a hf (shiftDivTau p hp τ j)
  have hF : HasSum (fun n : ℕ ↦ if p ∣ n then (p : ℂ) * a n * Function.Periodic.qParam p τ ^ n
      else 0) (∑ j ∈ Finset.range p, f (shiftDivTau p hp τ j)) := by
    convert hasSum_sum hj using 1
    funext n
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_root_of_unity_pow_eq_ite p hp n]
    split_ifs <;> ring
  rw [← (mul_left_injective_of_pos p hp).hasSum_iff (ite_dvd_eq_zero_off_range p _)] at hF
  convert hF using 1
  funext m
  simp [qParam_pow_mul_eq_qParam_one p hp]

private lemma hasSum_scaled_form {M p : ℕ} (hp : 0 < p) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (hf : hasIntegralQCoefficients f a) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ if p ∣ m then (a (m / p) : ℂ) * Function.Periodic.qParam 1 τ ^ m else 0)
      (f (scaleUpperHalfPlane p hp τ)) := by
  rw [← (mul_left_injective_of_pos p hp).hasSum_iff (ite_dvd_eq_zero_off_range p _)]
  convert has_sum_cusp_form_q_expansion f a hf (scaleUpperHalfPlane p hp τ) using 1
  funext k
  simp [qParam_scaled_pow, Nat.mul_div_cancel_left k hp]

private lemma sum_shifted_eq_hecke_relation {M p : ℕ} (hp : 0 < p) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (hf : hasIntegralQCoefficients f a) (e : ℤ)
    (hrec : ∀ n, a (p * n) = e * a n - if p ∣ n then p * a (n / p) else 0) (τ : ℍ) :
    ∑ j ∈ Finset.range p, f (shiftDivTau p hp τ j) =
      p * (e * f τ - p * f (scaleUpperHalfPlane p hp τ)) := by
  have h2 := (((has_sum_cusp_form_q_expansion f a hf τ).mul_left (e : ℂ)).sub
    ((hasSum_scaled_form hp f a hf τ).mul_left (p : ℂ))).mul_left (p : ℂ)
  refine (hasSum_sum_shifted_forms hp f a hf τ).unique ?_
  convert h2 using 1
  funext m
  rw [hrec m]
  split_ifs <;> push_cast <;> ring

private lemma denom_lowerUnipotent (N : ℕ) (τ : ℍ) :
    denom (lowerUnipotent3 N) τ = (N : ℂ) * τ + 1 := by
  rw [ModularGroup.denom_apply]
  simp [lowerUnipotent3]

private lemma lowerUnipotent_mem_Gamma0 (N : ℕ) : lowerUnipotent3 N ∈ Gamma0 N := by
  rw [Gamma0_mem]
  simp [lowerUnipotent3]

private lemma shifted_form_transform {p K : ℕ} (hp : 0 < p) (f : CuspForm (Gamma0 (p * K)) 2) (τ : ℍ)
    (j r : ℕ) (δ : SL(2, ℤ)) (hδ : δ ∈ Gamma0 (p * K))
    (hMapEq2 : !![1, (j : ℤ); 0, (p : ℤ) ^ 1] * (lowerUnipotent3 (p * K) : Matrix (Fin 2) (Fin 2) ℤ) =
      (δ : Matrix (Fin 2) (Fin 2) ℤ) * !![1, (r : ℤ); 0, (p : ℤ) ^ 1]) :
    f (shiftDivTau p hp (lowerUnipotent3 (p * K) • τ) j) =
      (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * f (shiftDivTau p hp τ r) := by
  have hTopLeft := congrFun (congrFun hMapEq2 0) 0
  have hEntry01 := congrFun (congrFun hMapEq2 0) 1
  have hEntry2 := congrFun (congrFun hMapEq2 1) 0
  have hPowEq := congrFun (congrFun hMapEq2 1) 1
  simp [lowerUnipotent3, Matrix.mul_apply, Fin.sum_univ_two] at hTopLeft hEntry01 hEntry2 hPowEq
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hc : (((p * K : ℕ) : ℂ) * τ + 1) ≠ 0 := by
    rw [← denom_lowerUnipotent]; exact denom_ne_zero _ _
  have hden : ((δ 1 0 : ℤ) : ℂ) * ((τ + r) / p) + ((δ 1 1 : ℤ) : ℂ) =
      ((p * K : ℕ) : ℂ) * τ + 1 := by
    field_simp
    have hBottomLeft2 : ((δ 1 0 : ℤ) : ℂ) = p * (p * K) := by exact_mod_cast hEntry2.symm
    have hDeltaBottomRight : (p : ℂ) = (δ 1 0 : ℤ) * r + (δ 1 1 : ℤ) * p := by exact_mod_cast hPowEq
    push_cast
    linear_combination τ * hBottomLeft2 - hDeltaBottomRight
  have hTopLeftEq4 : ((δ 0 0 : ℤ) : ℂ) = 1 + j * (p * K) := by exact_mod_cast hTopLeft.symm
  have hTopRight2 : (j : ℂ) = (δ 0 0 : ℤ) * r + (δ 0 1 : ℤ) * p := by exact_mod_cast hEntry01
  have hWitness : ((lowerUnipotent3 (p * K) • τ : ℍ) : ℂ) = τ / (((p * K : ℕ) : ℂ) * τ + 1) := by
    rw [coe_specialLinearGroup_apply]
    simp [lowerUnipotent3]
  have hPoint4 : δ • shiftDivTau p hp τ r = shiftDivTau p hp (lowerUnipotent3 (p * K) • τ) j := by
    ext
    rw [coe_specialLinearGroup_apply]
    simp only [shiftDivTau, coe_mk, hWitness]
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    rw [hden]
    push_cast at hc ⊢
    field_simp
    have hcBound3 : (τ : ℂ) * p * K + 1 ≠ 0 := by convert hc using 1; ring
    rw [div_add' _ _ _ hcBound3, div_left_inj' hcBound3]
    linear_combination τ * hTopLeftEq4 - hTopRight2
  rw [← hPoint4, SlashInvariantForm.slash_action_eqn_SL'' f hδ, ModularGroup.denom_apply]
  simp only [shiftDivTau, coe_mk]
  rw [hden]
  norm_cast

private lemma sum_shifted_slash_invariant {p K : ℕ} (hp : p.Prime) (f : CuspForm (Gamma0 (p * K)) 2)
    (hU : PrimePowerCosetPermutation) (τ : ℍ) :
    ∑ j ∈ Finset.range p, f (shiftDivTau p hp.pos (lowerUnipotent3 (p * K) • τ) j) =
      (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * ∑ j ∈ Finset.range p, f (shiftDivTau p hp.pos τ j) := by
  obtain ⟨ρ, δ, hδ⟩ :=
    hU (p * K) p 1 hp (dvd_mul_right p K) (lowerUnipotent3 (p * K)) (lowerUnipotent_mem_Gamma0 _)
  have hMem39 : ∀ i, δ i ∈ Gamma0 (p * K) := fun i ↦ by
    simpa using mul_mem (Gamma1_in_Gamma0 _ (hδ i).1) (lowerUnipotent_mem_Gamma0 (p * K))
  have hr : Finset.range p = Finset.range (p ^ 1) := by rw [pow_one]
  rw [Finset.mul_sum, hr, Finset.sum_range, Finset.sum_range,
    ← Equiv.sum_comp ρ (fun i ↦ (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * f (shiftDivTau p hp.pos τ i))]
  exact Finset.sum_congr rfl fun i _ ↦ shifted_form_transform hp.pos f τ i (ρ i) (δ i) (hMem39 i) (hδ i).2

private lemma scaled_form_slash_invariant {p K : ℕ} (hp : p.Prime) (f : CuspForm (Gamma0 (p * K)) 2)
    (a : ℕ → ℤ) (hf : hasIntegralQCoefficients f a) (e : ℤ)
    (hrec : ∀ n, a (p * n) = e * a n - if p ∣ n then p * a (n / p) else 0) (hU : PrimePowerCosetPermutation)
    (τ : ℍ) :
    f (scaleUpperHalfPlane p hp.pos (lowerUnipotent3 (p * K) • τ)) =
      (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * f (scaleUpperHalfPlane p hp.pos τ) := by
  have hKPow := sum_shifted_eq_hecke_relation hp.pos f a hf e hrec (lowerUnipotent3 (p * K) • τ)
  have E2 := sum_shifted_eq_hecke_relation hp.pos f a hf e hrec τ
  have GeometricPointStabilizers := sum_shifted_slash_invariant hp f hU τ
  have hEAux7 : f (lowerUnipotent3 (p * K) • τ) = (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * f τ := by
    rw [SlashInvariantForm.slash_action_eqn_SL'' f (lowerUnipotent_mem_Gamma0 _), denom_lowerUnipotent]
    norm_cast
  have hp2 : (p : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)
  apply mul_left_cancel₀ hp2
  linear_combination hKPow - GeometricPointStabilizers - (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * E2 + (p : ℂ) * e * hEAux7

private lemma slash_lowerUnipotent_eq_self {p K : ℕ} (hp : p.Prime) (f : CuspForm (Gamma0 (p * K)) 2)
    (a : ℕ → ℤ) (hf : hasIntegralQCoefficients f a) (e : ℤ)
    (hrec : ∀ n, a (p * n) = e * a n - if p ∣ n then p * a (n / p) else 0) (hU : PrimePowerCosetPermutation) :
    (f : ℍ → ℂ) ∣[(2 : ℤ)] lowerUnipotent3 K = f := by
  funext σ
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hd := denom_ne_zero (lowerUnipotent3 K) σ
  rw [denom_lowerUnipotent] at hd
  have h1 : scaleUpperHalfPlane p hp.pos (lowerUnipotent3 (p * K) • shiftDivTau p hp.pos σ 0) = lowerUnipotent3 K • σ := by
    ext
    simp only [scaleUpperHalfPlane, shiftDivTau, coe_mk, coe_specialLinearGroup_apply]
    simp [lowerUnipotent3]
    field_simp
  have h2 : scaleUpperHalfPlane p hp.pos (shiftDivTau p hp.pos σ 0) = σ := by
    ext
    simp only [scaleUpperHalfPlane, shiftDivTau, coe_mk]
    field_simp
    simp
  have h3 : ((p * K : ℕ) : ℂ) * (shiftDivTau p hp.pos σ 0 : ℂ) + 1 = (K : ℂ) * σ + 1 := by
    simp only [shiftDivTau, coe_mk]
    push_cast
    field_simp
    simp
  have h := scaled_form_slash_invariant hp f a hf e hrec hU (shiftDivTau p hp.pos σ 0)
  rw [h1, h2, h3] at h
  rw [ModularForm.SL_slash_apply, h, denom_lowerUnipotent, zpow_neg, zpow_two]
  field_simp

theorem hecke_relation_lowers_level : HeckePrimeExclusionReduction := by
  intro hLevel4 hInput2 hU a M p e hp hL hrec hpM
  obtain ⟨K, rfl⟩ := hpM
  obtain ⟨hM1, ⟨f, hf⟩, hMin2⟩ := hL
  have hK : 1 ≤ K := Nat.pos_of_ne_zero (by rintro rfl; simp at hM1)
  apply hMin2 p hp (dvd_mul_right p K)
  rw [Nat.mul_div_cancel_left K hp.pos]
  refine hLevel4 (p * K) K f a hM1 hK hf ?_
  let S : Subgroup SL(2, ℤ) :=
    { carrier := {γ | (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f}
      one_mem' := SlashAction.slash_one _ _
      mul_mem' := fun {x y} hx hy ↦ by
        rw [Set.mem_ofPred_eq, SlashAction.slash_mul, hx, hy]
      inv_mem' := fun {x} hx ↦ by
        rw [Set.mem_ofPred_eq]
        conv_lhs => rw [← hx, ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one] }
  have h0 : Gamma0 (p * K) ≤ S := fun γ hγ ↦ by
    show (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f
    rw [ModularForm.SL_slash]
    exact SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hγ)
  have hWitness : lowerUnipotent3 K ∈ S := slash_lowerUnipotent_eq_self hp f a hf e hrec hU
  have hle := sup_le h0 ((Subgroup.zpowers_le (H := S)).mpr hWitness)
  rw [hInput2 K p hp] at hle
  exact fun γ hγ ↦ hle hγ

end ArithmeticResults
