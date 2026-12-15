/- Reading edition
Establishes integral q-expansions for products of powers of the modular discriminant and
E4 and derives their leading terms at every cusp after restriction to principal congruence
subgroups.
-/

module
public import P.Consequences.D.DiscriminantRatiosAndThetaNonvanishing

@[expose] public section

namespace ArithmeticResults.ModularCuspExpansions

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open ArithmeticResults
open scoped MatrixGroups ModularForm ArithmeticFunction.sigma

lemma tensorAction_comp {p : ℕ} [Fact p.Prime]
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (a b : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : tensorAction ρ a (tensorAction ρ b φ) = tensorAction ρ (a * b) φ := by
  funext x
  simp only [tensorAction, map_mul, Matrix.mul_apply]
  simp_rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring

lemma tensorAction_mul_const {p : ℕ} [Fact p.Prime]
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (a : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) (d : ℂ) (x : Fin 3 → ZMod p) :
    tensorAction ρ a (fun y => φ y * d) x = tensorAction ρ a φ x * d := by
  simp only [tensorAction, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

lemma slash_pow_mul_weight (f : ℍ → ℂ) (k : ℤ) (γ : SL(2, ℤ)) (N : ℕ) :
    (f ^ N) ∣[(N : ℤ) * k] γ = (f ∣[k] γ) ^ N := by
  funext τ
  simp only [ModularForm.SL_slash_apply, Pi.pow_apply]
  rw [mul_pow, ← zpow_natCast (_ ^ (-k)), ← _root_.zpow_mul]
  congr 2
  ring

lemma analytic_qExpansion_pow_succ (N : ℕ) (F : ℍ → ℂ) (hF : AnalyticAt ℂ (cuspFunction N F) 0) :
    ∀ n : ℕ, AnalyticAt ℂ (cuspFunction N (F ^ (n + 1))) 0 ∧
      qExpansion N (F ^ (n + 1)) = qExpansion N F ^ (n + 1)
  | 0 => by simpa using hF
  | n + 1 => by
    obtain ⟨h1, h2⟩ := analytic_qExpansion_pow_succ N F hF n
    refine ⟨?_, ?_⟩
    · rw [pow_succ, cuspFunction_mul h1.continuousAt hF.continuousAt]
      exact h1.mul hF
    · rw [pow_succ, qExpansion_mul h1 hF, h2, ← pow_succ]

lemma analyticAt_cuspFunction_add {N : ℝ} {f g : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction N f) 0) (hg : AnalyticAt ℂ (cuspFunction N g) 0) :
    AnalyticAt ℂ (cuspFunction N (f + g)) 0 := by
  rw [cuspFunction_add hf.continuousAt hg.continuousAt]
  exact hf.add hg

lemma analyticAt_cuspFunction_mul {N : ℝ} {f g : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction N f) 0) (hg : AnalyticAt ℂ (cuspFunction N g) 0) :
    AnalyticAt ℂ (cuspFunction N (f * g)) 0 := by
  rw [cuspFunction_mul hf.continuousAt hg.continuousAt]
  exact hf.mul hg

lemma analyticAt_cuspFunction_smul {N : ℝ} {f : ℍ → ℂ} (a : ℂ)
    (hf : AnalyticAt ℂ (cuspFunction N f) 0) : AnalyticAt ℂ (cuspFunction N (a • f)) 0 := by
  rw [cuspFunction_smul hf.continuousAt]
  exact analyticAt_const.smul hf

lemma series_eq_X_pow_mul_shift (c : ℕ → ℂ) (r : ℕ) (hc : ∀ m < r, c m = 0) :
    PowerSeries.mk c = PowerSeries.X ^ r * PowerSeries.mk fun m => c (m + r) := by
  ext i
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  split_ifs with h
  · simp [Nat.sub_add_cancel h]
  · exact hc i (by omega)

lemma series_pow_leading_coeff (c : ℕ → ℂ) (r N : ℕ) (hc : ∀ m < r, c m = 0) :
    (PowerSeries.mk c ^ N).coeff (N * r) = c r ^ N ∧
      ∀ i < N * r, (PowerSeries.mk c ^ N).coeff i = 0 := by
  rw [series_eq_X_pow_mul_shift c r hc, mul_pow, ← pow_mul]
  refine ⟨?_, fun i hi => ?_⟩
  · rw [mul_comm r N, PowerSeries.coeff_X_pow_mul', ite_eq_left (le_refl _), Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow]
    simp
  · rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by rw [Nat.mul_comm]; exact not_le.mpr hi)]

lemma mem_power_series_map_range_iff (R : Subring ℂ) (P : PowerSeries ℂ) :
    P ∈ (PowerSeries.map R.subtype).range ↔ ∀ m, P.coeff m ∈ R := by
  constructor
  · rintro ⟨Q, rfl⟩ m
    rw [PowerSeries.coeff_map]
    exact Subtype.property _
  · intro hP
    refine ⟨PowerSeries.mk fun m => (⟨P.coeff m, hP m⟩ : R), ?_⟩
    ext m
    simp

def unitBallSubring2 {L : Type*} [Field L] (v : AbsoluteValue L ℝ) (hWitness : IsNonarchimedean v) :
    Subring L where
  carrier := {a | v a ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    nlinarith [v.nonneg a, v.nonneg b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (hWitness a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

lemma absValue_eq_one_of_pow_eq_one {L : Type*} [Field L] (v : AbsoluteValue L ℝ) {z : L}
    {M : ℕ} (hM : M ≠ 0) (hz : z ^ M = 1) : v z = 1 := by
  have h := congrArg v hz
  rw [map_pow, map_one] at h
  exact (pow_eq_one_iff_of_nonneg (v.nonneg z) hM).mp h

lemma absValue_sub_eq_of_lt {L : Type*} [Field L] (v : AbsoluteValue L ℝ)
    (hWitness : IsNonarchimedean v) {a b : L} (h : v b < v a) : v (a - b) = v a := by
  apply le_antisymm
  · calc v (a - b) = v (a + -b) := by rw [sub_eq_add_neg]
      _ ≤ max (v a) (v (-b)) := hWitness _ _
      _ = v a := by rw [map_neg_eq_map]; exact max_eq_left h.le
  · by_contra hlt
    push Not at hlt
    have := hWitness (a - b) b
    rw [sub_add_cancel] at this
    exact absurd this (not_le.mpr (max_lt hlt h))

lemma opposite_eigenvectors_first_coords {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) (u w : Fin 2 → ZMod p) (c : ZMod p) (hc : c ≠ 0)
    (hu : u ≠ 0) (hw : w ≠ 0) (hUBound13 : u ᵥ* M = c • u) (hMAux5 : w ᵥ* M = -c • w) :
    ¬ (u 0 = 0 ∧ w 0 = 0) ∧ (M 1 0 = 0 → u 0 = 0 ∨ w 0 = 0) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hTwoPow3 : c + c ≠ 0 := by rw [← two_mul]; exact mul_ne_zero h2 hc
  have hu0 := congrFun hUBound13 0
  have hu1 := congrFun hUBound13 1
  have hw0 := congrFun hMAux5 0
  have hw1 := congrFun hMAux5 1
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hu0 hu1
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hw0 hw1
  refine ⟨fun ⟨ha, hb⟩ => ?_, fun hAux2 => ?_⟩
  · have huOne2 : u 1 ≠ 0 := fun h => hu (funext fun i => by fin_cases i <;> simp [ha, h])
    have hYw : w 1 ≠ 0 := fun h => hw (funext fun i => by fin_cases i <;> simp [hb, h])
    rw [ha, zero_mul, zero_add] at hu1
    rw [hb, zero_mul, zero_add] at hw1
    have e1 := mul_left_cancel₀ huOne2 (hu1.trans (mul_comm _ _))
    have e2 := mul_left_cancel₀ hYw (hw1.trans (mul_comm _ _))
    exact hTwoPow3 (by linear_combination e2 - e1)
  · by_contra hNonzero
    push Not at hNonzero
    rw [hAux2, mul_zero, add_zero] at hu0 hw0
    have e1 := mul_left_cancel₀ hNonzero.1 (hu0.trans (mul_comm _ _))
    have e2 := mul_left_cancel₀ hNonzero.2 (hw0.trans (mul_comm _ _))
    exact hTwoPow3 (by linear_combination e2 - e1)

lemma coeff_zero_map_int_mul (V : PowerSeries ℤ) (E : PowerSeries ℂ) :
    (PowerSeries.map (Int.castRingHom ℂ) V * E).coeff 0 = (V.coeff 0 : ℂ) * E.coeff 0 := by
  simp [PowerSeries.coeff_mul]

lemma twelve_dvd_weighted_power_sum (d : ℕ) : 12 ∣ 5 * d ^ 3 + 7 * d ^ 5 := by
  apply Nat.dvd_of_mod_eq_zero
  have h := Nat.mod_lt d (by norm_num : 12 > 0)
  interval_cases hd : d % 12 <;> simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hd]

lemma twelve_dvd_five_sigma_three_add_seven_sigma_five (m : ℕ) : 12 ∣ 5 * σ 3 m + 7 * σ 5 m := by
  simp only [ArithmeticFunction.sigma_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.dvd_sum fun d _ => twelve_dvd_weighted_power_sum d

noncomputable def sigmaSeries4 (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => if m = 0 then 0 else (σ k m : ℤ)

noncomputable def weightedSigmaQuotientSeries : PowerSeries ℤ :=
  PowerSeries.mk fun m => if m = 0 then 0 else (((5 * σ 3 m + 7 * σ 5 m) / 12 : ℕ) : ℤ)

lemma twelve_mul_weighted_sigma_quotient :
    12 * weightedSigmaQuotientSeries = 5 * sigmaSeries4 3 + 7 * sigmaSeries4 5 := by
  ext m
  rcases eq_or_ne m 0 with rfl | hm
  · simp [weightedSigmaQuotientSeries, sigmaSeries4]
  · simp only [weightedSigmaQuotientSeries, sigmaSeries4, PowerSeries.coeff_ofNat_mul,
      PowerSeries.coeff_mk, map_add, hm, ite_false]
    have := Nat.mul_div_cancel' (twelve_dvd_five_sigma_three_add_seven_sigma_five m)
    exact_mod_cast this

lemma q_expansion_e_four_eq_map : qExpansion 1 ModularForm.E₄ =
    PowerSeries.map (Int.castRingHom ℂ) (1 + 240 * sigmaSeries4 3) := by
  ext m
  rw [EisensteinSeries.E_qExpansion_coeff _ ⟨2, rfl⟩]
  rcases eq_or_ne m 0 with rfl | hm
  · rw [PowerSeries.coeff_map]
    simp [sigmaSeries4, -PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_one]
  · simp [sigmaSeries4, hm, map_ofNat, show bernoulli 4 = -1 / 30 by decide +kernel]
    norm_num

lemma q_expansion_e_six_eq_map : qExpansion 1 ModularForm.E₆ =
    PowerSeries.map (Int.castRingHom ℂ) (1 - 504 * sigmaSeries4 5) := by
  ext m
  rw [EisensteinSeries.E_qExpansion_coeff _ ⟨3, rfl⟩]
  rcases eq_or_ne m 0 with rfl | hm
  · rw [PowerSeries.coeff_map]
    simp [sigmaSeries4, -PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_one]
  · simp [sigmaSeries4, hm, map_ofNat, show bernoulli 6 = 1 / 42 by decide +kernel]
    norm_num

noncomputable def eFourCubeSubESixSquare : ModularForm 𝒮ℒ 12 :=
  ModularForm.mcast (by decide) (ModularForm.E₄.pow 3) -
    ModularForm.mcast (by decide) (ModularForm.E₆.pow 2)

lemma q_expansion_discriminant_eq : qExpansion 1 ModularForm.discriminant =
    (1728 : ℂ)⁻¹ • (qExpansion 1 ModularForm.E₄ ^ 3 - qExpansion 1 ModularForm.E₆ ^ 2) := by
  have hFun : (ModularForm.discriminant : ℍ → ℂ) = ⇑((1728 : ℂ)⁻¹ • eFourCubeSubESixSquare) := by
    funext τ
    simp only [eFourCubeSubESixSquare, FunLike.coe_smul, _root_.sub_apply, Pi.smul_apply,
      ModularForm.coe_mcast, ModularForm.coe_pow, Pi.pow_apply, smul_eq_mul,
      ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  rw [hFun, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
  simp only [eFourCubeSubESixSquare, FunLike.coe_sub, ModularForm.coe_mcast,
    ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

lemma discriminant_integral_leading_term : ∃ D : PowerSeries ℤ,
    qExpansion 1 ModularForm.discriminant =
      PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X * D) ∧
        PowerSeries.constantCoeff D = 1 := by
  set placesTheta := sigmaSeries4 3
  set SubstitutionInvariance := sigmaSeries4 5
  set D : PowerSeries ℤ := weightedSigmaQuotientSeries + 100 * placesTheta ^ 2 + 8000 * placesTheta ^ 3 - 147 * SubstitutionInvariance ^ 2
  have hD : (1 + 240 * placesTheta) ^ 3 - (1 - 504 * SubstitutionInvariance) ^ 2 = 1728 * D := by
    simp only [D]
    linear_combination (-144) * twelve_mul_weighted_sigma_quotient
  have hq : qExpansion 1 ModularForm.discriminant = PowerSeries.map (Int.castRingHom ℂ) D := by
    rw [q_expansion_discriminant_eq, q_expansion_e_four_eq_map, q_expansion_e_six_eq_map, ← map_pow, ← map_pow,
      ← map_sub, hD, map_mul, map_ofNat]
    ext m
    simp
  have h0 : PowerSeries.constantCoeff D = 0 := by
    have h := CuspFormClass.qExpansion_coeff_zero (F := CuspForm 𝒮ℒ 12) (f := CuspForm.discriminant)
      one_pos one_mem_strictPeriods_SL
    rw [CuspForm.coe_discriminant, hq, PowerSeries.coeff_map] at h
    simpa using h
  obtain ⟨D1, hD1⟩ := PowerSeries.X_dvd_iff.mpr h0
  refine ⟨D1, by rw [hq, hD1], ?_⟩
  have h1 := ModularForm.discriminant_qExpansion_coeff_one
  rw [hq, hD1, PowerSeries.coeff_map, PowerSeries.coeff_succ_X_mul] at h1
  simpa using h1

lemma E4_integral_constant_one : ∃ A : PowerSeries ℤ,
    qExpansion 1 ModularForm.E₄ = PowerSeries.map (Int.castRingHom ℂ) A ∧
      PowerSeries.constantCoeff A = 1 := by
  refine ⟨_, q_expansion_e_four_eq_map, ?_⟩
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [sigmaSeries4, -PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_one]

noncomputable def discriminantE4Product (r j : ℕ) :
    ModularForm 𝒮ℒ ((r : ℤ) * 12 + (j : ℤ) * 4) :=
  ((CuspForm.discriminant : ModularForm 𝒮ℒ 12).pow r).mul (ModularForm.E₄.pow j)

lemma discriminantE4Product_apply (r j : ℕ) (τ : ℍ) : discriminantE4Product r j τ =
    ModularForm.discriminant τ ^ r * ModularForm.E₄ τ ^ j := by
  simp [discriminantE4Product, ModularForm.coe_pow]

lemma product_integral_leading_term (r j : ℕ) : ∃ U : PowerSeries ℤ,
    qExpansion 1 (discriminantE4Product r j) =
      PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ r * U) ∧
      PowerSeries.constantCoeff U = 1 := by
  obtain ⟨D, hD, hD1⟩ := discriminant_integral_leading_term
  obtain ⟨A, hA, hA1⟩ := E4_integral_constant_one
  refine ⟨D ^ r * A ^ j, ?_, by simp [hD1, hA1]⟩
  rw [discriminantE4Product, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  rw [show qExpansion 1 ⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12) =
    qExpansion 1 ModularForm.discriminant from rfl, hD, hA]
  simp only [map_mul, map_pow]
  ring

lemma qParam_pow_eq_level_one (p : ℕ) (hp : 1 ≤ p) (τ : ℍ) :
    Function.Periodic.qParam p τ ^ p = Function.Periodic.qParam 1 τ := by
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  have : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  push_cast
  field_simp

lemma exists_gamma_restriction_qExpansion (formHeight2 : ModularFormFromSlashFamily) (p : ℕ) (hp : 1 ≤ p) {k : ℤ}
    (f : ModularForm 𝒮ℒ k) : ∃ g : ModularForm (Gamma p) k, ⇑g = ⇑f ∧ ∀ γ : SL(2, ℤ),
      AnalyticAt ℂ (cuspFunction p (⇑g ∣[k] γ)) 0 ∧ qExpansion p (⇑g ∣[k] γ) =
        PowerSeries.mk fun m => if p ∣ m then (qExpansion 1 f).coeff (m / p) else 0 := by
  refine formHeight2 p k (fun _ => ⇑f)
    (fun _ m => if p ∣ m then (qExpansion 1 f).coeff (m / p) else 0) hp ?_ ?_ ?_
  · intro _ τ
    have h1 := ModularForm.hasSum_qExpansion f one_pos one_mem_strictPeriods_SL τ
    have hinj : Function.Injective (fun m : ℕ => p * m) := fun a b h =>
      Nat.eq_of_mul_eq_mul_left (by omega) h
    rw [← hinj.hasSum_iff]
    · convert h1 using 1
      funext m
      simp only [Function.comp, Nat.dvd_mul_right, ite_true,
        Nat.mul_div_cancel_left _ (by omega : 0 < p)]
      rw [pow_mul, qParam_pow_eq_level_one p hp]
    · intro m hm
      have : ¬ p ∣ m := by
        rintro ⟨d, rfl⟩
        exact hm ⟨d, rfl⟩
      simp [this]
  · intro _ δ
    exact SlashInvariantFormClass.slash_action_eq f (Matrix.SpecialLinearGroup.mapGL ℝ δ)
      (MonoidHom.mem_range.mpr ⟨δ, rfl⟩)
  · intro _ _
    rfl

lemma dilated_series_integral_leading_term (p r : ℕ) (hp : 1 ≤ p) (U : PowerSeries ℤ)
    (hU : PowerSeries.constantCoeff U = 1) : ∃ V : PowerSeries ℤ,
      (PowerSeries.mk fun m => if p ∣ m then
        (PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ r * U)).coeff (m / p) else 0) =
        PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ (p * r) * V) ∧
      PowerSeries.constantCoeff V = 1 := by
  refine ⟨PowerSeries.mk fun m => if p ∣ m then U.coeff (m / p) else 0, ?_, ?_⟩
  · ext m
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_map, PowerSeries.coeff_X_pow_mul']
    by_cases hpPow : p ∣ m
    · obtain ⟨u, rfl⟩ := hpPow
      have hpu : p * u / p = u := Nat.mul_div_cancel_left _ (by omega)
      by_cases hRelation5 : r ≤ u
      · have h1 : p * r ≤ p * u := Nat.mul_le_mul_left p hRelation5
        have h2 : p * u - p * r = p * (u - r) := (Nat.mul_sub p u r).symm
        simp [hpu, hRelation5, h1, h2, Nat.mul_div_cancel_left _ (by omega : 0 < p)]
      · have h1 : ¬ p * r ≤ p * u := fun h => hRelation5 (Nat.le_of_mul_le_mul_left h (by omega))
        simp [hpu, hRelation5, h1]
    · have hnd : ∀ h : p * r ≤ m, ¬ p ∣ m - p * r := fun h hd => hpPow (by
        have := Nat.dvd_add hd ⟨r, rfl⟩
        rwa [Nat.sub_add_cancel h] at this)
      by_cases h : p * r ≤ m
      · simp [hpPow, h, hnd h]
      · simp [hpPow, h]
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [PowerSeries.coeff_mk, dvd_zero, ite_true, Nat.zero_div]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hU]

lemma exists_gamma_product_cusp_expansion (formHeight2 : ModularFormFromSlashFamily) (p r j : ℕ) (hp : 1 ≤ p) :
    ∃ (g : ModularForm (Gamma p) ((r : ℤ) * 12 + (j : ℤ) * 4)) (V : PowerSeries ℤ),
      (∀ τ, g τ = ModularForm.discriminant τ ^ r * ModularForm.E₄ τ ^ j) ∧
      PowerSeries.constantCoeff V = 1 ∧
      ∀ γ : SL(2, ℤ), AnalyticAt ℂ (cuspFunction p (⇑g ∣[(r : ℤ) * 12 + (j : ℤ) * 4] γ)) 0 ∧
        qExpansion p (⇑g ∣[(r : ℤ) * 12 + (j : ℤ) * 4] γ) =
          PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ (p * r) * V) := by
  obtain ⟨g, hg, hgq⟩ := exists_gamma_restriction_qExpansion formHeight2 p hp (discriminantE4Product r j)
  obtain ⟨U, hU, hStepLe2⟩ := product_integral_leading_term r j
  obtain ⟨V, hV, hV1⟩ := dilated_series_integral_leading_term p r hp U hStepLe2
  refine ⟨g, V, fun τ => by rw [hg, discriminantE4Product_apply], hV1, fun γ => ⟨(hgq γ).1, ?_⟩⟩
  rw [(hgq γ).2, hU, hV]

end ArithmeticResults.ModularCuspExpansions
