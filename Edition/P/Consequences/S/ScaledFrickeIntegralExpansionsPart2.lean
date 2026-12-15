/- Reading edition
Builds the three scaled Fricke series and shows that cyclotomic conjugation multiplies the
first torsion index by the corresponding exponent.
-/

module
public import P.Consequences.L.LatticeInvariantsAsEisensteinPart3
public import P.Consequences.Q.QPowerSeriesExpansionAlgebraPart3
public import P.Consequences.A.AnalyticityAndUniquenessOfQSeriesPart3
public import P.Consequences.I.IntegralEisensteinSeriesExpansionsPart3
public import P.Consequences.I.InverseDiscriminantIntegralQSeriesPart3
public import P.Consequences.T.TorsionWeierstrassPSeriesPart3
public import P.Consequences.C.CyclotomicIntegralityOfCoefficientsPart3
public import P.Consequences.T.TorsionSeriesConjugationPart3

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private noncomputable def scaledFrickeSeries (k : Fin 3) (e₄ e₆ d : PowerSeries ℤ) (Z : PowerSeries ℂ) :
    PowerSeries ℂ :=
  match k with
  | 0 => -(PowerSeries.map (Int.castRingHom ℂ) d * PowerSeries.map (Int.castRingHom ℂ) e₄ *
      PowerSeries.map (Int.castRingHom ℂ) e₆ * Z)
  | 1 => PowerSeries.map (Int.castRingHom ℂ) d * PowerSeries.map (Int.castRingHom ℂ) e₄ ^ 2 * Z ^ 2
  | 2 => -(PowerSeries.map (Int.castRingHom ℂ) d * PowerSeries.map (Int.castRingHom ℂ) e₆ * Z ^ 3)

private noncomputable def scaledTorsionWpSeries (p : ℕ) [Fact p.Prime] (v : Fin 2 → ZMod p) :
    PowerSeries ℂ :=
  PowerSeries.C (12 * (p : ℂ)) * torsionVectorSeries p v

private theorem has_q_expansion_congr {p A : ℕ} {f g : ℍ → ℂ} {φ : PowerSeries ℂ}
    (h : hasShiftedQExpansion p A f φ) (hfg : ∀ τ, f τ = g τ) : hasShiftedQExpansion p A g φ := fun τ => by
  rw [← hfg τ]
  exact h τ

private theorem has_power_series_expansion_neg {p A : ℕ} {f : ℍ → ℂ} {φ : PowerSeries ℂ}
    (h : hasShiftedQExpansion p A f φ) : hasShiftedQExpansion p A (fun τ => -f τ) (-φ) := by
  refine has_q_expansion_congr ?_ fun τ => neg_one_mul (f τ)
  have h1 := h.const_mul2 (-1)
  rwa [map_neg, map_one, neg_one_mul] at h1

private theorem has_q_expansion_scaled_torsion_wp (p : ℕ) [Fact p.Prime] (v : Fin 2 → ZMod p) (hWitness : v ≠ 0) :
    hasShiftedQExpansion p 0 (fun τ => 12 * (p : ℂ) * (-(4 * (π : ℂ) ^ 2))⁻¹ * torsionWeierstrassP p v τ)
      (scaledTorsionWpSeries p v) := by
  have hπ : -(4 * (π : ℂ) ^ 2) ≠ 0 := by simp [pi_ne_zero]
  have h := (torsionWeierstrassP_series_expansion p v hWitness).const_mul2 (12 * (p : ℂ) * (-(4 * (π : ℂ) ^ 2))⁻¹)
  convert h using 1
  rw [scaledTorsionWpSeries, ← mul_assoc, ← map_mul, inv_mul_cancel_right₀ hπ]

private theorem has_q_expansion_scaled_fricke (k : Fin 3) (p : ℕ) [Fact p.Prime] (v : Fin 2 → ZMod p)
    (hWitness : v ≠ 0) (e₄ e₆ d : PowerSeries ℤ)
    (h₄ : hasShiftedQExpansion p 0 (fun τ => ModularForm.E₄ τ) (PowerSeries.map (Int.castRingHom ℂ) e₄))
    (h₆ : hasShiftedQExpansion p 0 (fun τ => ModularForm.E₆ τ) (PowerSeries.map (Int.castRingHom ℂ) e₆))
    (hd : hasShiftedQExpansion p p (fun τ => (ModularForm.discriminant τ)⁻¹)
      (PowerSeries.map (Int.castRingHom ℂ) d)) :
    hasShiftedQExpansion p p (fun τ => (frickeScale k p : ℂ) * frickeFunction k p v τ)
      (scaledFrickeSeries k e₄ e₆ d (scaledTorsionWpSeries p v)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hDataZ := has_q_expansion_scaled_torsion_wp p v hWitness
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_ne_zero
  match k with
  | 0 =>
    refine has_q_expansion_congr (has_power_series_expansion_neg (((hd.mul hp h₄).mul hp h₆).mul hp hDataZ)) fun τ => ?_
    have hΔ := ModularForm.discriminant_ne_zero τ
    simp only [frickeScale, frickeFunction, latticeC4_eq_E4, latticeC6_eq_E6, latticeDisc_eq_discriminant]
    push_cast
    norm_num
    field_simp
    ring
  | 1 =>
    refine has_q_expansion_congr ((hd.mul hp (h₄.pow hp 2)).mul hp (hDataZ.pow hp 2)) fun τ => ?_
    have hΔ := ModularForm.discriminant_ne_zero τ
    simp only [frickeScale, frickeFunction, latticeC4_eq_E4, latticeDisc_eq_discriminant]
    push_cast
    norm_num
    field_simp
    ring
  | 2 =>
    refine has_q_expansion_congr (has_power_series_expansion_neg ((hd.mul hp h₆).mul hp (hDataZ.pow hp 3))) fun τ => ?_
    have hΔ := ModularForm.discriminant_ne_zero τ
    simp only [frickeScale, frickeFunction, latticeC6_eq_E6, latticeDisc_eq_discriminant]
    push_cast
    norm_num
    field_simp
    ring

private theorem mem_map_subtype_range_iff_coeff_mem {S : Subring ℂ} {φ : PowerSeries ℂ} :
    φ ∈ (PowerSeries.map S.subtype).range ↔ ∀ n, PowerSeries.coeff n φ ∈ S := by
  constructor
  · rintro ⟨ψ, rfl⟩ n
    rw [PowerSeries.coeff_map]
    exact (PowerSeries.coeff n ψ).2
  · intro h
    exact ⟨PowerSeries.mk fun n => ⟨_, h n⟩, by ext n; simp [PowerSeries.coeff_map]⟩

private theorem scaled_fricke_series_coeff_mem_cyclotomic (k : Fin 3) (p : ℕ) [Fact p.Prime] (e₄ e₆ d : PowerSeries ℤ)
    (Z : PowerSeries ℂ) (hDataZ : ∀ n, PowerSeries.coeff n Z ∈ cyclotomicIntegers p) (n : ℕ) :
    PowerSeries.coeff n (scaledFrickeSeries k e₄ e₆ d Z) ∈ cyclotomicIntegers p := by
  have hi : ∀ e : PowerSeries ℤ, PowerSeries.map (Int.castRingHom ℂ) e ∈
      (PowerSeries.map (cyclotomicIntegers p).subtype).range := fun e =>
    mem_map_subtype_range_iff_coeff_mem.2 fun m => by
      rw [PowerSeries.coeff_map, eq_intCast]
      exact intCast_mem _ _
  have hZ' := mem_map_subtype_range_iff_coeff_mem.2 hDataZ
  revert n
  rw [← mem_map_subtype_range_iff_coeff_mem]
  match k with
  | 0 => exact neg_mem (mul_mem (mul_mem (mul_mem (hi d) (hi e₄)) (hi e₆)) hZ')
  | 1 => exact mul_mem (mul_mem (hi d) (pow_mem (hi e₄) 2)) (pow_mem hZ' 2)
  | 2 => exact neg_mem (mul_mem (mul_mem (hi d) (hi e₆)) (pow_mem hZ' 3))

private theorem map_scaled_fricke_series (σ : ℂ ≃+* ℂ) (k : Fin 3) (e₄ e₆ d : PowerSeries ℤ)
    (Z : PowerSeries ℂ) :
    PowerSeries.map (σ : ℂ →+* ℂ) (scaledFrickeSeries k e₄ e₆ d Z) =
      scaledFrickeSeries k e₄ e₆ d (PowerSeries.map (σ : ℂ →+* ℂ) Z) := by
  have hi : ∀ e : PowerSeries ℤ, PowerSeries.map (σ : ℂ →+* ℂ)
      (PowerSeries.map (Int.castRingHom ℂ) e) = PowerSeries.map (Int.castRingHom ℂ) e :=
    fun e => by ext n; simp [PowerSeries.coeff_map]
  match k with
  | 0 => simp only [scaledFrickeSeries, map_neg, map_mul, hi]
  | 1 => simp only [scaledFrickeSeries, map_mul, map_pow, hi]
  | 2 => simp only [scaledFrickeSeries, map_neg, map_mul, map_pow, hi]

private theorem map_scaled_torsion_wp_series (p : ℕ) [Fact p.Prime] (v : Fin 2 → ZMod p) (s : ZMod p)
    (σ : ℂ ≃+* ℂ) (hσ : σ (rootOfUnity p) = rootOfUnity p ^ s.val) :
    PowerSeries.map (σ : ℂ →+* ℂ) (scaledTorsionWpSeries p v) = scaledTorsionWpSeries p ![s * v 0, v 1] := by
  have hζ : rootOfUnity p ^ p = 1 := by
    rw [rootOfUnity, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  have hw : σ ((rootOfUnity p ^ (v 0).val)⁻¹) = (rootOfUnity p ^ (s * v 0).val)⁻¹ := by
    rw [map_inv₀, map_pow, hσ, ← pow_mul, ZMod.val_mul, ← pow_eq_pow_mod _ hζ]
  rw [scaledTorsionWpSeries, scaledTorsionWpSeries, map_mul, PowerSeries.map_C, torsionVectorSeries, torsionVectorSeries,
    map_torsionCoordinateSeries, hw]
  simp only [map_mul, map_natCast, map_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem fricke_integral_expansion : frickeIntegralExpansion := by
  intro k p _ v hWitness
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨e₄, h₄⟩ := exists_integral_eisenstein_four_series p hp
  obtain ⟨e₆, h₆⟩ := exists_integral_eisenstein_six_series p hp
  obtain ⟨d, -, hd⟩ := inv_discriminant_integral_qSeries p hp
  have h := has_q_expansion_scaled_fricke k p v hWitness e₄ e₆ d h₄ h₆ hd
  refine ⟨fun n => PowerSeries.coeff n (scaledFrickeSeries k e₄ e₆ d (scaledTorsionWpSeries p v)),
    scaled_fricke_series_coeff_mem_cyclotomic k p e₄ e₆ d _ (fun n => ?_), h.mdifferentiable2 hp, fun τ => h τ⟩
  rw [scaledTorsionWpSeries, PowerSeries.coeff_C_mul]
  exact twelve_p_mul_coeff_mem p v hWitness n

theorem fricke_galois_action : frickeGaloisAction := by
  intro k p _ v s σ β β' hWitness hs hσ hβ hβ' n
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨e₄, h₄⟩ := exists_integral_eisenstein_four_series p hp
  obtain ⟨e₆, h₆⟩ := exists_integral_eisenstein_six_series p hp
  obtain ⟨d, -, hd⟩ := inv_discriminant_integral_qSeries p hp
  have hv' : ![s * v 0, v 1] ≠ 0 := by
    intro h
    have h0 : s * v 0 = 0 := by simpa using congrFun h 0
    have h1 : v 1 = 0 := by simpa using congrFun h 1
    have hAtZero : v 0 = 0 := (mul_eq_zero.1 h0).resolve_left hs
    exact hWitness (funext fun i => by fin_cases i <;> simp [hAtZero, h1])
  have toQ : ∀ (f : ℍ → ℂ) (γ : ℕ → ℂ), HasShiftedQExpansion p p f γ →
      hasShiftedQExpansion p p f (PowerSeries.mk γ) := fun f γ h τ => by
    simpa only [PowerSeries.coeff_mk] using h.2 τ
  have e₁ := hasShiftedQExpansion.unique2 hp (toQ _ _ hβ) (has_q_expansion_scaled_fricke k p v hWitness e₄ e₆ d h₄ h₆ hd)
  have e₂ := hasShiftedQExpansion.unique2 hp (toQ _ _ hβ') (has_q_expansion_scaled_fricke k p _ hv' e₄ e₆ d h₄ h₆ hd)
  have c₁ := congrArg (PowerSeries.coeff n) e₁
  have c₂ := congrArg (PowerSeries.coeff n) e₂
  rw [PowerSeries.coeff_mk] at c₁ c₂
  rw [c₁, c₂, ← map_scaled_torsion_wp_series p v s σ hσ, ← map_scaled_fricke_series, PowerSeries.coeff_map]
  rfl

end ArithmeticResults
