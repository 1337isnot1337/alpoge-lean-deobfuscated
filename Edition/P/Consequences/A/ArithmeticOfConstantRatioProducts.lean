/- Reading edition
Combines finite product expansions with orbit constancy to obtain a nonzero constant whose
product with a cyclotomic integer is a power of p.
-/

module
public import P.Consequences.M.MatrixAgreementAndModularLifting
public import P.Consequences.C.ConstantPowerOfWeierstrassRatioProducts
public import P.Consequences.Q.QPowerSeriesExpansionAlgebraPart2
public import P.Consequences.F.FrickeAndKroneckerPropertyStatements
public import P.Consequences.A.AnalyticityAndUniquenessOfQSeriesPart2

@[expose] public section

namespace ArithmeticResults.Modular2

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private theorem q_expansion_const2 (p : ℕ) (c : ℂ) :
    hasShiftedQExpansion p 0 (fun _ => c) (PowerSeries.C c) := by
  intro τ
  convert hasSum_single (0 : ℕ) _ using 1
  · simp
  · intro n hn
    simp [PowerSeries.coeff_C, hn]

private theorem q_expansion_finset_prod {ι : Type*} {p A : ℕ} (hp : 0 < p) (t : Finset ι)
    (f : ι → ℍ → ℂ) (φ : ι → PowerSeries ℂ) (h : ∀ i ∈ t, hasShiftedQExpansion p A (f i) (φ i)) :
    hasShiftedQExpansion p (t.card * A) (fun τ => ∏ i ∈ t, f i τ) (∏ i ∈ t, φ i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using q_expansion_const2 p 1
  | insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    rw [Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact (h i (Finset.mem_insert_self i t)).mul hp
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem exists_wp_ratio_prod_pow_dvd_level_pow (hS : orbitPolynomialIntegral) (hIndexJ : jSurjectiveOrbits) (p : ℕ) [Fact (1 < p)]
    (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    ∃ (s : Finset ((Fin 2 → ZMod p) × (Fin 2 → ZMod p))) (k m : ℕ) (c y : ℂ),
      (a, b) ∈ s ∧ 0 < k ∧ (∀ x ∈ s, x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ x.1 ≠ x.2 ∧ x.1 ≠ -x.2) ∧
      c ≠ 0 ∧ y ∈ cyclotomicIntegers p ∧ c * y = (p : ℂ) ^ m ∧
      ∀ τ, (∏ x ∈ s, (p : ℂ) ^ 24 * wpDifferenceRatio p x.1 x.2 τ) ^ k = c := by
  classical
  obtain ⟨s, k, c, hProdConst, hk, hs, hc⟩ := exists_scaled_wp_ratio_prod_pow_constant hS hIndexJ p a b ha hb hab hab'
  have hp : 0 < p := (level_bounds_of_one_lt p).pos
  have hLocalExpansion : ∀ x : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), ∃ (β : PowerSeries ℂ) (r m : ℕ) (y : ℂ),
      x ∈ s → (∀ n, PowerSeries.coeff n β ∈ cyclotomicIntegers p) ∧
        hasShiftedQExpansion p (2 * p) (fun τ => (p : ℂ) ^ 24 * wpDifferenceRatio p x.1 x.2 τ) β ∧
        y ∈ cyclotomicIntegers p ∧ (∀ N < r, PowerSeries.coeff N β = 0) ∧
        PowerSeries.coeff r β * y = (p : ℂ) ^ m := by
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨h1, h2, h3, h4⟩ := hs x hx
      obtain ⟨β, r, m, y, H⟩ := scaled_wp_ratio_integral_expansion p x.1 x.2 h1 h2 h3 h4
      exact ⟨β, r, m, y, fun _ => H⟩
    · exact ⟨0, 0, 0, 0, fun h => absurd h hx⟩
  choose β r m y hβ using hLocalExpansion
  have hfac : ∀ x, ∃ γ : PowerSeries ℂ, x ∈ s → β x = PowerSeries.X ^ r x * γ := by
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨γ, hγ⟩ := PowerSeries.X_pow_dvd_iff.2 (hβ x hx).2.2.2.1
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose γ hγ using hfac
  have hlead : ∀ x ∈ s, PowerSeries.coeff 0 (γ x) = PowerSeries.coeff (r x) (β x) := by
    intro x hx
    rw [hγ x hx]
    have := PowerSeries.coeff_X_pow_mul (γ x) (r x) 0
    rw [zero_add] at this
    exact this.symm
  have hLeadingCoeffNe : ∀ x ∈ s, PowerSeries.coeff (r x) (β x) ≠ 0 := by
    intro x hx h0
    have := (hβ x hx).2.2.2.2
    rw [h0, zero_mul] at this
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne') this.symm
  set R := k * ∑ x ∈ s, r x with hR
  set G := (∏ x ∈ s, γ x) ^ k with hG
  set B := k * (s.card * (2 * p)) with hB
  have hFG : (∏ x ∈ s, β x) ^ k = PowerSeries.X ^ R * G := by
    rw [Finset.prod_congr rfl hγ, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_pow,
      ← pow_mul, mul_comm (∑ x ∈ s, r x) k]
  have hConstCoeffEq : PowerSeries.coeff 0 G = (∏ x ∈ s, PowerSeries.coeff (r x) (β x)) ^ k := by
    rw [hG, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, map_prod,
      Finset.prod_congr rfl fun x hx => by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hlead x hx]]
  have hConstCoeffNe : PowerSeries.coeff 0 G ≠ 0 := by
    rw [hConstCoeffEq]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 hLeadingCoeffNe)
  have h1 : hasShiftedQExpansion p B (fun _ => c) ((∏ x ∈ s, β x) ^ k) := by
    have H := (q_expansion_finset_prod hp s (fun x τ => (p : ℂ) ^ 24 * wpDifferenceRatio p x.1 x.2 τ) β
      fun x hx => (hβ x hx).2.1).pow hp k
    have hProdConstFun : (fun τ => (∏ x ∈ s, (p : ℂ) ^ 24 * wpDifferenceRatio p x.1 x.2 τ) ^ k) = fun _ => c :=
      funext hc
    rw [hProdConstFun] at H
    exact H
  have h2 : hasShiftedQExpansion p B (fun _ => c) (PowerSeries.X ^ B * PowerSeries.C c) := by
    have H := (q_expansion_const2 p c).X_pow_mul2 B
    rwa [zero_add] at H
  have heq := h1.unique2 hp h2
  rw [hFG] at heq
  have hCoeffEq := congrArg (PowerSeries.coeff R) heq
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C] at hCoeffEq
  simp only [le_refl, ite_true, Nat.sub_self] at hCoeffEq
  have hcEqCoeff : c = PowerSeries.coeff 0 G := by
    split_ifs at hCoeffEq
    · exact hCoeffEq.symm
    · exact absurd hCoeffEq hConstCoeffNe
    · exact absurd hCoeffEq hConstCoeffNe
  refine ⟨s, k, k * ∑ x ∈ s, m x, c, (∏ x ∈ s, y x) ^ k, hProdConst, hk, hs, ?_, ?_, ?_, hc⟩
  · rw [hcEqCoeff]
    exact hConstCoeffNe
  · exact pow_mem (prod_mem fun x hx => (hβ x hx).2.2.1) k
  · rw [hcEqCoeff, hConstCoeffEq, ← mul_pow, ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun x hx => (hβ x hx).2.2.2.2, Finset.prod_pow_eq_pow_sum, ← pow_mul,
      mul_comm]

end ArithmeticResults.Modular2
