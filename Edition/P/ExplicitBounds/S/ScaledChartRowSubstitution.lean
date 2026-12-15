/- Reading edition
Combines row substitution estimates with chart weight window bounds to prove weighted
degeneration and control the filtration degrees of coefficients in enlarged windows.
-/

import P.ExplicitBounds.C.ChartCoefficientFiltration
import P.ExplicitBounds.F.FilteredChartWeightsAndWindows
import P.ExplicitBounds.W.WeightedPolynomialFiltration

noncomputable section

namespace ArithBounds.WeightedMonomials

open MvPolynomial WittAuxiliary

def substituteChart {R : Type} [CommRing R] {s m : ℕ} (i₀ : Fin s) (η : Fin m → Construction6.WittChartPoly R s
    m) (M' : R)
    (N : ℕ) (Q : Construction6.WittChartPoly R s m) : Construction6.WittChartPoly R s m :=
  C (M' ^ N) * aeval (fun v : Fin s × Fin m => if v.1 = i₀ then η v.2 else X v) Q

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem exists_pow_inverse_eq_mul {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
    (Φ : Construction6.PolynomialGrowthFiltration K R s H) {M M' : R} {g : ℕ} (hMulInv5 : M * M' = 1) (hM : M ∈ Φ.space
        g)
    (hM' : M' ∈ Φ.space g) (N d B : ℕ) (h₁ : N ≤ d + B) (h₂ : d ≤ N + B) :
    ∃ U ∈ Φ.space (g * B), M' ^ N = U * M' ^ d := by
  rcases le_total d N with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨M' ^ k, Φ.mono (by gcongr; omega) (pow_mem_space Φ hM' k), by rw [pow_add, mul_comm]⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    refine ⟨M ^ k, Φ.mono (by gcongr; omega) (pow_mem_space Φ hM k), ?_⟩
    rw [pow_add, mul_left_comm, ← mul_pow, hMulInv5, one_pow, mul_one]

private theorem C_pow_weight_eq_prod {R σ τ : Type} [CommRing R] (w : σ → ℕ) (a : R) (b : σ →₀ ℕ) :
    (C (a ^ Finsupp.weight w b) : MvPolynomial τ R) = b.prod fun v e => C (a ^ w v) ^ e := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finsupp.prod, smul_eq_mul, ← map_pow,
    ← map_prod, ← pow_mul, Finset.prod_pow_eq_pow_sum, Nat.mul_comm]

private theorem weight_intCast_eq_sum_support {σ : Type} (w : σ → ℕ) (b : σ →₀ ℕ) :
    (Finsupp.weight w b : ℤ) = ∑ v ∈ b.support, (b v : ℤ) * w v := by
  simp [Finsupp.weight_apply, Finsupp.sum]

private theorem sum_mul_chartWeight_eq (p : ℕ) {s m : ℕ} (r : Fin s → ℤ) (v : Fin s × Fin m) :
    ∑ i, r i * (Construction6.wittBlockWeight p i v : ℤ) = r v.1 * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp [Construction6.wittBlockWeight, mul_ite]

private theorem sum_support_weighted_eq (p : ℕ) {s m : ℕ} (α g : ℕ) (i₀ : Fin s) (b : Fin s × Fin m →₀ ℕ) :
    ∑ v ∈ b.support, (b v : ℤ) *
        ((α * ((v.2 : ℕ) + 1) - exchangeWeight g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) =
      α * (Finsupp.weight (Construction6.chartLevelWeight p) b : ℤ) -
        ∑ i, (exchangeWeight g i₀ i : ℤ) * (Finsupp.weight (Construction6.wittBlockWeight p i) b : ℤ) := by
  simp only [weight_intCast_eq_sum_support, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : ∑ i, (exchangeWeight g i₀ i : ℤ) * ((b v : ℤ) * (Construction6.wittBlockWeight p i v : ℤ)) =
      (b v : ℤ) * ∑ i, (exchangeWeight g i₀ i : ℤ) * (Construction6.wittBlockWeight p i v : ℤ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, sum_mul_chartWeight_eq p (fun i => (exchangeWeight g i₀ i : ℤ)) v]
  simp only [Construction6.chartLevelWeight]
  push_cast
  ring

private theorem substituteChart_mem_bound {s H m g l c w₀ D : ℕ} {R : Type} [CommRing R] [Algebra K R]
    (Φ : Construction6.PolynomialGrowthFiltration K R s H) (i₀ : Fin s) {M M' : R} (η : Fin m →
        Construction6.WittChartPoly R s m) (Q : Construction6.WittChartPoly R s m)
    (hMulInv5 : M * M' = 1) (hM : M ∈ Φ.space g) (hM' : M' ∈ Φ.space g)
    (hη : ∀ α ≥ 8 * g, ∀ j : Fin m, WeightedCoeffBound p K Φ g α i₀
      ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
      (C (M' ^ p ^ ((j : ℕ) + 1)) * η j))
    (hSupport22 : ∀ b ∈ Q.support, AdmissibleExponent p l c w₀ b) (hD : ∀ b, Q.coeff b ∈ Φ.space D) (α : ℕ)
    (hα : α ≥ 8 * g) :
    WeightedCoeffBound p K Φ g α i₀ ((D : ℤ) + g * (c * (p : ℤ) ^ m) + α * w₀ -
      ∑ i, (exchangeWeight g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m))
      (substituteChart i₀ η M' (l * p ^ m) Q) := by
  set Ψ := weightedFiltration3 p K Φ m g α i₀
  let φ : Fin s × Fin m → Construction6.WittChartPoly R s m := fun v => if v.1 = i₀ then η v.2 else X v
  let scaledWeight : Fin s × Fin m → ℤ := fun v =>
    (α * ((v.2 : ℕ) + 1) - exchangeWeight g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)
  have hScaledPhiMem : ∀ v, C (M' ^ Construction6.wittBlockWeight p i₀ v) * φ v ∈ Ψ.F (scaledWeight v) := by
    intro v
    by_cases hWitness : v.1 = i₀
    · have h := (mem_chart_filtration_iff Φ m g α i₀ _ _).mpr (hη α hα v.2)
      simp only [φ, scaledWeight, Construction6.wittBlockWeight, exchangeWeight, hWitness]
      exact_mod_cast h
    · simpa [φ, scaledWeight, Construction6.wittBlockWeight, hWitness] using X_mem_chart_filtration Φ m g α i₀ v
  rw [← mem_chart_filtration_iff Φ m, substituteChart, Q.as_sum, map_sum, Finset.mul_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  obtain ⟨hWeight10, hwt, -⟩ := hSupport22 b hb
  obtain ⟨U, hU, hUSpec⟩ := exists_pow_inverse_eq_mul Φ hMulInv5 hM hM' (l * p ^ m)
    (Finsupp.weight (Construction6.wittBlockWeight p i₀) b) (c * p ^ m)
        (by zify; linarith [(abs_le.mp (hWeight10 i₀)).1])
    (by zify; linarith [(abs_le.mp (hWeight10 i₀)).2])
  have heq : C (M' ^ (l * p ^ m)) * aeval φ (monomial b (Q.coeff b)) =
      C (Q.coeff b) * C U * b.prod
          fun v e => (C (M' ^ Construction6.wittBlockWeight p i₀ v) * φ v) ^ e := by
    simp only [aeval_monomial, algebraMap_eq, mul_pow, Finsupp.prod_mul,
      ← C_pow_weight_eq_prod (τ := Fin s × Fin m) (Construction6.wittBlockWeight p i₀) M' b, hUSpec, map_mul]
    ring
  have hle : (D : ℤ) + ((g * (c * p ^ m) : ℕ) : ℤ) + ∑ v ∈ b.support, (b v : ℤ) * scaledWeight v ≤
      (D : ℤ) + g * (c * (p : ℤ) ^ m) + α * w₀ -
        ∑ i, (exchangeWeight g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) := by
    rw [sum_support_weighted_eq p α g i₀ b]
    have h1 : (α : ℤ) * (Finsupp.weight (Construction6.chartLevelWeight p) b : ℤ) ≤ α * w₀ := by gcongr
    have h2 : ∑ i, (exchangeWeight g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) ≤
        ∑ i, (exchangeWeight g i₀ i : ℤ) * (Finsupp.weight (Construction6.wittBlockWeight p i) b : ℤ) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hWeight10 i)).1]) (by positivity)
    push_cast
    linarith
  rw [heq]
  exact chart_filtration_monotone Φ m g α i₀ hle <| Ψ.mul (Ψ.mul
    (C_mem_chart_filtration Φ m g α i₀ D _ (hD b)) (C_mem_chart_filtration Φ m g α i₀ _ U hU))
    (prod_mem_filtration_sum Ψ b.support _ _ fun v _ => pow_mem_filtration_mul Ψ (hScaledPhiMem v) (b v))

theorem scaled_row_substitution_bounds {s H m g l c w₀ D : ℕ} {R : Type} [CommRing R] [Algebra K R]
    (Φ : Construction6.PolynomialGrowthFiltration K R s H) (i₀ : Fin s) {M M' : R} (η : Fin m →
        Construction6.WittChartPoly R s m) (Q : Construction6.WittChartPoly R s m)
    (hMulInv5 : M * M' = 1) (hM : M ∈ Φ.space g) (hM' : M' ∈ Φ.space g)
    (hη : ∀ α ≥ 8 * g, ∀ j : Fin m, WeightedCoeffBound p K Φ g α i₀
      ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
      (C (M' ^ p ^ ((j : ℕ) + 1)) * η j))
    (hSupport22 : ∀ b ∈ Q.support, AdmissibleExponent p l c w₀ b) (hD : ∀ b, Q.coeff b ∈ Φ.space D) :
    WeightedDegeneration (Construction6.chartLevelWeight p) w₀ (substituteChart i₀ η M' (l * p ^ m) Q) ∧
      ∀ y ≥ c, ∀ b, AdmissibleExponent p l y w₀ b →
        (substituteChart i₀ η M' (l * p ^ m) Q).coeff b ∈ Φ.space (D + 25 * g * s * y * p ^ m) := by
  have key := substituteChart_mem_bound Φ i₀ η Q hMulInv5 hM hM' hη hSupport22 hD
  refine ⟨fun b hb => ?_, fun y hy b hb => ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    set Z : ℤ := (D : ℤ) + g * (c * (p : ℤ) ^ m) -
        ∑ i, (exchangeWeight g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) +
        ∑ i, (exchangeWeight g i₀ i : ℤ) * (Finsupp.weight (Construction6.wittBlockWeight p i) b : ℤ)
    refine (MvPolynomial.mem_support_iff.mp hb) ((key (8 * g + Z.toNat + 1) (by omega) b).1 ?_)
    have hZLeToNat : Z ≤ (Z.toNat : ℤ) := Int.self_le_toNat Z
    have hw : (w₀ : ℤ) + 1 ≤ (Finsupp.weight (Construction6.chartLevelWeight p) b : ℤ) := by omega
    have hWeightProductLe : ((8 * g + Z.toNat + 1 : ℕ) : ℤ) * ((w₀ : ℤ) + 1) ≤
        ((8 * g + Z.toNat + 1 : ℕ) : ℤ) * (Finsupp.weight (Construction6.chartLevelWeight p) b : ℤ) :=
            by gcongr
    simp only [shiftedWeight]
    push_cast at hWeightProductLe ⊢
    linarith [Nat.cast_nonneg (α := ℤ) g]
  · refine Φ.mono (Int.toNat_le.mpr ?_) (key (8 * g) le_rfl b).2
    obtain ⟨hWeight10, -, hWeightBound⟩ := hb
    have hs : (1 : ℤ) ≤ s := by have := Fin.pos i₀; omega
    have hCLeY : (c : ℤ) ≤ y := by exact_mod_cast hy
    have hsum : ∑ i, (exchangeWeight g i₀ i : ℤ) * (Finsupp.weight (Construction6.wittBlockWeight p i) b : ℤ) ≤
        ∑ i, (exchangeWeight g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) +
          s * (8 * g * ((y + c) * (p : ℤ) ^ m)) := by
      have hc : ∑ _i : Fin s, (8 * g * ((y + c) * (p : ℤ) ^ m) : ℤ) =
          s * (8 * g * ((y + c) * (p : ℤ) ^ m)) := by simp
      rw [← hc, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hr : (exchangeWeight g i₀ i : ℤ) ≤ 8 * g := by
        unfold exchangeWeight; split_ifs <;> push_cast <;> linarith
      have hd := (abs_le.mp (hWeight10 i)).2
      have h1 := mul_le_mul_of_nonneg_left (show (Finsupp.weight (Construction6.wittBlockWeight p i) b : ℤ)
          -
        ((l : ℤ) - c) * (p : ℤ) ^ m ≤ (y + c) * (p : ℤ) ^ m by linarith)
        (show (0 : ℤ) ≤ exchangeWeight g i₀ i by positivity)
      have h2 := mul_le_mul_of_nonneg_right hr
        (show (0 : ℤ) ≤ (y + c) * (p : ℤ) ^ m by positivity)
      linarith
    have hW : (w₀ : ℤ) ≤ Finsupp.weight (Construction6.chartLevelWeight p) b + y * (p : ℤ) ^ m :=
        by exact_mod_cast hWeightBound
    have e1 := mul_le_mul_of_nonneg_left
      (show (w₀ : ℤ) - Finsupp.weight (Construction6.chartLevelWeight p) b ≤ y * (p : ℤ) ^ m by linarith)
      (show (0 : ℤ) ≤ 8 * g by positivity)
    have e2 : (g : ℤ) * (c * (p : ℤ) ^ m) ≤ g * (y * (p : ℤ) ^ m) := by gcongr
    have hScaledSumLe : (s : ℤ) * (8 * g * ((y + c) * (p : ℤ) ^ m)) ≤
        s * (8 * g * ((y + y) * (p : ℤ) ^ m)) := by gcongr
    have hLeMulS : (g : ℤ) * (y * (p : ℤ) ^ m) * 9 ≤ g * (y * (p : ℤ) ^ m) * 9 * s := by
      have : (0 : ℤ) ≤ g * (y * (p : ℤ) ^ m) * 9 := by positivity
      nlinarith
    simp only [shiftedWeight]
    push_cast at hsum ⊢
    linarith

end ArithBounds.WeightedMonomials
