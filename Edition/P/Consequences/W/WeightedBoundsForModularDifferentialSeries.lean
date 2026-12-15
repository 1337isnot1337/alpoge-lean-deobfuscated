/- Reading edition
Develops weighted coefficient bounds for truncated power series and applies arithmetic and
differentiation estimates to the modular differential expression at j0 equal to 0 or 1728.
-/

module
public import P.Consequences.A.AdaptedLiftCoefficientRecurrence

@[expose] public section

namespace ArithmeticResults

open PowerSeries

private def coefficientWeight (N : ℕ) (e : ℤ) : ℤ :=
  if e ≤ 0 then 100 * e else if e ≤ (N : ℤ) - 2 then 100 * e - 50 else 100 * e - 100

private lemma coefficientWeight_mono (N : ℕ) {a b : ℤ} (h : a ≤ b) :
    coefficientWeight N a ≤ coefficientWeight N b := by
  unfold coefficientWeight; split_ifs <;> omega

private lemma coefficientWeight_superadditive (N : ℕ) (a b : ℤ) :
    coefficientWeight N a + coefficientWeight N b ≤ coefficientWeight N (a + b) := by
  unfold coefficientWeight; split_ifs <;> omega

private def HasWeightedCoeffBound (H N M : ℕ) (d c : ℤ) (A : (Polynomial ℚ)⟦X⟧) : Prop :=
  ∀ n ≤ M, HasScaledCoeffBound H (coefficientWeight N ((n : ℤ) - d) + c) (coeff n A)

private noncomputable def intConstSeries (k : ℤ) : (Polynomial ℚ)⟦X⟧ :=
  C (Polynomial.C (k : ℚ))

section Main2

variable {H N M : ℕ} (hW : ScaledCoeffBoundRules) (hH : 2 ≤ H)
include hW hH

private lemma HasWeightedCoeffBound.mono {d d' c c' : ℤ} {A : (Polynomial ℚ)⟦X⟧}
    (h : HasWeightedCoeffBound H N M d c A) (hd : d' ≤ d) (hc : c ≤ c') :
    HasWeightedCoeffBound H N M d' c' A := by
  obtain ⟨hmono, -⟩ := hW H hH
  intro n hn
  refine hmono _ _ _ ?_ (h n hn)
  have := coefficientWeight_mono N (show (n : ℤ) - d ≤ n - d' by omega)
  omega

private lemma HasWeightedCoeffBound.mul (hM : M + 1 ≤ H) {d d' c c' : ℤ}
    {A B : (Polynomial ℚ)⟦X⟧} (hA : HasWeightedCoeffBound H N M d c A)
    (hB : HasWeightedCoeffBound H N M d' c' B) :
    HasWeightedCoeffBound H N M (d + d') (c + c' + 1) (A * B) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hSeriesSpec, -⟩ := hW H hH
  intro k hk
  have := hSeriesSpec A B (fun i => coefficientWeight N ((i : ℤ) - d) + c)
    (fun j => coefficientWeight N ((j : ℤ) - d') + c')
    (fun k => coefficientWeight N ((k : ℤ) - (d + d')) + (c + c')) M hM hA hB
    (fun i j _ => by
      have e : (((i + j : ℕ) : ℤ) - (d + d')) = ((i : ℤ) - d) + ((j : ℤ) - d') := by
        push_cast; ring
      simp only [e]
      have := coefficientWeight_superadditive N ((i : ℤ) - d) ((j : ℤ) - d')
      omega) k hk
  simpa only [add_assoc] using this

private lemma HasWeightedCoeffBound.add {dA hMAux combinedOffset modelInst : ℤ} (d c : ℤ) {A B : (Polynomial ℚ)⟦X⟧}
    (hA : HasWeightedCoeffBound H N M dA combinedOffset A) (hB : HasWeightedCoeffBound H N M hMAux modelInst B)
    (hdBound : d ≤ dA) (hBBound2 : d ≤ hMAux) (hMemA : combinedOffset ≤ c) (hB3 : modelInst ≤ c) :
    HasWeightedCoeffBound H N M d (c + 1) (A + B) := by
  have hA' := hA.mono hW hH hdBound hMemA
  have hB' := hB.mono hW hH hBBound2 hB3
  obtain ⟨-, -, -, -, -, hAdd2, -⟩ := hW H hH
  intro n hn
  rw [map_add, ← add_assoc]
  exact hAdd2 _ _ _ (hA' n hn) (hB' n hn)

private lemma HasWeightedCoeffBound.sub2 {dA hMAux combinedOffset modelInst : ℤ} (d c : ℤ) {A B : (Polynomial ℚ)⟦X⟧}
    (hA : HasWeightedCoeffBound H N M dA combinedOffset A) (hB : HasWeightedCoeffBound H N M hMAux modelInst B)
    (hdBound : d ≤ dA) (hBBound2 : d ≤ hMAux) (hMemA : combinedOffset ≤ c) (hB3 : modelInst ≤ c) :
    HasWeightedCoeffBound H N M d (c + 1) (A - B) := by
  have hA' := hA.mono hW hH hdBound hMemA
  have hB' := hB.mono hW hH hBBound2 hB3
  obtain ⟨-, -, -, -, -, hAdd2, hneg, -⟩ := hW H hH
  intro n hn
  rw [map_sub, sub_eq_add_neg, ← add_assoc]
  exact hAdd2 _ _ _ (hA' n hn) (hneg _ _ (hB' n hn))

private lemma HasWeightedCoeffBound.intConstSeries {k : ℤ} (hk : k.natAbs ≤ H) :
    HasWeightedCoeffBound H N M 0 1 (intConstSeries k) := by
  obtain ⟨-, hZeroTerm, -, hconst, -⟩ := hW H hH
  intro n hn
  rw [ArithmeticResults.intConstSeries, coeff_C]
  split_ifs with h
  · subst h
    simpa [coefficientWeight] using hconst k hk
  · exact hZeroTerm _

private lemma HasWeightedCoeffBound.X : HasWeightedCoeffBound H N M 1 1 (X : (Polynomial ℚ)⟦X⟧) := by
  obtain ⟨-, hZeroTerm, -, hconst, -⟩ := hW H hH
  intro n hn
  rw [coeff_X]
  split_ifs with h
  · subst h
    simpa [coefficientWeight] using hconst 1 (by omega)
  · exact hZeroTerm _

private lemma HasWeightedCoeffBound.derivative2 {d c : ℤ} {A : (Polynomial ℚ)⟦X⟧}
    (hA : HasWeightedCoeffBound H N M d c A) (hWitness : ∀ n, N ≤ n → coeff n A = 0) (hNM : N ≤ M)
    (hIndexBound : N ≤ H) :
    HasWeightedCoeffBound H N M (d - 1) (c + 1) (derivative A) := by
  obtain ⟨-, hZeroTerm, -, -, -, -, -, hMul9, -⟩ := hW H hH
  intro n hn
  rw [coeff_derivative]
  by_cases h : N ≤ n + 1
  · rw [hWitness _ h, zero_mul]
    exact hZeroTerm _
  · have hb := hMul9 _ ((n + 1 : ℕ) : ℤ) _ (by rw [Int.natAbs_natCast]; omega)
      (hA (n + 1) (by omega))
    have e : (((n + 1 : ℕ) : ℤ) - d) = ((n : ℤ) - (d - 1)) := by push_cast; ring
    rw [e] at hb
    rw [← add_assoc]
    convert hb using 1
    rw [mul_comm]
    congr 1
    simp

end Main2

private lemma derivative_coeff_zero_of_cutoff {N : ℕ} {A : (Polynomial ℚ)⟦X⟧}
    (hWitness : ∀ n, N ≤ n → coeff n A = 0) : ∀ n, N ≤ n → coeff n (derivative A) = 0 := by
  intro n hn
  rw [coeff_derivative, hWitness (n + 1) (by omega), zero_mul]

private lemma modular_differential_expr_expand (j₀ a b g : ℤ)
    (hj : (j₀ = 0 ∧ a = -1728 ∧ b = -1968 ∧ g = 1536) ∨
      (j₀ = 1728 ∧ a = 1728 ∧ b = 1488 ∧ g = 1296)) (ψ : (Polynomial ℚ)⟦X⟧) :
    adaptedLiftResidual (j₀ : Polynomial ℚ) ψ =
      (intConstSeries 2 * (derivative ψ * derivative (derivative (derivative ψ))) -
          intConstSeries 3 * (derivative (derivative ψ) * derivative (derivative ψ))) *
          ((X * (intConstSeries a + X)) * (X * (intConstSeries a + X))) *
          ((ψ * (intConstSeries a + ψ)) * (ψ * (intConstSeries a + ψ))) +
        derivative ψ * derivative ψ * (derivative ψ * derivative ψ) *
          (intConstSeries 1728 * intConstSeries g + intConstSeries b * ψ + ψ * ψ) *
          ((X * (intConstSeries a + X)) * (X * (intConstSeries a + X))) -
        derivative ψ * derivative ψ *
          (intConstSeries 1728 * intConstSeries g + intConstSeries b * X + X * X) *
          ((ψ * (intConstSeries a + ψ)) * (ψ * (intConstSeries a + ψ))) := by
  rcases hj with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    simp only [adaptedLiftResidual, intConstSeries] <;> push_cast <;>
    simp only [map_ofNat, map_neg, map_zero, zero_add] <;> ring

theorem weighted_bound_of_polynomial_bounds : ResidualBoundOfCoeffRules := by
  intro hW H N j₀ φ hj hN hH hIndexBound h0 h1 hk
  have hEntropyLe : 2 ≤ H := by omega
  obtain ⟨hmono, hZeroTerm, hBAux2, -⟩ := hW H hEntropyLe
  set ψ : (Polynomial ℚ)⟦X⟧ := (trunc N φ : (Polynomial ℚ)⟦X⟧) with hPsiEq
  have hWitness : ∀ n, N ≤ n → coeff n ψ = 0 := by
    intro n hn
    rw [hPsiEq, Polynomial.coeff_coe, coeff_trunc]
    split_ifs with h
    · omega
    · rfl
  have hψ : HasWeightedCoeffBound H N (N + 1) 1 0 ψ := by
    intro n hn
    rw [hPsiEq, Polynomial.coeff_coe, coeff_trunc]
    split_ifs with hnN
    · rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl | rfl | h2
      · rw [coeff_zero_eq_constantCoeff_apply, h0]
        exact hZeroTerm _
      · rw [h1]
        simpa [coefficientWeight] using hBAux2
      · have := hk n h2 hnN
        convert this using 2
        unfold coefficientWeight
        split_ifs <;> omega
    · exact hZeroTerm _
  have hM : N + 1 + 1 ≤ H := by omega
  have hNM : N ≤ N + 1 := by omega
  have hNLe17 : N ≤ H := by omega
  have hDerivAux9 := hψ.derivative2 hW hEntropyLe hWitness hNM hNLe17
  have hv1 := derivative_coeff_zero_of_cutoff hWitness
  have hTwoPow := hDerivAux9.derivative2 hW hEntropyLe hv1 hNM hNLe17
  have hThree2 := hTwoPow.derivative2 hW hEntropyLe (derivative_coeff_zero_of_cutoff hv1) hNM hNLe17
  obtain ⟨a, b, g, hCases11⟩ : ∃ a b g : ℤ,
      (j₀ = 0 ∧ a = -1728 ∧ b = -1968 ∧ g = 1536) ∨
        (j₀ = 1728 ∧ a = 1728 ∧ b = 1488 ∧ g = 1296) := by
    rcases hj with rfl | rfl
    · exact ⟨_, _, _, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨_, _, _, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
  have ha : a.natAbs ≤ H := by
    rcases hCases11 with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> norm_num <;> omega
  have hb : b.natAbs ≤ H := by
    rcases hCases11 with ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩ <;> norm_num <;> omega
  have hg : g.natAbs ≤ H := by
    rcases hCases11 with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;> norm_num <;> omega
  have hXs : HasWeightedCoeffBound H N (N + 1) 1 1 X := HasWeightedCoeffBound.X hW hEntropyLe
  have hA : HasWeightedCoeffBound H N (N + 1) 0 1 (intConstSeries a) := HasWeightedCoeffBound.intConstSeries hW hEntropyLe ha
  have hB : HasWeightedCoeffBound H N (N + 1) 0 1 (intConstSeries b) := HasWeightedCoeffBound.intConstSeries hW hEntropyLe hb
  have hG : HasWeightedCoeffBound H N (N + 1) 0 1 (intConstSeries g) := HasWeightedCoeffBound.intConstSeries hW hEntropyLe hg
  have h1728 : HasWeightedCoeffBound H N (N + 1) 0 1 (intConstSeries 1728) :=
    HasWeightedCoeffBound.intConstSeries hW hEntropyLe (by norm_num; omega)
  have h2 : HasWeightedCoeffBound H N (N + 1) 0 1 (intConstSeries 2) :=
    HasWeightedCoeffBound.intConstSeries hW hEntropyLe (by norm_num; omega)
  have h3 : HasWeightedCoeffBound H N (N + 1) 0 1 (intConstSeries 3) :=
    HasWeightedCoeffBound.intConstSeries hW hEntropyLe (by norm_num; omega)
  have hD := HasWeightedCoeffBound.sub2 hW hEntropyLe (-2) 7
    (h2.mul hW hEntropyLe hM (hDerivAux9.mul hW hEntropyLe hM hThree2))
    (h3.mul hW hEntropyLe hM (hTwoPow.mul hW hEntropyLe hM hTwoPow)) (by omega) (by omega) (by omega) (by omega)
  have hRestriction2 := hXs.mul hW hEntropyLe hM
    (HasWeightedCoeffBound.add hW hEntropyLe 0 1 hA hXs (by omega) (by omega) (by omega) (by omega))
  have hPLeY := hψ.mul hW hEntropyLe hM
    (HasWeightedCoeffBound.add hW hEntropyLe 0 1 hA hψ (by omega) (by omega) (by omega) (by omega))
  have hRestrictionSq := hRestriction2.mul hW hEntropyLe hM hRestriction2
  have hPAux11 := hPLeY.mul hW hEntropyLe hM hPLeY
  have hT1 := (hD.mul hW hEntropyLe hM hRestrictionSq).mul hW hEntropyLe hM hPAux11
  have hGAux := h1728.mul hW hEntropyLe hM hG
  have hQLe8 := HasWeightedCoeffBound.add hW hEntropyLe 0 4
    (HasWeightedCoeffBound.add hW hEntropyLe 0 3 hGAux (hB.mul hW hEntropyLe hM hψ)
      (by omega) (by omega) (by omega) (by omega))
    (hψ.mul hW hEntropyLe hM hψ) (by omega) (by omega) (by omega) (by omega)
  have hQx := HasWeightedCoeffBound.add hW hEntropyLe 0 4
    (HasWeightedCoeffBound.add hW hEntropyLe 0 3 hGAux (hB.mul hW hEntropyLe hM hXs)
      (by omega) (by omega) (by omega) (by omega))
    (hXs.mul hW hEntropyLe hM hXs) (by omega) (by omega) (by omega) (by omega)
  have hEleven := hDerivAux9.mul hW hEntropyLe hM hDerivAux9
  have hUpperBound := ((hEleven.mul hW hEntropyLe hM hEleven).mul hW hEntropyLe hM hQLe8).mul hW hEntropyLe hM hRestrictionSq
  have hTCube := (hEleven.mul hW hEntropyLe hM hQx).mul hW hEntropyLe hM hPAux11
  have imported_bound_spec := HasWeightedCoeffBound.sub2 hW hEntropyLe 2 27
    (HasWeightedCoeffBound.add hW hEntropyLe 2 26 hT1 hUpperBound (by omega) (by omega) (by omega) (by omega))
    hTCube (by omega) (by omega) (by omega) (by omega)
  rw [modular_differential_expr_expand j₀ a b g hCases11 ψ]
  refine hmono _ _ _ ?_ (imported_bound_spec (N + 1) le_rfl)
  unfold coefficientWeight
  split_ifs <;> omega

end ArithmeticResults
