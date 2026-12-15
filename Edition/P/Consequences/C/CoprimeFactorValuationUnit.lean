/- Reading edition
Shows that a Bézout relation with integral coefficients forces the cofactor to be a unit
at places where the factor vanishes, and combines growth bounds into a coprime factor
support estimate.
-/

module
public import P.Consequences.P.ProjectiveOrbitPrimitivePrimeReductions
public import P.Consequences.P.ProjectiveIteratesAndCoprimeFibers
public import P.Consequences.I.IterateFormsEvaluationProof

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open NumberField IsDedekindDomain Polynomial StatementData ArithmeticCore.V.Vojta ProjectiveDynamics

variable {F : Type} [Field F] [NumberField F]

private lemma valuation_eval_le_one_of_coeff_le_one {v : HeightOneSpectrum (𝓞 F)} {p : F[X]} {a : F}
    (hp : ∀ k, v.valuation F (p.coeff k) ≤ 1) (ha : v.valuation F a ≤ 1) :
    v.valuation F (p.eval a) ≤ 1 := by
  rw [Polynomial.eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun k _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hp k) (pow_le_one' ha k)

private lemma valuation_eval_eq_one_of_bezout {v : HeightOneSpectrum (𝓞 F)} {A B u w : F[X]} {a : F}
    (hBezout : u * A + w * B = 1) (hu : ∀ k, v.valuation F (u.coeff k) ≤ 1)
    (hw : ∀ k, v.valuation F (w.coeff k) ≤ 1) (hB : ∀ k, v.valuation F (B.coeff k) ≤ 1)
    (ha : v.valuation F a ≤ 1) (hA : v.valuation F (A.eval a) < 1) :
    v.valuation F (B.eval a) = 1 := by
  have h₁ : u.eval a * A.eval a + w.eval a * B.eval a = 1 := by
    simpa using congrArg (Polynomial.eval a) hBezout
  have hlt : v.valuation F (u.eval a * A.eval a) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' (valuation_eval_le_one_of_coeff_le_one hu ha)).trans_lt hA
  have h₂ : v.valuation F (w.eval a * B.eval a) = 1 := by
    rw [← Valuation.map_one_sub_of_lt _ hlt, ← h₁, add_sub_cancel_left]
  rw [map_mul] at h₂
  exact le_antisymm (valuation_eval_le_one_of_coeff_le_one hB ha)
    (h₂.symm.le.trans (mul_le_of_le_one_left' (valuation_eval_le_one_of_coeff_le_one hw ha)))

private lemma iterate_four_growth_bound {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    2 * (6 * (G^[4] g + 1)) * G^[4] g ≤ G' g := by
  have hG := hL.1
  have h₆ : 6 ≤ G^[4] g := hG.up (le_trans (by norm_num) (hG.thousand_le_iterate g)) (by norm_num)
  have h₁ : G^[4] g + 1 ≤ G^[5] g := hG.val_add_le le_rfl (by omega)
  have h₂ : 6 * (G^[4] g + 1) ≤ G^[6] g := hG.val_prod_le_add (hG.up h₆ (by norm_num)) h₁
  have h₃ : 2 * (6 * (G^[4] g + 1)) ≤ G^[7] g :=
    hG.val_prod_le_add (hG.up (show 2 ≤ G^[4] g by omega) (by norm_num)) h₂
  exact hL.le (hG.val_prod_le_add h₃ (hG.up le_rfl (by norm_num))) (by norm_num)

theorem coprime_factor_support_bound : SimplePrimeTransferReduction := by
  classical
  intro G G' hL hCountable hNe hKernel4 hDiv hBezoutAux hDecompose3 g F _ _ d f β i P Q hd hf hβ hi hPm hPQ hcop
  have hG := hL.1
  set T := dehomogenize4 (f.preimageForm β i) with hTDef2
  set B := dehomogenize4 (f.iterateForms i 1) with hBDef4
  obtain ⟨hBoundAux4, hBb⟩ := hKernel4 g F d f β i hf hβ hi
  have hPb : PolynomialHeightBound (G (G g)) P := hDiv (G g) F T P (hNe F d f β i hd) hBoundAux4 hPm ⟨Q, hPQ⟩
  have hQb : PolynomialHeightBound (G (G (G g))) Q :=
    hDecompose3 (G (G g)) F P Q hPm.ne_zero hPb (hPQ ▸ hBoundAux4.mono (hG.le_growth_iterate 1 (G g)))
  obtain ⟨u₁, w₁, hu₁, hw₁, hb₁⟩ :=
    hBezoutAux (G (G (G g))) F P Q (hPb.mono (hG.le_growth_iterate 1 _)) hQb hcop
  obtain ⟨secondVolume, w₂, hu₂, hw₂, hb₂⟩ := hBezoutAux (G g) F T B hBoundAux4 hBb (isCoprime_preimage_denominator f β i)
  set K := G^[4] g with hK
  have hle (j : ℕ) (hj : j ≤ 4) : G^[j] g ≤ K := hG.iterate_growth_le_tower hj le_rfl
  let p : Fin 6 → F[X] := ![Q, B, u₁, w₁, secondVolume, w₂]
  have hp : ∀ j, PolynomialHeightBound K (p j) := by
    intro j
    fin_cases j
    · exact hQb.mono (hle 3 (by norm_num))
    · exact hBb.mono (hle 1 (by norm_num))
    · exact hu₁
    · exact hw₁
    · exact hu₂.mono (hle 2 (by norm_num))
    · exact hw₂.mono (hle 2 (by norm_num))
  let Y : Finset F := (Finset.univ ×ˢ Finset.range (K + 1)).image fun hBlockEnd => (p hBlockEnd.1).coeff hBlockEnd.2
  have hYCard : Y.card ≤ 6 * (K + 1) :=
    Finset.card_image_le.trans (by simp [Finset.card_product])
  have hYHeight3 : ∀ y ∈ Y, ht y ≤ (K : ℝ) := by
    intro y hy
    obtain ⟨⟨j, k⟩, -, rfl⟩ := Finset.mem_image.1 hy
    exact (hp j).2 k
  obtain ⟨S, hS, hSSpec7⟩ := hCountable F Y K hYHeight3
  refine ⟨S, ?_, fun v hWitness a ha hPa hPAdmissible => ?_⟩
  · calc normalizedLogNormSum S ≤ 2 * Y.card * (K : ℝ) := hS
      _ ≤ 2 * ((6 * (K + 1) : ℕ) : ℝ) * K := by gcongr
      _ = ((2 * (6 * (K + 1)) * K : ℕ) : ℝ) := by push_cast; ring
      _ ≤ G' g := by exact_mod_cast iterate_four_growth_bound hL g
  have hint (j : Fin 6) (k : ℕ) : v.valuation F ((p j).coeff k) ≤ 1 := by
    by_cases h0 : (p j).coeff k = 0
    · simp [h0]
    refine (hSSpec7 v hWitness _ (Finset.mem_image.2 ⟨(j, k), ?_, rfl⟩) h0).le
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2
      (Nat.lt_succ_of_le ((le_natDegree_of_ne_zero h0).trans (hp j).1))⟩
  have hQa : v.valuation F (Q.eval a) = 1 :=
    valuation_eval_eq_one_of_bezout hb₁ (hint 2) (hint 3) (hint 0) ha hPa
  have hTPowA : v.valuation F (T.eval a) = v.valuation F (P.eval a) := by
    rw [hPQ, eval_mul, map_mul, hQa, mul_one]
  have haBound3 : v.valuation F (B.eval a) = 1 :=
    valuation_eval_eq_one_of_bezout hb₂ (hint 4) (hint 5) (hint 1) ha (hTPowA ▸ hPa)
  have hx := iterate_forms_evaluation F d f i ![a, 1]
  have h₁ : (f.apply^[i] ![a, 1]) 1 = B.eval a := by
    rw [hx, hBDef4, eval_dehomogenize_one]
  have h₀ : (f.apply^[i] ![a, 1]) 0 - β * (f.apply^[i] ![a, 1]) 1 = T.eval a := by
    rw [hx, hTDef2, eval_dehomogenize_one]
    simp [preimageForm]
  have hx₁ : (f.apply^[i] ![a, 1]) 1 ≠ 0 := fun h => by simp [h₁ ▸ h] at haBound3
  refine ⟨by rw [IsValuationCloseTo, h₀, h₁, haBound3, hTPowA]; exact hPa, fun y hy => ?_⟩
  rw [← mul_div_cancel_right₀ β hx₁, ← sub_div, map_div₀, h₀, h₁, haBound3, div_one, hTPowA]
  exact hPAdmissible y hy

end ArithmeticResults.HomogeneousMap
