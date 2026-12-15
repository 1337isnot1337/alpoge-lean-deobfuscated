/- Reading edition
Writes each shear coefficient as an integer exponent multiple of a coefficient of G,
bounds exponents by the degree N, and concludes shear coefficient height ≤ height of G +
[F:ℚ]·log N.
-/

import P.Arithmetic.P.PlaneCurveShearStatements

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.ProjectiveLineIndex

open NumberField Height MvPolynomial Module

namespace ShearCoeffHeightBound

theorem logHeight_natCast_le {K ι : Type*} [Field K] [AdmissibleAbsValues K] [Finite ι] (k : ι → ℕ) {N : ℕ}
    (hN : 1 ≤ N) (hk : ∀ i, k i ≤ N) :
    logHeight (fun i => (k i : K)) ≤ totalWeight K * Real.log N := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have key : mulHeight (fun i => (k i : K)) ≤ (N : ℝ) ^ totalWeight K := by
    rcases eq_or_ne (fun i => (k i : K)) 0 with h | h
    · rw [h, mulHeight_zero]
      exact one_le_pow₀ hN'
    have : Nonempty ι := (Function.ne_iff.mp h).nonempty
    rw [mulHeight_eq h]
    have hProdSupLe : (AdmissibleAbsValues.archAbsVal.map fun v : AbsoluteValue K ℝ => ⨆ i, v (k i : K)).prod ≤
        (N : ℝ) ^ totalWeight K := by
      rw [totalWeight, ← Multiset.prod_replicate, ← Multiset.map_const']
      refine Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _)
        fun v _ => ciSup_le fun i => (v.apply_nat_le_self (k i)).trans (by exact_mod_cast hk i)
    have hnon : ∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K), ⨆ i, v.val (k i : K) ≤ 1 := by
      have hle (v : AdmissibleAbsValues.nonarchAbsVal (K := K)) : ⨆ i, v.val (k i : K) ≤ 1 :=
        ciSup_le fun i => IsNonarchimedean.apply_natCast_le_one (by simp) (by simp)
          (AdmissibleAbsValues.isNonarchimedean v.val v.property)
      by_cases hs : (Function.mulSupport fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) =>
          ⨆ i, v.val (k i : K)).Finite
      · rw [finprod_eq_prod_of_mulSupport_subset _ hs.coe_toFinset.symm.subset]
        exact Finset.prod_le_one₀ (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v.val _) fun v _ => hle v
      · rw [finprod_of_infinite_mulSupport hs]
    calc _ ≤ (N : ℝ) ^ totalWeight K * 1 :=
          mul_le_mul hProdSupLe hnon (finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _)
            (by positivity)
      _ = _ := mul_one _
  rw [logHeight_eq_log_mulHeight, ← Real.log_pow]
  exact Real.log_le_log (mulHeight_pos _) key


def shearExponent (Λ : Finset (Fin 3)) (c j : Fin 3) : Fin 3 →₀ ℕ :=
  (if c ∈ Λ then Finsupp.single c 1 else 0) + Finsupp.single j (Λ.erase c).card

theorem shear_family_eq_pderiv_mul_monomial {F : Type} [Field F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (c j : Fin 3) :
    shearFamily Λ G (c, j) = pderiv c G * monomial (shearExponent Λ c j) 1 := by
  unfold shearFamily shearExponent
  rw [X_pow_eq_monomial]
  split_ifs <;> simp [X, monomial_mul_monomial, mul_assoc]

def shiftedExponent (Λ : Finset (Fin 3)) (c j : Fin 3) (β : Fin 3 →₀ ℕ) : Fin 3 →₀ ℕ :=
  β - shearExponent Λ c j + Finsupp.single c 1

theorem coeff_shear_eq_mul {F : Type} [Field F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (c j : Fin 3)
    (β : Fin 3 →₀ ℕ) (hβ : (shearFamily Λ G (c, j)).coeff β ≠ 0) :
    (shearFamily Λ G (c, j)).coeff β = ((shiftedExponent Λ c j β c : ℕ) : F) * G.coeff (shiftedExponent Λ c j β) := by
  rw [shear_family_eq_pderiv_mul_monomial, coeff_mul_monomial'] at hβ ⊢
  split_ifs at hβ ⊢ with h
  · rw [coeff_pderiv]
    simp [shiftedExponent, mul_comm]
  · exact absurd rfl hβ

theorem coeff_ne_zero_of_shear_coeff {F : Type} [Field F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F)
    (c j : Fin 3) (β : Fin 3 →₀ ℕ) (hβ : (shearFamily Λ G (c, j)).coeff β ≠ 0) :
    G.coeff (shiftedExponent Λ c j β) ≠ 0 := by
  have h := hβ
  rw [coeff_shear_eq_mul Λ G c j β hβ] at h
  exact right_ne_zero_of_mul h

theorem exponent_le_degree_of_coeff {F : Type} [Field F] {N : ℕ} {G : MvPolynomial (Fin 3) F}
    (hG : G.IsHomogeneous N) {α : Fin 3 →₀ ℕ} (hα : G.coeff α ≠ 0) (c : Fin 3) : α c ≤ N := by
  have h := hG hα
  have h' : α.degree = N := by
    rw [← h, Finsupp.degree_eq_weight_one]
    rfl
  exact h' ▸ Finsupp.le_degree c α

end ShearCoeffHeightBound

open ShearCoeffHeightBound in
theorem shear_coeff_height_bound_holds : ShearCoeffHeightBound := by
  intro N F _ _ Λ G hN hG
  classical
  let y : (Σ _ : Unit, G.support) → F := fun p => G.coeff p.2
  let π : (Σ q, (shearFamily Λ G q).support) → Σ _ : Unit, G.support := fun p =>
    ⟨(), ⟨shiftedExponent Λ p.1.1 p.1.2 p.2, mem_support_iff.mpr
      (coeff_ne_zero_of_shear_coeff Λ G p.1.1 p.1.2 p.2 (mem_support_iff.mp p.2.2))⟩⟩
  let k : (Σ q, (shearFamily Λ G q).support) → ℕ := fun p => shiftedExponent Λ p.1.1 p.1.2 p.2 p.1.1
  have hx : (fun p : Σ q, (shearFamily Λ G q).support => (shearFamily Λ G p.1).coeff p.2) =
      (fun p => (k p : F)) * (y ∘ π) := by
    funext p
    exact coeff_shear_eq_mul Λ G p.1.1 p.1.2 p.2 (mem_support_iff.mp p.2.2)
  have hk (p : Σ q, (shearFamily Λ G q).support) : k p ≤ N :=
    exponent_le_degree_of_coeff hG
      (coeff_ne_zero_of_shear_coeff Λ G p.1.1 p.1.2 p.2 (mem_support_iff.mp p.2.2)) _
  unfold coeffHeight2
  rw [hx]
  calc _ ≤ logHeight (fun p => (k p : F)) + logHeight (y ∘ π) := logHeight_mul_le _ _
    _ ≤ totalWeight F * Real.log N + logHeight y :=
        add_le_add (logHeight_natCast_le k hN hk) (logHeight_comp_le _ _)
    _ = _ := by rw [totalWeight_eq_finrank, add_comm]

end ArithmeticCore.WeightedCopyFamily.ProjectiveLineIndex
