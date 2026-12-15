/- Reading edition
Bounds the radical contribution of a product of linear factors by a sum over finite places
and derives a height inequality for bounded root sets.
-/

module
public import P.Consequences.P.PolynomialHeightAndGapEstimateInputs

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open NumberField IsDedekindDomain Polynomial StatementData ArithmeticCore.V.Vojta

variable {F : Type} [Field F] [NumberField F]

private theorem finite_root_and_pole_places (R : Finset F) {x : F} (hx : x ∉ R) :
    {v : HeightOneSpectrum (𝓞 F) |
      1 < v.valuation F x ∨ ∃ ρ ∈ R, v.valuation F (x - ρ) < 1}.Finite := by
  have hρ : ∀ ρ ∈ (R : Set F),
      {v : HeightOneSpectrum (𝓞 F) | v.valuation F (x - ρ) < 1}.Finite := by
    intro ρ hρ
    have hSubRootNeZero : x - ρ ≠ 0 := sub_ne_zero.mpr fun h => hx (h ▸ hρ)
    refine (HeightOneSpectrum.Support.finite (𝓞 F) (x - ρ)⁻¹).subset fun v hWitness => ?_
    change 1 < v.valuation F (x - ρ)⁻¹
    rwa [Valuation.one_lt_val_iff _ (inv_ne_zero hSubRootNeZero), inv_inv]
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (R.finite_toSet.biUnion hρ)).subset ?_
  rintro v (hWitness | ⟨ρ, hρ, hWitness⟩)
  · exact Or.inl hWitness
  · exact Or.inr (Set.mem_biUnion hρ hWitness)

private theorem exists_small_factor_of_product (R : Finset F) (x : F)
    (v : HeightOneSpectrum (𝓞 F))
    (h : v.valuation F ((∏ ρ ∈ R, (X - C ρ)).eval x) < 1) :
    ∃ ρ ∈ R, v.valuation F (x - ρ) < 1 := by
  by_contra! hle
  simp only [eval_prod, eval_sub, eval_X, eval_C, map_prod] at h
  exact h.not_ge (Finset.one_le_prod hle)

private theorem product_radical_le_root_radical (R : Finset F) {x : F} (hx : x ∉ R) :
    polynomialPrimeSum (∏ ρ ∈ R, (X - C ρ)) x ≤ rootSetPrimeSum R x := by
  classical
  have hB := finite_root_and_pole_places R hx
  have hsub : ∀ v : HeightOneSpectrum (𝓞 F),
      (1 < v.valuation F x ∨ v.valuation F ((∏ ρ ∈ R, (X - C ρ)).eval x) < 1) →
        1 < v.valuation F x ∨ ∃ ρ ∈ R, v.valuation F (x - ρ) < 1 := by
    rintro v (h | h)
    · exact Or.inl h
    · exact Or.inr (exists_small_factor_of_product R x v h)
  unfold polynomialPrimeSum rootSetPrimeSum
  simp only [finsum_eq_if]
  refine div_le_div_of_nonneg_right (finsum_le_finsum ?_ ?_ fun v => ?_) (Nat.cast_nonneg _)
  · exact hB.subset fun v hWitness => hsub v (by_contra fun h => hWitness (ite_eq_right h))
  · exact hB.subset fun v hWitness => by_contra fun h => hWitness (ite_eq_right h)
  · split_ifs with h₁ h₂
    · exact le_rfl
    · exact absurd (hsub v h₁) h₂
    · exact Real.log_natCast_nonneg _
    · exact le_rfl

private theorem root_height_bound_aux {G : ℕ → ℕ} {g₀ g g₁ : ℕ} (hRootProd : RootProductCoefficientHeightBound)
    (hGap11 : NumberFieldPolynomialGapBound F G g₀) (hg : g₀ ≤ g) (hgg : g ≤ g₁) (hg₁ : 2 ^ g * (g + 1) ≤ g₁)
    (R : Finset F) (hcard : R.card ≤ g) (hR : ∀ ρ ∈ R, ht ρ ≤ g) {x : F} (hx : x ∉ R) :
    ((R.card : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht x ≤ rootSetPrimeSum R x + G g₁ := by
  have hProdDegree : (∏ ρ ∈ R, (X - C ρ)).natDegree = R.card := by
    rw [Finset.prod_eq_multiset_prod, natDegree_multiset_prod_X_sub_C_eq_card, Finset.card_val]
  have hP : PolynomialHeightBound g₁ (∏ ρ ∈ R, (X - C ρ)) := by
    refine ⟨hProdDegree.le.trans (hcard.trans hgg), fun k => ?_⟩
    have hk := hRootProd F R.val g (Nat.cast_nonneg g) (fun r hr => hR r hr) k
    rw [← Finset.prod_eq_multiset_prod, Finset.card_val] at hk
    refine hk.trans ?_
    calc (2 : ℝ) ^ R.card * ((g : ℝ) + 1) ≤ 2 ^ g * ((g : ℝ) + 1) := by
          gcongr
          norm_num
      _ ≤ g₁ := by exact_mod_cast hg₁
  have hsep : (∏ ρ ∈ R, (X - C ρ)).Separable :=
    separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ h => h
  have heval : (∏ ρ ∈ R, (X - C ρ)).eval x ≠ 0 := by
    rw [eval_prod, Finset.prod_ne_zero_iff]
    intro ρ hρ
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    rintro rfl
    exact hx hρ
  have key := hGap11 g₁ _ (hg.trans hgg) hP hsep x heval
  rw [hProdDegree] at key
  have hε : 1 / ((g₁ : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hgg 1)
  calc ((R.card : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht x
      ≤ ((R.card : ℝ) - 1 - 1 / ((g₁ : ℝ) + 1)) * ht x :=
        mul_le_mul_of_nonneg_right (by linarith) (ht_nonneg x)
    _ ≤ polynomialPrimeSum (∏ ρ ∈ R, (X - C ρ)) x + G g₁ := key
    _ ≤ rootSetPrimeSum R x + G g₁ := by
        have := product_radical_le_root_radical R hx
        linarith

theorem derive_root_set_height_bound : RootSetGapFromPolynomialGap := by
  intro G G' hG hRootProd F _ _ g₀ hGap11 g R hg hcard hR x hx
  have hgg : g ≤ 2 ^ g * (g + 1) :=
    Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ g.succ_pos)
  have h₁ : g + 1 ≤ G^[1] g := hG.1.lowerTail g
  have h₂ : 2 ^ g ≤ G^[1] g := hG.1.two_pow_le_growth (i := 0) le_rfl
  have hGLeGPrime : G (2 ^ g * (g + 1)) ≤ G' g := hG.le (hG.1.growth_le_step (hG.1.val_prod_le_add h₂ h₁)) (by norm_num)
  have := root_height_bound_aux hRootProd hGap11 hg hgg le_rfl R hcard hR hx
  have hcast : (G (2 ^ g * (g + 1)) : ℝ) ≤ G' g := by exact_mod_cast hGLeGPrime
  linarith

end ArithmeticResults.HomogeneousMap
