/- Reading edition
For two distinct selected coordinates, splits Witt monomials into the selected
pair and the outside coordinates and decomposes their weights. A polynomial of
exact weight has binary coefficients of the stated complementary exact weight. A
nonzero polynomial has a nonzero binary coefficient at an outside index of minimal
outside weight. The name `slotWeight2` is the outside pair weight only.
-/

import P.ExplicitBounds.W.WittMinorsAndBinaryExtraction
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section Split
variable {N : ℕ} (m : ℕ) (j₁ j₂ : Fin N)

private def outsidePairIndex (α : WittMultiIndex fun _ : Fin N => m + 1) : WittMultiIndex fun _ : Fin N => m + 1 :=
  α.filter fun v => ¬(v.1.1 = j₁ ∨ v.1.1 = j₂)

private def pairIndex2 (α : WittMultiIndex fun _ : Fin N => m + 1) : WittMultiIndex fun _ : Fin 2 => m + 1 :=
  Finsupp.equivFunOnFinite.symm fun w => α (binaryWittIndexMap m j₁ j₂ w)

variable {m j₁ j₂}

private theorem pair_index_apply (α : WittMultiIndex fun _ : Fin N => m + 1) (w : CoordIndex fun _ : Fin 2 => m + 1) :
    pairIndex2 m j₁ j₂ α w = α (binaryWittIndexMap m j₁ j₂ w) := rfl

private theorem pair_index_add (α β : WittMultiIndex fun _ : Fin N => m + 1) :
    pairIndex2 m j₁ j₂ (α + β) = pairIndex2 m j₁ j₂ α + pairIndex2 m j₁ j₂ β := by
  ext w
  simp only [pair_index_apply, Finsupp.coe_add, Pi.add_apply]

private theorem pair_index_zero : pairIndex2 m j₁ j₂ (0 : WittMultiIndex fun _ : Fin N => m + 1) = 0 := by
  ext w
  simp only [pair_index_apply, Finsupp.coe_zero, Pi.zero_apply]

private theorem outside_pair_index_add (α β : WittMultiIndex fun _ : Fin N => m + 1) :
    outsidePairIndex m j₁ j₂ (α + β) = outsidePairIndex m j₁ j₂ α + outsidePairIndex m j₁ j₂ β := by
  unfold outsidePairIndex
  exact Finsupp.filter_add

private theorem outside_pair_index_zero : outsidePairIndex m j₁ j₂ (0 : WittMultiIndex fun _ : Fin N => m + 1) = 0 := by
  unfold outsidePairIndex
  exact Finsupp.filter_zero _

private theorem pair_coord_zero_eq_of_first (v : CoordIndex fun _ : Fin N => m + 1) (h : v.1.1 = j₁) :
    binaryWittIndexMap m j₁ j₂ ⟨(0, v.1.2), v.2⟩ = v :=
  Subtype.ext (Prod.ext (by simp [binaryWittIndexMap, h]) rfl)

private theorem pair_coord_one_eq_of_second (v : CoordIndex fun _ : Fin N => m + 1) (h : v.1.1 = j₂) :
    binaryWittIndexMap m j₁ j₂ ⟨(1, v.1.2), v.2⟩ = v :=
  Subtype.ext (Prod.ext (by simp [binaryWittIndexMap, h]) rfl)

private theorem pair_coord_mem_pair (w : CoordIndex fun _ : Fin 2 => m + 1) :
    (binaryWittIndexMap m j₁ j₂ w).1.1 = j₁ ∨ (binaryWittIndexMap m j₁ j₂ w).1.1 = j₂ := by
  obtain ⟨⟨i, l⟩, hl⟩ := w
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i
  · left; simp [binaryWittIndexMap]
  · right; simp [binaryWittIndexMap]

private theorem pair_coord_embedding_injective_of_ne (h12 : j₁ ≠ j₂) : Function.Injective (binaryWittIndexMap m j₁
    j₂) := by
  rintro ⟨⟨i, l⟩, hl⟩ ⟨⟨i', l'⟩, hl'⟩ h
  have h1 : ![j₁, j₂] i = ![j₁, j₂] i' := congrArg (fun v => v.1.1) h
  have h2 : l = l' := congrArg (fun v => v.1.2) h
  subst h2
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i <;>
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i' <;>
  first
  | rfl
  | exact absurd (by simpa using h1) h12
  | exact absurd (by simpa using h1.symm) h12

private theorem pair_index_single_first (h12 : j₁ ≠ j₂) (v : CoordIndex fun _ : Fin N => m + 1) (h : v.1.1
    = j₁) (k : ℕ) :
    pairIndex2 m j₁ j₂ (Finsupp.single v k) = Finsupp.single ⟨(0, v.1.2), v.2⟩ k := by
  ext w
  rw [pair_index_apply]
  by_cases hw : w = ⟨(0, v.1.2), v.2⟩
  · subst hw
    rw [pair_coord_zero_eq_of_first v h, Finsupp.single_eq_same]
    exact Finsupp.single_eq_same.symm
  · have hNonzero : binaryWittIndexMap m j₁ j₂ w ≠ v := fun e =>
      hw (pair_coord_embedding_injective_of_ne h12 (e.trans (pair_coord_zero_eq_of_first v h).symm))
    rw [Finsupp.single_apply, if_neg (Ne.symm hNonzero)]
    exact (Finsupp.single_apply_eq_zero.mpr fun e => absurd e hw).symm

private theorem pair_index_single_second (h12 : j₁ ≠ j₂) (v : CoordIndex fun _ : Fin N => m + 1) (h : v.1.1
    = j₂) (k : ℕ) :
    pairIndex2 m j₁ j₂ (Finsupp.single v k) = Finsupp.single ⟨(1, v.1.2), v.2⟩ k := by
  ext w
  rw [pair_index_apply]
  by_cases hw : w = ⟨(1, v.1.2), v.2⟩
  · subst hw
    rw [pair_coord_one_eq_of_second v h, Finsupp.single_eq_same]
    exact Finsupp.single_eq_same.symm
  · have hNonzero : binaryWittIndexMap m j₁ j₂ w ≠ v := fun e =>
      hw (pair_coord_embedding_injective_of_ne h12 (e.trans (pair_coord_one_eq_of_second v h).symm))
    rw [Finsupp.single_apply, if_neg (Ne.symm hNonzero)]
    exact (Finsupp.single_apply_eq_zero.mpr fun e => absurd e hw).symm

private theorem pair_index_single_outside (v : CoordIndex fun _ : Fin N => m + 1) (h : ¬(v.1.1 = j₁ ∨ v.1.1
    = j₂)) (k : ℕ) :
    pairIndex2 m j₁ j₂ (Finsupp.single v k) = 0 := by
  ext w
  have hNonzero : binaryWittIndexMap m j₁ j₂ w ≠ v := fun e => h (by rw [← e]; exact pair_coord_mem_pair w)
  simp [pair_index_apply, Finsupp.single_apply, hNonzero, Ne.symm hNonzero]

private theorem outside_pair_index_single_inside (v : CoordIndex fun _ : Fin N => m + 1) (h : v.1.1 = j₁ ∨ v.1.1 =
    j₂) (k : ℕ) :
    outsidePairIndex m j₁ j₂ (Finsupp.single v k) = 0 := by
  unfold outsidePairIndex
  exact Finsupp.filter_single_of_neg _ (not_not.mpr h)

private theorem outside_pair_index_single_outside (v : CoordIndex fun _ : Fin N => m + 1) (h : ¬(v.1.1 = j₁ ∨ v.1.1
    = j₂)) (k : ℕ) :
    outsidePairIndex m j₁ j₂ (Finsupp.single v k) = Finsupp.single v k := by
  unfold outsidePairIndex
  exact Finsupp.filter_single_of_pos _ h

private theorem eq_of_pair_and_outside_index_eq (h12 : j₁ ≠ j₂) {α β : WittMultiIndex fun _ : Fin N => m +
    1}
    (hi : pairIndex2 m j₁ j₂ α = pairIndex2 m j₁ j₂ β) (ho : outsidePairIndex m j₁ j₂ α = outsidePairIndex m j₁ j₂
        β) :
    α = β := by
  ext v
  by_cases h1 : v.1.1 = j₁
  · have e : α (binaryWittIndexMap m j₁ j₂ ⟨(0, v.1.2), v.2⟩) = β (binaryWittIndexMap m j₁ j₂ ⟨(0, v.1.2),
      v.2⟩) :=
      DFunLike.congr_fun hi ⟨(0, v.1.2), v.2⟩
    rwa [pair_coord_zero_eq_of_first v h1] at e
  · by_cases h2 : v.1.1 = j₂
    · have e : α (binaryWittIndexMap m j₁ j₂ ⟨(1, v.1.2), v.2⟩) = β (binaryWittIndexMap m j₁ j₂ ⟨(1, v.1.2),
        v.2⟩) :=
        DFunLike.congr_fun hi ⟨(1, v.1.2), v.2⟩
      rwa [pair_coord_one_eq_of_second v h2] at e
    · have e := DFunLike.congr_fun ho v
      simpa [outsidePairIndex, Finsupp.filter_apply, h1, h2] using e
end Split

private theorem monomial_zero_one2 {σ R : Type*} [CommSemiring R] : (monomial (0 : σ →₀ ℕ)
    (1 : R)) = 1 := by
  rw [← C_apply, C_1]

private theorem monomial_add_one {σ R : Type*} [CommSemiring R] (s s' : σ →₀ ℕ) :
    (monomial (s + s') (1 : R)) = monomial s 1 * monomial s' 1 := by
  rw [monomial_mul, mul_one]

section SeparatingPairs
variable {N m : ℕ} {j₁ j₂ : Fin N} {K : Type} [Field K]

private theorem split_pair_X (v : CoordIndex fun _ : Fin N => m + 1) :
    splitOffBinaryCoordinates m j₁ j₂ K (X v) = if v.1.1 = j₁ then C (X ⟨(0, v.1.2), v.2⟩)
      else if v.1.1 = j₂ then C (X ⟨(1, v.1.2), v.2⟩) else X v := by
  simp only [splitOffBinaryCoordinates, aeval_X]

private theorem split_pair_single_monomial (h12 : j₁ ≠ j₂) (v : CoordIndex fun _ : Fin N => m + 1) (k : ℕ) :
    splitOffBinaryCoordinates m j₁ j₂ K (monomial (Finsupp.single v k) 1) =
      C (monomial (pairIndex2 m j₁ j₂ (Finsupp.single v k)) 1) *
        monomial (outsidePairIndex m j₁ j₂ (Finsupp.single v k)) 1 := by
  rw [← X_pow_eq_monomial, map_pow, split_pair_X]
  by_cases h1 : v.1.1 = j₁
  · rw [if_pos h1, pair_index_single_first h12 v h1, outside_pair_index_single_inside v (Or.inl h1),
      monomial_zero_one2, mul_one, ← map_pow]
    exact congrArg C X_pow_eq_monomial
  · rw [if_neg h1]
    by_cases h2 : v.1.1 = j₂
    · rw [if_pos h2, pair_index_single_second h12 v h2, outside_pair_index_single_inside v (Or.inr h2),
        monomial_zero_one2, mul_one, ← map_pow]
      exact congrArg C X_pow_eq_monomial
    · rw [if_neg h2, pair_index_single_outside v (not_or.mpr ⟨h1, h2⟩), outside_pair_index_single_outside v
        (not_or.mpr ⟨h1, h2⟩),
        monomial_zero_one2, map_one, one_mul, X_pow_eq_monomial]

private theorem split_pair_monomial_one (h12 : j₁ ≠ j₂) (α : WittMultiIndex fun _ : Fin N => m + 1) :
    splitOffBinaryCoordinates m j₁ j₂ K (monomial α 1) =
      C (monomial (pairIndex2 m j₁ j₂ α) 1) * monomial (outsidePairIndex m j₁ j₂ α) 1 := by
  induction α using Finsupp.induction_linear with
  | zero => simp only [pair_index_zero, outside_pair_index_zero, monomial_zero_one2, map_one, mul_one]
  | add α β hα hβ =>
    simp only [pair_index_add, outside_pair_index_add, monomial_add_one, map_mul, hα, hβ]
    ring
  | single v k => exact split_pair_single_monomial h12 v k

private theorem split_pair_monomial (h12 : j₁ ≠ j₂) (α : WittMultiIndex fun _ : Fin N => m + 1) (c : K) :
    splitOffBinaryCoordinates m j₁ j₂ K (monomial α c) =
      C (monomial (pairIndex2 m j₁ j₂ α) c) * monomial (outsidePairIndex m j₁ j₂ α) 1 := by
  have e : (monomial α c : CoordPolynomial K fun _ : Fin N => m + 1) = C c * monomial α 1 := by
    rw [C_mul_monomial, mul_one]
  have hC : splitOffBinaryCoordinates m j₁ j₂ K (C c) = C (C c) := by
    simp only [splitOffBinaryCoordinates, aeval_C, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  rw [e, map_mul, hC, split_pair_monomial_one h12, ← mul_assoc, ← C_mul]
  congr 2
  rw [C_mul_monomial, mul_one]

private theorem pair_coeff_eq_support_sum (h12 : j₁ ≠ j₂) (b : WittMultiIndex fun _ : Fin N => m + 1) (P : CoordPolynomial K fun _ :
    Fin N => m + 1) :
    binaryCoefficient m j₁ j₂ K b P = ∑ α ∈ P.support,
      if outsidePairIndex m j₁ j₂ α = b then monomial (pairIndex2 m j₁ j₂ α) (P.coeff α) else 0 := by
  unfold binaryCoefficient
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [split_pair_monomial h12, coeff_C_mul, coeff_monomial]
  split_ifs <;> simp_all
end SeparatingPairs

section Weights
variable {N m : ℕ} {j₁ j₂ : Fin N} {p : ℕ}

private theorem pair_index_weight_single (w : CoordIndex fun _ : Fin 2 => m + 1) (k : ℕ) :
    indexWeight p (1 : Fin 2 → ℝ) (Finsupp.single w k) = k * ((p : ℝ) ^ (w.1.2 + 1) / (p : ℝ) ^ (m +
            1)) := by
  simp [indexWeight, coordWeight, Finsupp.weight_single]

private theorem index_weight_eq_pair_add_outside (h12 : j₁ ≠ j₂) (α : WittMultiIndex fun _ : Fin N => m + 1) :
    indexWeight p (1 : Fin N → ℝ) α = indexWeight p (1 : Fin 2 → ℝ) (pairIndex2 m j₁ j₂ α) +
      (slotWeight2 m j₁ j₂ p α : ℝ) * p / (p : ℝ) ^ (m + 1) := by
  induction α using Finsupp.induction_linear with
  | zero => simp [indexWeight, slotWeight2, pair_index_zero]
  | add α β hα hβ =>
    simp only [indexWeight, slotWeight2, pair_index_add, map_add, Nat.cast_add] at hα hβ ⊢
    rw [hα, hβ]
    ring
  | single v k =>
    by_cases h1 : v.1.1 = j₁
    · have hi : indexWeight p (1 : Fin 2 → ℝ) (pairIndex2 m j₁ j₂ (Finsupp.single v k)) =
          k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)) := by
        rw [pair_index_single_first h12 v h1]
        exact pair_index_weight_single _ k
      rw [hi]
      simp [indexWeight, slotWeight2, outsidePairCoordinateWeight, coordWeight, Finsupp.weight_single, h1] <;> ring
    · by_cases h2 : v.1.1 = j₂
      · have hi : indexWeight p (1 : Fin 2 → ℝ) (pairIndex2 m j₁ j₂ (Finsupp.single v k)) =
            k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)) := by
          rw [pair_index_single_second h12 v h2]
          exact pair_index_weight_single _ k
        rw [hi]
        simp [indexWeight, slotWeight2, outsidePairCoordinateWeight, coordWeight, Finsupp.weight_single, h2] <;> ring
      · rw [pair_index_single_outside v (not_or.mpr ⟨h1, h2⟩)]
        simp [indexWeight, slotWeight2, outsidePairCoordinateWeight, coordWeight, Finsupp.weight_single, h1, h2] <;> ring

private theorem outside_weight_outside_pair_index (α : WittMultiIndex fun _ : Fin N => m + 1) :
    slotWeight2 m j₁ j₂ p (outsidePairIndex m j₁ j₂ α) = slotWeight2 m j₁ j₂ p α := by
  induction α using Finsupp.induction_linear with
  | zero => rw [outside_pair_index_zero]
  | add α β hα hβ =>
    simp only [slotWeight2, outside_pair_index_add, map_add] at hα hβ ⊢
    rw [hα, hβ]
  | single v k =>
    by_cases h : v.1.1 = j₁ ∨ v.1.1 = j₂
    · rw [outside_pair_index_single_inside v h]
      simp [slotWeight2, outsidePairCoordinateWeight, Finsupp.weight_single, h]
    · rw [outside_pair_index_single_outside v h]
end Weights

theorem pair_coeff_weight_and_nonvanishing : BinaryCoefficientWeightProperties := by
  intro p _ K _ N m j₁ j₂ h12 P
  refine ⟨fun b γ _ hP => ?_, fun hP0 => ?_⟩
  · rw [pair_coeff_eq_support_sum h12]
    refine sum_mem fun α hα => ?_
    split_ifs with hb
    · unfold exactWeight
      rw [monomial_mem_restrictSupport]
      left
      have hIndexWeightEqGamma : indexWeight p (1 : Fin N → ℝ) α = γ := by
        unfold exactWeight at hP
        rw [mem_restrictSupport_iff] at hP
        exact hP hα
      rw [index_weight_eq_pair_add_outside h12 α, ← outside_weight_outside_pair_index, hb] at hIndexWeightEqGamma
      show indexWeight p (1 : Fin 2 → ℝ) (pairIndex2 m j₁ j₂ α) = _
      linarith
    · exact zero_mem _
  · obtain ⟨d, hd⟩ := ne_zero_iff.mp hP0
    obtain ⟨α₀, hα₀, hMinWeight⟩ := P.support.exists_min_image (slotWeight2 m j₁ j₂ p) ⟨d,
        mem_support_iff.mpr hd⟩
    refine ⟨outsidePairIndex m j₁ j₂ α₀, fun v hVOutsidePair => ?_, fun a ha => ?_, fun h0 => ?_⟩
    · unfold outsidePairIndex at hVOutsidePair
      rw [Finsupp.support_filter, Finset.mem_filter] at hVOutsidePair
      exact not_or.mp hVOutsidePair.2
    · rw [outside_weight_outside_pair_index]
      exact hMinWeight a ha
    · have e := congrArg (fun q : CoordPolynomial K fun _ : Fin 2 => m + 1 => q.coeff (pairIndex2 m j₁ j₂ α₀)) h0
      rw [pair_coeff_eq_support_sum h12, coeff_sum, Finset.sum_eq_single α₀, if_pos rfl, coeff_monomial,
          if_pos rfl] at e
      · exact mem_support_iff.mp hα₀ e
      · intro α _ hNonzero
        split_ifs with hb
        · rw [coeff_monomial, if_neg]
          intro hi
          exact hNonzero (eq_of_pair_and_outside_index_eq h12 hi hb)
        · rfl
      · intro h
        exact absurd hα₀ h

end ArithBounds.SubspaceTheorem2
