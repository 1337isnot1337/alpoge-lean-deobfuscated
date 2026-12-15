/- Reading edition
Packages finite profile data with an injective coordinate embedding and builds labelled
index and bucket types, an affine bucketing map, cardinality formulas, fiber bounds and
the collision structure of distinct labels.
-/

module

public import P.Zeta.B.BucketCorrelationReduction
public import P.Zeta.A.AveragedProfileLineMatrix
public import P.Zeta.G.GridWeightShiftIdentities

@[expose] public section

namespace ZetaTheory.ParameterEstimates

open ZeroEstimates ZeroEstimates.Field.Quantitative2

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

structure ProfileCodeData (F : Type) where
  rowCount : ℕ → ℕ
  GaloisTransferData : ℕ → ℕ
  Q : ℕ → ℕ
  g : ∀ n, Fin (rowCount n) → ℤ → ℕ
  g' : ∀ n, Fin (GaloisTransferData n) → Bool → ℤ → ℕ
  y : ∀ n, Fin (rowCount n) × Fin (Q n) → F
  yInjective : ∀ n, Function.Injective (y n)

def reverseShift (depth2 : ℕ) (f : ℤ → ℕ) : ℕ → ℕ := fun j => f ((depth2 : ℤ) - 1 - j)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical in
noncomputable def ProfileCodeData.ρ (D : ProfileCodeData F) (n : ℕ) (u : F) : Option (Fin (D.rowCount n)) :=
  if h : ∃ p, D.y n p = u then some (Classical.choose h).1 else none

abbrev LabelIndex (D : ProfileCodeData F) (num : ι → ℕ) : Type :=
  Σ k : ι, F × Fin (D.Q (num k)) × (Fin (D.rowCount (num k)) ⊕ Fin (D.GaloisTransferData (num k)))

abbrev BucketIndex (D : ProfileCodeData F) (num : ι → ℕ) : Type :=
  (F × F) ⊕ (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.GaloisTransferData (num k)))

def bucketMap (D : ProfileCodeData F) (e : ι → F) (num : ι → ℕ) : LabelIndex D num → BucketIndex D num
  | ⟨k, a, r, .inl t⟩ => .inl (a, D.y (num k) (t, r) - a * e k)
  | ⟨k, a, r, .inr t⟩ => .inr ⟨k, a, r, t⟩

open Classical in
noncomputable def profileAssignment (D : ProfileCodeData F) (num : ι → ℕ) (component2 : ι → (L ≃ₐ[ℚ] L)) (depth2 : ℕ) :
    LabelIndex D num → (L ≃ₐ[ℚ] L) → ℕ → ℕ
  | ⟨k, _, _, .inl t⟩ => fun τ => if τ = component2 k then reverseShift depth2 (D.g (num k) t) else fun _ => 0
  | ⟨k, _, _, .inr t⟩ => fun τ => reverseShift depth2 (D.g' (num k) t (decide (τ = component2 k)))

def reversedProfileReal (D : ProfileCodeData F) (depth2 : ℕ) (n : ℕ) (t : Fin (D.rowCount n)) (j : ℕ) : ℝ :=
  (reverseShift depth2 (D.g n t) j : ℝ)

theorem bucketProfileSum_inl_eq_affineLineSum (D : ProfileCodeData F) (e : ι → F) (he : Function.Injective e) (component2 : ι → (L ≃ₐ[ℚ] L))
    (num start : ι → ℕ) (depth2 : ℕ) (η : ℝ) (a b : F) :
    bucketProfileSum L η (bucketMap D e num) (fun n => start n.1) (profileAssignment L D num component2 depth2) (.inl (a, b)) =
      affineLineSum e (indexedShiftedStepCoeff η (fun n => Fin (D.rowCount n)) (reversedProfileReal D depth2) D.ρ component2 num start) (a, b) := by
  classical
  funext τ u
  simp only [bucketProfileSum, affineLineSum, indexedShiftedStepCoeff, Finset.sum_apply]
  rw [Finset.sum_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hex : ∃ p, D.y (num k) p = a * e k + b
  · obtain ⟨p₀, hp₀⟩ := hex
    have hρ : D.ρ (num k) (a * e k + b) = some p₀.1 := by
      unfold ProfileCodeData.ρ
      rw [dif_pos ⟨p₀, hp₀⟩]
      have hc := Classical.choose_spec (⟨p₀, hp₀⟩ : ∃ p, D.y (num k) p = a * e k + b)
      rw [D.yInjective (num k) (hc.trans hp₀.symm)]
    rw [Finset.sum_eq_single (a, p₀.2, .inl p₀.1)]
    · have hInlPair : bucketMap D e num ⟨k, a, p₀.2, .inl p₀.1⟩ = .inl (a, b) := by
        simp [bucketMap, hp₀]
      rw [if_pos hInlPair, hρ]
      by_cases hτ : τ = component2 k
      · subst hτ
        simp [profileAssignment, optionProfile]
        try rfl
      · have hτ' : ¬component2 k = τ := fun h => hτ h.symm
        simp [profileAssignment, hτ, hτ', shiftedStepFunction]
    · rintro ⟨a', r, x⟩ _ hNonzero
      split_ifs with hb
      · exfalso
        apply hNonzero
        rcases x with t | t
        · simp only [bucketMap, Sum.inl.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, hb2⟩ := hb
          have hy : D.y (num k) (t, r) = D.y (num k) p₀ := by
            rw [hp₀]; linear_combination hb2
          have := D.yInjective _ hy
          subst this
          rfl
        · simp [bucketMap] at hb
      · rfl
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hρ : D.ρ (num k) (a * e k + b) = none := by
      unfold ProfileCodeData.ρ
      rw [dif_neg hex]
    rw [hρ, Finset.sum_eq_zero]
    · simp [optionProfile, shiftedStepFunction]
    · rintro ⟨a', r, x⟩ _
      split_ifs with hb
      · exfalso
        rcases x with t | t
        · simp only [bucketMap, Sum.inl.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, hb2⟩ := hb
          exact hex ⟨(t, r), by linear_combination hb2⟩
        · simp [bucketMap] at hb
      · rfl

open Classical in
theorem bucketProfileSum_inr_eq (D : ProfileCodeData F) (e : ι → F) (component2 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ)
    (depth2 : ℕ) (η : ℝ) (k : ι) (a : F) (r : Fin (D.Q (num k))) (t : Fin (D.GaloisTransferData (num k))) :
    bucketProfileSum L η (bucketMap D e num) (fun n => start n.1) (profileAssignment L D num component2 depth2) (.inr ⟨k, a, r, t⟩) =
      fun τ u => shiftedStepFunction η (fun j => (reverseShift depth2 (D.g' (num k) t (decide (τ = component2 k))) j : ℝ))
        (start k) u := by
  funext τ u
  simp only [bucketProfileSum]
  rw [Finset.sum_eq_single_of_mem (⟨k, a, r, .inr t⟩ : LabelIndex D num)]
  · rfl
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    try rfl
  · intro n hn hNonzero
    exfalso
    apply hNonzero
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
    have hn' := hn
    obtain ⟨k', a', r', x⟩ := n
    rcases x with t' | t'
    · simp [bucketMap] at hn'
    · simp only [bucketMap, Sum.inr.injEq] at hn'
      cases hn'
      rfl

theorem card_labelIndex (D : ProfileCodeData F) (num : ι → ℕ) :
    Fintype.card (LabelIndex D num) =
      ∑ k, Fintype.card F * (D.Q (num k) * (D.rowCount (num k) + D.GaloisTransferData (num k))) := by
  simp [LabelIndex, Fintype.card_sigma, Fintype.card_prod, Fintype.card_sum]

theorem card_bucketIndex (D : ProfileCodeData F) (num : ι → ℕ) :
    Fintype.card (BucketIndex D num) =
      Fintype.card F ^ 2 + ∑ k, Fintype.card F * (D.Q (num k) * D.GaloisTransferData (num k)) := by
  simp [BucketIndex, Fintype.card_sigma, Fintype.card_prod, Fintype.card_sum, sq]

theorem card_bucketMap_fiber_le (D : ProfileCodeData F) (e : ι → F) (num : ι → ℕ) (b : BucketIndex D num) :
    (Finset.univ.filter fun n : LabelIndex D num => bucketMap D e num n = b).card ≤ Fintype.card ι := by
  calc _ ≤ (Finset.univ : Finset ι).card := by
        have key : ∀ n n' : LabelIndex D num, bucketMap D e num n = bucketMap D e num n' → n.1 = n'.1 → n = n' := by
          intro n n' hb hk
          obtain ⟨k, a, r, x⟩ := n
          obtain ⟨k', a', r', x'⟩ := n'
          simp only at hk
          subst hk
          rcases x with t | t <;> rcases x' with t' | t'
          · simp only [bucketMap, Sum.inl.injEq, Prod.mk.injEq] at hb
            obtain ⟨rfl, hb2⟩ := hb
            have := D.yInjective _ (sub_left_injective hb2)
            simp only [Prod.mk.injEq] at this
            obtain ⟨rfl, rfl⟩ := this
            rfl
          · simp [bucketMap] at hb
          · simp [bucketMap] at hb
          · simp only [bucketMap, Sum.inr.injEq] at hb
            cases hb
            rfl
        refine Finset.card_le_card_of_injOn (fun n => n.1) (fun _ _ => Finset.mem_univ _) ?_
        intro n hn n' hn' hk
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hn hn'
        exact key n n' (hn.trans hn'.symm) hk
    _ = Fintype.card ι := Finset.card_univ

theorem ne_and_same_site_of_bucket_collision (D : ProfileCodeData F) (e : ι → F) (num : ι → ℕ) (component2 : ι → (L ≃ₐ[ℚ] L)) (depth2 : ℕ)
    (n n' : LabelIndex D num) (hNonzero : n ≠ n') (hb : bucketMap D e num n = bucketMap D e num n') (τ : L ≃ₐ[ℚ] L)
    (h1 : ∃ j, profileAssignment L D num component2 depth2 n τ j ≠ 0) (h2 : ∃ j, profileAssignment L D num component2 depth2 n' τ j ≠ 0) :
    n.1 ≠ n'.1 ∧ component2 n.1 = τ ∧ component2 n'.1 = τ := by
  have hl : ∀ (k : ι) (a : F) (r : Fin (D.Q (num k))) (t : Fin (D.rowCount (num k))),
      (∃ j, profileAssignment L D num component2 depth2 ⟨k, a, r, .inl t⟩ τ j ≠ 0) → component2 k = τ := by
    rintro k a r t ⟨j, hj⟩
    by_contra hNonzero
    have : τ ≠ component2 k := fun h => hNonzero h.symm
    simp [profileAssignment, this] at hj
  obtain ⟨k, a, r, x⟩ := n
  obtain ⟨k', a', r', x'⟩ := n'
  rcases x with t | t <;> rcases x' with t' | t'
  · refine ⟨?_, hl k a r t h1, hl k' a' r' t' h2⟩
    intro hk
    simp only at hk
    subst hk
    apply hNonzero
    simp only [bucketMap, Sum.inl.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, hb2⟩ := hb
    have := D.yInjective _ (sub_left_injective hb2)
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rfl
  · simp [bucketMap] at hb
  · simp [bucketMap] at hb
  · simp only [bucketMap, Sum.inr.injEq] at hb
    cases hb
    exact absurd rfl hNonzero

end ZetaTheory.ParameterEstimates
