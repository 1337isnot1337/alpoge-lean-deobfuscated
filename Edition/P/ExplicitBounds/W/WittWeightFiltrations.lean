/- Reading edition
Proves Witt degree bounds for integer casts and products over a general filtration.
It builds private auxiliary and exact weight filtrations on Witt coordinate
polynomials, proves monotonicity for the auxiliary filtration, and bounds the
homogenizing tail and lifted variables. For indices below the truncation level, it
bounds truncated inverse coefficients and gives exact weight for extended relation
coefficients. Warning: `homogenizer_degreeBound` concerns the homogenizing tail,
and `inverseSeries_coeff_mem` concerns a truncated inverse.
-/

import P.ExplicitBounds.W.WeightedWittHomogenizationData

open scoped BigOperators Pointwise
noncomputable section
namespace ArithBounds.WeightedHomogenization
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

variable {ι κ φ : Type} {s : ℕ} {p : ℕ} [Fact p.Prime]

section WittVector

variable {S : Type} [CommRing S] {Φ : WittAuxiliary.Filtration2 S} {m : ℕ}

private theorem has_witt_degree_bound_int_cast (c : ℤ) : WittAuxiliary.HasWittDegreeBound Φ 0 m (c : WittVector p S) := by
  induction c using Int.induction_on with
  | zero => simpa using WittAuxiliary.HasWittDegreeBound.zero_wittVector
  | succ i ih => simpa using ih.add WittAuxiliary.HasWittDegreeBound.one2
  | pred i ih => simpa [sub_eq_add_neg] using ih.add WittAuxiliary.HasWittDegreeBound.one2.neg2

private theorem degreeBound_prod_pow {σ : Type} (t : Finset σ) (f : σ → WittVector p S) (e : σ → ℕ)
    (γ : σ → ℤ) (h : ∀ v ∈ t, WittAuxiliary.HasWittDegreeBound Φ (γ v) m (f v)) :
    WittAuxiliary.HasWittDegreeBound Φ (∑ v ∈ t, (e v : ℤ) * γ v) m (∏ v ∈ t, f v ^ e v) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using WittAuxiliary.HasWittDegreeBound.one2
  | insert v t hvNotMem ih =>
    rw [Finset.prod_insert hvNotMem, Finset.sum_insert hvNotMem]
    exact ((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

end WittVector

section InverseSeriesCoefficients

variable (p) (K : Type) [CommRing K] (n k : ℕ) (τ : ι → ℝ)

private def homogTailSupportSet (N : ℤ) : Set (WittMultiIndex (fun _ : LiftedVar ι φ s => n)) :=
  {a | (tupleWeight p n k τ a : ℤ) ≤ N ∧ ∀ v, a v ≠ 0 → v.1.1 = homogVar ∧ 0 < v.1.2}

private def homogTailFiltration : WittAuxiliary.Filtration2 (CoordPolynomial K (fun _ : LiftedVar ι φ s => n)) where
  F N := (restrictSupport K (homogTailSupportSet (ι := ι) (φ := φ) (s := s) p n k τ N)).toAddSubgroup
  one := by
    have h : (1 : CoordPolynomial K (fun _ : LiftedVar ι φ s => n)) ∈ restrictSupport K 0 := by
      rw [restrictSupport_zero]
      exact Submodule.one_le.1 le_rfl
    refine restrictSupport_mono (R := K) ?_ h
    rintro _ rfl
    simp [homogTailSupportSet, tupleWeight]
  mul {x y f g} hf hg := by
    have hfg : f * g ∈ restrictSupport K (homogTailSupportSet (ι := ι) (φ := φ) (s := s) p n k τ x +
        homogTailSupportSet p n k τ y) := by
      rw [restrictSupport_add]
      exact Submodule.mul_mem_mul hf hg
    refine restrictSupport_mono (R := K) ?_ hfg
    rintro _ ⟨a, ⟨ha₁, ha₂⟩, b, ⟨hb₁, hb₂⟩, rfl⟩
    refine ⟨by simpa [tupleWeight] using add_le_add ha₁ hb₁, fun v hvNeZero => ?_⟩
    by_cases h : a v = 0
    · exact hb₂ v (by simpa [h] using hvNeZero)
    · exact ha₂ v h

variable {p K n k τ}

omit [Fact p.Prime] in
private theorem mem_homogTailFiltration_iff {N : ℤ} {F : CoordPolynomial K (fun _ : LiftedVar ι φ s => n)} :
    F ∈ (homogTailFiltration p K n k τ).F N ↔
      ∀ a ∈ F.support, a ∈ homogTailSupportSet (ι := ι) (φ := φ) (s := s) p n k τ N :=
  (mem_restrictSupport_iff _).trans ⟨fun h _ ha => h ha, fun h a ha => h a ha⟩

omit [Fact p.Prime] in
private theorem homogTailFiltration_monotone :
    Monotone (homogTailFiltration (ι := ι) (φ := φ) (s := s) p K n k τ).F := by
  intro x y hxy F hF
  rw [mem_homogTailFiltration_iff] at hF ⊢
  exact fun a ha => ⟨(hF a ha).1.trans hxy, (hF a ha).2⟩

omit [Fact p.Prime] in
private theorem homogenizer_degreeBound (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (homogTailFiltration (ι := ι) (φ := φ) (s := s) p K n k τ) 1 m (homogenizingTail p K n) := by
  classical
  intro j _
  rw [homogenizingTail, WittVector.coeff_mk]
  split_ifs with h
  · rw [mem_homogTailFiltration_iff]
    intro a ha
    obtain rfl : a =
        Finsupp.single (⟨(homogVar, j), h.2⟩ : CoordIndex (fun _ : LiftedVar ι φ s => n)) 1 :=
      Finset.mem_singleton.1 (support_monomial_subset ha)
    refine ⟨?_, fun v hvNeZero => ?_⟩
    · change (tupleWeight p n k τ (Finsupp.single _ 1) : ℤ) ≤ 1 * (p : ℤ) ^ j
      rw [tupleWeight]
      erw [Finsupp.weight_single]
      simp [tupleSlotWeight, homogVar]
    obtain ⟨rfl, -⟩ := Finsupp.single_apply_ne_zero.1 hvNeZero
    exact ⟨rfl, h.1⟩
  · exact zero_mem _

theorem inverseSeries_coeff_mem (K : Type) [Field K] (n k : ℕ)
    (τ : ι → ℝ) (m : ℕ) {j : ℕ} (hj : j < n) :
    (truncatedInversePower (ι := ι) (φ := φ) (s := s) p K n m).coeff j ∈
      tupleWeightAtMost p K n k τ ((n - 1) * p ^ j) ⊓
        restrictSupport K {a : WittMultiIndex (fun _ : LiftedVar ι φ s => n) |
          ∀ v, a v ≠ 0 → v.1.1 = homogVar ∧ 0 < v.1.2} := by
  have hb : WittAuxiliary.HasWittDegreeBound (homogTailFiltration (ι := ι) (φ := φ) (s := s) p K n k τ) ((n - 1 : ℕ) : ℤ) j
      (truncatedInversePower p K n m) := by
    refine WittAuxiliary.HasWittDegreeBound.sum2 fun i hi => ?_
    have hi' : (i : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by
      have := Finset.mem_range.1 hi
      omega
    exact ((has_witt_degree_bound_int_cast _).mul (((homogenizer_degreeBound j).pow i).mono homogTailFiltration_monotone
      (by simpa using hi'))).of_eq2 (zero_add _)
  have h := mem_homogTailFiltration_iff.1 (hb j le_rfl)
  refine Submodule.mem_inf.2 ⟨(mem_restrictSupport_iff _).2 fun a ha => ?_,
    (mem_restrictSupport_iff _).2 fun a ha => (h a ha).2⟩
  exact_mod_cast (h a ha).1

end InverseSeriesCoefficients

section Relation

variable (p) (K : Type) [Field K] (n k : ℕ) (τ : ι → ℝ)

private def coordWeight4 (v : CoordIndex (fun _ : LiftedVar ι φ s => n)) : ℤ :=
  (tupleSlotWeight n k τ v.1.1 * p ^ v.1.2 : ℕ)

private def weightedFiltration2 : WittAuxiliary.Filtration2 (CoordPolynomial K (fun _ : LiftedVar ι φ s => n)) where
  F x := (weightedHomogeneousSubmodule K
    (coordWeight4 (ι := ι) (φ := φ) (s := s) p n k τ) x).toAddSubgroup
  one := isWeightedHomogeneous_one _ _
  mul ha hb := IsWeightedHomogeneous.mul ha hb

variable {p K n k τ}

omit [Fact p.Prime] in
private theorem mem_homogeneous_of_weighted {F : CoordPolynomial K (fun _ : LiftedVar ι φ s => n)}
    {N : ℕ} (h : F ∈ (weightedFiltration2 p K n k τ).F N) : F ∈ tupleWeightExact p K n k τ N :=
  (mem_restrictSupport_iff _).2 fun a ha => by
    have h' := h (mem_support_iff.1 ha)
    simp only [Finsupp.weight_apply, Finsupp.sum, coordWeight4, nsmul_eq_mul] at h'
    change Finsupp.weight _ a = N
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    exact_mod_cast h'

omit [Fact p.Prime] in
private theorem has_witt_degree_bound_lifted_variable (l : LiftedVar ι φ s) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (weightedFiltration2 p K n k τ) (tupleSlotWeight n k τ l) m
      (wittVariables p (fun _ : LiftedVar ι φ s => n) K l) := by
  intro j _
  simp only [wittVariables, WittVector.coeff_mk]
  split_ifs with h
  · change IsWeightedHomogeneous (coordWeight4 p n k τ) _ _
    convert isWeightedHomogeneous_X K (coordWeight4 p n k τ)
      (⟨(l, j), h⟩ : CoordIndex (fun _ : LiftedVar ι φ s => n)) using 1
    simp [coordWeight4]
  · exact zero_mem _

end Relation

theorem liftedRelation_coeff_mem (n k : ℕ)
    (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : κ) {j : ℕ}
    (hj : j < n) :
    (extendedRelationFamily (s := s) p n k τ ρ u (Sum.inl i)).coeff j ∈
      tupleWeightExact p (PrimeCoordinates.PrimeFieldClosure p) n k τ (weightedDegree (scaledWeight n k τ) (ρ i) * p ^ j) := by
  classical
  refine mem_homogeneous_of_weighted ?_
  have key : WittAuxiliary.HasWittDegreeBound (weightedFiltration2 p (PrimeCoordinates.PrimeFieldClosure p) n k τ)
      (weightedDegree (scaledWeight n k τ) (ρ i) : ℤ) j
      (extendedRelationFamily (s := s) p n k τ ρ u (Sum.inl i)) := by
    simp only [extendedRelationFamily, loweredSystem, homogenizeWith, map_sum]
    refine WittAuxiliary.HasWittDegreeBound.sum2 fun a ha => ?_
    have hwt : Finsupp.weight (scaledWeight n k τ) a ≤ weightedDegree (scaledWeight n k τ) (ρ i) :=
      Finset.le_sup (f := fun a => Finsupp.weight (scaledWeight n k τ) a) ha
    rw [aeval_monomial, eq_intCast, Finsupp.prod]
    refine ((has_witt_degree_bound_int_cast _).mul (degreeBound_prod_pow _ _ _ (fun v => (tupleSlotWeight n k τ v : ℤ))
      fun v _ => has_witt_degree_bound_lifted_variable v j)).of_eq2 ?_
    have hw : Finsupp.weight (tupleSlotWeight (φ := φ) (s := s) n k τ)
        (Finsupp.mapDomain Sum.inl a + Finsupp.single homogVar
          (weightedDegree (scaledWeight n k τ) (ρ i) - Finsupp.weight (scaledWeight n k τ) a)) =
        weightedDegree (scaledWeight n k τ) (ρ i) := by
      rw [map_add, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul]),
        Finsupp.weight_single]
      change Finsupp.weight (scaledWeight n k τ) a + (_ - _) • 1 = _
      rw [smul_eq_mul, mul_one]
      omega
    have hsum (S : LiftedVar ι φ s →₀ ℕ) :
        ∑ v ∈ S.support, (S v : ℤ) * (tupleSlotWeight n k τ v : ℤ) =
          (Finsupp.weight (tupleSlotWeight n k τ) S : ℤ) := by
      rw [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [smul_eq_mul, Nat.cast_mul]
    rw [zero_add, hsum, hw]
  simpa using key j le_rfl

end ArithBounds.WeightedHomogenization
