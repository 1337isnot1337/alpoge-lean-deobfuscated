import RationalAbc.Auxiliary.Divisibility
import RationalAbc.Membership.Weights
import RationalAbc.UniformTransfer.Descent

/-!
# Weight filtrations on the extended coordinates

Let p be prime and j < n. Coefficient j of the truncated inverse power
series has weighted degree at most (n - 1) p^j, and it involves only the
homogenizing coordinates of positive level (`inverseSeries_coeff_mem`).
Each monomial in the support of coefficient j of a lifted homogenized
old relation has weight p^j W. Here W = maxWeight (roundedWeight …) (ρ i) is the largest
weighted degree of a monomial of the relation under the rounded weights
(`liftedRelation_coeff_mem`).
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support RationalAbcReading.WeightedPoint
open RationalAbcReading.Membership

noncomputable section

namespace RationalAbcReading.UniformTransfer

open scoped Pointwise

variable {ι κ φ : Type} {s : ℕ} {p : ℕ} [Fact p.Prime]

section WittVector

variable {S : Type} [CommRing S] {Φ : Filtration S} {m : ℕ}

-- Project 11 · P.M35661 · lines 14–18
private theorem has_witt_degree_bound_int_cast (c : ℤ) : DegreeBound Φ 0 m (c : WittVector p S) := by
  induction c using Int.induction_on with
  | zero => simpa using DegreeBound.zero
  | succ i ih => simpa using ih.add DegreeBound.one
  | pred i ih => simpa [sub_eq_add_neg] using ih.add DegreeBound.one.neg

-- Project 11 · P.M35661 · lines 20–29
private theorem degreeBound_prod_pow {σ : Type} (t : Finset σ) (f : σ → WittVector p S) (e : σ → ℕ)
    (γ : σ → ℤ) (h : ∀ v ∈ t, DegreeBound Φ (γ v) m (f v)) :
    DegreeBound Φ (∑ v ∈ t, (e v : ℤ) * γ v) m (∏ v ∈ t, f v ^ e v) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using DegreeBound.one
  | insert v t hWitness ih =>
    rw [Finset.prod_insert hWitness, Finset.sum_insert hWitness]
    exact ((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

end WittVector

section SupportingLemmas

variable (p) (K : Type) [CommRing K] (n k : ℕ) (τ : ι → ℝ)

-- Project 11 · P.M35661 · lines 37–38
private def auxSupportSet (N : ℤ) : Set (WittMultiIndex (fun _ : ExtendedVariables ι φ s => n)) :=
  {a | (weightedDegree p n k τ a : ℤ) ≤ N ∧ ∀ v, a v ≠ 0 → v.1.1 = homogenizingVariable ∧ 0 < v.1.2}

-- Project 11 · P.M35661 · lines 40–59
private def auxFiltration : Filtration (WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n)) where
  F N := (restrictSupport K (auxSupportSet (ι := ι) (φ := φ) (s := s) p n k τ N)).toAddSubgroup
  one := by
    have h : (1 : WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n)) ∈ restrictSupport K 0 := by
      rw [restrictSupport_zero]
      exact Submodule.one_le.1 le_rfl
    refine restrictSupport_mono (R := K) ?_ h
    rintro _ rfl
    simp [auxSupportSet, weightedDegree]
  mul {x y f g} hf hg := by
    have hfg : f * g ∈ restrictSupport K (auxSupportSet (ι := ι) (φ := φ) (s := s) p n k τ x +
        auxSupportSet p n k τ y) := by
      rw [restrictSupport_add]
      exact Submodule.mul_mem_mul hf hg
    refine restrictSupport_mono (R := K) ?_ hfg
    rintro _ ⟨a, ⟨ha₁, ha₂⟩, b, ⟨hb₁, hb₂⟩, rfl⟩
    refine ⟨by simpa [weightedDegree] using add_le_add ha₁ hb₁, fun v hWitness => ?_⟩
    by_cases h : a v = 0
    · exact hb₂ v (by simpa [h] using hWitness)
    · exact ha₂ v h

variable {p K n k τ}

-- Project 11 · P.M35661 · lines 63–67
omit [Fact p.Prime] in
private theorem mem_auxFiltration_iff {N : ℤ} {F : WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n)} :
    F ∈ (auxFiltration p K n k τ).F N ↔
      ∀ a ∈ F.support, a ∈ auxSupportSet (ι := ι) (φ := φ) (s := s) p n k τ N :=
  (mem_restrictSupport_iff _).trans ⟨fun h _ ha => h ha, fun h a ha => h a ha⟩

-- Project 11 · P.M35661 · lines 69–74
omit [Fact p.Prime] in
private theorem auxFiltration_monotone :
    Monotone (auxFiltration (ι := ι) (φ := φ) (s := s) p K n k τ).F := by
  intro x y hxy F hF
  rw [mem_auxFiltration_iff] at hF ⊢
  exact fun a ha => ⟨(hF a ha).1.trans hxy, (hF a ha).2⟩

-- Project 11 · P.M35661 · lines 76–95
omit [Fact p.Prime] in
private theorem homogenizer_degreeBound (m : ℕ) :
    DegreeBound (auxFiltration (ι := ι) (φ := φ) (s := s) p K n k τ) 1 m (homogenizingTail p K n) := by
  classical
  intro j _
  rw [homogenizingTail, WittVector.coeff_mk]
  split_ifs with h
  · rw [mem_auxFiltration_iff]
    intro a ha
    obtain rfl : a =
        Finsupp.single (⟨(homogenizingVariable, j), h.2⟩ : WittCoordIdx (fun _ : ExtendedVariables ι φ s => n)) 1 :=
      Finset.mem_singleton.1 (support_monomial_subset ha)
    refine ⟨?_, fun v hWitness => ?_⟩
    · change (weightedDegree p n k τ (Finsupp.single _ 1) : ℤ) ≤ 1 * (p : ℤ) ^ j
      rw [weightedDegree]
      erw [Finsupp.weight_single]
      simp [coordinateDegrees, homogenizingVariable]
    obtain ⟨rfl, -⟩ := Finsupp.single_apply_ne_zero.1 hWitness
    exact ⟨rfl, h.1⟩
  · exact zero_mem _

-- Project 11 · P.M35661 · lines 97–114
theorem inverseSeries_coeff_mem (K : Type) [Field K] (n k : ℕ)
    (τ : ι → ℝ) (m : ℕ) {j : ℕ} (hj : j < n) :
    (truncatedInversePower (ι := ι) (φ := φ) (s := s) p K n m).coeff j ∈
      weightedDegreeAtMost p K n k τ ((n - 1) * p ^ j) ⊓
        restrictSupport K {a : WittMultiIndex (fun _ : ExtendedVariables ι φ s => n) |
          ∀ v, a v ≠ 0 → v.1.1 = homogenizingVariable ∧ 0 < v.1.2} := by
  have hb : DegreeBound (auxFiltration (ι := ι) (φ := φ) (s := s) p K n k τ) ((n - 1 : ℕ) : ℤ) j
      (truncatedInversePower p K n m) := by
    refine DegreeBound.sum fun i hi => ?_
    have hi' : (i : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by
      have := Finset.mem_range.1 hi
      omega
    exact ((has_witt_degree_bound_int_cast _).mul (((homogenizer_degreeBound j).pow i).mono auxFiltration_monotone
      (by simpa using hi'))).congr (zero_add _)
  have h := mem_auxFiltration_iff.1 (hb j le_rfl)
  refine Submodule.mem_inf.2 ⟨(mem_restrictSupport_iff _).2 fun a ha => ?_,
    (mem_restrictSupport_iff _).2 fun a ha => (h a ha).2⟩
  exact_mod_cast (h a ha).1

end SupportingLemmas

section Relation

variable (p) (K : Type) [Field K] (n k : ℕ) (τ : ι → ℝ)

-- Project 11 · P.M35661 · lines 122–123
private def integerCoordinateDegree (v : WittCoordIdx (fun _ : ExtendedVariables ι φ s => n)) : ℤ :=
  (coordinateDegrees n k τ v.1.1 * p ^ v.1.2 : ℕ)

-- Project 11 · P.M35661 · lines 125–129
private def coordinateDegreeFiltration : Filtration (WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n)) where
  F x := (weightedHomogeneousSubmodule K
    (integerCoordinateDegree (ι := ι) (φ := φ) (s := s) p n k τ) x).toAddSubgroup
  one := isWeightedHomogeneous_one _ _
  mul ha hb := IsWeightedHomogeneous.mul ha hb

variable {p K n k τ}

-- Project 11 · P.M35661 · lines 133–141
omit [Fact p.Prime] in
private theorem mem_homogeneous_of_weighted {F : WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n)}
    {N : ℕ} (h : F ∈ (coordinateDegreeFiltration p K n k τ).F N) : F ∈ weightedDegreeExact p K n k τ N :=
  (mem_restrictSupport_iff _).2 fun a ha => by
    have h' := h (mem_support_iff.1 ha)
    simp only [Finsupp.weight_apply, Finsupp.sum, integerCoordinateDegree, nsmul_eq_mul] at h'
    change Finsupp.weight _ a = N
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    exact_mod_cast h'

-- Project 11 · P.M35661 · lines 143–154
omit [Fact p.Prime] in
private theorem variable_coordinate_degree_bound (l : ExtendedVariables ι φ s) (m : ℕ) :
    DegreeBound (coordinateDegreeFiltration p K n k τ) (coordinateDegrees n k τ l) m
      (wittVariables p (fun _ : ExtendedVariables ι φ s => n) K l) := by
  intro j _
  simp only [wittVariables, WittVector.coeff_mk]
  split_ifs with h
  · change IsWeightedHomogeneous (integerCoordinateDegree p n k τ) _ _
    convert isWeightedHomogeneous_X K (integerCoordinateDegree p n k τ)
      (⟨(l, j), h⟩ : WittCoordIdx (fun _ : ExtendedVariables ι φ s => n)) using 1
    simp [integerCoordinateDegree]
  · exact zero_mem _

end Relation

-- Project 11 · P.M35661 · lines 158–190
theorem liftedRelation_coeff_mem (n k : ℕ)
    (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : κ) {j : ℕ}
    (hj : j < n) :
    (extendedRelationFamily (s := s) p n k τ ρ u (Sum.inl i)).coeff j ∈
      weightedDegreeExact p (PrimeFieldClosure p) n k τ (maxWeight (roundedWeight n k τ) (ρ i) * p ^ j) := by
  classical
  refine mem_homogeneous_of_weighted ?_
  have key : DegreeBound (coordinateDegreeFiltration p (PrimeFieldClosure p) n k τ)
      (maxWeight (roundedWeight n k τ) (ρ i) : ℤ) j
      (extendedRelationFamily (s := s) p n k τ ρ u (Sum.inl i)) := by
    simp only [extendedRelationFamily, extendedRelations, homogenize, map_sum]
    refine DegreeBound.sum fun a ha => ?_
    have hwt : Finsupp.weight (roundedWeight n k τ) a ≤ maxWeight (roundedWeight n k τ) (ρ i) :=
      Finset.le_sup (f := fun a => Finsupp.weight (roundedWeight n k τ) a) ha
    rw [aeval_monomial, eq_intCast, Finsupp.prod]
    refine ((has_witt_degree_bound_int_cast _).mul (degreeBound_prod_pow _ _ _ (fun v => (coordinateDegrees n k τ v : ℤ))
      fun v _ => variable_coordinate_degree_bound v j)).congr ?_
    have hw : Finsupp.weight (coordinateDegrees (φ := φ) (s := s) n k τ)
        (Finsupp.mapDomain Sum.inl a + Finsupp.single homogenizingVariable
          (maxWeight (roundedWeight n k τ) (ρ i) - Finsupp.weight (roundedWeight n k τ) a)) =
        maxWeight (roundedWeight n k τ) (ρ i) := by
      rw [map_add, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul]),
        Finsupp.weight_single]
      change Finsupp.weight (roundedWeight n k τ) a + (_ - _) • 1 = _
      rw [smul_eq_mul, mul_one]
      omega
    have hsum (S : ExtendedVariables ι φ s →₀ ℕ) :
        ∑ v ∈ S.support, (S v : ℤ) * (coordinateDegrees n k τ v : ℤ) =
          (Finsupp.weight (coordinateDegrees n k τ) S : ℤ) := by
      rw [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [smul_eq_mul, Nat.cast_mul]
    rw [zero_add, hsum, hw]
  simpa using key j le_rfl

end RationalAbcReading.UniformTransfer
