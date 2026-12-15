/- Reading edition
Transfers a bound with functions A and B through an incidence construction, enlarging the
size parameter and adding a degree-dependent correction.
-/

module
public import P.Consequences.H.HeightBoundTransferStatements
public import P.Consequences.I.InfiniteSubgroupFromIncidenceCondition
public import P.Consequences.T.TensorConeHeightAndBoundaryBounds
public import P.Consequences.I.IncidenceConstructionSizeBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial heightBoundTransfer SpecialisationClosureToGroupBound

theorem transfer_bound_via_incidence : heightBoundTransfer := by
  intro hCoset A B hoff g k _ _ θ r ι ι' _ _ ρ hρ ω G hω hSchemeCriterion hsize F E _ _ _ _ _ _ _ _ σ hσ hcard hDeg z P hP hSigmaAction
  classical
  have hz : ∀ i, aeval z (ρ i) = 0 := fun i => by
    have := hP.satisfies_equations hρ i
    rw [show (fun l => algebraMap F E (z l)) = algebraMap F E ∘ z from rfl, aeval_algebraMap_apply] at this
    exact (map_eq_zero_iff _ (algebraMap F E).injective).1 this
  obtain ⟨o, hΛ, ho⟩ := hP.has_open_chart
  have hzoNeZero : z o ≠ 0 := fun h => ho (by simp [h])
  have hint : Interior2 ω.Λ z := ⟨o, hΛ, hzoNeZero⟩
  set c := indexedCoeff σ with hcEq
  have hc0 : ∀ s, c s ≠ 0 := fun s => Finsupp.mem_support_iff.1 (Finset.mem_filter.1 s.2.2).1
  have hc1 : ∀ s, c s ≠ 1 := fun s => (Finset.mem_filter.1 s.2.2).2
  set ω' := restrict2 (liftedForms (NonunitCoeffIndex σ) ω) (liftedEquation k σ) with hOmega
  have hY : ∀ i, aeval (extendedCoordinates2 z c) (Sum.elim (eqns ρ) (liftedEquation k σ) i) = 0 := by
    rintro (i | p)
    · exact aeval_eqns_embedding hρ hz hc0 hc1 i
    · simp only [Sum.elim_inr]
      rw [aeval_embedding_stageSlot]
      have h := (hP.isOn_iff_of_chart_coordinates hσ).1 hSigmaAction p.2
      rw [show (fun l => algebraMap F E (z l)) = algebraMap F E ∘ z from rfl, aeval_algebraMap_apply] at h
      rw [(map_eq_zero_iff _ (algebraMap F E).injective).1 h, mul_zero]
  have hIntScaled : Interior2 ω'.Λ (extendedCoordinates2 z c) := interior_embedding hint c
  by_cases hs : ω'.HasFullRankDifferentialModel fun j => algebraMap F (AlgebraicClosure F) (extendedCoordinates2 z c j)
  · left
    set z' : Fin (r + 1) → AlgebraicClosure F := fun l => algebraMap F (AlgebraicClosure F) (z l)
    have hz' : ∀ i, aeval z' (ρ i) = 0 := fun i => by
      rw [show z' = algebraMap F (AlgebraicClosure F) ∘ z from rfl, aeval_algebraMap_apply]
      exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).2 (hz i)
    obtain ⟨P', hP'⟩ : ∃ P' : G.RationalPoint2 (AlgebraicClosure F), P'.Has2 z' :=
      importedLogForms.RationalPoint2.exists_point_of_equations (ω := ω) hρ hz' ⟨o, hΛ, (map_ne_zero _).2 hzoNeZero⟩
    obtain ⟨H', hHPrimeSpec, hHPrimeProp⟩ := exists_infinite_subgroup_of_incidence hCoset hρ G hω hσ hP' hs
    let f : AlgebraicClosure F →ₐ[F] E := (IsAlgClosure.equiv F (AlgebraicClosure F) E : _ →ₐ[F] E)
    let fRestrict : AlgebraicClosure F →ₐ[k] E := f.restrictScalars k
    have hPf : G.map hρ fRestrict P' = P := by
      refine importedLogForms.RationalPoint2.Has2.ext (G.map_has_coords hρ fRestrict hP') ?_
      convert hP using 2 with l
      simp [fRestrict, f, z']
    refine ⟨H'.map (G.map hρ fRestrict), ?_, fun b hb => ?_⟩
    · haveI := hHPrimeSpec
      exact Infinite.of_injective (AddSubgroup.equivMapOfInjective H' _ (G.map_injective3 hρ fRestrict))
        (AddSubgroup.equivMapOfInjective H' _ (G.map_injective3 hρ fRestrict)).injective
    · obtain ⟨b', hb', rfl⟩ := AddSubgroup.mem_map.1 hb
      rw [← hPf, ← map_add]
      have hQ := importedLogForms.RationalPoint2.has_rep (P' + b')
      refine ((G.map_has_coords hρ fRestrict hQ).isOn_iff_of_chart_coordinates hσ).2 fun i => ?_
      have h0 := (hQ.isOn_iff_of_chart_coordinates hσ).1 (hHPrimeProp b' hb') i
      have := congrArg f h0
      rw [map_zero, MvPolynomial.comp_aeval_apply] at this
      exact this
  · right
    have h1 := hoff (eliminationGrowthBound g) k θ _ _ (Sum.elim (eqns ρ) (liftedEquation k σ))
      (homogeneous_sum_elim (isHomogeneous_eqns hρ) (isHomogeneous_stageSlot hσ)) ω'
      (spanning_restrict _ (spanning_liftedForms hω)) (closed_restrict _ (closed_liftedForms hSchemeCriterion))
      (data_of_size_incidence hsize hcard hDeg) F (extendedCoordinates2 z c) hY hIntScaled hs
    have h2 := log_height_le_tensor_cone z c
    have h3 := boundary_count_tensor_cone_le ω ω' rfl z c hc0 hc1
    set d := finrank ℚ F
    set fs := eliminationGrowthBound g
    set L := 1 + Real.log |(discr F : ℝ)|
    set H := ∑ i, ∑ α ∈ (σ i).support, logHeight₁ ((σ i).coeff α)
    have hsum : ∑ s, (3 * logHeight₁ (c s) + (d : ℝ) * Real.log 2) =
        3 * ∑ s, logHeight₁ (c s) + (Fintype.card (NonunitCoeffIndex σ) : ℝ) * (d * Real.log 2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h4 : ∑ s, logHeight₁ (c s) ≤ H := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_le_sum fun i _ => ?_
      refine (Finset.sum_coe_sort _ (fun α => logHeight₁ ((σ i).coeff α))).le.trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => zero_le_logHeight₁ _
    have hHs : 0 ≤ ∑ s, logHeight₁ (c s) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
    have h5 : (Fintype.card (NonunitCoeffIndex σ) : ℝ) ≤ fs := by exact_mod_cast card_incidence_le_size_bound hcard hsize.2.2.2.1 hDeg
    have hLogSumNonneg : 0 ≤ ω.boundaryCount2 z := finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
    have hD : 0 ≤ Real.log |(discr F : ℝ)| :=
      Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
    have hLogTwoLeL : Real.log 2 ≤ L := by have := Real.log_two_lt_d9; linarith
    have ha : (0 : ℝ) ≤ A fs := Nat.cast_nonneg _
    have hb : (0 : ℝ) ≤ B fs d := Nat.cast_nonneg _
    have e1 : (Fintype.card (NonunitCoeffIndex σ) : ℝ) * (d * Real.log 2) ≤ fs * d * L := by
      have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      rw [mul_assoc]
      exact mul_le_mul h5 (mul_le_mul_of_nonneg_left hLogTwoLeL hd) (mul_nonneg hd hLogTwoNonneg) (Nat.cast_nonneg _)
    have e2 := mul_le_mul_of_nonneg_left h3 ha
    have hMulEOne := mul_le_mul_of_nonneg_left e1 ha
    have hMulHFour := mul_le_mul_of_nonneg_left h4 ha
    have hMulNonneg := mul_nonneg ha hLogSumNonneg
    show logHeight z ≤ ((3 * A fs : ℕ) : ℝ) * (ω.boundaryCount2 z + H) + ((B fs d + A fs * fs * d : ℕ) : ℝ) * L
    push_cast
    rw [hsum] at e2
    linear_combination h2 + h1 + e2 + hMulEOne + 3 * hMulHFour + 2 * hMulNonneg

end ArithmeticResults.LogCotangent2
