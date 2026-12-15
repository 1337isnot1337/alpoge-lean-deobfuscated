/- Reading edition
Proves the pair selection step, choosing an even characteristic and integer weights
satisfying regularity and bounding their absolute values by the growth function, using
rational coefficient maps.
-/

module
public import P.AbelianHeights.T.ThetaProductDegreeGrowth
public import P.AbelianHeights.W.WeightedComponentsOfThetaRelations
public import Mathlib.Data.Fintype.Option
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 Fintype
open scoped Nat

private theorem total_degree_map_rat_le {σ : Type} (p : MvPolynomial σ ℤ) : (castPoly2 ℚ p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

private theorem map_rat_characteristic_poly {g M : ℕ} {η : Type} [DecidablePred (IsParityLift (g := g) (M := M))]
    (n : (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ) (hn : ∀ σ, n σ ≠ 0 → IsParityLift σ) :
    castPoly2 ℚ (thetaProductPolynomial (η := η) n) =
      ∑ i : {σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M // IsParityLift σ},
        n i.1 • castPoly2 ℚ (selectedThetaMonomial (η := η) i.1) := by
  have hCastSmul : ∀ σ, castPoly2 ℚ (C (n σ) * selectedThetaMonomial (η := η) σ) = n σ • castPoly2 ℚ (selectedThetaMonomial (η := η) σ) := by
    intro σ
    rw [map_mul, castPoly2, map_C, zsmul_eq_mul]
    congr 1
  rw [thetaProductPolynomial, map_sum]
  simp_rw [hCastSmul]
  rw [← Fintype.sum_subtype_add_sum_subtype (IsParityLift (g := g) (M := M))]
  have hSumEq : ∑ i : {σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M // ¬ IsParityLift σ},
      n i.1 • castPoly2 ℚ (selectedThetaMonomial (η := η) i.1) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have : n i.1 = 0 := by
      by_contra h
      exact i.2 (hn i.1 h)
    rw [this, zero_smul]
  rw [hSumEq, add_zero]

theorem growth_lift_of_bounded_presentation : PairSelectionStep := by
  classical
  intro G G' hL hT g M s P hg hP
  have hGood : Good G := hL.1
  obtain ⟨σ₀, n₂, hNondeg⟩ := hg.2.2.2.2.2.2.2.2 P
  obtain ⟨f, hf, hgen⟩ := hP.exists_bounded_generators_up_to_factorial hT
  have hSpanMult : ∀ F ∈ P.relationIdeal2, ∃ n : ℕ, 0 < n ∧ n • F ∈ Ideal.span (Set.range f) := fun F hF => by
    obtain ⟨a, ha⟩ := hgen F hF
    exact ⟨(G s)! ^ a, pow_pos (Nat.factorial_pos _) _, ha⟩
  have hfP : ∀ j, f j ∈ P.relationIdeal2 := fun j => (hf j).1
  obtain ⟨multiplicities, hn₂, h₀, -, hreg⟩ := (plane_model_pair_iff f hfP hSpanMult σ₀ n₂).1 hNondeg
  have hidx : card P.PresentationVariable2 ≤ s := by
    obtain ⟨τ, _, y, hy, hSized⟩ := hP.sized
    exact le_trans (Fintype.card_le_of_injective Sum.inl Sum.inl_injective) hSized.2.1
  let ν := {σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M // IsParityLift σ}
  have hν : card ν ≤ G^[2] s := (Fintype.card_subtype_le _).trans (card_characteristic_maps_le_growth hGood (hP.level))
  have h4 : 4 ^ g ≤ G s := four_pow_le_growth_of_le hGood (by have := hP.level; omega)
  have hs1 : s ≤ G^[2] s := hGood.le_growth_iterate 2 s
  have hGrowthStep : G s + 1 ≤ G^[2] s := by
    have := hGood.add_two_le_growth (G s)
    simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
    omega
  have hsum : card P.PresentationVariable2 + card (Option (Fin (G s))) + card ν ≤ G^[4] s := by
    rw [Fintype.card_option, Fintype.card_fin]
    have h3 : card P.PresentationVariable2 + (G s + 1) ≤ G^[3] s := hGood.val_add_le (hidx.trans hs1) hGrowthStep
    have hCardLe : card ν ≤ G^[3] s := hGood.up hν (by norm_num)
    exact hGood.val_add_le h3 hCardLe
  have hGLe : G s ≤ G^[4] s := hGood.up (x := G s) (i := 1) (by simp) (by norm_num)
  let discWeightedEval : Option (Fin (G s)) → MvPolynomial P.PresentationVariable2 ℚ := fun o =>
    o.elim (castPoly2 ℚ (selectedThetaMonomial (η := P.η) σ₀)) fun j => castPoly2 ℚ (f j)
  let h : ν → MvPolynomial P.PresentationVariable2 ℚ := fun i => castPoly2 ℚ (selectedThetaMonomial (η := P.η) i.1)
  have hEvalDeg : ∀ o, (discWeightedEval o).totalDegree ≤ G^[4] s := by
    rintro (_ | j)
    · exact (total_degree_map_rat_le _).trans ((thetaProduct_totalDegree_le σ₀).trans (h4.trans hGLe))
    · exact (total_degree_map_rat_le _).trans (((hf j).2.1).trans hGLe)
  have hDegLe : ∀ i, (h i).totalDegree ≤ G^[4] s := fun i =>
    (total_degree_map_rat_le _).trans ((thetaProduct_totalDegree_le i.1).trans (h4.trans hGLe))
  have hSaturated : ∀ x, (∑ i, n₂ i.1 • h i) * x ∈ Ideal.span (Set.range discWeightedEval) → x ∈ Ideal.span (Set.range discWeightedEval) := by
    intro x hx
    rw [← map_rat_characteristic_poly n₂ hn₂] at hx
    exact hreg x hx
  obtain ⟨n', hY2_2, hn'⟩ := hT.2.1.2.2.2.2.2.2.2.1 (G^[4] s) P.PresentationVariable2 (Option (Fin (G s))) ν discWeightedEval h
    (fun i => n₂ i.1) hsum hEvalDeg hDegLe hSaturated
  let n₃ : (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ := fun σ =>
    if hσ : IsParityLift σ then n' ⟨σ, hσ⟩ else 0
  have hn₃ : ∀ σ, n₃ σ ≠ 0 → IsParityLift σ := fun σ hnNe => by
    by_contra hσ
    simp only [n₃, dite_eq_right_of_eq_false (eq_false hσ)] at hnNe
    exact hnNe rfl
  have hSumRepresentation : castPoly2 ℚ (thetaProductPolynomial (η := P.η) n₃) = ∑ i, n' i • h i := by
    rw [map_rat_characteristic_poly n₃ hn₃]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show n₃ i.1 = n' i from dite_eq_left_of_eq_true (eq_true i.2)]
  have hIdealCancel : ∀ x, castPoly2 ℚ (thetaProductPolynomial (η := P.η) n₃) * x ∈ eliminationIdeal P f σ₀ → x ∈ eliminationIdeal P f σ₀ := by
    intro x hx
    rw [hSumRepresentation] at hx
    exact hn' x hx
  refine ⟨σ₀, n₃, (plane_model_pair_iff f hfP hSpanMult σ₀ n₃).2 ⟨multiplicities, hn₃, h₀,
    plane_model_regular_criterion f hfP hSpanMult σ₀ n₃ hIdealCancel, hIdealCancel⟩, fun σ => ?_⟩
  have hb : (n₃ σ).natAbs ≤ G (G^[4] s) := by
    by_cases hσ : IsParityLift σ
    · simp only [n₃, dite_eq_left_of_eq_true (eq_true hσ)]
      exact hY2_2 _
    · simp only [n₃, dite_eq_right_of_eq_false (eq_false hσ), Int.natAbs_zero]
      exact Nat.zero_le _
  exact hL.le (i := 5) (hb.trans (le_of_eq (Function.iterate_succ_apply' G 4 s).symm)) (by norm_num)

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
