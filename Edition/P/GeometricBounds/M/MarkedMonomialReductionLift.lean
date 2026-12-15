/- Reading edition
Lifts a residue field power condition to normalized Laurent generators congruent to
monomials and a distinguished element whose marked values lie in the maximal ideal.
-/

import P.GeometricBounds.M.MarkedHeightReductionDependencies

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace ArithmeticCore.MilnorWood2.StepBounds.Scheme2.MarkedMonomialLift
open ArithmeticCore.MilnorWood2.Genus2
open HahnSeries (single)

variable {R R' : Type} [CommRing R] [CommRing R']

private theorem monic_pole_map_of_scale_one {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsLeadingScaledAuto 1 Φ) {k : ℕ} {y : R⸨X⸩}
    (hy : IsMonicPole k y) : IsMonicPole k (Φ y) := by
  obtain ⟨h0, h1⟩ := hΦ (-(k : ℤ)) y hy.2
  refine ⟨?_, h0⟩
  rw [h1, hy.1]
  simp

private theorem monic_pole_single (k : ℕ) : IsMonicPole k (single (-(k : ℤ)) (1 : R)) :=
  ⟨HahnSeries.coeff_single_same _ _, fun _ hn => HahnSeries.coeff_single_of_ne hn.ne⟩

private theorem single_neg_one_pow (k : ℕ) : (single (-1 : ℤ) (1 : R)) ^ k = single (-(k : ℤ)) 1 := by
  rw [HahnSeries.single_pow]
  simp

private theorem map_single_one2 (ρ : R →+* R') (n : ℤ) : (single n (1 : R)).map ρ = single n (1 : R') := by
  ext m
  simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem coeff_neg_eq_delta_of_two_mul_genus_le {g : ℕ} {C : SaturatedFiltration R g} (hC : C.IsStandard) (l : ℕ) {i : ℕ} (hi : 2 * g ≤ i) :
    (C.f l).coeff (-(i : ℤ)) = if i = l then 1 else 0 := by
  have hi' : i ∉ C.order_nonpos_and_gap_encard_eq := fun h => by
    have := (hC.range i h).2
    omega
  by_cases hl : l ∈ C.order_nonpos_and_gap_encard_eq
  · have := (hC.range l hl).2
    rw [hC.zero l hl]
    simp [show i ≠ l by omega]
  · exact hC.coeffSingle l hl i hi'

private def lowerAdjustedGenerator {g : ℕ} (C : SaturatedFiltration R g) (j : ℕ) (c : ℕ → R) : R⸨X⸩ :=
  C.f j + ∑ l ∈ Finset.range j, c l • C.f l

private theorem lower_adjusted_generator_mem_ring {g : ℕ} (C : SaturatedFiltration R g) (j : ℕ) (c : ℕ → R) :
    lowerAdjustedGenerator C j c ∈ C.ring := by
  have hf : ∀ l, C.f l ∈ C.ring := fun l => Algebra.subset_adjoin (Set.mem_range_self l)
  exact add_mem (hf j) (Subalgebra.sum_mem _ fun l _ => smul_mem_laurent_subalgebra _ _ (hf l))

private theorem monic_pole_lower_adjusted_generator {g : ℕ} {C : SaturatedFiltration R g} (hC : C.IsStandard) {j : ℕ} (hj : 2 * g ≤ j)
    (c : ℕ → R) : IsMonicPole j (lowerAdjustedGenerator C j c) := by
  have key : ∀ i : ℕ, j ≤ i → (lowerAdjustedGenerator C j c).coeff (-(i : ℤ)) = if i = j then 1 else 0 := by
    intro i hi
    simp only [lowerAdjustedGenerator, HahnSeries.coeff_add, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
      smul_eq_mul]
    rw [coeff_neg_eq_delta_of_two_mul_genus_le hC j (by omega), Finset.sum_eq_zero, add_zero]
    intro l hl
    have : i ≠ l := by simp at hl; omega
    rw [coeff_neg_eq_delta_of_two_mul_genus_le hC l (by omega)]
    simp [this]
  refine ⟨by simpa using key j le_rfl, fun n hn => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [key i (by omega)]
  simp only [ite_eq_right_iff]
  omega

private theorem map_lower_adjusted_generator {g : ℕ} (C : SaturatedFiltration R g) (ρ : R →+* R') (j : ℕ) (c : ℕ → R) :
    (lowerAdjustedGenerator C j c).map ρ = lowerAdjustedGenerator (C.map ρ) j (fun l => ρ (c l)) := by
  ext n
  simp [lowerAdjustedGenerator, SaturatedFiltration.map, HahnSeries.coeff_sum, map_sum]

theorem exists_marked_monomial_lift (field_arithmetic_inputs : StepBoundInputs) (pointEval2 : PointEvaluationProperties2) {O : Type} [CommRing O]
    [IsLocalRing O] {g n : ℕ} {D : PointedFiltration O g n} (hg : 0 < g) (hUnit25 : IsUnit (small g : O)) (hD : D.IsStandard)
    (hSeparable9 : (D.map (residue O)).errorSubspace) :
    ∃ (Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩) (y : ℕ → O⸨X⸩) (L : O⸨X⸩), IsLeadingScaledAuto 1 Ψ ∧
      IsNormalizedGenerators g (D.ring.map (Ψ : O⸨X⸩ →ₐ[O] O⸨X⸩)) y ∧
      (∀ j ∈ Set.Icc (2 * g) (4 * g + 1), SupportedIn (maximalIdeal O : Set O) (y j - single (-(j : ℤ)) 1)) ∧
      L ∈ D.ring ∧ Ψ L = y (2 * g) ∧ ∀ i, nonpositiveCoeffPairing (D.val i) L ∈ maximalIdeal O := by
  have hS := field_arithmetic_inputs.cells.order_zero_constant_coeff
  obtain ⟨T, hT, hTPowSpec⟩ := hSeparable9
  have hResidueFiltration : (D.toSaturatedFiltration.map (residue O)).IsStandard :=
    ((hS.hReduce O g D.toSaturatedFiltration hD.1).2.2.2.2.2.1 (ResidueField O) (residue O)).1
  obtain ⟨Φ₁, ⟨hΦ₁, hPhiOneT⟩, -⟩ := hS.root (ResidueField O) 1 T one_pos (by simp) hT
  have hPhiTEq : Φ₁ T = single (-1 : ℤ) 1 := by simpa using hPhiOneT
  have hPhiSymmProp : IsLeadingScaledAuto 1 Φ₁.symm := by
    simpa using (((hS.base2 (ResidueField O)).2 1).2 Φ₁ hΦ₁).1
  have hTPowEq : ∀ j : ℕ, T ^ j = Φ₁.symm (single (-(j : ℤ)) 1) := by
    intro j
    rw [← single_neg_one_pow, ← hPhiTEq, ← map_pow, AlgEquiv.symm_apply_apply]
  have hTPowMonicPole : ∀ j : ℕ, IsMonicPole j (T ^ j) := fun j => by
    rw [hTPowEq j]
    exact monic_pole_map_of_scale_one hPhiSymmProp (monic_pole_single j)
  have hPhiTPow : ∀ j : ℕ, Φ₁ (T ^ j) = single (-(j : ℤ)) 1 := fun j => by
    rw [hTPowEq j, AlgEquiv.apply_symm_apply]
  have hPowReconstruction : ∀ j, 2 * g ≤ j →
      T ^ j = lowerAdjustedGenerator (D.toSaturatedFiltration.map (residue O)) j (fun l => (T ^ j).coeff (-(l : ℤ))) := by
    intro j hj
    have hPowAux := ((hS.hReduce _ g _ hResidueFiltration).1 (T ^ j)).1 (hTPowSpec j hj).1
    rw [finsum_eq_sum_of_support_subset (s := Finset.range (j + 1))] at hPowAux
    · conv_lhs => rw [hPowAux]
      rw [Finset.sum_range_succ, (hTPowMonicPole j).1, one_smul, add_comm]
      rfl
    · intro l hl
      simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hl ⊢
      by_contra hlj
      exact hl (by rw [(hTPowMonicPole j).2 _ (by omega), zero_smul])
  let σ := Function.surjInv (residue_surjective (R := O))
  let L : ℕ → O⸨X⸩ := fun j => lowerAdjustedGenerator D.toSaturatedFiltration j (fun l => σ ((T ^ j).coeff (-(l : ℤ))))
  have hLResidue : ∀ j, 2 * g ≤ j → (L j).map (residue O) = T ^ j := by
    intro j hj
    rw [map_lower_adjusted_generator]
    simp only [σ, Function.surjInv_eq]
    exact (hPowReconstruction j hj).symm
  have hLSpec : ∀ j, 2 * g ≤ j → IsMonicPole j (L j) := fun j hj => monic_pole_lower_adjusted_generator hD.1 hj _
  have hunit : IsUnit ((2 * g : ℕ) : O) := by
    refine isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) ?_)) hUnit25
    calc 2 * g ≤ 4 * g + 2 := by omega
      _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  obtain ⟨Θ, ⟨hΘ, hThetaL⟩, -⟩ := hS.root O (2 * g) (L (2 * g)) (by omega) hunit (hLSpec _ le_rfl)
  obtain ⟨thetaResidue, hThetaResProp, hThetaResEq⟩ :=
    (((hS.base2 O).2 1).2 Θ hΘ).2.2.1 (ResidueField O) (residue O)
  rw [map_one] at hThetaResProp
  have hThetaResEqPhi : thetaResidue = Φ₁ := by
    have hTwoGUnit : IsUnit ((2 * g : ℕ) : ResidueField O) := by
      rw [← map_natCast (residue O)]
      exact hunit.map _
    obtain ⟨Φ₀, -, huniq⟩ := hS.root (ResidueField O) (2 * g) (T ^ (2 * g)) (by omega) hTwoGUnit (hTPowMonicPole _)
    have h1 : thetaResidue = Φ₀ := huniq thetaResidue ⟨hThetaResProp, by
      rw [← hLResidue _ le_rfl, hThetaResEq, hThetaL, map_single_one2]⟩
    have h2 : Φ₁ = Φ₀ := huniq Φ₁ ⟨hΦ₁, by rw [hPhiTPow]⟩
    rw [h1, h2]
  have hThetaLResidue : ∀ j, 2 * g ≤ j → (Θ (L j)).map (residue O) = single (-(j : ℤ)) 1 := by
    intro j hj
    rw [← hThetaResEq, hLResidue j hj, hThetaResEqPhi, hPhiTPow]
  refine ⟨Θ, fun j => Θ (L j), L (2 * g), hΘ, ⟨hThetaL, fun j hj => ⟨Subalgebra.mem_map.2 ⟨L j,
    lower_adjusted_generator_mem_ring D.toSaturatedFiltration _ _, rfl⟩, monic_pole_map_of_scale_one hΘ (hLSpec j hj.1)⟩⟩, fun j hj n => ?_,
    lower_adjusted_generator_mem_ring D.toSaturatedFiltration _ _, rfl, fun i => ?_⟩
  · have hn := congrArg (fun y : (ResidueField O)⸨X⸩ => y.coeff n) (hThetaLResidue j hj.1)
    simp only [HahnSeries.map_coeff] at hn
    show (Θ (L j) - single (-(j : ℤ)) 1).coeff n ∈ maximalIdeal O
    rw [← residue_eq_zero_iff, HahnSeries.coeff_sub, map_sub, hn, ← map_single_one2 (residue O), HahnSeries.map_coeff,
      sub_self]
  · rw [← residue_eq_zero_iff]
    have hResidueValueSpec := ((pointEval2 O g D.toSaturatedFiltration hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 (ResidueField O) (residue O)
    rw [← hResidueValueSpec.2, hLResidue _ le_rfl]
    exact (hTPowSpec (2 * g) le_rfl).2 i

end ArithmeticCore.MilnorWood2.StepBounds.Scheme2.MarkedMonomialLift
