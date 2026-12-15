/- Reading edition
Establishes compatible period representations for abelian varieties over number fields and
proves computability of the aggregate level height bound from computable inputs.
-/

import P.Periods.P.PeriodLatticeFieldAndHeightBounds
import P.Periods.P.PadicThetaBalanceAndTorsionFixing
import P.Periods.F.FourfoldPeriodLatticesAndPolarizations
import P.Periods.I.InfinitesimalProductsAndInertia
import P.Periods.P.PeriodMatrixTraceDualityTransfer
import P.Periods.E.EffectiveEquivariantPolarizationBounds

open ArithBounds ArithBounds.IsArithmeticSubgroup ArithBounds.EffectiveBounds ArithBounds.importedTwoVarietyStatement
namespace PeriodLatticeRealization

open Matrix Module NumberField IntermediateField

private theorem exists_matrix_pair_witness {κ : Type} [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ)
    (E : Matrix κ κ ℤ) :
    ∃ t, GeneratedBySmallTrace j E t := by
  obtain ⟨s, hs⟩ : (endomorphismRing j).toAddSubgroup.toIntSubmodule.FG := IsNoetherian.noetherian _
  refine ⟨s.sup fun T => (rosatiTrace E T).toNat, fun T hT => ⟨1, one_ne_zero, ?_⟩⟩
  rw [one_smul]
  refine AddSubgroup.closure_mono (h := s) (fun S hS => ?_) ?_
  · exact ⟨hs.le (Submodule.subset_span hS), (Int.self_le_toNat _).trans
      (Nat.cast_le.2 (Finset.le_sup (f := fun T => (rosatiTrace E T).toNat) hS))⟩
  · rw [← Submodule.span_int_eq_addSubgroupClosure, hs]
    exact hT

theorem has_compatible_period_representations {K : AlgebraicIntermediateField2} [NumberField K] (A : AbelianVariety5 K) : HasCompatiblePeriodRepresentations A :=
    fun e g F => by
  obtain rfl := F.dim_eq
  obtain ⟨n, good⟩ := (good_reduction_almost_everywhere K A).1
  obtain ⟨Ω, fac, -⟩ :=
    exists_period_data_with_field_bounds (finrank ℚ K + dimension6 A) (n + finrank ℚ K + (discr K).natAbs) K A _ _
    _ _
    le_self_add le_add_self ⟨by omega, le_add_self⟩ (fun w E l => good w E (by omega)) F.expCompat
  obtain ⟨j, remaining_condition, pr⟩ := exists_polarized_complex_structure fac.1
  obtain ⟨t, span⟩ := exists_matrix_pair_witness j (-J _ ℤ)
  replace span :=
    span.mono (le_self_add
    (b := Fintype.card (Fin (8 * dimension6 A) ⊕ Fin (8 * dimension6 A))))
  obtain ⟨H, -, f⟩ := split_product
  obtain ⟨I, -, i⟩ := reduction_via_congruence_rigidity exists_computable_polarization_bound
  obtain ⟨χ, hχ⟩ := (exists_period_data_and_finite_fixers K).1
  obtain ⟨d, d₀, dual⟩ : ∃ d, 0 < d ∧ HasTraceDuality F.complex d := ⟨_, Nat.factorial_pos _,
    IsSiegelLatticeEmbedding.scaledTraceBound fac F.periodCompat F.kernel remaining_condition (IsPrincipalPolarization.scaledTraceBound pr le_add_self span)⟩
  obtain ⟨k, k₀, E, hE⟩ : ∃ k, 0 < k ∧ ∃ E, IsPolarizationForm F.complex E k := ⟨_, by positivity,
    IsogenousToSiegelLattice.exists_polarization_sq_exponent (fac.exists_bounded_period_realization remaining_condition (Nat.factorial_ne_zero _)
      (f _ j _ _ le_add_self pr span)) (Nat.factorial_ne_zero _) F.periodCompat F.kernel⟩
  obtain ⟨E', hEPrime, inv⟩ :=
    i _ _ F.complex F.law χ E (d + k + Fintype.card (symplecticIndex (dimension6 A))) le_add_self
    (dual.of_dvd3 (Nat.dvd_factorial d₀ (by omega))) (hE.of_dvd3 (Nat.dvd_factorial k₀ (by omega)))
    (polarized_period_galois_compat K A e _ F χ hχ E _ hE) fun s a ha => (galois_descent_of_period_matrices K A A e _ F F a ha).1 s
  exact ⟨_, F.exists_embedInterval_eq hχ hEPrime (Nat.factorial_ne_zero _) inv⟩

private theorem computable_sum_range_succ {α : Type} [Primcodable α] {n : α → ℕ} {f : α → ℕ →
    ℕ} (hn : Computable n)
    (hf : Computable₂ f) : Computable fun a => ∑ i ∈ Finset.range (n a), f a i :=
  (BasicComputability.computable_list_nat_sum (BasicComputability.computable_list_map
    (BasicComputability.computable_list_range hn) hf)).of_eq fun a => by
    induction n a <;> simp [List.range_succ, Finset.sum_range_succ, *]

theorem computable_aggregate_level_height {M : ℕ → ℕ} {C : ℕ → ℕ →
    ℕ} (hM : Computable M) (hC : Computable₂ C) :
    Computable (aggregateLevelHeightBound M C) := by
  have p : Computable levelThirtyTwoDegreeBound := by
    unfold levelThirtyTwoDegreeBound
    fun_prop
  have n : Computable fun b : ℕ => 32 * b + 1 := by fun_prop
  have d : Computable FieldOfDefinitionBounds.extensionDegreeBound := by
    unfold FieldOfDefinitionBounds.extensionDegreeBound
    fun_prop
  have D := d.comp (BasicComputability.computable_nat_add4 p (computable_sum_range_succ n (hM.comp .snd).to₂))
  have q : Computable fun x : ℕ × ℕ => M x.2 ^ x.2 :=
    BasicComputability.computable_nat_pow4 (hM.comp .snd) .snd
  exact BasicComputability.computable_nat_add4 D (computable_sum_range_succ n (BasicComputability.computable_nat_add4
    (BasicComputability.computable_nat_mul4 (BasicComputability.computable_nat_mul4 q q)
    (BasicComputability.computable_nat_mul4 q q))
    (computable_sum_range_succ (BasicComputability.computable_nat_add4 (D.comp .fst) (.const 1))
      (hC.comp (BasicComputability.computable_snd .fst) .snd).to₂)).to₂)

end PeriodLatticeRealization
