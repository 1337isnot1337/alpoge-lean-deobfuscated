/- Reading edition
Shows that the logarithmic size function scales linearly under integer powers, so the size
of x raised to m equals m times the size of x. This is used for a basis bound statement.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds
import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

namespace DimScaling

theorem dim_zpow (x : ℝ≥0) (m : ℤ) : size2 (x ^ m) = m * size2 x := by
  simp [size2, NNReal.coe_zpow, Real.log_zpow]

end DimScaling

theorem zpow_dim_scaling_statement : AdaptedBasisGoal := by
  intro hC hA hB L Ω F _ _ _ _ _ _ t hb hg C b r hr
  obtain ⟨hBFst, -, ⟨r', e, hSpan, hli, hinv, hLogHeightLe, -⟩, -, -⟩ := hB L Ω F t hb hg C 2 le_rfl
  have : FiniteDimensional Ω (C.X.R 2 0) := hC.finiteDim Ω F _
  have hDegEq : ((2 : ℤ) • C.X.K + 0 : Divisor2 Ω F).indexWeight = 4 * (genus2 Ω F : ℤ) - 4 := by
    rw [add_zero, Divisor2.degree_zsmul, hC.degreeAdd Ω F C.X]; ring
  have hdim : finrank Ω (C.X.R 2 0) = r := by
    have h1 := hC.weightData Ω F ((2 : ℤ) • C.X.K + 0) (by rw [hDegEq]; omega)
    rw [hDegEq] at h1
    show finrank Ω (riemannRochSpace2 Ω ((2 : ℤ) • C.X.K + 0)) = r
    omega
  have hr' : r' = r := by
    rw [← hdim, ← hSpan, finrank_span_eq_card hli, Fintype.card_fin]
  subst hr'
  obtain ⟨g, c, hCombo, hon⟩ := (hA.degree L Ω t hb F F F).exists_bounded_basis2 C.N (C.ν 2) r' e b hli hLogHeightLe
    (by rw [hSpan]; exact hBFst.1 b)
  obtain ⟨hu, ⟨w, hwMemN, hwSpec⟩, -⟩ := (hA.mean L Ω t hb).exists_local_uniformizer_pow_factorization C.N b
  have hw0 : w ≠ 0 := by rintro rfl; rw [map_zero, neg_log_zero] at hwSpec; linarith
  have heMem : ∀ k, e k ∈ C.X.R 2 0 := fun k => hSpan ▸ Submodule.subset_span ⟨k, rfl⟩
  set S : Fin r' → F := fun i => ∑ k, g i k • e k with hS
  have hSMem : ∀ i, S i ∈ C.X.R 2 0 := fun i =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (heMem k)
  have hc0 : ∀ i, c i ≠ 0 := by
    intro i h
    have h1 := hon.apply i
    rw [h, zero_smul, hon.apply_zero2] at h1
    exact zero_ne_one h1
  set n : Fin r' → ℤ := fun i => ⌊size2 (b.1 (c i)) / b.positiveOrderInf C.N⌋ with hn
  have hcs : ∀ i, (c i * w ^ (-n i)) • (w ^ n i • S i) = c i • S i := fun i => by
    rw [smul_smul, mul_assoc, ← zpow_add₀ hw0, neg_add_cancel, zpow_zero, mul_one]
  refine ⟨fun i => (w ^ n i) • S i, fun i => c i * w ^ (-n i), ?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact Submodule.smul_mem _ _ (hSMem i)
    · have hLinIndep := hon.linear_independent2
      have hle : Submodule.span Ω (Set.range fun i => c i • S i) ≤ C.X.R 2 0 := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact Submodule.smul_mem _ _ (hSMem i)
      have heq := Submodule.eq_of_le_of_finrank_eq hle
        (by rw [finrank_span_eq_card hLinIndep, Fintype.card_fin, hdim])
      rw [← heq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      show c i • S i ∈ _
      rw [← hcs i]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro γ i
    have hfix : ∀ a ∈ C.N.1, γ a = a := fun a ha => γ.commutes ⟨a, ha⟩
    have hRhoSmul : ∀ (a : Ω) (f : F), C.ρ γ (a • f) = γ a • C.ρ γ f := fun a f => by
      rw [Algebra.smul_def, map_mul, C.hFixed66, ← Algebra.smul_def]
    show C.ρ γ (w ^ n i • ∑ k, g i k • e k) = w ^ n i • ∑ k, g i k • e k
    rw [hRhoSmul, map_zpow₀, hfix w hwMemN, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hRhoSmul, hfix _ (hCombo i k), hinv γ k]
  · have h3 : (fun i => (c i * w ^ (-n i)) • (w ^ n i • S i)) = fun i => c i • S i := funext hcs
    rw [h3]; exact hon
  · intro i
    have hbc : b.1 (c i) ≠ 0 := (Valuation.ne_zero_iff _).2 (hc0 i)
    have hbw : b.1 w ≠ 0 := (Valuation.ne_zero_iff _).2 hw0
    rw [map_mul, map_zpow₀, neg_log_mul hbc (zpow_ne_zero _ hbw), DimScaling.dim_zpow, hwSpec]
    have h1 := Int.floor_le (size2 (b.1 (c i)) / b.positiveOrderInf C.N)
    have h2 := Int.lt_floor_add_one (size2 (b.1 (c i)) / b.positiveOrderInf C.N)
    rw [le_div_iff₀ hu] at h1
    rw [div_lt_iff₀ hu] at h2
    simp only [hn]
    push_cast
    constructor <;> nlinarith

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
