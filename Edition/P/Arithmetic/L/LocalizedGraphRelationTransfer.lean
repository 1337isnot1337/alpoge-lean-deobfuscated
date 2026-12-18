/- Reading edition
Transfers a fraction field evaluation identity to a polynomial relation with bounded
multiplier weight by clearing denominator powers and embedding the graph equations into
the augmented variables.
-/

import P.Arithmetic.F.ForwardChainFieldEvaluation
import P.Arithmetic.I.InjectiveWittCoordinateReindexing

noncomputable section
namespace ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.NumberFields
open ArithmeticCore.V.PeriodRepresentation (evalSpace)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

namespace Data2
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : Data2 p α β κ)

private theorem lift_graph_pull_inl_eq_lift_base (F : UniformCoordPolynomial (PrimeFieldClosure p) D.n α) : D.liftGraphVars (pull p (PrimeFieldClosure p) D.n .inl F) = D.pullLeft F := by
  have h1 : pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) F =
      ev (PrimeFieldClosure p) _ (fun s => wittVariables p (fun _ : α ⊕ β => D.n) (PrimeFieldClosure p) (Sum.inl s)) F := rfl
  rw [liftGraphVars, pullLeft, h1, ArithmeticCore.UniformSelection.IsSplitGadget.pull_ev]
  simp only [ArithmeticCore.V.QuotientClosure.Construction14.map_pull_wittVariables]
  rfl

private theorem map_pull_rel (l : β) :
    WittVector.map (pull p (PrimeFieldClosure p) D.n (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool)).toRingHom
      (rel p (PrimeFieldClosure p) D.n D.den D.num l) = D.auxiliaryPolys (some (.inl l)) := by
  simp only [rel, auxiliaryPolys, augmentedGraphEquations, evalWittPolynomial, MvPolynomial.algebraMap_eq, coe_eval₂Hom, map_sub, map_mul,
    ArithmeticCore.V.QuotientClosure.Construction14.map_pull_eval_wittVariables, ArithmeticCore.V.QuotientClosure.Construction14.map_pull_wittVariables, eval₂_sub,
    eval₂_mul, eval₂_rename, eval₂_X, Function.comp_def]

theorem transfer {b e : ℕ} (hb : 1 ≤ b) (hTwoBLe : 2 * b ≤ D.k') (he : e * D.N ≤ b) {A : UniformCoordPolynomial (PrimeFieldClosure p) D.n (α ⊕ β)}
    {Q : UniformCoordPolynomial (PrimeFieldClosure p) D.n α} (hA : A ∈ weightAtMost p _ (PrimeFieldClosure p) 1 b) (hQ : Q ∈ weightAtMost p _ (PrimeFieldClosure p) 1 b)
    (h : algebraMap _ D.Field D.denominatorFrobeniusPower2 ^ e * D.graphEval2 A = algebraMap _ D.Field Q) :
    D.pullLeft D.denominatorFrobeniusPower2 ^ (e + D.n * (2 * b - 1)) * D.liftGraphVars (D.T A) -
      D.pullLeft D.denominatorFrobeniusPower2 ^ (D.n * (2 * b)) * D.pullLeft Q ∈
        D.relationSubmodule3 * weightAtMost p _ (PrimeFieldClosure p) 1 (2 * b + D.n * D.N * (2 * b) : ℕ) := by
  obtain ⟨pulledDen, hpd⟩ : ∃ pulledDen, pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) D.denominatorFrobeniusPower2 = pulledDen := ⟨_, rfl⟩
  have hDenEq : denominatorFrobeniusPower p (PrimeFieldClosure p) D.n (β := β) D.den = pulledDen := D.pull_denominator_frobenius_power.symm.trans hpd
  obtain ⟨A', hA'⟩ : ∃ A', A' = pulledDen ^ e * A - pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) Q := ⟨_, rfl⟩
  have hEvZero : ev (PrimeFieldClosure p) _ D.trivialAbelianVariety A' = 0 := by
    change D.graphEval2 A' = 0
    rw [hA', map_sub, map_mul, map_pow, ← hpd, D.gen_succ_pull, D.gen_succ_pull, h, sub_self]
  have hRel : VanishesOnGraph p (PrimeFieldClosure p) D.n D.den D.num A' :=
    D.generic2 p (PrimeFieldClosure p) α β D.Field D.n D.den D.num D.trivialAbelianVariety A' D.bitsBound D.graph_base_eval_injective D.graph_den_coeff_zero_ne_zero
      D.den_mul_graph_coord_eq_num hEvZero
  have hPullInl := D.split_gadget_property_all_levels (Sum.inl : α → α ⊕ β) Sum.inl_injective
  have hPullQMem : pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) Q ∈ weightAtMost p _ (PrimeFieldClosure p) 1 b :=
    hPullInl.1 1 b Q (by rw [Pi.one_comp]; exact hQ)
  have hPowMem : pulledDen ^ e ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (e * D.N : ℕ) := by
    have := pow_mem_weight_le (ArithmeticCore.V.QuotientClosure.WeightedChartLifting.denominator_frobenius_power_weight_bound (β := β) D.bitsBound D.denLe) e
    rw [hDenEq] at this
    simpa [Nat.cast_mul] using this
  have hAMem : A' ∈ weightAtMost p _ (PrimeFieldClosure p) 1 ((2 * b : ℕ) : ℝ) := by
    have hb' : (e : ℝ) * D.N ≤ b := by exact_mod_cast he
    rw [hA']
    refine sub_mem (ArithmeticCore.V.QuotientClosure.WeightedChartLifting.mem_weight_at_most_of_le15 (mul_mem_weightAtMost hPowMem hA) ?_)
      (ArithmeticCore.V.QuotientClosure.WeightedChartLifting.mem_weight_at_most_of_le15 hPullQMem ?_)
    · push_cast; linarith
    · push_cast; linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
  have hT := D.transfer_bound2 (2 * b) A' (by omega) hAMem hRel
  rw [hDenEq] at hT
  have hTA : D.T A' = pulledDen ^ e * D.T A - pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) Q * pulledDen ^ D.n := by
    have hTPull : D.T (pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) Q) = pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) Q * pulledDen ^ D.n := by
      rw [← mul_one (pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) Q), D.pullCommute, D.T_one, mul_one, hDenEq]
    rw [hA', map_sub, hTPull, ← hpd, ← map_pow, D.pullCommute]
  have hCombEq : pulledDen ^ (e + D.n * (2 * b - 1)) * D.T A - pulledDen ^ (D.n * (2 * b)) * pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) Q =
      pulledDen ^ (D.n * (2 * b - 1)) * D.T A' := by
    have h2 : D.n * (2 * b) = D.n * (2 * b - 1) + D.n := by
      rw [← Nat.mul_succ]; congr 1; omega
    rw [hTA, h2]
    ring
  have hMapLe : (relationSpace p (PrimeFieldClosure p) D.n (2 * b) (rel p (PrimeFieldClosure p) D.n D.den D.num)).map D.liftGraphVars.toLinearMap ≤ D.relationSubmodule3 :=
    ((D.split_gadget_property_all_levels (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).2.2.2.2 (some ∘ Sum.inl) _ D.auxiliaryPolys (2 * b)
      ((Option.some_injective _).comp Sum.inl_injective) fun l j _ => by
        rw [Function.comp_apply, ← D.map_pull_rel l]).trans (ArithmeticCore.UniformSelection.HasSmallRelation3.relationSpace_mono8 hTwoBLe _)
  have hMapWeightLe : ∀ c : ℝ, (weightAtMost p _ (PrimeFieldClosure p) 1 c).map D.liftGraphVars.toLinearMap ≤ weightAtMost p _ (PrimeFieldClosure p) 1 c := by
    rintro c _ ⟨B, hB, rfl⟩
    exact (D.split_gadget_property_all_levels (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).1 1 c B (by rw [Pi.one_comp]; exact hB)
  have h1 := Submodule.mem_map_of_mem (f := D.liftGraphVars.toLinearMap) hT
  rw [Submodule.map_mul] at h1
  rw [← hCombEq] at h1
  have h2 := mul_le_mul' hMapLe (hMapWeightLe _) h1
  rw [AlgHom.toLinearMap_apply, map_sub, map_mul, map_mul, map_pow, map_pow, ← hpd, D.lift_graph_pull_inl_eq_lift_base,
    D.lift_graph_pull_inl_eq_lift_base] at h2
  exact h2

end Data2
end ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction
