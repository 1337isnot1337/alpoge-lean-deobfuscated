/- Reading edition
Shows evaluation of convergent series factors through slices in the second block of
variables, through left embeddings, and through variable renaming, combining these into
one compatibility statement.
-/

import Mathlib
import P.AdditionalResults.W.WeightedConvergentPowerSeriesToolkit

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.B.SliceEvaluation

open scoped NNReal ENNReal
open ModularFiniteness.B

theorem monomialEval_sum_elim {Λ X : Type} [Fintype Λ] [Fintype X] (lam : Λ → ℂ) (x : X → ℂ)
    (γ : Λ →₀ ℕ) (β : X →₀ ℕ) :
    monomialValue5 (Sum.elim lam x) (sumMultiIndex γ β) = monomialValue5 lam γ * monomialValue5 x β := by
  simp only [monomialValue5, sumMultiIndex, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finsupp.sumFinsuppEquivProdFinsupp_symm_inl, Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]

theorem norm_monomialEval_le {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (y : σ → ℂ)
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) (α : σ →₀ ℕ) :
    ‖monomialValue5 y α‖ ≤ (wt ρ α).toReal := by
  rw [monomialValue5, norm_prod, wt, ENNReal.toReal_prod]
  refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow, ENNReal.toReal_pow, ENNReal.coe_toReal]
  exact pow_le_pow_left₀ (norm_nonneg _) (hy i) _

theorem summable_coeff_smul_monomial {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ)
    (hf : weightedNorm2 ρ f < ⊤) (y : σ → ℂ) (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) :
    Summable (fun α : σ →₀ ℕ => MvPowerSeries.coeff α f • monomialValue5 y α) := by
  have hs : Summable (fun α : σ →₀ ℕ =>
      ((‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α).toReal) :=
    ENNReal.summable_toReal hf.ne
  refine Summable.of_norm_bounded hs fun α => ?_
  rw [norm_smul, ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnnorm]
  exact mul_le_mul_of_nonneg_left (norm_monomialEval_le ρ y hy α) (norm_nonneg _)

theorem has_sum_eval_slice_mul_monomial : ∀ (Λ X : Type) [Fintype Λ] [Fintype X] (rho7 : Λ → ℝ≥0) (rhoRight : X → ℝ≥0)
      (f : MvPowerSeries (Λ ⊕ X) ℂ), weightedNorm2 (Sum.elim rho7 rhoRight) f < ⊤ →
      ∀ (lam : Λ → ℂ) (x : X → ℂ), (∀ i, ‖lam i‖ ≤ (rho7 i : ℝ)) → (∀ i, ‖x i‖ ≤ (rhoRight i : ℝ)) →
        HasSum (fun β : X →₀ ℕ => ev (slice f β) lam * monomialValue5 x β) (ev f (Sum.elim lam x)) := by
  intro Λ X _ _ rho7 rhoRight f hf lam x hLamBound hx
  have hy : ∀ i, ‖Sum.elim lam x i‖ ≤ ((Sum.elim rho7 rhoRight i : ℝ≥0) : ℝ) := by
    intro i
    cases i with
    | inl i => exact hLamBound i
    | inr i => exact hx i
  have hsum := summable_coeff_smul_monomial (Sum.elim rho7 rhoRight) f hf (Sum.elim lam x) hy
  set g : (Λ ⊕ X →₀ ℕ) → ℂ :=
    fun α => MvPowerSeries.coeff α f • monomialValue5 (Sum.elim lam x) α with hg
  let E : (X →₀ ℕ) × (Λ →₀ ℕ) ≃ (Λ ⊕ X →₀ ℕ) :=
    (Equiv.prodComm (X →₀ ℕ) (Λ →₀ ℕ)).trans
      (Finsupp.sumFinsuppEquivProdFinsupp (α := Λ) (β := X) (γ := ℕ)).symm
  have hE : ∀ p : (X →₀ ℕ) × (Λ →₀ ℕ), E p = sumMultiIndex p.2 p.1 := fun p => rfl
  have hG : HasSum (g ∘ E) (ev f (Sum.elim lam x)) := by
    rw [E.hasSum_iff]
    exact hsum.hasSum
  have hSliceSum : ∀ β : X →₀ ℕ,
      HasSum (fun γ : Λ →₀ ℕ => (g ∘ E) (β, γ)) (ev (slice f β) lam * monomialValue5 x β) := by
    intro β
    have hs := hG.summable.prod_factor β
    have heq : (fun γ : Λ →₀ ℕ => (g ∘ E) (β, γ)) =
        fun γ => (MvPowerSeries.coeff γ (slice f β) • monomialValue5 lam γ) * monomialValue5 x β := by
      funext γ
      have hc : MvPowerSeries.coeff γ (slice f β) = MvPowerSeries.coeff (sumMultiIndex γ β) f := by
        rw [MvPowerSeries.coeff_apply]
        rfl
      simp only [Function.comp_apply, hE, hg, monomialEval_sum_elim, hc, smul_eq_mul, mul_assoc]
    rw [heq] at hs ⊢
    have h1 := hs.hasSum
    rw [tsum_mul_right] at h1
    exact h1
  exact hG.prod_fiberwise hSliceSum

theorem eval_lift_left : ∀ (Λ X : Type) [Fintype Λ] [Fintype X] (a : MvPowerSeries Λ ℂ)
      (lam : Λ → ℂ) (x : X → ℂ), ev (embedLeft (X := X) a) (Sum.elim lam x) = ev a lam := by
  intro Λ X _ _ a lam x
  classical
  have hinj : Function.Injective (fun γ : Λ →₀ ℕ => sumMultiIndex γ (0 : X →₀ ℕ)) := by
    intro γ γ' h
    have := congrArg (fun δ => (Finsupp.sumFinsuppEquivProdFinsupp δ).1) h
    simpa [sumMultiIndex] using this
  have hsupp : Function.support (fun δ : Λ ⊕ X →₀ ℕ =>
      MvPowerSeries.coeff δ (embedLeft (X := X) a) • monomialValue5 (Sum.elim lam x) δ) ⊆
      Set.range (fun γ : Λ →₀ ℕ => sumMultiIndex γ (0 : X →₀ ℕ)) := by
    intro δ hδ
    by_cases h2 : (Finsupp.sumFinsuppEquivProdFinsupp δ).2 = 0
    · refine ⟨(Finsupp.sumFinsuppEquivProdFinsupp δ).1, ?_⟩
      apply (Finsupp.sumFinsuppEquivProdFinsupp (α := Λ) (β := X) (γ := ℕ)).injective
      simp only [sumMultiIndex, Equiv.apply_symm_apply]
      exact Prod.ext rfl h2.symm
    · exfalso
      apply hδ
      have hc : MvPowerSeries.coeff δ (embedLeft (X := X) a) = 0 := by
        rw [MvPowerSeries.coeff_apply]
        simp only [embedLeft, if_neg h2]
      simp [hc]
  unfold ev evalPowerSeries
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun γ => ?_
  have hc : MvPowerSeries.coeff (sumMultiIndex γ (0 : X →₀ ℕ)) (embedLeft (X := X) a) =
      MvPowerSeries.coeff γ a := by
    rw [MvPowerSeries.coeff_apply]
    simp only [embedLeft, sumMultiIndex, Equiv.apply_symm_apply, if_pos]
  have h0 : monomialValue5 x (0 : X →₀ ℕ) = 1 := by simp [monomialValue5]
  simp only [hc, monomialEval_sum_elim, h0, mul_one]

theorem ev_renameSeries : ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (e : σ ≃ τ)
      (f : MvPowerSeries σ ℂ) (y : τ → ℂ),
      ev (renameSeries e f) y = ev f (fun i => y (e i)) := by
  intro σ τ _ _ e f y
  unfold ev evalPowerSeries
  rw [← (Finsupp.equivCongrLeft (M := ℕ) e).tsum_eq]
  refine tsum_congr fun α => ?_
  have hα : Finsupp.equivMapDomain e.symm (Finsupp.equivCongrLeft (M := ℕ) e α) = α := by
    ext s
    simp [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply]
  have hc : MvPowerSeries.coeff (Finsupp.equivCongrLeft (M := ℕ) e α) (renameSeries e f) =
      MvPowerSeries.coeff α f := by
    rw [MvPowerSeries.coeff_apply]
    simp only [renameSeries]
    rw [hα]
  have hx : monomialValue5 y (Finsupp.equivCongrLeft (M := ℕ) e α) = monomialValue5 (fun i => y (e i)) α := by
    unfold monomialValue5
    refine (Fintype.prod_equiv e (fun s => y (e s) ^ α s) _ fun s => ?_).symm
    simp [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply]
  rw [hc, hx]

theorem eval_slice_compat_holds : ModularFiniteness.B.evalSliceCompat := ⟨has_sum_eval_slice_mul_monomial, eval_lift_left, ev_renameSeries⟩

end ModularFiniteness.B.SliceEvaluation
