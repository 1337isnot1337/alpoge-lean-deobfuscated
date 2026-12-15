/- Reading edition
Uses independence of linear forms and the dimension of their common kernel to reorder a
basis so the initial evaluation block has nonzero determinant.
-/

module
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open Module

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {n c : ℕ}

private lemma linearIndependent_eval_rows (D : Basis (Fin n) K V) {ψ : Fin c → V →ₗ[K] K}
    (hψ : LinearIndependent K ψ) : LinearIndependent K (Matrix.of fun i j => ψ i (D j)).row :=
  hψ.map' (D.constr K).symm.toLinearMap (D.constr K).symm.ker

private lemma span_eval_cols_eq_top (D : Basis (Fin n) K V) {ψ : Fin c → V →ₗ[K] K}
    (hψ : LinearIndependent K ψ) :
    Submodule.span K (Set.range (Matrix.of fun i j => ψ i (D j)).col) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row,
    finrank_span_eq_card (linearIndependent_eval_rows D hψ), Module.finrank_fin_fun, Fintype.card_fin]

private lemma exists_independent_eval_cols (D : Basis (Fin n) K V)
    {ψ : Fin c → V →ₗ[K] K} (hψ : LinearIndependent K ψ) :
    ∃ τ : Fin c → Fin n, Function.Injective τ ∧
      LinearIndependent K ((Matrix.of fun i j => ψ i (D j)).col ∘ τ) := by
  obtain ⟨κ, a, ha, hKappaInj, hli⟩ := exists_linearIndependent' K (Matrix.of fun i j => ψ i (D j)).col
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hκ : Fintype.card κ = c := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, hKappaInj,
      span_eval_cols_eq_top D hψ, finrank_top, Module.finrank_fin_fun]
  let e := Fintype.equivFinOfCardEq hκ
  exact ⟨a ∘ e.symm, ha.comp e.symm.injective, hli.comp _ e.symm.injective⟩

private lemma card_add_finrank_kernel_eq {m : ℕ} (D : Basis (Fin n) K V)
    {ψ : Fin c → V →ₗ[K] K} (hψ : LinearIndependent K ψ)
    (hm : finrank K ↥(⨅ i, LinearMap.ker (ψ i)) = m) : c + m = n := by
  have : FiniteDimensional K V := Module.Finite.of_basis D
  have hrange : LinearMap.range (LinearMap.pi ψ) = ⊤ := by
    rw [eq_top_iff, ← span_eval_cols_eq_top D hψ, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨D j, by ext i; rfl⟩
  have h := LinearMap.finrank_range_add_finrank_ker (LinearMap.pi ψ)
  rwa [hrange, finrank_top, Module.finrank_fin_fun, LinearMap.ker_pi, hm,
    Module.finrank_eq_card_basis D, Fintype.card_fin] at h

theorem exists_basis_split_det_ne_zero {m : ℕ} (D : Basis (Fin n) K V) (ψ : Fin c → V →ₗ[K] K)
    (hψ : LinearIndependent K ψ) (hm : finrank K ↥(⨅ i, LinearMap.ker (ψ i)) = m) :
    ∃ C : Fin c ⊕ Fin m ≃ Fin n, (Matrix.of fun i j => ψ i (D (C (.inl j)))).det ≠ 0 := by
  classical
  obtain ⟨τ, hτ, hli⟩ := exists_independent_eval_cols D hψ
  have hRankBound := card_add_finrank_kernel_eq D hψ hm
  have hcard : Fintype.card {j // j ∉ Set.range τ} = m := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin,
      (Set.card_range_of_injective hτ).trans (Fintype.card_fin c)]
    omega
  let C : Fin c ⊕ Fin m ≃ Fin n :=
    (Equiv.sumCongr (Equiv.ofInjective τ hτ) (Fintype.equivFinOfCardEq hcard).symm).trans
      (Equiv.sumCompl (· ∈ Set.range τ))
  refine ⟨C, ?_⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_cols_iff_isUnit]
  convert hli using 1
  ext j i
  simp only [Matrix.col, C, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.sumCompl_apply_inl, Equiv.ofInjective_apply]
  rfl

end ArithmeticResults.GeneratedCotangent2
