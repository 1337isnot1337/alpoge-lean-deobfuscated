/- Reading edition
Proves that if every vector annihilated by the given rows lies in a subspace of dimension
at most n, some square submatrix of complementary size has nonzero determinant.
-/

module
public import P.AbelianHeights.J.JacobianMinorIngredients
import P.AbelianHeights.L.LinearIndependenceNonzeroMinor
import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.primeAvoidsJacobianMinor

open Module Fintype

public theorem nonvanishing_minor_exists : NonvanishingMinorExists := by
  intro L κ μ _ _ _ r n V hn hVDim hV
  classical
  set W : Submodule L (κ → L) := Submodule.span L (Set.range r)
  let ψ : Module.Dual L (κ → L) →ₗ[L] (κ → L) :=
    LinearMap.pi fun j => LinearMap.applyₗ (Pi.single j (1 : L))
  have hψ : ∀ ξ j, ψ ξ j = ξ (Pi.single j 1) := fun _ _ => rfl
  have hAnnMem : ∀ ξ ∈ W.dualAnnihilator, ψ ξ ∈ V := by
    intro ξ hξ
    refine hVDim _ fun i => ?_
    have h0 : ξ (r i) = 0 := (Submodule.mem_dualAnnihilator ξ).mp hξ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hsum := congrArg ξ ((Pi.basisFun L κ).sum_repr (r i))
    simp only [map_sum, map_smul, Pi.basisFun_repr, Pi.basisFun_apply, smul_eq_mul] at hsum
    simpa [hψ, hsum] using h0
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ξ hξ
    refine (Pi.basisFun L κ).ext fun j => ?_
    simpa [hψ] using congr_fun hξ j
  let f : W.dualAnnihilator →ₗ[L] V :=
    (ψ.comp W.dualAnnihilator.subtype).codRestrict V fun ξ => hAnnMem ξ.1 ξ.2
  have hf : Function.Injective f := fun a b hab =>
    Subtype.ext (hinj (congrArg Subtype.val hab))
  have hdim : card κ ≤ finrank L W + n := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hf
    have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq W
    rw [Module.finrank_fintype_fun_eq_card] at h2
    omega
  obtain ⟨T, hTSub, hTSpan, hTIndep⟩ := exists_linearIndependent L (Set.range r)
  haveI : Fintype T := (LinearIndependent.setFinite hTIndep).fintype
  have hRankW : finrank L W = card T := by
    change finrank L (Submodule.span L (Set.range r)) = card T
    rw [← hTSpan, ← finrank_span_eq_card hTIndep, Subtype.range_coe]
  set m := card κ - n with hm
  have hmLe : m ≤ card T := by omega
  let emb : Fin m ↪ T := (Fin.castLEEmb hmLe).trans (Fintype.equivFin T).symm.toEmbedding
  let ρ : Fin m → κ → L := fun k => (emb k : κ → L)
  have hρ : LinearIndependent L ρ := hTIndep.comp emb emb.injective
  have hRhoRange : ∀ k, ∃ i, r i = ρ k := fun k => hTSub (emb k).2
  choose row hTensorPowPos using hRhoRange
  obtain ⟨col, hcol⟩ := SpecializedKernelBound.exists_nonzero_minor_of_linIndep L κ m ρ hρ
  have hColInjective : Function.Injective col := by
    intro a b hab
    by_contra hNonzero
    exact hcol (Matrix.det_zero_of_column_eq hNonzero fun k => by simp [hab])
  let B : Finset κ := Finset.univ.image col
  have hB : ∀ x, x ∈ B ↔ x ∈ Set.range col := fun x => by simp [B]
  let τ : B ≃ Fin m := (Equiv.subtypeEquivRight hB).trans (Equiv.ofInjective col hColInjective).symm
  have hτ : ∀ b : B, col (τ b) = b := fun b =>
    Equiv.apply_ofInjective_symm hColInjective ⟨b, (hB b).mp b.2⟩
  refine ⟨B, fun b => row (τ b), ?_, ?_⟩
  · have : B.card = m := by
      rw [Finset.card_image_of_injective _ hColInjective, Finset.card_univ, Fintype.card_fin]
    omega
  · have hsub : (Matrix.of fun i j : B => r (row (τ i)) j) =
        (Matrix.of fun k k' => ρ k (col k')).submatrix τ τ := by
      ext i j
      simp [hTensorPowPos, hτ]
    rw [hsub, Matrix.det_submatrix_equiv_self]
    exact hcol

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.primeAvoidsJacobianMinor
