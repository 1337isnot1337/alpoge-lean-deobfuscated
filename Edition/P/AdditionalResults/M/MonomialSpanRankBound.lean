/- Reading edition
Shows monomial evaluation is multiplicative, expands polynomial evaluation as a sum of
monomials, and bounds the span dimension of degree D monomials by the low-rank exponent
count under vanishing hypotheses.
-/

import Mathlib
import P.AdditionalResults.M.MonomialSpansAndCountingStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.H.MonomialCounting

open Finset

noncomputable abbrev lexOrder2 : MonomialOrder (Fin 8) := MonomialOrder.lex

theorem monomialEval_add (v : Fin 8 → ℤ) (a b : Fin 8 → ℕ) : monomialEval4 v (a + b) = monomialEval4 v a * monomialEval4 v b := by
  simp only [monomialEval4, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem eval_eq_sum_monomialEval (G : MvPolynomial (Fin 8) ℂ) (v : Fin 8 → ℤ) :
    MvPolynomial.eval (fun j => (v j : ℂ)) G = ∑ d ∈ G.support, G.coeff d * monomialEval4 v ⇑d := by
  rw [MvPolynomial.eval_eq']; rfl

theorem monomial_mem_span_lowRank (CellAssignment : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (z δ D : ℕ)
    (hS : HasHomogeneousProjectionRelations z δ (CellAssignment : Set ℂ) x) (β : Fin 8 → ℕ) (hβ : ∑ j, β j = D) :
    (fun u : CellAssignment => monomialEval4 (x u) β) ∈ Submodule.span ℂ
      (((IntegralChangeOfBasis z δ D).image (fun γ => fun u : CellAssignment => monomialEval4 (x u) γ) : Finset (CellAssignment → ℂ)) :
        Set (CellAssignment → ℂ)) := by
  set V := Submodule.span ℂ
    (((IntegralChangeOfBasis z δ D).image (fun γ => fun u : CellAssignment => monomialEval4 (x u) γ) : Finset (CellAssignment → ℂ)) :
      Set (CellAssignment → ℂ)) with hV
  suffices main : ∀ s : lexOrder2.syn, ∀ b : Fin 8 →₀ ℕ, lexOrder2.toSyn b = s → ∑ j, b j = D →
      (fun u : CellAssignment => monomialEval4 (x u) ⇑b) ∈ V by
    have := main _ (Finsupp.equivFunOnFinite.symm β) rfl (by simpa using hβ)
    simpa using this
  intro s
  induction s using WellFoundedLT.induction with
  | _ s ih =>
  intro b hbs hb
  by_cases hR : (⇑b) ∈ IntegralChangeOfBasis z δ D
  · refine Submodule.subset_span ?_
    rw [Finset.coe_image]
    exact ⟨_, hR, rfl⟩
  · have hCardLe : z + 1 ≤ (univ.filter (fun j => δ ≤ b j)).card := by
      simp only [IntegralChangeOfBasis, mem_filter, Finset.Nat.mem_antidiagonalTuple, not_and, not_le] at hR
      exact hR hb
    obtain ⟨J, hJSubset, hJCard⟩ := Finset.exists_subset_card_eq hCardLe
    obtain ⟨G, hGNonneg, hGPrime, hGProperty, hGAux⟩ := hS J hJCard
    set γ := lexOrder2.degree G with hGammaDef2
    have hγ : γ ∈ G.support := (lexOrder2.degree_mem_support_iff G).mpr hGNonneg
    have hSupportDegree : ∀ d ∈ G.support, ∑ j, d j = δ := by
      intro d hd
      have := hGPrime (MvPolynomial.mem_support_iff.mp hd)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
    have hsupp : ∀ d ∈ G.support, ∀ j, j ∉ J → d j = 0 := by
      intro d hd j hj
      by_contra hNonzero
      have : j ∈ G.vars := (MvPolynomial.mem_vars_iff_mem_support j).mpr
        ⟨d, hd, Finsupp.mem_support_iff.mpr hNonzero⟩
      exact hj (MvPolynomial.mem_supported.mp hGProperty this)
    have hGammaLeB : γ ≤ b := by
      rw [Finsupp.le_def]
      intro j
      by_cases hj : j ∈ J
      · have h1 : γ j ≤ δ := hSupportDegree γ hγ ▸
          Finset.single_le_sum (fun i _ => Nat.zero_le (γ i)) (mem_univ j)
        have h2 := hJSubset hj
        simp only [mem_filter, mem_univ, true_and] at h2
        omega
      · rw [hsupp γ hγ j hj]; exact Nat.zero_le _
    set b₁ := b - γ with hbOneDef
    have hb₁ : b₁ + γ = b := tsub_add_cancel_of_le hGammaLeB
    have hB1DegreeSum : ∑ j, b₁ j + δ = D := by
      have := congrArg (fun c : Fin 8 →₀ ℕ => ∑ j, c j) hb₁
      simp only [Finsupp.add_apply, Finset.sum_add_distrib] at this
      rw [hSupportDegree γ hγ] at this
      omega
    have hShiftedMem : ∀ d ∈ G.support.erase γ, (fun u : CellAssignment => monomialEval4 (x u) ⇑(b₁ + d)) ∈ V := by
      intro d hd
      have hDNeGamma : d ≠ γ := ne_of_mem_erase hd
      have hd' := mem_of_mem_erase hd
      have hlt : lexOrder2.toSyn d < lexOrder2.toSyn γ :=
        lt_of_le_of_ne (lexOrder2.le_degree hd') (fun h => hDNeGamma (lexOrder2.toSyn.injective h))
      refine ih (lexOrder2.toSyn (b₁ + d)) ?_ (b₁ + d) rfl ?_
      · rw [← hbs, ← hb₁, map_add, map_add]; exact add_lt_add_of_le_of_lt le_rfl hlt
      · simp only [Finsupp.add_apply, Finset.sum_add_distrib]; rw [hSupportDegree d hd']; omega
    have hLinearRelation : ∑ d ∈ G.support, G.coeff d • (fun u : CellAssignment => monomialEval4 (x u) ⇑(b₁ + d)) = 0 := by
      funext u
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Finsupp.coe_add,
        monomialEval_add]
      have := hGAux u u.2
      rw [eval_eq_sum_monomialEval] at this
      calc ∑ d ∈ G.support, G.coeff d * (monomialEval4 (x u) ⇑b₁ * monomialEval4 (x u) ⇑d)
          = monomialEval4 (x u) ⇑b₁ * ∑ d ∈ G.support, G.coeff d * monomialEval4 (x u) ⇑d := by
            rw [Finset.mul_sum]; exact sum_congr rfl (fun d _ => by ring)
        _ = 0 := by rw [this, mul_zero]
    rw [← Finset.add_sum_erase _ _ hγ, hb₁] at hLinearRelation
    have hc : G.coeff γ ≠ 0 := MvPolynomial.mem_support_iff.mp hγ
    have key : G.coeff γ • (fun u : CellAssignment => monomialEval4 (x u) ⇑b) ∈ V := by
      rw [eq_neg_of_add_eq_zero_left hLinearRelation]
      exact neg_mem (sum_mem (fun d hd => Submodule.smul_mem _ _ (hShiftedMem d hd)))
    exact (Submodule.smul_mem_iff V hc).mp key

end ModularUnlikelyIntersections.H.MonomialCounting

namespace ModularUnlikelyIntersections.H

theorem rank_bound_holds : HeightBoundStatement6 := by
  intro n τ CellAssignment x z δ D _ hS
  have hle : monomialSpan4 τ CellAssignment x D 0 ∅ ≤ Submodule.span ℂ
      (((IntegralChangeOfBasis z δ D).image (fun γ => fun u : CellAssignment => monomialEval4 (x u) γ) : Finset (CellAssignment → ℂ)) :
        Set (CellAssignment → ℂ)) := by
    rw [monomialSpan4, Submodule.span_le]
    rintro f ⟨β, hβ, a, _, ha, rfl⟩
    have ha0 : a = 0 := funext fun k => Nat.le_zero.mp (ha k)
    subst ha0
    have : (fun u : CellAssignment => mono τ x β 0 (u : ℂ)) = fun u : CellAssignment => monomialEval4 (x u) β := by
      funext u; simp [mono]
    rw [this]
    exact MonomialCounting.monomial_mem_span_lowRank CellAssignment x z δ D hS β (Finset.Nat.mem_antidiagonalTuple.mp hβ)
  calc Module.finrank ℂ (monomialSpan4 τ CellAssignment x D 0 ∅) ≤ _ := Submodule.finrank_mono hle
    _ ≤ ((IntegralChangeOfBasis z δ D).image (fun γ => fun u : CellAssignment => monomialEval4 (x u) γ)).card :=
        finrank_span_finset_le_card _
    _ ≤ (IntegralChangeOfBasis z δ D).card := Finset.card_image_le

end ModularUnlikelyIntersections.H
