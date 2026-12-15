/- Reading edition
Proves the scaled approximation statement for Dedekind data by unpacking structural
hypotheses on the given configuration and combining Bézout-type and valuation inputs
supplied as assumptions.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds
import P.Arithmetic.R.ReductionMapsAndBranchLocalOrders

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

theorem scaled_approximation_of_dedekind_data : GlobalEigenImplication := by
  intro hS hE hX hB hPa hC hL hK hR hAux L _ S G e ζ lam D
  obtain ⟨hd, -, -, hIdentity, hStructure, -, -⟩ := hS L S
  obtain ⟨hKeySigma, hkBound10, -, hKAddTwo, hProjAnnihil, hWeightedMulLe, hDiffMemSpan, -⟩ := hK L S G e ζ lam D
  obtain ⟨r1, -, hImageEq, evalFour, hRAux⟩ := hR L S G e ζ lam D
  obtain ⟨f, f1, f2, hBezoutEq, hBezoutSpec⟩ := hAux L S D.validity
  have nn : ∀ {V : Type} [AddCommGroup V] [Module L V] (T : End L V) (W : Submodule L V), 0 ≤ eigenAge e ζ T W :=
    fun T W => by unfold eigenAge; positivity
  obtain ⟨x1, -, hx1Spec⟩ := hX L _ _ e ζ G.T (LinearMap.funLeft L L G.π.symm) _ f r1 fun q hq => by
    funext β
    obtain ⟨β, rfl⟩ := G.π.surjective β
    rw [LinearMap.funLeft_apply, Equiv.symm_apply_apply, f1 _ (r1.map q hq), f1 q hq]
    by_cases h : β ∈ S.positiveDegreeBranches
    · rw [if_pos h, if_pos ((hKAddTwo β).2.2 h), hRAux q hq β (mem_filter.1 h).1]
    · rw [if_neg h, if_neg fun h' => h ((hKAddTwo β).2.1 h')]
  rw [f2] at x1
  rw [f2, hBezoutEq] at hx1Spec
  have hA : G.A e ζ =
      eigenAge e ζ G.T (⨆ i, componentSubmodule S i) + eigenAge e ζ (LinearMap.funLeft L L G.π.symm) (edgeSpan L S.positiveDegreeBranches S.proximity2) := by
    simp only [GraphAutomorphism.A, eigenAge, hx1Spec, Nat.cast_add, add_mul, sum_add_distrib]
  have hM : nontrivialEigenDim e ζ G.T (S.gluedDifferentials 2 0) =
      nontrivialEigenDim e ζ G.T (⨆ i, componentSubmodule S i) + nontrivialEigenDim e ζ (LinearMap.funLeft L L G.π.symm) (edgeSpan L S.positiveDegreeBranches S.proximity2) := by
    simp only [nontrivialEigenDim, hx1Spec, Nat.cast_add, sum_add_distrib]
  obtain ⟨p1, p2⟩ := hPa L _ e ζ S.positiveDegreeBranches S.proximity2 G.π D.pos D.prim hkBound10 fun β hβ =>
    have hn := (mem_filter.1 hβ).1
    have h := (hStructure D.validity β hn).2 hβ
    ⟨(hKAddTwo β).2.2 hβ, h.2, (hIdentity β hn h.1).2.1, (hIdentity β hn h.1).2.2.1, hProjAnnihil β hβ⟩
  have ind : iSupIndep (componentSubmodule S) := fun i => by
    refine Submodule.disjoint_def.2 ?_
    rintro _ ⟨y, -, rfl⟩ h
    have : (⨆ j, ⨆ (_ : j ≠ i), componentSubmodule S j) ≤ LinearMap.ker (LinearMap.proj i) := iSup₂_le fun j hj => by
      rintro _ ⟨z, -, rfl⟩
      simp [Pi.single_eq_of_ne hj.symm]
    have h0 : y = 0 := by simpa using this h
    rw [h0, map_zero]
  obtain ⟨B, hScaledLe, hTagCapacity, hCardLePow⟩ := hB L _ _ e ζ G.T (componentSubmodule S) G.σ x1 hKeySigma ind hImageEq
  have hB0 : 0 ≤ 4 * B := le_trans (sum_nonneg fun i _ => Nat.cast_nonneg _) hCardLePow
  have tr : ∀ i φ, G.ActsLocallyBy 1 i φ → 0 < S.d i →
      eigenAge e ζ G.T (componentSubmodule S i) = eigenAge e ζ (pull (S.X i) φ) ((S.X i).R 2 (S.indicatorDivisor i)) ∧
      nontrivialEigenDim e ζ G.T (componentSubmodule S i) = nontrivialEigenDim e ζ (pull (S.X i) φ) ((S.X i).R 2 (S.indicatorDivisor i)) := fun i φ h hi => by
    have := (hX L _ _ e ζ _ G.T _ (LinearMap.single L S.K i) (hC L _ _ _ φ e ζ _ _ ((hDiffMemSpan 1 i φ h).2.2 hi)).1
      fun v _ => (evalFour i φ h v).symm).2.2
    simp only [LinearMap.ker_single, inf_bot_eq, show ∀ j, eigenspaceDim ζ (pull (S.X i) φ) ⊥ j = 0 by simp [eigenspaceDim],
      zero_add] at this
    simp only [eigenAge, nontrivialEigenDim, this, componentSubmodule, and_self]
  have hFixedLe : ∀ i, G.σ i = i → eigenAge e ζ G.T (componentSubmodule S i) ≤ G.A e ζ := fun i hi => by
    have := single_le_sum (s := univ.filter fun i => G.σ i = i) (fun i _ => nn G.T (componentSubmodule S i))
      (mem_filter.2 ⟨mem_univ i, hi⟩)
    have := nn (LinearMap.funLeft L L G.π.symm) (edgeSpan L S.positiveDegreeBranches S.proximity2)
    linarith
  have s0 : 0 ≤ ∑ i with G.σ i = i, eigenAge e ζ G.T (componentSubmodule S i) := sum_nonneg fun i _ => nn _ _
  have hFunLeftSpec := nn (LinearMap.funLeft L L G.π.symm) (edgeSpan L S.positiveDegreeBranches S.proximity2)
  refine ⟨?_, fun i φ h hi => (tr i φ h hi).1 ▸ hFixedLe i h.1, fun i h hi => ?_, ?_⟩
  · have : ∑ i with G.σ i = i, nontrivialEigenDim e ζ G.T (componentSubmodule S i) ≤ 2000 * ∑ i with G.σ i = i, eigenAge e ζ G.T (componentSubmodule S i) := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rcases (D.validity.1 i).1.eq_or_lt with h | h
      · rw [hBezoutSpec i h.symm]
        simp [nontrivialEigenDim, eigenAge, show ∀ j, eigenspaceDim ζ G.T ⊥ j = 0 by simp [eigenspaceDim]]
      · obtain ⟨φ, hφ⟩ := hWeightedMulLe 1 i (mem_filter.1 hi).2
        rw [(tr i φ hφ h).1, (tr i φ hφ h).2]
        exact (hL L _ _ _ φ e ζ _ _ ((hDiffMemSpan 1 i φ hφ).2.2 h)).1
    linarith
  · have h0 : 0 < S.d i := by omega
    by_cases hσ : G.σ i = i
    · obtain ⟨φ, hφ⟩ := hWeightedMulLe 1 i hσ
      refine le_trans ?_ (hFixedLe i hσ)
      rw [(tr i φ hφ h0).1]
      exact (hL L _ _ _ φ e ζ _ _ ((hDiffMemSpan 1 i φ hφ).2.2 h0)).2 (fun h' => h (by rwa [h'] at hφ)) (by omega)
    · obtain ⟨φ, hφ⟩ := hWeightedMulLe 0 i rfl
      have c2 := (hC L _ _ _ φ e ζ _ _ ((hDiffMemSpan 0 i φ hφ).2.2 h0)).2.1
      have hFinrankEq : finrank L (componentSubmodule S i) = finrank L ((S.X i).R 2 (S.indicatorDivisor i)) :=
        (Submodule.equivMapOfInjective _ (Pi.single_injective i) _).finrank_eq.symm
      have hFinrankGe : (8 : ℝ) ≤ finrank L (componentSubmodule S i) := by exact_mod_cast (by omega : 8 ≤ finrank L (componentSubmodule S i))
      have := single_le_sum (s := univ.filter fun i => G.σ i ≠ i) (f := fun i => (finrank L (componentSubmodule S i) : ℝ))
        (fun i _ => Nat.cast_nonneg _) (mem_filter.2 ⟨mem_univ i, hσ⟩)
      linarith
  · have : (G.movedEdges.card : ℝ) ≤ 8 * eigenAge e ζ (LinearMap.funLeft L L G.π.symm) (edgeSpan L S.positiveDegreeBranches S.proximity2) := by
      unfold GraphAutomorphism.movedEdges
      convert p2
    linarith

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
