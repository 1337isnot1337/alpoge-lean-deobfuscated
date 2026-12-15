/- Reading edition
Proves by induction on minimal polynomial degree that a derivation bound on a subfield
transfers to integral elements, losing a factorial power, using critical points and root
separation.
-/

import P.AdditionalResults.D.DualInternalImportBarrel

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val

open Polynomial IntermediateField
open scoped NNReal

namespace AlgebraicDerivation

variable {E : Type} [Field E]

theorem valuation_nat_cast_le_one19 (w : Valuation E ℝ≥0) (n : ℕ) : w (n : E) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (w.map_add _ _).trans (max_le ih (by simp))

theorem algebraic_derivation_bound_of_degree (hR : CriticalPointNearRoot) (hI : RootDerivativeValuationBound) [IsAlgClosed E] [CharZero E]
    (w : Valuation E ℝ≥0) (D : Derivation ℤ E E) (k : Subfield E) (γ : ℝ≥0) (N : ℕ)
    (hk : ∀ a ∈ k, γ * w (D a) ≤ w a) (d : ℕ) : d ≤ N → ∀ α : E, IsIntegral k α →
      (minpoly k α).natDegree = d → γ * w (N.factorial : E) ^ d ^ 2 * w (D α) ≤ w α := by
  classical
  set l := w (N.factorial : E)
  have hValLe28 : l ≤ 1 := valuation_nat_cast_le_one19 w _
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro hDLe α hα hMinpolyDeg
  set p := minpoly k α
  set f := p.map (algebraMap k E) with hf
  have hfm : f.Monic := (minpoly.monic hα).map _
  have hfNe : f ≠ 0 := hfm.ne_zero
  have hfd : f.natDegree = d := by rw [hf, natDegree_map, hMinpolyDeg]
  have hfProd : f = (f.roots.map (X - C ·)).prod :=
    (IsAlgClosed.splits f).eq_prod_roots_of_monic hfm
  have hcard : f.roots.card = d := by rw [IsAlgClosed.card_roots_eq_natDegree, hfd]
  have hRootsIff : ∀ b, b ∈ f.roots ↔ aeval b p = 0 := by
    intro b
    rw [mem_roots hfNe, IsRoot.def, hf, eval_map, ← aeval_def]
  have hAlphaRoot : α ∈ f.roots := (hRootsIff α).2 (minpoly.aeval _ _)
  have hnd : f.roots.Nodup := nodup_roots ((minpoly.irreducible hα).separable.map)
  have hdPos : 1 ≤ d := hMinpolyDeg ▸ minpoly.natDegree_pos hα
  by_cases hFar : ∀ b ∈ f.roots.erase α, l * w α ≤ w (α - b)
  · by_cases hα0 : α = 0
    · simp [hα0]
    have hcons : α ::ₘ f.roots.erase α = f.roots := Multiset.cons_erase hAlphaRoot
    have key := hI E w D α (f.roots.erase α) l γ ?_ hα0 ?_
    · rw [Multiset.card_erase_of_mem hAlphaRoot, hcard] at key
      refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le) zero_le) key
      exact pow_le_pow_of_le_one zero_le hValLe28 (by rw [Nat.pred_eq_sub_one]; exact (Nat.sub_le d 1).trans (Nat.le_self_pow two_ne_zero d))
    · intro b hb
      rcases le_or_gt (w b) (w α) with h | h
      · rw [max_eq_left h]
        exact hFar b hb
      · rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right _ h]
        exact mul_le_of_le_one_left zero_le hValLe28
    · intro j
      rw [hcons, ← hfProd, hf, coeff_map]
      exact hk _ (p.coeff j).2
  · push Not at hFar
    obtain ⟨b₀, hb₀, hbSpec5⟩ := hFar
    obtain ⟨α', hAlphaMemErase, hAlphaMin⟩ := (f.roots.erase α).toFinset.exists_min_image (fun b => w (α - b))
      ⟨b₀, Multiset.mem_toFinset.2 hb₀⟩
    rw [Multiset.mem_toFinset] at hAlphaMemErase
    have hAlphaNe : α' ≠ α := ((Multiset.Nodup.mem_erase_iff hnd).1 hAlphaMemErase).1
    have hAlphaMemRoots : α' ∈ f.roots := Multiset.mem_of_mem_erase hAlphaMemErase
    have hLtW : w (α - α') < l * w α := (hAlphaMin b₀ (Multiset.mem_toFinset.2 hb₀)).trans_lt hbSpec5
    obtain ⟨a, ha, hRSpec⟩ := hR E w f N α α' hfNe (hfd ▸ hDLe) ((mem_roots hfNe).1 hAlphaRoot)
      ((mem_roots hfNe).1 hAlphaMemRoots) hAlphaNe.symm
    have hDerivNe : derivative p ≠ 0 := by
      rw [Ne, derivative_eq_zero]
      omega
    have hpa : aeval a (derivative p) = 0 := by
      rw [aeval_def, ← eval_map, ← derivative_map, ← hf]
      exact ha
    have haIntegral : IsIntegral k a := IsAlgebraic.isIntegral ⟨_, hDerivNe, hpa⟩
    have haDegLe : (minpoly k a).natDegree ≤ d - 1 :=
      (natDegree_le_of_dvd (minpoly.dvd k a hpa) hDerivNe).trans
        ((natDegree_derivative_le p).trans (by rw [hMinpolyDeg]))
    have : FiniteDimensional k k⟮a⟯ := adjoin.finiteDimensional haIntegral
    have : Module.Free k k⟮a⟯ := Module.Free.of_divisionRing _ _
    have hK : ∀ b : k⟮a⟯, γ * l ^ (d - 1) ^ 2 * w (D b) ≤ w b := by
      intro b
      have hbIntegral : IsIntegral k (b : E) :=
        (IsIntegral.of_finite k b).map (IsScalarTower.toAlgHom k k⟮a⟯ E)
      have hbDegLe : (minpoly k (b : E)).natDegree ≤ d - 1 := by
        rw [← IntermediateField.minpoly_eq]
        exact (minpoly.natDegree_le b).trans ((adjoin.finrank haIntegral).le.trans haDegLe)
      refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le) zero_le)
        (ih _ (by omega) (by omega) (b : E) hbIntegral rfl)
      exact pow_le_pow_of_le_one zero_le hValLe28 (Nat.pow_le_pow_left hbDegLe 2)
    set g : (k⟮a⟯)[X] := (p.map (algebraMap k k⟮a⟯)).taylor (AdjoinSimple.gen k a) with hg
    have hgMap : g.map (algebraMap k⟮a⟯ E) = ((f.roots.map (· - a)).map (X - C ·)).prod := by
      rw [hg, map_taylor, Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
        AdjoinSimple.algebraMap_gen, ← hf]
      conv_lhs => rw [hfProd]
      rw [taylor_apply, multiset_prod_comp, Multiset.map_map, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro b _
      simp only [Function.comp, sub_comp, X_comp, C_comp, map_sub]
      ring
    set β := α - a with hβ
    have hDerivValBound : γ * l ^ (d - 1) ^ 2 * l ^ (d - 1) * w (D β) ≤ w β := by
      by_cases hBetaZero2 : β = 0
      · simp [hBetaZero2]
      have key := hI E w D β ((f.roots.erase α).map (· - a)) l (γ * l ^ (d - 1) ^ 2) ?_ hBetaZero2 ?_
      · rwa [Multiset.card_map, Multiset.card_erase_of_mem hAlphaRoot, hcard, Nat.pred_eq_sub_one] at key
      · intro x hx
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
        have hMinLe : w (α - α') ≤ w (α - b) := hAlphaMin b (Multiset.mem_toFinset.2 hb)
        have h1 : β - (b - a) = α - b := by rw [hβ]; ring
        rw [h1, mul_max_of_nonneg _ _ zero_le]
        refine max_le (hRSpec.trans hMinLe) ?_
        have h2 : b - a = (b - α) + β := by rw [hβ]; ring
        rw [h2]
        calc l * w (b - α + β) ≤ l * max (w (b - α)) (w β) :=
              mul_le_mul_of_nonneg_left (w.map_add _ _) zero_le
          _ = max (l * w (b - α)) (l * w β) := mul_max_of_nonneg _ _ zero_le
          _ ≤ w (α - b) := max_le (by
                rw [Valuation.map_sub_swap]
                exact mul_le_of_le_one_left zero_le hValLe28) (hRSpec.trans hMinLe)
      · intro j
        have hProdCons : ((β ::ₘ (f.roots.erase α).map (· - a)).map (X - C ·)).prod =
            g.map (algebraMap k⟮a⟯ E) := by
          rw [hgMap, hβ, ← Multiset.cons_erase hAlphaRoot, Multiset.map_cons, Multiset.erase_cons_head]
          simp only [Multiset.map_cons]
        rw [hProdCons, coeff_map]
        exact hK _
    have hBetaLt : w β < w α := lt_of_mul_lt_mul_left (hRSpec.trans_lt hLtW) zero_le
    have hwa : w a = w α := by
      have h3 : a = α - β := by rw [hβ]; ring
      rw [h3, Valuation.map_sub_eq_of_lt_left _ hBetaLt]
    have hKBound : γ * l ^ (d - 1) ^ 2 * w (D a) ≤ w a := hK ⟨a, mem_adjoin_simple_self k a⟩
    have hDAdd : D α = D β + D a := by
      rw [← map_add]
      congr 1
      rw [hβ]
      ring
    have hsq : ∀ e : ℕ, e ^ 2 + e ≤ (e + 1) ^ 2 := fun e => by nlinarith
    have hPowLe : l ^ d ^ 2 ≤ l ^ (d - 1) ^ 2 * l ^ (d - 1) := by
      rw [← pow_add]
      refine pow_le_pow_of_le_one zero_le hValLe28 ?_
      have := hsq (d - 1)
      rwa [Nat.sub_add_cancel hdPos] at this
    calc γ * l ^ d ^ 2 * w (D α)
        ≤ γ * (l ^ (d - 1) ^ 2 * l ^ (d - 1)) * max (w (D β)) (w (D a)) := by
          rw [hDAdd]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hPowLe zero_le) (w.map_add _ _) zero_le zero_le
      _ = max (γ * (l ^ (d - 1) ^ 2 * l ^ (d - 1)) * w (D β))
            (γ * (l ^ (d - 1) ^ 2 * l ^ (d - 1)) * w (D a)) := mul_max_of_nonneg _ _ zero_le
      _ ≤ max (w β) (w a) := by
          refine max_le_max (by rw [← mul_assoc]; exact hDerivValBound) ?_
          rw [← mul_assoc]
          refine le_trans (mul_le_mul_of_nonneg_right ?_ zero_le) hKBound
          exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hValLe28)
      _ = w α := by rw [hwa]; exact max_eq_right hBetaLt.le

end AlgebraicDerivation

theorem algebraic_derivation_proof : AlgebraicDerivationStep := by
  intro hR hI E _ _ _ w D k γ N hk α hα hN
  have hValLe28 : w (N.factorial : E) ≤ 1 := AlgebraicDerivation.valuation_nat_cast_le_one19 w _
  calc γ * w (N.factorial : E) ^ N ^ 2 * w (D α)
      ≤ γ * w (N.factorial : E) ^ (minpoly k α).natDegree ^ 2 * w (D α) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one zero_le hValLe28 (Nat.pow_le_pow_left hN 2)) zero_le) zero_le
    _ ≤ w α := AlgebraicDerivation.algebraic_derivation_bound_of_degree hR hI w D k γ N hk _ hN α hα rfl

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val
