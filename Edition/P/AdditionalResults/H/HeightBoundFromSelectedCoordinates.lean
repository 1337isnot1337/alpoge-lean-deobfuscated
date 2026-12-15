/- Reading edition
Bounds the height of a point by the height of selected coordinates plus a uniform constant
when normalized polynomial identities hold.
-/

import P.Heights.C.CanonicalHeightModelsAndEffectiveBounds
import P.Heights.P.PolynomialCertificatesAndCoordinateBounds
set_option autoImplicit false
open MvPolynomial
open Sum (inl inr elim)

theorem CanonicalHeights2.P.SpecialSet2.one2 (size2 : CanonicalHeights2.LocalToGlobalHeightBound) {σ ι : Type} [Fintype σ] [Fintype ι] (u : ι → σ) (G : σ → ι → MvPolynomial σ CanonicalHeights2.Q) : ∃ C : ℝ, ∀ p : σ → CanonicalHeights2.Q, p ∘ u ≠ 0 →
    (∀ k c, c * p k = 1 → ∑ i, eval (c • p) (G k i) * (c • p) (u i) = 1) → CanonicalHeights2.ht p ≤ C + CanonicalHeights2.ht (p ∘ u) := by
  classical
  obtain ⟨D, hD⟩ : ∃ D : Finset (σ →₀ ℕ), ∀ k i, (G k i).support ⊆ D :=
    ⟨Finset.univ.biUnion fun x : σ × ι => (G x.1 x.2).support, fun k i => Finset.subset_biUnion_of_mem (fun x : σ × ι => (G x.1 x.2).support) (Finset.mem_univ (k, i))⟩
  refine ⟨Real.log ((Fintype.card (ι × D) + 1 : ℕ) : ℝ) + CanonicalHeights2.ht (CanonicalHeights2.one2 fun x : σ × ι × D => (G x.1 x.2.1).coeff x.2.2), fun p hp h => ?_⟩
  have := size2 σ ι (Option (σ × ι × D)) p (p ∘ u) (CanonicalHeights2.one2 fun x : σ × ι × D => (G x.1 x.2.1).coeff x.2.2) 1 1 1 (Fintype.card (ι × D) + 1) one_ne_zero hp
    (fun h0 => one_ne_zero (congrFun h0 none)) (Nat.succ_pos _) fun v => by
      rw [map_one, one_mul, pow_one, pow_one]
      exact CanonicalHeights2.P.SpecialSet2.sup_abs_le_of_scaled_polynomial_identity v u G D hD (Real.iSup_nonneg fun _ => v.nonneg _)
        (fun k i m => le_ciSup (f := fun o => v (CanonicalHeights2.one2 (fun x : σ × ι × D => (G x.1 x.2.1).coeff x.2.2) o)) (Finite.bddAbove_range _) (some (k, i, m))) p
        (fun h0 => hp (by rw [h0]; rfl)) h
  rw [Nat.cast_one, one_mul, one_mul] at this
  linarith

theorem CanonicalHeights2.P.height_bound_of_coordinate_selection (hk : CanonicalHeights2.ProjectiveHeightLaws) (size2 : CanonicalHeights2.LocalToGlobalHeightBound) : CanonicalHeights2.HomogeneousHeightComparison := by
  intro ι κ _ _ e S hh h0
  let := e.toAlgebra
  obtain ⟨G, hG⟩ := CanonicalHeights2.P.SpecialSet2.exists_polynomials_normalizing_both_blocks (K := CanonicalHeights2.Q) S hh h0
  obtain ⟨C1, h1⟩ := CanonicalHeights2.P.SpecialSet2.one2 size2 (inl : ι → ι ⊕ κ) fun k i => G k (inl i)
  obtain ⟨hHeightLift, h2⟩ := CanonicalHeights2.P.SpecialSet2.one2 size2 (inr : κ → ι ⊕ κ) fun k i => G k (inr i)
  refine ⟨max C1 hHeightLift, fun a b s t hs hS => ?_⟩
  obtain ⟨l, hlFinOrder, a0, hNeZero, h⟩ := hG a b s t hs hS
  have a1 : CanonicalHeights2.ht (elim a (l • b)) ≤ C1 + CanonicalHeights2.ht a := h1 (elim a (l • b)) a0 fun k c hc => (h k c hc).1
  have a2 : CanonicalHeights2.ht (elim a (l • b)) ≤ hHeightLift + CanonicalHeights2.ht (l • b) := h2 (elim a (l • b)) (smul_ne_zero hlFinOrder hNeZero) fun k c hc => (h k c hc).2
  have a3 : CanonicalHeights2.ht a ≤ CanonicalHeights2.ht (elim a (l • b)) := (hk _ _ (elim a (l • b)) a).2.2.2.2.2.1 fun j => Or.inr ⟨inl j, 1, IsOfFinOrder.one, (one_mul _).symm⟩
  have hHeightLeElim : CanonicalHeights2.ht (l • b) ≤ CanonicalHeights2.ht (elim a (l • b)) := (hk _ _ (elim a (l • b)) (l • b)).2.2.2.2.2.1 fun j => Or.inr ⟨inr j, 1, IsOfFinOrder.one, (one_mul _).symm⟩
  have hHeightSmulEq : CanonicalHeights2.ht (l • b) = CanonicalHeights2.ht b := (hk _ _ (l • b) b).2.1 b ⟨l, hlFinOrder, rfl⟩
  rw [abs_le]
  constructor <;> linarith [le_max_left C1 hHeightLift, le_max_right C1 hHeightLift]
