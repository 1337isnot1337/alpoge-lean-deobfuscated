/- Reading edition
Use a universal polynomial for each defining equation. Projecting its fibre gives a
bound for the closure of a coordinate projection. Combine this with the component
cover and descend both bounds from the uncountable extension to the original field.
-/

import P.UniformPoints.E.EffectivePointBoundStatements
import P.UniformPoints.C.CutOutSetsDescentAndProjection
import P.UniformPoints.E.EffectiveIrreducibleComponentCovers
set_option autoImplicit false

namespace UniformPoints2.ValuationDerivation.Y
open MvPolynomial Set UniformPoints2.W UniformPoints2.EffectiveAlgebraicCharts.W
theorem bounded_coeff_X_sub_X {σ : Type} {g : ℕ} (o : 2 ≤ g) (i j : σ) : ImportedFramework.productCoeff g (X i - X j : MvPolynomial σ ArithmeticBackground.Qbar) := by
  classical
  refine ⟨(totalDegree_sub _ _).trans (by simp; omega), fun m => ?_⟩
  rw [coeff_sub, coeff_X', coeff_X']
  split_ifs
  · simpa using ImportedFramework.boundedNum_zero (g := g) (by omega)
  · simpa using ImportedFramework.boundedNum_one o
  · simpa using ImportedFramework.boundedNum_int (q := -1) (g := g) (by simp; omega)
  · simpa using ImportedFramework.boundedNum_zero (g := g) (by omega)
theorem cutOutInWeight_projection (equivExtension : ImportedFramework.equivalenceExtension) (hFiberIdealBounds : ImportedFramework.fiberIdealAndSubspaceBounds) {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (u : Uncountable k) {N M σ : ℕ} (l : N ≤ σ) (l' : M ≤ σ) (o : 0 < σ) (π : Fin M → Fin N) {X : Set (Fin N → k)}
    (c : UniformBounds2.GeneralPosition2.CutOutInWeight2 σ X) : UniformBounds2.GeneralPosition2.CutOutInWeight2 (ImportedFramework.U 9 (ImportedFramework.U 9 (budget σ))) (valClosure (· ∘ π) X) := by
  obtain ⟨T, d, hX⟩ := c
  obtain ⟨n, hn, g, hGSpec, hg⟩ := UniformPoints2.AlgebraicRelationBounds.exists_finite_defining_subset T d
  choose a ha using fun i => exists_expansion_in_exponent_box (d _ (hGSpec i))
  have : Algebra.IsAlgebraic ℚ ArithmeticBackground.Qbar := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra ArithmeticBackground.Qbar k := (IsAlgClosed.lift (R := ℚ) (S := ArithmeticBackground.Qbar) (M := k)).toRingHom.toAlgebra
  have p : (σ + 1) ^ N ≤ (σ + 1) ^ σ := Nat.pow_le_pow_right σ.succ_pos l
  have p2 := Nat.mul_le_mul (hn.trans p) p
  have hPowLeSelfMul := Nat.le_mul_self ((σ + 1) ^ σ)
  have hMulSigmaLe := Nat.mul_le_mul_right σ l
  have hUniversalPolynomialBound : ∀ i : Fin n, ImportedFramework.productCoeff (budget σ) (map (Int.castRingHom ArithmeticBackground.Qbar) (universalPolynomial N σ i)) := fun i =>
    ⟨(Finset.sup_mono (support_map_subset _ _)).trans ((universal_poly_total_degree_le i).trans (by unfold budget; omega)), fun m => by
      rw [coeff_map]
      exact ImportedFramework.boundedNum_int ((universal_poly_coeff_nat_abs_le i m).trans_lt (by unfold budget; omega))⟩
  have ev : ∀ i x, aeval (Sum.elim (fun q : Fin n × (Fin N → Fin (σ + 1)) => a q.1 q.2) x) (map (Int.castRingHom ArithmeticBackground.Qbar) (universalPolynomial N σ i)) = eval x (g i) := fun i x => by
    rw [ha, generic_polynomial_eq_sum_monomials]
    simp
  have hLeMulSelf := Nat.le_mul_self σ
  have hBudget := ImportedFramework.le_U 9 (budget σ)
  have cd : Fintype.card (Fin n × (Fin N → Fin (σ + 1))) + M + N + 1 ≤ budget σ ∧ 2 ≤ budget σ := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    unfold budget
    omega
  have h := (hFiberIdealBounds k (Fin M) (Fin n × (Fin N → Fin (σ + 1))) (ImportedFramework.U 9 (budget σ)) (by rw [Fintype.card_fin]; omega) inferInstance).1
    {w | ∃ z, (∀ i, aeval (Sum.elim (w ∘ .inl) z) (map (Int.castRingHom ArithmeticBackground.Qbar) (universalPolynomial N σ i)) = 0) ∧ ∀ j, z (π j) = w (.inr j)} (fun q => a q.1 q.2) u fun w w' s ⟨z, h, h'⟩ => by
      obtain ⟨z', t⟩ := (equivExtension k _ (Fin N) (budget σ) (by rw [Fintype.card_sum, Fintype.card_fin M, Fintype.card_fin N]; omega) inferInstance).1 k w w' z s
      refine ⟨z', fun i => ?_, fun j => by simpa [sub_eq_zero] using (t _ (bounded_coeff_X_sub_X cd.2 (.inr (π j)) (.inl (.inr j)))).1 (by simp [h' j])⟩
      have v := t _ ((hUniversalPolynomialBound i).reindex2 (by omega) (Sum.inl_injective.sumMap Function.injective_id))
      rw [aeval_rename, aeval_rename, Sum.elim_comp_map, Sum.elim_comp_map] at v
      exact v.1 (h i)
  have e : {y | Sum.elim (fun q : Fin n × (Fin N → Fin (σ + 1)) => a q.1 q.2) y ∈ {w : _ ⊕ Fin M → k | ∃ z, (∀ i, aeval (Sum.elim (w ∘ .inl) z) (map (Int.castRingHom ArithmeticBackground.Qbar) (universalPolynomial N σ i)) = 0) ∧
      ∀ j, z (π j) = w (.inr j)}} = (· ∘ π) '' X :=
    Set.ext fun y => exists_congr fun x => and_congr ⟨fun r => hX.ge (hg x fun i => (ev i x).symm.trans (r i)), fun r i => (ev i x).trans (hX.le r _ (hGSpec i))⟩ funext_iff.symm
  rw [e] at h
  refine ⟨{P ∈ vanishingIdeal k ((· ∘ π) '' X) | P.totalDegree ≤ _}, fun _ r => r.2, Eq.trans (Set.ext fun y => forall_congr' fun P => imp_congr_left ?_)
    ((congrArg (zeroLocus k) (h.2 _ (.inl rfl)).1).trans (zeroLocus_span _))⟩
  exact (mem_vanishingIdeal_iff.trans forall_mem_image).symm
theorem decomposition_projection_bounds (equivExtension : ImportedFramework.equivalenceExtension) (hCommonFieldExtension : ImportedFramework.boundedCommonFieldExtension) (hFiberIdealBounds : ImportedFramework.fiberIdealAndSubspaceBounds) : UniformPoints2.Y.ComponentAndLinearImageBounds := by
  refine ⟨fun s => ImportedFramework.U 9 (ImportedFramework.U 9 (budget (s + s + 1))), fun s => (Control.map_mem2 (uniform_bound_le_ack_iterate 9 _) (Control.map_mem2 (iterated_bound_le_exponential_bound _) (Control.succ_of_scale_by_q (j := 1) (.add .pairSub .pairSub)))).mono, fun s k _ _ _ N l X c => ?_⟩
  obtain ⟨K, _, _, _, u⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : IsAlgClosed K), Uncountable K := let ⟨K, a, b, e, _, _, u, _⟩ := hCommonFieldExtension k k; ⟨K, a, b, e, u⟩
  have := UniformBounds2.charZero_of_algebra k K
  have m := ImportedFramework.le_U 9 (ImportedFramework.U 9 (budget (s + s + 1)))
  exact ⟨irreducible_cover_of_extension (K := K) c fun Y y => (exists_bounded_irreducible_cover hFiberIdealBounds u (by omega) (cut_out_mono y (by omega))).imp fun _ p => ⟨p.1.trans (Nat.cast_le.2 m), p.2.1, fun Z z => ⟨(p.2.2 Z z).1, cut_out_mono (p.2.2 Z z).2 m⟩⟩,
    fun M l' f => proj (K := K) c f fun Y y => cutOutInWeight_projection equivExtension hFiberIdealBounds u (by omega) (by omega) (by omega) _ (cut_out_mono y (by omega))⟩
end UniformPoints2.ValuationDerivation.Y
