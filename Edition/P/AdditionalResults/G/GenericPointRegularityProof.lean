/- Reading edition
Proves the bounded-degree genericity hypothesis by bounding degrees of polynomial
compositions, specializing via valuation reductions, and extracting a low-degree
separating polynomial from the defining ideal.
-/

import P.AdditionalResults.I.IrreducibleRelationsAndMinimalPrimeCounts
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConditions.K
open MvPolynomial Module Set
open ArithmeticBackground (Qbar)
open BoundContext (defectIdeal Over maxValuation2)
open IntermediateField (adjoin)
noncomputable section
variable {k Ω Ω' ι σ τ : Type} [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']

variable [Fintype ι] {S : Set (MvPolynomial ι k)} {T : ℕ}

omit [Fintype ι] in
theorem totalDegree_aeval_le4 {q : σ → MvPolynomial ι k} (hq : ∀ a, (q a).totalDegree ≤ T) (χ : MvPolynomial σ k) :
    (aeval q χ).totalDegree ≤ χ.totalDegree * T := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun a _ => (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (hq a))).trans ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ (le_totalDegree hd)
omit [Fintype ι] in
theorem exists_reduction_of_ideal_le [IsAlgClosed Ω] {y' : σ → Ω'} {y : σ → Ω} (h : defectIdeal k y' ≤ defectIdeal k y) : ∃ (O : ValuationSubring Ω') (r : Ω' → Ω),
    Over k O ∧ BoundContext.exists_common_evaluation_bases.IsResidueMap k O r ∧ ∀ a, y' a ∈ O ∧ r (y' a) = y a := by
  classical
  let φ := (aeval y' : MvPolynomial σ k →ₐ[k] Ω').toRingHom
  obtain ⟨ξ, hξ⟩ : ∃ ξ : φ.range →+* Ω, ∀ P, ξ (φ.rangeRestrict P) = aeval y P :=
    ⟨φ.rangeRestrict.liftOfSurjective φ.rangeRestrict_surjective ⟨(aeval y : _ →ₐ[k] Ω).toRingHom, fun P hP =>
      h (mem_defect_ideal_iff.2 (congrArg Subtype.val (RingHom.mem_ker.1 hP)))⟩, fun P => RingHom.liftOfRightInverse_comp_apply _ _ _ _ _⟩
  obtain ⟨O, hle, ρ, h1, h2⟩ := BoundContext.exists_valuationSubring_extending_hom φ.range ξ
  have e : ∀ (P : MvPolynomial σ k) {a} (_ : aeval y' P = a), ∃ ha : a ∈ O, ρ ⟨a, ha⟩ = aeval y P := by
    rintro P _ rfl
    exact ⟨hle ⟨P, rfl⟩, (h1 (φ.rangeRestrict P)).trans (hξ P)⟩
  exact ⟨O, fun a => if h : a ∈ O then ρ ⟨a, h⟩ else 0, fun c => (e _ (aeval_C _ c)).1, BoundContext.exists_common_evaluation_bases.is_reduction_of_ring_hom _ ρ
    (fun c => (e _ (aeval_C _ c)).2.trans (aeval_C _ c)) h2 fun a ha => dif_pos ha, fun a => ⟨(e _ (aeval_X _ a)).1,
      (dif_pos (e _ (aeval_X _ a)).1).trans ((e _ (aeval_X _ a)).2.trans (aeval_X _ a))⟩⟩
theorem cut2 [CharZero k] [IsAlgClosed Ω] (hT : 2 ≤ T) (hS : filtrationScore S T) {z' : ι → Ω'} (hz : Top S z') {z : ι → Ω}
    (hn : ¬ defectIdeal k z' ≤ defectIdeal k z) : ∃ r ∈ defectIdeal k z', r ∉ defectIdeal k z ∧ r.totalDegree ≤ T ^ (2 * Fintype.card ι) := by
  obtain ⟨I, -, hIndep, hISpec⟩ := exists_pair_det_eq_vanishingProduct (k := k) z' (J := ∅) algebraicIndependent_empty_type
  obtain ⟨c, hc⟩ := exists_linear_normalization (k := k) ((fun i : I => z' i) ∘ (Fintype.equivFin I).symm) z' fun i => by
    rw [IsAlgebraicOverAdjoin3, (Equiv.surjective _).range_comp]; exact hISpec i
  obtain ⟨lin, l1, hLinDeg, hLinIndep⟩ : ∃ lin : (ι → k) → MvPolynomial ι k, (∀ c, (lin c).totalDegree ≤ 1) ∧
      (∀ c (x : ι → Ω), aeval x (lin c) = ∑ i, c i • x i) ∧ ∀ c, ∑ i, c i • z' i = aeval z' (lin c) :=
    ⟨fun c => ∑ i, c i • X i, fun c => totalDegree_finsetSum_le fun i _ => (totalDegree_smul_le _ _).trans (totalDegree_X i).le,
      fun c x => by simp, fun c => by simp⟩
  simp only [hLinIndep] at hc
  have int : ∀ i, IsIntegral (Algebra.adjoin k (range fun a => aeval z' (lin (c a)))) (z' i) := fun i => isIntegral_of_maxValuation_dominated hc
    (isIntegral_algebraMap (x := (⟨z' i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin k (range z'))))
  have hAlgIndep : AlgebraicIndependent k fun a => aeval z' (lin (c a)) := algebraicIndependent_iff2.2 ((Nat.cast_le.2 (Fintype.card_fin _).le).trans
    ((algebraicIndependent_iff2.1 hIndep).trans (growthRate_le (t := fun a => aeval z' (lin (c a))) fun i => (int i.1).isAlgebraic)))
  obtain ⟨d, hd⟩ := BoundContext.D.exists_inj_on_linear_combination (k := k) _ ((finite_of_encard_le_coe (BoundContext.D.fiber_card_le_degree2 z' (fun a => lin (c a)) (adjoin_isIntegrallyClosed hAlgIndep)
    int Ω fun a => aeval z (lin (c a)))).insert z)
  obtain ⟨Y, hYDeg, hYNone, y2⟩ : ∃ Y : Option (Fin (Fintype.card I)) → MvPolynomial ι k, (∀ o, (Y o).totalDegree ≤ 1) ∧ Y none = lin d ∧
    ∀ a, lin (c a) = Y (some a) := ⟨fun o => lin (o.elim d c), fun _ => l1 _, rfl, fun _ => rfl⟩
  simp only [y2] at hc hAlgIndep hd
  obtain ⟨R, -, r2, hRSpec⟩ := exists_irreducible_relation_bounded (by omega) hS Y (fun o => (hYDeg o).trans (by omega)) hz hAlgIndep fun i => by
    simp only [← y2]; exact (int i).isAlgebraic
  refine ⟨aeval Y R, mem_defect_ideal_iff.2 ((comp_aeval_apply Y (aeval z') R).trans ((hRSpec R).2 dvd_rfl)), fun h => hn ?_,
    (totalDegree_aeval_le4 hYDeg R).trans ((mul_one _).trans_le (r2.trans (succ_mul_pow_le_pow_two_mul hT _)))⟩
  obtain ⟨O, r, o, hr, e⟩ := exists_reduction_of_ideal_le (k := k) (y' := fun o => aeval z' (Y o)) (y := fun o => aeval z (Y o)) fun P hP =>
    Ideal.mem_of_dvd _ ((hRSpec P).1 (mem_defect_ideal_iff.1 hP)) (mem_defect_ideal_iff.2 ((comp_aeval_apply Y (aeval z) R).symm.trans (mem_defect_ideal_iff.1 h)))
  have ev := hr.aeval o (mem_of_maxValuation_le_max_one (hc O o) fun a => (e (some a)).1)
  have le : defectIdeal k z' ≤ defectIdeal k (r ∘ z') := fun P hP =>
    mem_defect_ideal_iff.2 (by rw [ev, mem_defect_ideal_iff.1 hP, ← map_zero (aeval (R := k) z'), ← ev, map_zero])
  have e0 := (ev (Y none)).trans (e none).2
  rw [hYNone, hLinDeg, hLinDeg] at e0
  rwa [hd (Or.inr ⟨le, fun a => (ev (Y (some a))).trans (e (some a)).2⟩) (Or.inl rfl) e0] at le
theorem genericSpecializationBound_holds : GenericSpecializationBound2 := fun ι _ => ⟨2 * Fintype.card ι + 2 * Fintype.card ι, fun T S Ω _ _ z hT hS hz => by
  obtain ⟨s, r, s1, s2, hsSpec, hrSpec⟩ := exists_homogeneous_jet_indicator (top_iff_adjoin_eq_top.1 hz) (fun r => r.totalDegree ≤ T ^ (2 * Fintype.card ι)) fun Q hQ hn => by
    obtain ⟨L, _, _, _, z', rfl⟩ := BoundContext.D.trivialAbelianVariety hQ.1.1
    rw [← BoundContext.exists_common_evaluation_bases.defect_ideal_le_comp (IsScalarTower.toAlgHom Qbar Ω (AlgebraicClosure Ω)) z] at hn ⊢
    exact cut2 hT hS (top_iff_adjoin_eq_top.2 hQ) hn
  refine ⟨_, (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ _ s2).trans ?_), mt mem_defect_ideal_iff.2 hsSpec,
    fun a ha h => hrSpec _ (RingHom.ker_isPrime _) (Ideal.span_le.2 ha) (mt mem_defect_ideal_iff.1 h)⟩
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (card_minimalPrimes_le_pow hT hS s s1)⟩

end
end SupplementaryConditions.K
