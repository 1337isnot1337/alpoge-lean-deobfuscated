/- Reading edition
Factors minimal polynomials over an integral closure into linear factors indexed by
conjugates and uses this factorization to derive a conditional height estimate.
-/

import P.ExplicitBounds.I.IntegralClosureSizeFramework

section

noncomputable section
namespace ArithBounds.Construction6
open Polynomial
variable {s : ℕ}

private theorem nat_cast_le_pow_of_two_le {u : ℝ} (hu : 2 ≤ u) (N : ℕ) : (N : ℝ) ≤ u ^ N :=
  calc (N : ℝ) ≤ 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
    _ ≤ u ^ N := by gcongr

private theorem exists_aut_of_minpoly_root {y a : FracClosure s} (hy : IsIntegral (IntPoly s) y)
    (ha : aeval a (minpoly (IntPoly s) y) = 0) :
    ∃ φ : FracClosure s ≃ₐ[IntPolyFrac s] FracClosure s, φ y = a := by
  refine minpoly.exists_algEquiv_of_root' hy.tower_top.isAlgebraic ?_
  rwa [minpoly.isIntegrallyClosed_eq_field_fractions' (IntPolyFrac s) hy, aeval_map_algebraMap]

private theorem minpoly_splits_into_conjugates (y : IntegralClosureRing s) :
    ∃ Z : Multiset (IntegralClosureRing s), (minpoly (IntPoly s) y).map intPolyEmbed = (Z.map fun z => X - C z).prod ∧
      Multiset.card Z = (minpoly (IntPoly s) y).natDegree ∧
      ∀ z ∈ Z, ∃ φ : FracClosure s ≃ₐ[IntPolyFrac s] FracClosure s, φ (y : FracClosure s) = (z : FracClosure s) := by
  have hIntegral38 : IsIntegral (IntPoly s) (y : FracClosure s) := y.2
  have hMinpolyCoe : minpoly (IntPoly s) (y : FracClosure s) = minpoly (IntPoly s) y :=
    minpoly.algebraMap_eq Subtype.val_injective y
  have hqm : (minpoly (IntPoly s) (y : FracClosure s)).Monic := minpoly.monic hIntegral38
  set p := (minpoly (IntPoly s) (y : FracClosure s)).map (algebraMap (IntPoly s) (FracClosure s)) with hpDef
  have hcard : Multiset.card p.roots = p.natDegree := splits_iff_card_roots.1 (IsAlgClosed.splits p)
  have hRootsAevalZero : ∀ a ∈ p.roots, aeval a (minpoly (IntPoly s) (y : FracClosure s)) = 0 := fun a ha => by
    have h := (mem_roots'.1 ha).2
    rwa [IsRoot, hpDef, eval_map, ← aeval_def] at h
  have hint : ∀ a ∈ p.roots, IsIntegral (IntPoly s) a := fun a ha =>
    ⟨_, hqm, by rw [← aeval_def]; exact hRootsAevalZero a ha⟩
  refine ⟨p.roots.attach.map fun a => ⟨a.1, hint a.1 a.2⟩, ?_, ?_, ?_⟩
  · apply Polynomial.map_injective (algebraMap (IntegralClosureRing s) (FracClosure s)) Subtype.val_injective
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, ← hMinpolyCoe, Polynomial.map_multiset_prod,
      Multiset.map_map, Multiset.map_map, ← prod_multiset_X_sub_C_of_monic_of_roots_card_eq
        (hqm.map _) hcard, ← Multiset.attach_map_val' p.roots (fun a => X - C a)]
    congr 1
    exact Multiset.map_congr rfl fun a _ => by simp
  · rw [Multiset.card_map, Multiset.card_attach, hcard, hpDef, hqm.natDegree_map, hMinpolyCoe]
  · intro z hz
    obtain ⟨⟨a, ha⟩, _, rfl⟩ := Multiset.mem_map.1 hz
    exact exists_aut_of_minpoly_root hIntegral38 (hRootsAevalZero a ha)

end ArithBounds.Construction6

open Polynomial IntermediateField ArithBounds.Construction6 in
theorem ArithBounds.Construction6.height_bound_of_conjugate_estimates : ArithBounds.Construction6.MinpolyBoundsFromClosure := by
  intro hBaseSpec hExtensionSpec rootParam b N s K _ y hy hX hN hH
  obtain ⟨Z, hZPow, hZc, hZSpec⟩ := minpoly_splits_into_conjugates y
  set q := minpoly (IntPoly s) y with hq
  have hIntegral38 : IsIntegral (IntPoly s) (y : FracClosure s) := y.2
  have hqm : q.Monic := minpoly.monic (integralClosure.isIntegral y)
  have hF : minpoly (IntPolyFrac s) (y : FracClosure s) = q.map (algebraMap (IntPoly s) (IntPolyFrac s)) := by
    rw [hq, ← minpoly.algebraMap_eq Subtype.val_injective y]
    exact minpoly.isIntegrallyClosed_eq_field_fractions' (IntPolyFrac s) hIntegral38
  have hK : minpoly (IntPolyFrac s) (⟨y, hy⟩ : K) = q.map (algebraMap (IntPoly s) (IntPolyFrac s)) := by
    rw [← hF]
    exact (minpoly.algebraMap_eq (algebraMap K (FracClosure s)).injective ⟨y, hy⟩).symm
  have hyIntegralInK : IsIntegral (IntPolyFrac s) (⟨y, hy⟩ : K) := IsIntegral.of_finite _ _
  have hDegreeLeN : q.natDegree ≤ N := by
    have h := minpoly.natDegree_le (A := IntPolyFrac s) (⟨y, hy⟩ : K)
    rw [hK, hqm.natDegree_map] at h
    exact h.trans hN
  have hZElements : ∀ z ∈ Z, HasEvaluationBound rootParam b z := by
    intro z hz
    obtain ⟨φ, hφ⟩ := hZSpec z hz
    have hint : IsIntegral (IntPoly s) (φ (y : FracClosure s)) := hφ ▸ z.2
    have e : (⟨φ (y : FracClosure s), hint⟩ : IntegralClosureRing s) = z := Subtype.ext hφ
    exact e ▸ (hBaseSpec s rootParam b b y y hX).2.2.2.2.2.2 φ hint hH
  have hMappedFactorization : ∀ χ : IntegralClosureRing s →+* ℂ, (q.map intPolyEmbed).map χ = ((Z.map χ).map fun w => X - C w).prod := by
    intro χ
    rw [hZPow, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun z _ => by simp)
  have hu : ∀ r : ℝ, 1 ≤ r → (2 : ℝ) ≤ rootParam * r := fun r hr => by
    have : (2 : ℝ) ≤ rootParam := by exact_mod_cast hX
    nlinarith
  have hbound : ∀ (χ : IntegralClosureRing s →+* ℂ) (r : ℝ), 1 ≤ r → (∀ i, ‖χ (intPolyEmbed (MvPolynomial.X i))‖ ≤ r) →
      ∀ w ∈ Z.map χ, ‖w‖ ≤ ((rootParam : ℝ) * r) ^ b := by
    intro χ r hr hχ w hw
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hw
    exact hZElements z hz χ r hr hχ
  have hcoeff : ∀ k, HasEvaluationBound rootParam (N * b + N) (intPolyEmbed (q.coeff k)) := by
    intro k χ r hr hχ
    set P := ((Z.map χ).map fun w => X - C w).prod
    have hDegreeEq : P.natDegree = q.natDegree := by
      rw [natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, hZc]
    have hu1 : 1 ≤ ((rootParam : ℝ) * r) ^ b := one_le_pow₀ (by linarith [hu r hr])
    have h := coeff_le_of_roots_le (f := RingHom.id ℂ) k (monic_multiset_prod_of_monic _ _
      fun w _ => monic_X_sub_C w) (by rw [Polynomial.map_id]; exact IsAlgClosed.splits _)
      (by rw [Polynomial.map_id, roots_multiset_prod_X_sub_C]; exact hbound χ r hr hχ)
    rw [Polynomial.map_id, hDegreeEq] at h
    rw [← coeff_map, ← coeff_map, hMappedFactorization]
    calc ‖P.coeff k‖ ≤ (((rootParam : ℝ) * r) ^ b) ^ (q.natDegree - k) * q.natDegree.choose k := h
      _ ≤ (((rootParam : ℝ) * r) ^ b) ^ N * ((rootParam : ℝ) * r) ^ N := by
        refine mul_le_mul (pow_le_pow_right₀ hu1 ((Nat.sub_le _ _).trans hDegreeLeN)) ?_ (by positivity)
          (by positivity)
        calc (q.natDegree.choose k : ℝ) ≤ 2 ^ N := by
              exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hDegreeLeN)
          _ ≤ ((rootParam : ℝ) * r) ^ N := by gcongr; exact hu r hr
      _ = ((rootParam : ℝ) * r) ^ (N * b + N) := by rw [← pow_mul, ← pow_add, mul_comm b]
  refine ⟨⟨hDegreeLeN.trans ?_, fun k => ?_⟩, hDegreeLeN, ?_, ?_⟩
  · exact (Nat.le_add_left N (N * b)).trans (Nat.le_mul_of_pos_left _ s.succ_pos)
  · have e : (s + 1) * (N * b + N) = N * b + N + s * (N * b + N) := by ring
    exact e ▸ (hExtensionSpec rootParam (N * b + N) s _ hX (hcoeff k)).2.2
  ·
    refine ⟨(Module.finrank (IntPolyFrac s)⟮(⟨y, hy⟩ : K)⟯ K : IntPoly s) * -q.nextCoeff, ?_, ?_⟩
    · rw [trace_eq_finrank_mul_minpoly_nextCoeff, hK,
        nextCoeff_map (IsFractionRing.injective (IntPoly s) (IntPolyFrac s)), map_mul, map_neg, map_natCast]
    intro χ r hr hχ
    have hFinrankMulDegreeLeN : Module.finrank (IntPolyFrac s)⟮(⟨y, hy⟩ : K)⟯ K * q.natDegree ≤ N := by
      have : Module.Free (IntPolyFrac s) (IntPolyFrac s)⟮(⟨y, hy⟩ : K)⟯ := Module.Free.of_divisionRing _ _
      have : Module.Free (IntPolyFrac s)⟮(⟨y, hy⟩ : K)⟯ K := Module.Free.of_divisionRing _ _
      have := Module.finrank_mul_finrank (IntPolyFrac s) (IntPolyFrac s)⟮(⟨y, hy⟩ : K)⟯ K
      rw [IntermediateField.adjoin.finrank hyIntegralInK, hK, hqm.natDegree_map] at this
      rw [mul_comm, this]
      exact hN
    have hnext : χ (intPolyEmbed q.nextCoeff) = -(Z.map χ).sum := by
      rw [← nextCoeff_map_eq_of_isUnit_leadingCoeff intPolyEmbed (hqm.leadingCoeff ▸ isUnit_one),
        ← nextCoeff_map_eq_of_isUnit_leadingCoeff χ ((hqm.map intPolyEmbed).leadingCoeff ▸ isUnit_one),
        hMappedFactorization, multiset_prod_X_sub_C_nextCoeff]
    have hs : ‖(Z.map χ).sum‖ ≤ q.natDegree * ((rootParam : ℝ) * r) ^ b := by
      refine (norm_multiset_sum_le _).trans ?_
      have := Multiset.sum_le_card_nsmul ((Z.map χ).map norm) _ fun t ht => by
        obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 ht
        exact hbound χ r hr hχ w hw
      simpa [hZc] using this
    simp only [map_mul, map_neg, map_natCast, hnext, neg_neg, norm_mul, Complex.norm_natCast]
    calc (Module.finrank (IntPolyFrac s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) * ‖(Z.map χ).sum‖
        ≤ (Module.finrank (IntPolyFrac s)⟮(⟨y, hy⟩ : K)⟯ K * q.natDegree : ℕ) * ((rootParam : ℝ) * r) ^ b := by
          push_cast; rw [mul_assoc]; gcongr
      _ ≤ ((rootParam : ℝ) * r) ^ N * ((rootParam : ℝ) * r) ^ b := by
        gcongr
        exact (Nat.cast_le.2 hFinrankMulDegreeLeN).trans (nat_cast_le_pow_of_two_le (hu r hr) N)
      _ = ((rootParam : ℝ) * r) ^ (b + N) := by rw [← pow_add, add_comm]
  ·
    by_cases hy0 : y = 0
    · have h0 : ∀ c, HasEvaluationBound rootParam c (0 : IntegralClosureRing s) := fun c χ r hr _ => by
        rw [map_zero, norm_zero]
        exact pow_nonneg (by linarith [hu r hr]) _
      exact ⟨0, 0, by simp, by simp [hy0], fun h => absurd hy0 h, by rw [map_zero]; exact h0 _,
        h0 _⟩
    have hDegreePos : 0 < q.natDegree := minpoly.natDegree_pos (integralClosure.isIntegral y)
    refine ⟨q.coeff 0, -aeval y (divX q), ?_, ?_, fun _ h => ?_,
      (hBaseSpec s rootParam (N * b + N) (2 * (N * b + N)) (intPolyEmbed (q.coeff 0)) y hX).1 (hcoeff 0) (by omega), ?_⟩
    · have e : ((aeval y (divX q) : IntegralClosureRing s) : FracClosure s) =
          K.val (aeval (⟨y, hy⟩ : K) ((divX q).map (algebraMap (IntPoly s) (IntPolyFrac s)))) := by
        rw [← aeval_algHom_apply, aeval_map_algebraMap]
        exact (aeval_algHom_apply (IntegralClosureRing s).val y _).symm
      exact neg_mem (e ▸ (aeval (⟨y, hy⟩ : K) _).2)
    · have h := congrArg (aeval y) (divX_mul_X_add q)
      rw [minpoly.aeval, map_add, map_mul, aeval_X, aeval_C] at h
      linear_combination h
    · have hyIntegral : IsIntegral (IntPolyFrac s) (y : FracClosure s) := hIntegral38.tower_top
      have h1 := minpoly.coeff_zero_ne_zero hyIntegral fun h' => hy0 (Subtype.ext h')
      rw [hF, coeff_map, h, map_zero] at h1
      exact h1 rfl
    intro χ r hr hχ
    have hsum : aeval y (divX q) =
        ∑ i ∈ Finset.range q.natDegree, intPolyEmbed (q.coeff (i + 1)) * y ^ i := by
      rw [aeval_eq_sum_range' (n := q.natDegree)
        (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_divX, Algebra.smul_def]
    rw [hsum, map_neg, map_sum, norm_neg]
    calc ‖∑ i ∈ Finset.range q.natDegree, χ (intPolyEmbed (q.coeff (i + 1)) * y ^ i)‖
        ≤ ∑ i ∈ Finset.range q.natDegree,
            ((rootParam : ℝ) * r) ^ (N * b + N) * ((rootParam : ℝ) * r) ^ (N * b) := by
          refine norm_sum_le_of_le _ fun i hi => ?_
          rw [map_mul, map_pow, norm_mul, norm_pow]
          refine mul_le_mul (hcoeff (i + 1) χ r hr hχ) ?_ (by positivity) (by positivity)
          calc ‖χ y‖ ^ i ≤ (((rootParam : ℝ) * r) ^ b) ^ i := by gcongr; exact hH χ r hr hχ
            _ ≤ (((rootParam : ℝ) * r) ^ b) ^ N := by
              gcongr
              · exact one_le_pow₀ (by linarith [hu r hr])
              · have := Finset.mem_range.1 hi; omega
            _ = ((rootParam : ℝ) * r) ^ (N * b) := by rw [← pow_mul, mul_comm b]
      _ ≤ ((rootParam : ℝ) * r) ^ N * (((rootParam : ℝ) * r) ^ (N * b + N) * ((rootParam : ℝ) * r) ^ (N * b)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        gcongr
        exact (Nat.cast_le.2 hDegreeLeN).trans (nat_cast_le_pow_of_two_le (hu r hr) N)
      _ = ((rootParam : ℝ) * r) ^ (2 * (N * b + N)) := by rw [← pow_add, ← pow_add]; ring_nf
