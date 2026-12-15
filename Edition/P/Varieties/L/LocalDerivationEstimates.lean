/- Reading edition
Derives local derivation estimates from directional inclusion, valuation cover
compactness, local normal crossing frames and kernel local data.
-/

import P.Varieties.A.AnalyticInputPackage
import P.Varieties.C.CauchyBinetMinorValuations
import P.Varieties.L.LogTensorExpansionTransfer
import P.Varieties.N.NonarchimedeanBoundsForDerivationFrames
import P.Varieties.V.ValuationAbsoluteValueComparisons
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter SmoothHypersurfaces2 ProjectiveVarieties2.NonarchimedeanFrameBounds ProjectiveVarieties2.B ProjectiveVarieties2.B.SpanProof IntermediateField ArithmeticCore.ImportedLogarithmicSpecialAck
namespace ProjectiveVarieties2.D

theorem local_derivation_estimates_of_inputs : DirectionsIncluded → ValuationCoverCompactness → ExistsMaximalLogJacobian → ValuationContainmentBound → JacobianDeterminantCriterion := by
  intro hFirstAux cp ignoreExtra hp K ι _ _ _ s p m x ψ τ f _ hIndexFormula _ hF δ du
  classical
  have hDerivAdjoin : ∀ D : Fin p → Derivation ℚ K K, (∀ a b, D a (τ b) = if a = b then 1 else 0) → ∀ u ∈ adjoin ℚ (Set.range τ), ∀ a,
      D a u = δ a u ∧ δ a u ∈ adjoin ℚ (Set.range τ) := fun D d u h a => by
    obtain ⟨c, c1, c2⟩ := seriesInput.chain_of_normal h
    have e : ∀ D : Fin p → Derivation ℚ K K, (∀ a b, D a (τ b) = if a = b then 1 else 0) → D a u = c a := fun D d => by simpa [d] using c2 K (.id K) (D a)
    rw [e D d, e δ du]
    exact ⟨rfl, c1 a⟩
  obtain ⟨J, hJEq⟩ : ∃ J : {u : Fin p → K // logJacobian4 δ u ≠ 0 ∧ ∀ i, u i ∈ adjoin ℚ (Set.range τ)} → K, ∀ u, J u = logJacobian4 δ u := ⟨_, fun _ => rfl⟩
  have hJNe : ∀ u, J u ≠ 0 := fun u => (hJEq u).trans_ne u.2.1
  have hJMem : ∀ u, J u ∈ adjoin ℚ (Set.range τ) := fun u => by
    rw [hJEq, logJacobian4, Matrix.det_apply']
    exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => div_mem (hDerivAdjoin δ du _ (u.2.2 i) _).2 (u.2.2 i))
  have fr : ∀ O : ValuationSubring K, Over ℚ O → ∃ u ξ, ξ ≠ 0 ∧ ξ ∈ O ∧ (∀ a, f * one2 τ a / (J u * ξ) ^ m ∈ O) ∧
      (Good ψ O x → O.valuation ξ < 1 ∨ ∀ i, O.valuation (u.1 i) = 1) := fun O o => by
    obtain ⟨ρ, ⟨q, z, t, z0, e, l⟩, hρ⟩ := hF O o
    obtain ⟨u, D, u1, d1, hBaseCond, hFirstCond⟩ := ignoreExtra ℚ K O _ p _ (Finset.univ.image z) o (MinorValuationBounds.right_independent_of_basis_change τ hIndexFormula)
    replace d1 : ∀ a i, D a (τ i) = if a = i then 1 else 0 := d1
    obtain ⟨I, n, hI⟩ := MinorValuationBounds.hundred_le_lam O o (Matrix.of t) (Matrix.of fun i b => D b (z i) / z i) (Matrix.ext fun a b => by
      rw [Matrix.one_apply, Matrix.mul_apply]
      exact ((e (D b) a).symm.trans (d1 b a)).trans (if_congr eq_comm rfl rfl)) ρ l
    rw [← Matrix.det_transpose, show ((Matrix.of fun i b => D b (z i) / z i).submatrix I id).transpose.det = logJacobian4 D fun i => z (I i) from rfl] at n hI
    obtain ⟨hCondLeft, hCondRight⟩ := hFirstCond (fun i => z (I i)) fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [show logJacobian4 D u = logJacobian4 δ u from congrArg Matrix.det (Matrix.ext fun a i => congrArg (· / u i) (hDerivAdjoin D d1 _ (u1 i) a).1)] at hBaseCond hCondLeft hCondRight
    have v0 := O.valuation.pos_iff.2 hBaseCond
    refine ⟨⟨u, hBaseCond, u1⟩, _, div_ne_zero n hBaseCond, (O.valuation_le_one_iff _).1 ((map_div₀ _ _ _).trans_le ((div_le_one₀ v0).2 hCondLeft)), fun i => ?_, fun g =>
      or_iff_not_imp_right.2 fun r => (map_div₀ _ _ _).trans_lt ((div_lt_one₀ v0).2 (hCondRight (not_forall.1 r) fun i => (z0 _).2 g))⟩
    rw [hJEq, mul_div_cancel₀ _ hBaseCond]
    exact hI m _ (hρ i)
  have hDivMem : ∀ (O : ValuationSubring K) u ξ a, ξ ≠ 0 → ξ ∈ O → f * one2 τ a / (J u * ξ) ^ m ∈ O → f * one2 τ a / J u ^ m ∈ O := fun O u ξ a n r h => by
    have := mul_mem h (pow_mem r m)
    rwa [mul_pow, ← div_div, div_mul_cancel₀ _ (pow_ne_zero m n)] at this
  have lo : IsAlgebraicOverAdjoin τ f := MinorValuationBounds.isAlgebraic_of_mem_all_valuations _ fun O o => by
    obtain ⟨u, ξ, a, b, c, -⟩ := fr O fun q => o _ (IntermediateField.algebraMap_mem _ q)
    have := mul_mem (hDivMem O u ξ 0 a b (c 0)) (pow_mem (o _ (hJMem u)) m)
    rwa [div_mul_cancel₀ _ (pow_ne_zero m (hJNe u)), show one2 τ 0 = 1 from rfl, mul_one] at this
  obtain ⟨L, hL⟩ : ∃ L : Subfield K, ∀ y, y ∈ L ↔ IsAlgebraicOverAdjoin τ y := ⟨(algebraicClosure (adjoin ℚ (Set.range τ)) K).toSubfield, fun _ => mem_algebraicClosure_iff⟩
  have hAdjoinMemL : ∀ y ∈ adjoin ℚ (Set.range τ), y ∈ L := fun y h => (hL y).2 (isAlgebraic_algebraMap (⟨y, h⟩ : adjoin ℚ (Set.range τ)))
  have hBasisMemL : ∀ a, one2 τ a ∈ L := Fin.cases (one_mem L) fun a => hAdjoinMemL _ (subset_adjoin ℚ _ ⟨a, rfl⟩)
  have hQuotMemL : ∀ u a, f * one2 τ a / J u ^ m ∈ L := fun u a => div_mem (mul_mem ((hL f).2 lo) (hBasisMemL a)) (pow_mem (hAdjoinMemL _ (hJMem u)) m)
  obtain ⟨s₀, M, H, M0, c₀⟩ := embedInterval hFirstAux.first_component hp (fun u => Finset.univ.image fun a => (⟨_, hQuotMemL u a⟩ : L)) ∅ fun O o _ => by
    obtain ⟨O', e⟩ := seriesInput.ext L.subtype O
    obtain ⟨u, ξ, a, b, c, -⟩ := fr O' fun q => L.subtype.toRatAlgHom.commutes q ▸ (e _).2 (o q)
    exact ⟨u, Finset.coe_image.trans_le (Set.image_subset_iff.2 fun i _ => (e _).1 (hDivMem O' u ξ i a b (c i)))⟩
  obtain ⟨u₀, -⟩ := fr ⊤ fun _ => trivial
  have ce : ∀ O : ValuationSubring K, ∃ (A A' : Finset K) (n : ℕ) (u : _) (ξ : K), 0 < n ∧ ξ ≠ 0 ∧ ((∀ a ∈ A, a ∈ O) ∧ ∀ b ∈ A', O.valuation b < 1) ∧
      ∀ O' : ValuationSubring K, ((∀ a ∈ A, a ∈ O') ∧ ∀ b ∈ A', O'.valuation b < 1) → ¬ O'.valuation n < 1 → (∀ i, x i ∈ O') →
        (∃ l, ¬ O'.valuation (aeval x (ψ l)) < 1) → ξ ∈ O' ∧ (∀ a, f * one2 τ a / (J u * ξ) ^ m ∈ O') ∧ (O'.valuation ξ < 1 ∨ ∀ i, O'.valuation (u.1 i) = 1) := fun O => by
    by_cases c1 : ∃ n : ℕ, 0 < n ∧ O.valuation n < 1
    · obtain ⟨n, a, b⟩ := c1
      exact ⟨∅, {(n : K)}, n, u₀, 1, a, one_ne_zero, by simpa using b, fun O' h r => (r (h.2 _ (Finset.mem_singleton_self _))).elim⟩
    have o : Over ℚ O := rat_mem_of_valuation_not_lt_one fun n a b => c1 ⟨n, a, b⟩
    by_cases c2 : ∀ i, x i ∈ O
    swap
    · obtain ⟨i, c2⟩ := not_forall.1 c2
      have n0 : x i ≠ 0 := fun z => c2 (z ▸ zero_mem O)
      exact ⟨∅, {(x i)⁻¹}, 1, u₀, 1, one_pos, one_ne_zero, ⟨by simp, fun b r => Finset.mem_singleton.1 r ▸ (outputMatrix n0).2 c2⟩,
        fun O' h _ r => ((outputMatrix n0).1 (h.2 _ (Finset.mem_singleton_self _)) (r i)).elim⟩
    by_cases hcNot : ∃ l, O.valuation (aeval x (ψ l)) = 1
    swap
    · exact ⟨∅, Finset.univ.image fun l => aeval x (ψ l), 1, u₀, 1, one_pos, one_ne_zero, ⟨by simp, Finset.forall_mem_image.2 fun l _ =>
        ((O.valuation_le_one_iff _).2 (aeval_mem_of_mem7 O o c2 _)).lt_of_ne fun r => hcNot ⟨l, r⟩⟩, fun O' h _ _ ⟨l, r⟩ => (r (h.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))).elim⟩
    obtain ⟨u, ξ, a, b, c, d⟩ := fr O o
    obtain ⟨W, hXiMem, hQuotMemW, hUMemW⟩ : ∃ W : Finset K, ξ ∈ W ∧ (∀ a, f * one2 τ a / (J u * ξ) ^ m ∈ W) ∧ ∀ i, u.1 i ∈ W ∧ (u.1 i)⁻¹ ∈ W := Eventually.exists (f := atTop) (by
      simp only [eventually_and, eventually_all, eventually_finset_mem_atTop, implies_true, and_self])
    have k : ∀ O' : ValuationSubring K, (∀ a ∈ W.filter (· ∈ O), a ∈ O') → ∀ y ∈ W, y ∈ O → y ∈ O' := fun O' h y r t => h y (Finset.mem_filter.2 ⟨r, t⟩)
    exact ⟨W.filter (· ∈ O), W.filter (O.valuation · < 1), 1, u, ξ, one_pos, a, ⟨fun _ r => (Finset.mem_filter.1 r).2, fun _ r => (Finset.mem_filter.1 r).2⟩, fun O' h _ _ _ =>
      ⟨k O' h.1 _ hXiMem b, fun i => k O' h.1 _ (hQuotMemW i) (c i), (d ⟨c2, hcNot⟩).imp (fun r => h.2 _ (Finset.mem_filter.2 ⟨hXiMem, r⟩)) fun r i => (MinorValuationBounds.valuation_eq_one_iff9 _ _).2
        (((MinorValuationBounds.valuation_eq_one_iff9 _ _).1 (r i)).imp_right (And.imp (k O' h.1 _ (hUMemW i).1) (k O' h.1 _ (hUMemW i).2)))⟩⟩
  choose A A' n u ξ n0 hXi2 c1 c2 using ce
  obtain ⟨s₁, c₁⟩ := cp K _ A A' fun O => ⟨O, c1 O⟩
  obtain ⟨S, S0, S1⟩ : ∃ S : Finset _, s₀ ⊆ S ∧ ∀ O ∈ s₁, u O ∈ S := ⟨s₀ ∪ s₁.image u, Finset.subset_union_left, fun O r => Finset.mem_union_right _ (Finset.mem_image_of_mem _ r)⟩
  obtain ⟨T, t1, t2, hBasisMemT, hJMemT, hRestMemT⟩ : ∃ T : Finset K, (∀ y ∈ H, y.1 ∈ T) ∧ f ∈ T ∧ (∀ a, one2 τ a ∈ T) ∧ (∀ u ∈ S, J u ∈ T ∧ (∀ a, f * one2 τ a / J u ^ m ∈ T) ∧ ∀ i, u.1 i ∈ T) ∧
      ∀ O ∈ s₁, ξ O ∈ T ∧ ∀ a, f * one2 τ a / (J (u O) * ξ O) ^ m ∈ T := Eventually.exists (f := atTop) (by
    simp only [eventually_and, eventually_all, eventually_all_finset, eventually_finset_mem_atTop, implies_true, and_self])
  have P0 : 0 < ∏ O ∈ s₁, n O := Finset.prod_pos fun O _ => n0 O
  obtain ⟨c, e, he⟩ : ∃ (c : ℕ) (e : Fin c → _), ∀ u ∈ S, ∃ j, e j = u := ⟨_, fun j => S.equivFin.symm j, fun u r => ⟨S.equivFin ⟨u, r⟩, by simp⟩⟩
  refine ⟨c, (∏ O ∈ s₁, n O) * M, fun j => (e j).1, fun j => J (e j), T.filter (· ∈ L), T, by positivity, lo, fun j => ⟨hJEq _, hJNe _, (e j).2.2⟩,
    fun g r => (hL g).1 (Finset.mem_filter.1 r).2, fun B F _ _ ev v hT ⟨φ, hPhiEq⟩ => ?_⟩
  have hB : ∀ y ∈ T, y ∈ L → y ∈ B := fun y a b => hT (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨a, b⟩))
  have ex : ∀ a, ∀ y ∈ B, y ≠ 0 → f * one2 τ a / y ^ m ∈ B → v (ev f * ev (one2 τ a)) = v (ev (f * one2 τ a / y ^ m)) * v (ev y) ^ m := fun a y r n t => by
    rw [← map_pow, ← map_mul, ← ev_mul hPhiEq (hB _ t2 ((hL f).2 lo)) (hB _ (hBasisMemT a) (hBasisMemL a)), show ev y ^ m = ev (y ^ m) from
      ((hPhiEq (⟨y, r⟩ ^ m)).trans ((map_pow φ _ m).trans (congrArg (· ^ m) (hPhiEq ⟨y, r⟩).symm))).symm, ← ev_mul hPhiEq t (pow_mem r m), div_mul_cancel₀ _ (pow_ne_zero m n)]
  have JB := fun u r => hB _ (hJMemT u r).1 (hAdjoinMemL _ (hJMem u))
  have hQuotB := fun u r a => hB _ ((hJMemT u r).2.1 a) (hQuotMemL u a)
  obtain ⟨ar, hAr⟩ := c₀ (B.comap L.subtype.toRatAlgHom) F (φ.comp (L.subtype.restrict (B.comap L.subtype.toRatAlgHom) B fun _ h => h)) (fun y => ev y) v
    (fun y => hPhiEq ⟨y.1, y.2⟩) (fun y r => hB _ (t1 y r) y.2) (by simp)
  refine ⟨fun ha => ?_, fun hAbsSumLe => ⟨?_, fun hMemOr v1 hx ⟨l, hψ⟩ => ?_⟩⟩
  · obtain ⟨g, r, h⟩ := ar ha
    obtain ⟨j, rfl⟩ := he g (S0 r)
    exact ⟨j, fun a => (ex a _ (JB _ (S0 r)) (hJNe _) (hQuotB _ (S0 r) a)).trans_le (mul_le_mul_of_nonneg_right ((h _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      (hQuotB _ (S0 r) a)).trans (Nat.cast_le.2 (Nat.le_mul_of_pos_left M P0))) (by positivity))⟩
  · obtain ⟨g, r, h⟩ := hAr hAbsSumLe
    obtain ⟨j, rfl⟩ := he g (S0 r)
    refine ⟨j, fun a => ?_⟩
    rw [map_mul, ex a _ (JB _ (S0 r)) (hJNe _) (hQuotB _ (S0 r) a), ← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) ((mul_le_mul_of_nonneg_right (abs_natCast_le_of_dvd hAbsSumLe (Dvd.intro_left _ rfl)) (v.nonneg _)).trans
      (h _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)) (hQuotB _ (S0 r) a)))
  · obtain ⟨O, o⟩ := stageFactor B.toSubring φ hAbsSumLe
    have o' : ∀ y ∈ B, (y ∈ O ↔ v (ev y) ≤ 1) ∧ (O.valuation y < 1 ↔ v (ev y) < 1) := fun y r => by rw [hPhiEq ⟨y, r⟩]; exact o ⟨y, r⟩
    have hTMemB : ∀ y ∈ T, y ∈ O → y ∈ B := fun y a b => by_contra fun r => ((hMemOr y a).resolve_left r).elim fun d z =>
      (outputMatrix fun w : y = 0 => r (w ▸ zero_mem B)).1 ((o' _ d).2.2 (by rw [z, map_zero]; exact one_pos)) b
    obtain ⟨O₁, r, h⟩ := c₁ O
    have hxFirst := fun i => (hx i).1
    obtain ⟨hAdjoint, hkAddTwo, hLower⟩ := c2 O₁ O h (fun z => ((o' _ (natCast_mem B _)).2.1 z).not_ge ((v1.symm.trans_le (abs_natCast_le_of_dvd hAbsSumLe ((Finset.dvd_prod_of_mem n r).mul_right _))).trans_eq
      (congrArg v ((hPhiEq (n O₁)).trans (map_natCast φ _)).symm))) (fun i => (o' _ (hxFirst i)).1.2 (hx i).2)
      ⟨l, fun z => ((o' _ (aeval_mem_of_mem7 B B.algebraMap_mem hxFirst _)).2.1 z).ne (aeval_specialize_comm hPhiEq hxFirst _ ▸ hψ)⟩
    have r' := S1 _ r
    have hJAux := hTMemB _ (hRestMemT _ r).1 hAdjoint
    have hQuotAux := fun a => hTMemB _ ((hRestMemT _ r).2 a) (hkAddTwo a)
    obtain ⟨j, q⟩ := he _ r'
    rw [← q] at r' hkAddTwo hLower hQuotAux
    rcases hLower with z | z
    · refine ⟨j, ev (ξ O₁), .inl ((o' _ hJAux).2.1 z), fun a => ?_⟩
      rw [ex a _ (mul_mem (JB _ r') hJAux) (mul_ne_zero (hJNe _) (hXi2 _)) (hQuotAux a), ev_mul hPhiEq (JB _ r') hJAux]
      exact mul_le_of_le_one_left (by positivity) ((o' _ (hQuotAux a)).1.1 (hkAddTwo a))
    · refine ⟨j, 1, .inr ⟨rfl, fun i => ?_⟩, fun a => ?_⟩
      · have w := o' _ (hB _ ((hJMemT _ r').2.2 i) (hAdjoinMemL _ ((e j).2.2 i)))
        exact le_antisymm (w.1.1 ((O.valuation_le_one_iff _).1 (z i).le)) (not_lt.1 fun t => (w.2.2 t).ne (z i))
      · rw [mul_one, ex a _ (JB _ r') (hJNe _) (hQuotB _ r' a)]
        exact mul_le_of_le_one_left (by positivity) ((o' _ (hQuotB _ r' a)).1.1 (hDivMem O _ _ a (hXi2 _) hAdjoint (hkAddTwo a)))
end ProjectiveVarieties2.D
