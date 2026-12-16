/- Reading edition
Combines reduction of bounded-degree monomials with residue field and derivation
compatibility to obtain a finitely generated rational space representing Cartier images.
-/

import P.AdditionalResults.D.DerivationFramesAndCartierReduction
import P.AdditionalResults.D.DegreeFilteredMonomialSpans
set_option autoImplicit false
noncomputable section
namespace DerivationHeights.Frame2
open Filter Submodule Finset
namespace ValuationBounds5
variable {K L ι : Type} [Field K] [Field L] [Fintype ι] {W : ValuationSubring K} {a b : K} {f : ι → K}
def ρ (W : ValuationSubring K) : W →+* upperThreshold W := IsLocalRing.residue W
theorem upper_threshold_of_core_bounds (h : a ∈ W) : residueImage2 W a = ρ W ⟨a, h⟩ := dif_pos h
theorem reduce_mul4 (h : a ∈ W) (h' : b ∈ W) : residueImage2 W (a * b) = residueImage2 W a * residueImage2 W b := by
  rw [upper_threshold_of_core_bounds h, upper_threshold_of_core_bounds h', upper_threshold_of_core_bounds (mul_mem h h'), ← map_mul]; rfl
theorem reduce_one3 : residueImage2 W 1 = 1 := (upper_threshold_of_core_bounds (one_mem W)).trans (map_one (ρ W))
theorem reduce_pow3 (h : a ∈ W) (n : ℕ) : residueImage2 W (a ^ n) = residueImage2 W a ^ n := by rw [upper_threshold_of_core_bounds h, upper_threshold_of_core_bounds (pow_mem h n), ← map_pow]; rfl
theorem reduce_sum3 (h : ∀ i, f i ∈ W) : residueImage2 W (∑ i, f i) = ∑ i, residueImage2 W (f i) := by
  rw [sum_congr rfl fun i _ => upper_threshold_of_core_bounds (h i), ← map_sum, upper_threshold_of_core_bounds (sum_mem fun i _ => h i)]
  exact congrArg _ (Subtype.ext (by simp))
theorem reduce_prod2 (h : ∀ i, f i ∈ W) : residueImage2 W (∏ i, f i) = ∏ i, residueImage2 W (f i) := by
  rw [prod_congr rfl fun i _ => upper_threshold_of_core_bounds (h i), ← map_prod, upper_threshold_of_core_bounds (prod_mem fun i _ => h i)]
  exact congrArg _ (Subtype.ext (by simp))
theorem reduce_surjective6 (x : upperThreshold W) : ∃ a ∈ W, residueImage2 W a = x :=
  let ⟨a, e⟩ := IsLocalRing.residue_surjective (R := W) x
  ⟨a.1, a.2, (upper_threshold_of_core_bounds a.2).trans e⟩
theorem reduce_image_bounded_monomials (h : ∀ i, f i ∈ W) (N : ℕ) : residueImage2 W '' monomialsUpTo2 f N = monomialsUpTo2 (residueImage2 W ∘ f) N := by
  rw [monomialsUpTo2, Set.image_image]
  exact Set.image_congr fun α _ => (reduce_prod2 fun i => pow_mem (h i) _).trans (prod_congr rfl fun i _ => reduce_pow3 (h i) _)
theorem of_ringHom_adjoin_range [boundedStrip L] (φ : K →+* L) (f : ι → K) (h : ∀ a, φ a ∈ IntermediateField.adjoin ℚ (Set.range (φ ∘ f))) : boundedStrip K :=
  haveI := φ.charZero
  { fg := ⟨(Set.finite_range f).toFinset, eq_top_iff.2 fun a _ => by
      obtain ⟨b, m, e⟩ := (IntermediateField.adjoin_map ℚ _ φ.toRatAlgHom).ge (Set.range_comp φ f ▸ h a)
      rw [Set.Finite.coe_toFinset]
      exact φ.injective e ▸ m⟩
    reg := fun a g =>
      let ⟨q, e⟩ := IntermediateField.mem_bot.1 (boundedStrip.reg (φ a) (g.algHom φ.toRatAlgHom))
      IntermediateField.mem_bot.2 ⟨q, φ.injective ((φ.toRatAlgHom.commutes q).trans e)⟩ }
end ValuationBounds5
open ValuationBounds5
theorem localPairing (reductionAxioms_holds : ReductionAxioms) (residue_degree_trace_compat : degreeTraceAndFrameReduction) : boundedRepresentatives := by
  intro W R L σ _ _ _ _ z D s G I H fr s0 hSCond hTailCond
  obtain ⟨K, _, _, y, fd, _, hy, hK⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra K L) (y : σ → K), FiniteDimensional K L ∧
      Algebra.IsSeparable K L ∧ algebraMap K L ∘ y = z ∧ ∀ a, algebraMap K L a ∈ IntermediateField.adjoin ℚ (Set.range z) :=
    ⟨_, _, _, fun i => ⟨z i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, fr.fin, fr.sep, rfl, fun a => a.2⟩
  have := of_ringHom_adjoin_range _ y (hy ▸ hK)
  have := of_ringHom_adjoin_range (algebraMap ℚ L) (0 : σ → ℚ) fun a => IntermediateField.algebraMap_mem _ a
  obtain ⟨n, m, m', du⟩ := dualValuation (k := K) (L := L)
  obtain ⟨U, fU, u1, hHLe, hOneMem, u4⟩ : ∃ U : Submodule ℚ L, U.FG ∧ G ≤ U ∧ (∀ r ∈ I, H r ≤ U) ∧ 1 ∈ U ∧ ∀ l, m l ∈ U ∧ m' l ∈ U :=
    ⟨G ⊔ I.sup H ⊔ span ℚ (insert 1 (Set.range m ∪ Set.range m')), (hSCond.sup (fg_finset_sup I H fun r _ => hTailCond r)).sup
      (fg_span (((Set.finite_range m).union (Set.finite_range m')).insert 1)), le_sup_of_le_left le_sup_left,
      fun r h => le_sup_of_le_left (le_sup_of_le_right (Finset.le_sup h)), mem_sup_right (subset_span (.inl rfl)),
      fun l => ⟨mem_sup_right (subset_span (.inr (.inl ⟨l, rfl⟩))), mem_sup_right (subset_span (.inr (.inr ⟨l, rfl⟩)))⟩⟩
  obtain ⟨d, e, d0, -, hd⟩ := den ((fU.mul (fU.mul fU)).map ((algebraMap K L).toAddMonoidHom.comp
    (Algebra.trace K L).toAddMonoidHom).toRatLinearMap) (by rintro _ ⟨x, -, rfl⟩; exact hK _)
  refine ⟨(Q ℚ z (e * 3) * U).map (LinearMap.mulLeft ℚ (d⁻¹ ^ 3)), ((fg_span (finite_monomials_of_degree_le _ _)).mul fU).map _, ?_⟩
  obtain ⟨a1, a2, a3, -⟩ := reductionAxioms_holds W R ℚ L
  unfold Good
  filter_upwards [a1, (reductionAxioms_holds W R K L).1, (residue_degree_trace_compat W R K L).1 fd, a3 _ (finite_monomials_of_degree_le z e), eventually_all.2 fun i => R.mem L (z i),
    eventually_all.2 fun i => (R.mem L (m i)).and (R.mem L (m' i)), R.mem L d, R.mem L d⁻¹,
    show {p | p.Prime} ∈ primesAtTop from mem_inf_of_right (mem_principal_self _)]
    with p ⟨_, c1, c2⟩ ⟨⟨o⟩, finiteness_branch_of_auxiliary_results, _⟩ b1 b2 wz hMemPair wd hUnitMem8 hp o' C hC j r hr q g hg
  obtain ⟨hFinrankEq, hScaledBound⟩ := @b1 o
  have : FiniteDimensional (upperThreshold (W K p)) (upperThreshold (W L p)) := Module.finite_of_finrank_pos (hFinrankEq ▸ Module.finrank_pos)
  have t0 : ∀ a ∈ W L p, algebraMap K L (Algebra.trace K L a) ∈ W L p ∧
      o.β (Algebra.trace _ _ (residueImage2 (W L p) a)) = residueImage2 _ (algebraMap K L (Algebra.trace K L a)) := fun a h =>
    ⟨o.bounded_of_le9.1.ge (hScaledBound a h).1, (congrArg o.β (hScaledBound a h).2).trans (o.bounded_of_le9.2 _)⟩
  have hMemLift : ∀ {V : Submodule ℚ L} {x}, x ∈ V → residueImage2 _ x ∈ residueImageSpan (W ℚ p) (W L p) V := fun h => subset_span ⟨_, h, rfl⟩
  have hLiftMono : ∀ {V : Submodule ℚ L}, V ≤ U → residueImageSpan (W ℚ p) (W L p) V ≤ residueImageSpan _ _ U := fun h => span_mono (Set.image_mono h)
  have := pow_three_mul_map_mem_mul_of_mem_pow_mul (τ := o.β.toAddMonoidHom.comp (Algebra.trace (upperThreshold (W K p)) (upperThreshold (W L p))).toAddMonoidHom) (d := residueImage2 _ d) (e := e) hp hC.lin
    hC.mon hC.gen o.β.range (by
      rintro _ ⟨c, rfl⟩ x
      exact (congrArg o.β (map_smul (Algebra.trace _ _) c x)).trans (map_mul _ _ _))
    (fun x => (congrArg o.β (trace_pow_char hp x)).trans (map_pow _ _ _)) (fun x => ⟨_, rfl⟩) (fun i => ⟨_, (o.bounded_of_le9.2 (y i)).trans (congrArg _ (congrFun hy i))⟩)
    (m := residueImage2 _ ∘ m) (m' := residueImage2 _ ∘ m') (fun x => by
      obtain ⟨x, h, rfl⟩ := reduce_surjective6 x
      have t := fun l => t0 _ (mul_mem (hMemPair l).1 h)
      refine ((congrArg _ (du x)).trans (reduce_sum3 fun l => mul_mem (t l).1 (hMemPair l).2)).trans (sum_congr rfl fun l _ => ?_)
      rw [reduce_mul4 (t l).1 (hMemPair l).2, ← (t l).2, reduce_mul4 (hMemPair l).1 h]; rfl)
    (reduce_one3 (W := W L p) ▸ hMemLift hOneMem) (fun l => ⟨hMemLift (u4 l).1, hMemLift (u4 l).2⟩) (fun a h b h' c h'' => by
      obtain ⟨a, i, w, rfl⟩ := (a2 p U a).1 h
      obtain ⟨b, i', w', rfl⟩ := (a2 p U b).1 h'
      obtain ⟨c, i'', w'', rfl⟩ := (a2 p U c).1 h''
      have t := t0 _ (mul_mem w (mul_mem w' w''))
      rw [← reduce_mul4 w' w'', ← reduce_mul4 w (mul_mem w' w''), Q, ← reduce_image_bounded_monomials wz, ← b2.1]
      have := hMemLift (hd (algebraMap K L (Algebra.trace K L (a * (b * c)))) ⟨_, mul_mem_mul i (mul_mem_mul i' i''), rfl⟩)
      rw [reduce_mul4 wd t.1, ← t.2] at this
      exact this)
    (show j ≤ p by nlinarith) (mul_le_mul' (pow_le_pow_left' (hLiftMono u1) j) (hLiftMono (hHLe r hr)) hg)
  obtain ⟨x, i, w, v⟩ := (a2 p (Q ℚ z (e * 3) * U) _).1 (mul_le.2 (fun a h b h' => by
    rw [Q, ← reduce_image_bounded_monomials wz] at h
    obtain ⟨a, i, w, rfl⟩ := (a2 p (Q ℚ z (e * 3)) a).1 (span_mono (Set.image_mono subset_span) h)
    obtain ⟨b, i', w', rfl⟩ := (a2 p U b).1 h'
    exact reduce_mul4 w w' ▸ hMemLift (mul_mem_mul i i')) this)
  exact ⟨_, ⟨x, i, rfl⟩, (reduce_mul4 (pow_mem hUnitMem8 3) w).trans (by
    rw [v, reduce_pow3 hUnitMem8, ← mul_assoc, ← mul_pow, ← reduce_mul4 hUnitMem8 wd, inv_mul_cancel₀ d0, reduce_one3, one_pow, one_mul])⟩
end DerivationHeights.Frame2
