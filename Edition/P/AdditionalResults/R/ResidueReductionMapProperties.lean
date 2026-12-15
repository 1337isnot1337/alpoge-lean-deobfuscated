/- Reading edition
Develops the reduction map from a field to the residue field of a valuation subring,
covering ring operations, inverses, determinants, induced additive maps, scalar
compatibility, and reductions of linearly independent combinations.
-/

import P.AdditionalResults.M.ModPReductionHypothesisStatements
set_option autoImplicit false

namespace DerivationHeights.ModPReduction.ResidueBasis
open DerivationHeights.Frame2 hiding boundedStrip ValuationFamily IntegralChangeOfBasis DefiningMatrixHeightBound ForAllFieldPairs ReductionAxioms degreeTraceAndFrameReduction ReductionPreservesFrame Good IsUniformizingCoord ForAllGaloisExtensions boundedRepresentatives DescendingChainBound EquationHeightBound LogDerivativeBound2 productSpaceJacobianBound cartierReductionImpliesProductBound stabilityAndProductBoundImplyMatrix
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter
noncomputable section
variable {K K' ι : Type} [Field K] [Field K'] {W : ValuationSubring K} {W' : ValuationSubring K'} {a b : K}

def ρ (W : ValuationSubring K) : W →+* upperThreshold W := IsLocalRing.residue W
theorem upper_threshold_of_core_bounds (h : a ∈ W) : residueImage2 W a = ρ W ⟨a, h⟩ := dif_pos h
theorem reduce_of_not_mem4 (h : a ∉ W) : residueImage2 W a = 0 := dif_neg h
theorem reduce_zero3 : residueImage2 W 0 = 0 := (upper_threshold_of_core_bounds (zero_mem W)).trans (map_zero (ρ W))
theorem reduce_one3 : residueImage2 W 1 = 1 := (upper_threshold_of_core_bounds (one_mem W)).trans (map_one (ρ W))
theorem reduce_add4 (ha : a ∈ W) (hb : b ∈ W) : residueImage2 W (a + b) = residueImage2 W a + residueImage2 W b := by
  rw [upper_threshold_of_core_bounds ha, upper_threshold_of_core_bounds hb, upper_threshold_of_core_bounds (add_mem ha hb), ← map_add]; rfl
theorem reduce_sub3 (ha : a ∈ W) (hb : b ∈ W) : residueImage2 W (a - b) = residueImage2 W a - residueImage2 W b := by
  rw [upper_threshold_of_core_bounds ha, upper_threshold_of_core_bounds hb, upper_threshold_of_core_bounds (sub_mem ha hb), ← map_sub]; rfl
theorem reduce_mul4 (ha : a ∈ W) (hb : b ∈ W) : residueImage2 W (a * b) = residueImage2 W a * residueImage2 W b := by
  rw [upper_threshold_of_core_bounds ha, upper_threshold_of_core_bounds hb, upper_threshold_of_core_bounds (mul_mem ha hb), ← map_mul]; rfl
theorem reduce_pow3 (ha : a ∈ W) (n : ℕ) : residueImage2 W (a ^ n) = residueImage2 W a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, reduce_one3]
  | succ n ih => rw [pow_succ, pow_succ, reduce_mul4 (pow_mem ha n) ha, ih]
theorem reduce_natCast3 (n : ℕ) : residueImage2 W n = n := by
  induction n with
  | zero => rw [Nat.cast_zero, Nat.cast_zero, reduce_zero3]
  | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, reduce_add4 (natCast_mem W n) (one_mem W), ih, reduce_one3]
theorem reduce_sum3 (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ W) : residueImage2 W (∑ i ∈ s, f i) = ∑ i ∈ s, residueImage2 W (f i) := by
  induction s using Finset.cons_induction with
  | empty => exact reduce_zero3
  | cons i s n ih =>
    have k := fun j m => h j (Finset.mem_cons_of_mem m)
    rw [Finset.sum_cons, Finset.sum_cons, reduce_add4 (h i (Finset.mem_cons_self _ _)) (sum_mem k), ih k]
theorem reduce_prod2 (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ W) : residueImage2 W (∏ i ∈ s, f i) = ∏ i ∈ s, residueImage2 W (f i) := by
  induction s using Finset.cons_induction with
  | empty => exact reduce_one3
  | cons i s n ih =>
    have k := fun j m => h j (Finset.mem_cons_of_mem m)
    rw [Finset.prod_cons, Finset.prod_cons, reduce_mul4 (h i (Finset.mem_cons_self _ _)) (prod_mem k), ih k]
theorem reduce_surjective2 (x : upperThreshold W) : ∃ a ∈ W, residueImage2 W a = x :=
  let ⟨y, e⟩ := IsLocalRing.residue_surjective (R := W) x; ⟨y, y.2, (upper_threshold_of_core_bounds y.2).trans e⟩
theorem reduce_eq_zero_iff8 (h : a ∈ W) : residueImage2 W a = 0 ↔ W.valuation a < 1 := by
  rw [upper_threshold_of_core_bounds h]; exact (IsLocalRing.residue_eq_zero_iff _).trans (W.valuation_lt_one_iff ⟨a, h⟩)
theorem mem_of_reduce_ne_zero (h : residueImage2 W a ≠ 0) : a ∈ W := by_contra fun n => h (reduce_of_not_mem4 n)
theorem valuation_eq_one_of_reduce_ne_zero (h : residueImage2 W a ≠ 0) : W.valuation a = 1 :=
  ((W.valuation_le_one_iff a).2 (mem_of_reduce_ne_zero h)).eq_of_not_lt (mt (reduce_eq_zero_iff8 (mem_of_reduce_ne_zero h)).2 h)
theorem ne_zero_of_reduce_ne_zero (h : residueImage2 W a ≠ 0) : a ≠ 0 := fun z => h (z ▸ reduce_zero3)
theorem inv_mem_of_reduce_ne_zero (h : residueImage2 W a ≠ 0) : a⁻¹ ∈ W := (W.valuation_le_one_iff _).1 (by rw [map_inv₀, valuation_eq_one_of_reduce_ne_zero h, inv_one])
theorem scaleParameter (z : a ≠ 0) (h : a ∈ W) (i : a⁻¹ ∈ W) : residueImage2 W a ≠ 0 :=
  left_ne_zero_of_mul_eq_one (b := residueImage2 W a⁻¹) (by rw [← reduce_mul4 h i, mul_inv_cancel₀ z, reduce_one3])
theorem reduce_inv2 (h : residueImage2 W a ≠ 0) : residueImage2 W a⁻¹ = (residueImage2 W a)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← reduce_mul4 (mem_of_reduce_ne_zero h) (inv_mem_of_reduce_ne_zero h), mul_inv_cancel₀ (ne_zero_of_reduce_ne_zero h), reduce_one3])
theorem reduce_det_of_entries_mem [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (h : ∀ i j, M i j ∈ W) : residueImage2 W M.det = (M.map (residueImage2 W)).det := by
  let M' : Matrix ι ι W := Matrix.of fun i j => ⟨_, h i j⟩
  have e : M.det = (M'.det : K) := (W.subtype.map_det M').symm
  rw [e, upper_threshold_of_core_bounds M'.det.2]
  exact ((ρ W).map_det M').trans (congrArg Matrix.det (Matrix.ext fun i j => (upper_threshold_of_core_bounds (h i j)).symm))
theorem exists_residue_addHom_lift2 (T : K →+ K') (h : ∀ a ∈ W, T a ∈ W') (z : ∀ a ∈ W, residueImage2 W a = 0 → residueImage2 W' (T a) = 0) :
    ∃ T' : upperThreshold W →+ upperThreshold W', ∀ a ∈ W, T' (residueImage2 W a) = residueImage2 W' (T a) := by
  choose s s1 s2 using reduce_surjective2 (W := W)
  have k : ∀ a ∈ W, residueImage2 W' (T (s (residueImage2 W a))) = residueImage2 W' (T a) := fun a m => by
    rw [← sub_eq_zero, ← reduce_sub3 (h _ (s1 _)) (h a m), ← map_sub]
    exact z _ (sub_mem (s1 _) m) (by rw [reduce_sub3 (s1 _) m, s2, sub_self])
  refine ⟨AddMonoidHom.mk' (fun x => residueImage2 W' (T (s x))) fun x y => ?_, k⟩
  have := k _ (add_mem (s1 x) (s1 y))
  rwa [reduce_add4 (s1 x) (s1 y), s2, s2, map_add, reduce_add4 (h _ (s1 x)) (h _ (s1 y))] at this
theorem exists_matrixScaleBound_of_comap2 (α : K →+* K') (h : W'.comap α = W) : ∃ β, CompatibleReduction W W' α β := by
  have m : ∀ a, α a ∈ W' ↔ a ∈ W := fun a => SetLike.ext_iff.1 h a
  obtain ⟨T, k⟩ := exists_residue_addHom_lift2 (W := W) (W' := W') α.toAddMonoidHom (fun a => (m a).2) fun a ha z => by_contra fun n =>
    scaleParameter (fun y => ne_zero_of_reduce_ne_zero n (by rw [y]; exact map_zero α)) ha ((m _).1 (by rw [map_inv₀]; exact inv_mem_of_reduce_ne_zero n)) z
  replace k : ∀ a ∈ W, T (residueImage2 W a) = residueImage2 W' (α a) := k
  have hTOne : T 1 = 1 := by rw [← reduce_one3, k _ (one_mem W), map_one, reduce_one3]
  have hTMul : ∀ x y, T (x * y) = T x * T y := fun x y => by
    obtain ⟨x, hx, rfl⟩ := reduce_surjective2 x
    obtain ⟨y, hy, rfl⟩ := reduce_surjective2 y
    rw [← reduce_mul4 hx hy, k _ (mul_mem hx hy), k _ hx, k _ hy, map_mul, reduce_mul4 ((m _).2 hx) ((m _).2 hy)]
  refine ⟨⟨⟨⟨T, hTOne⟩, hTMul⟩, map_zero T, map_add T⟩, h, fun a => ?_⟩
  by_cases ha : a ∈ W
  · exact k a ha
  · rw [reduce_of_not_mem4 ha, reduce_of_not_mem4 (mt (m a).1 ha), map_zero]

section
variable [Algebra K K'] [o : Corresponds W W'] {g : K'}
theorem algebraMap_reduce (a : K) : algebraMap (upperThreshold W) (upperThreshold W') (residueImage2 W a) = residueImage2 W' (algebraMap K K' a) := o.bounded_of_le9.2 a
theorem algebraMap_mem_iff3 : algebraMap K K' a ∈ W' ↔ a ∈ W := SetLike.ext_iff.1 o.bounded_of_le9.1 a
theorem smul_mem' (h : a ∈ W) (k : g ∈ W') : a • g ∈ W' := by rw [Algebra.smul_def]; exact mul_mem (algebraMap_mem_iff3.2 h) k
theorem reduce_smul4 (h : a ∈ W) (k : g ∈ W') : residueImage2 W' (a • g) = residueImage2 W a • residueImage2 W' g := by
  rw [Algebra.smul_def, Algebra.smul_def, algebraMap_reduce, reduce_mul4 (algebraMap_mem_iff3.2 h) k]
theorem reduce_mem_frobeniusLift {U : Submodule K K'} (h : g ∈ U) : residueImage2 W' g ∈ residueImageSpan W W' U := Submodule.subset_span ⟨g, h, rfl⟩
theorem reduced_span_mono {U U' : Submodule K K'} (h : U ≤ U') : residueImageSpan W W' U ≤ residueImageSpan W W' U' := Submodule.span_mono (Set.image_mono h)
theorem lift_top2 : residueImageSpan W W' ⊤ = ⊤ := top_unique fun x _ => let ⟨_, _, e⟩ := reduce_surjective2 x; e ▸ reduce_mem_frobeniusLift trivial
variable (g : ι → K') (li : LinearIndependent (upperThreshold W) (residueImage2 W' ∘ g)) (s : Finset ι) (c : ι → K)
include li
theorem mem_of_linearIndependent (i : ι) : g i ∈ W' := mem_of_reduce_ne_zero (li.ne_zero i)
theorem reduce_sum_smul2 (h : ∀ i ∈ s, c i ∈ W) : residueImage2 W' (∑ i ∈ s, c i • g i) = ∑ i ∈ s, residueImage2 W (c i) • residueImage2 W' (g i) := by
  rw [reduce_sum3 _ _ fun i m => smul_mem' (h i m) (mem_of_linearIndependent g li i)]
  exact Finset.sum_congr rfl fun i m => reduce_smul4 (h i m) (mem_of_linearIndependent g li i)
theorem exists_normalized_scaling : ∃ (q : K) (c' : ι → K), (∀ i ∈ s, c' i ∈ W ∧ c i = q * c' i) ∧
    ∑ i ∈ s, c i • g i = algebraMap K K' q * ∑ i ∈ s, c' i • g i ∧ (q = 0 ∨ residueImage2 W' (∑ i ∈ s, c' i • g i) ≠ 0) := by
  suffices H : ∃ (q : K) (c' : ι → K), (∀ i ∈ s, c' i ∈ W ∧ c i = q * c' i) ∧ (q = 0 ∨ residueImage2 W' (∑ i ∈ s, c' i • g i) ≠ 0) by
    obtain ⟨q, c', h, k⟩ := H
    refine ⟨q, c', h, ?_, k⟩
    rw [← Algebra.smul_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i m => by rw [(h i m).2, mul_smul]
  by_cases h : ∀ i ∈ s, c i = 0
  · exact ⟨0, 0, fun i m => ⟨zero_mem W, by rw [h i m, zero_mul]⟩, .inl rfl⟩
  obtain ⟨i₀, h⟩ := not_forall.1 h
  obtain ⟨m₀, h⟩ := Classical.not_imp.1 h
  obtain ⟨j, m, k⟩ := s.exists_max_image (fun i => W.valuation (c i)) ⟨i₀, m₀⟩
  have z : c j ≠ 0 := fun z => h (by simpa [z] using k i₀ m₀)
  have l : ∀ i ∈ s, c i / c j ∈ W := fun i x => (W.valuation_le_one_iff _).1 (by
    rw [map_div₀]; exact div_le_one_of_le₀ (k i x) zero_le)
  refine ⟨c j, fun i => c i / c j, fun i x => ⟨l i x, (mul_div_cancel₀ _ z).symm⟩, .inr fun e => ?_⟩
  rw [reduce_sum_smul2 g li s _ l] at e
  have := linearIndependent_iff'.1 li s (fun i => residueImage2 W (c i / c j)) e j m
  rw [div_self z, reduce_one3] at this
  exact one_ne_zero this
theorem coord2 (h : ∑ i ∈ s, c i • g i ∈ W') : ∀ i ∈ s, c i ∈ W := fun i m => by
  obtain ⟨q, c', k, e, u⟩ := exists_normalized_scaling g li s c
  rw [(k i m).2]
  refine mul_mem ?_ (k i m).1
  rcases u with rfl | u
  · exact zero_mem W
  · have := mul_mem h (inv_mem_of_reduce_ne_zero u)
    rw [e, mul_inv_cancel_right₀ (ne_zero_of_reduce_ne_zero u)] at this
    exact algebraMap_mem_iff3.1 this
end
theorem expTower {K'' : Type} [Field K''] {W'' : ValuationSubring K''} [Algebra K K'] [Algebra K' K''] [Algebra K K''] [Corresponds W W'] [Corresponds W' W'']
    [Corresponds W W''] (h : IsScalarTower K K' K'') : IsScalarTower (upperThreshold W) (upperThreshold W') (upperThreshold W'') := IsScalarTower.of_algebraMap_eq fun x => by
  obtain ⟨a, -, rfl⟩ := reduce_surjective2 x
  rw [algebraMap_reduce, algebraMap_reduce, algebraMap_reduce, ← IsScalarTower.algebraMap_apply]
theorem eventually_reduce_ne_zero2 {𝒲 : ValuationFamily 𝕜} (r : IntegralChangeOfBasis 𝒲) [Algebra 𝕜 K] [boundedStrip 𝕜 K] (z : a ≠ 0) : ∀ᶠ p in primesAtTop, residueImage2 (𝒲 K p) a ≠ 0 :=
  ((r.mem K a).and (r.mem K a⁻¹)).mono fun _ h => scaleParameter z h.1 h.2
theorem self4 : boundedStrip 𝕜 𝕜 := ⟨⟨∅, Subsingleton.elim _ _⟩, fun a _ => (⊥ : IntermediateField 𝕜 𝕜).algebraMap_mem a⟩

end
end DerivationHeights.ModPReduction.ResidueBasis
