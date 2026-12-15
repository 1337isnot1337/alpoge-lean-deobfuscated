/- Reading edition
Develops reduction of field elements into residue fields of valuation subrings, proving
ring homomorphism rules, span and adjunction compatibility, and eventual behaviour over
large primes for finitely generated extensions.
-/

import P.AdditionalResults.M.ModPReductionHypothesisStatements
set_option autoImplicit false

namespace DerivationHeights.ModPReduction
open DerivationHeights.Frame2 hiding boundedStrip ValuationFamily IntegralChangeOfBasis DefiningMatrixHeightBound ForAllFieldPairs ReductionAxioms degreeTraceAndFrameReduction ReductionPreservesFrame Good IsUniformizingCoord ForAllGaloisExtensions boundedRepresentatives DescendingChainBound EquationHeightBound LogDerivativeBound2 productSpaceJacobianBound cartierReductionImpliesProductBound stabilityAndProductBoundImplyMatrix
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open IntermediateField Filter Submodule IsLocalRing
noncomputable section
namespace Preliminaries12
section
variable {K K' : Type} [Field K] [Field K'] {W : ValuationSubring K} {W' : ValuationSubring K'} {a b : K}
def limitForm (W : ValuationSubring K) : W →+* upperThreshold W := residue W
theorem reduce_of_mem2 (h : a ∈ W) : residueImage2 W a = limitForm W ⟨a, h⟩ := dif_pos h
theorem reduce_coe2 (a : W) : residueImage2 W a = limitForm W a := dif_pos a.2
theorem reduce_of_not_mem2 (h : a ∉ W) : residueImage2 W a = 0 := dif_neg h
theorem reduce_zero3 : residueImage2 W 0 = 0 := (reduce_coe2 0).trans (map_zero _)
theorem reduce_one3 : residueImage2 W 1 = 1 := (reduce_coe2 1).trans (map_one _)
theorem reduce_add4 (h : a ∈ W) (k : b ∈ W) : residueImage2 W (a + b) = residueImage2 W a + residueImage2 W b :=
  (reduce_coe2 ((⟨a, h⟩ : W) + ⟨b, k⟩)).trans (by rw [map_add, reduce_of_mem2 h, reduce_of_mem2 k])
theorem reduce_sub3 (h : a ∈ W) (k : b ∈ W) : residueImage2 W (a - b) = residueImage2 W a - residueImage2 W b :=
  (reduce_coe2 ((⟨a, h⟩ : W) - ⟨b, k⟩)).trans (by rw [map_sub, reduce_of_mem2 h, reduce_of_mem2 k])
theorem reduce_mul4 (h : a ∈ W) (k : b ∈ W) : residueImage2 W (a * b) = residueImage2 W a * residueImage2 W b :=
  (reduce_coe2 ((⟨a, h⟩ : W) * ⟨b, k⟩)).trans (by rw [map_mul, reduce_of_mem2 h, reduce_of_mem2 k])
theorem reduce_pow3 (h : a ∈ W) (n : ℕ) : residueImage2 W (a ^ n) = residueImage2 W a ^ n := (reduce_coe2 ((⟨a, h⟩ : W) ^ n)).trans (by rw [map_pow, reduce_of_mem2 h])
theorem reduce_sum3 {ι : Type} (s : Finset ι) {f : ι → K} (h : ∀ i, f i ∈ W) : residueImage2 W (∑ i ∈ s, f i) = ∑ i ∈ s, residueImage2 W (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact reduce_zero3
  | insert a s n ih => rw [Finset.sum_insert n, Finset.sum_insert n, reduce_add4 (h a) (sum_mem fun i _ => h i), ih]
theorem reduce_prod2 {ι : Type} (s : Finset ι) {f : ι → K} (h : ∀ i, f i ∈ W) : residueImage2 W (∏ i ∈ s, f i) = ∏ i ∈ s, residueImage2 W (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact reduce_one3
  | insert a s n ih => rw [Finset.prod_insert n, Finset.prod_insert n, reduce_mul4 (h a) (prod_mem fun i _ => h i), ih]
theorem reduce_surjective2 (x : upperThreshold W) : ∃ a ∈ W, residueImage2 W a = x := let ⟨a, e⟩ := residue_surjective (R := W) x; ⟨a, a.2, (reduce_coe2 a).trans e⟩
theorem reduce_eq_zero_iff_val_lt_one (h : a ∈ W) : residueImage2 W a = 0 ↔ W.valuation a < 1 := by
  rw [reduce_of_mem2 h]; exact (residue_eq_zero_iff _).trans (W.valuation_lt_one_iff ⟨a, h⟩)
theorem reduce_eq_zero_iff_inv_not_mem2 (h : a ∈ W) : residueImage2 W a = 0 ↔ a = 0 ∨ a⁻¹ ∉ W := (reduce_eq_zero_iff_val_lt_one h).trans (W.mem_nonunits_iff.symm.trans W.mem_nonunits_iff_or)
theorem reduce_inv2 (a : K) : residueImage2 W a⁻¹ = (residueImage2 W a)⁻¹ := by
  by_cases z : a = 0
  · simp [z, reduce_zero3]
  by_cases h : a ∈ W <;> by_cases k : a⁻¹ ∈ W
  · exact eq_inv_of_mul_eq_one_left (by rw [← reduce_mul4 k h, inv_mul_cancel₀ z, reduce_one3])
  · rw [reduce_of_not_mem2 k, (reduce_eq_zero_iff_inv_not_mem2 h).2 (.inr k), inv_zero]
  · rw [reduce_of_not_mem2 h, (reduce_eq_zero_iff_inv_not_mem2 k).2 (.inr (by rwa [inv_inv])), inv_zero]
  · exact ((W.mem_or_inv_mem a).elim h k).elim
theorem perfectField_residue {W : ValuationSubring 𝕜} {p : ℕ} [hp : Fact p.Prime] [CharP (upperThreshold W) p] : PerfectField (upperThreshold W) := by
  let := ZMod.algebra (upperThreshold W) p
  have : Algebra.IsAlgebraic (ZMod p) (upperThreshold W) := ⟨fun x => by
    obtain ⟨a, h, rfl⟩ := reduce_surjective2 x
    obtain ⟨f, n, e⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ 𝕜).2 (Algebra.IsAlgebraic.isAlgebraic a)
    refine ⟨f.primPart.map (Int.castRingHom _), fun z => (Nat.prime_iff_prime_int.1 hp.1).not_unit (f.isPrimitive_primPart _
      ((Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
        (by simpa using congrArg (·.coeff i) z))), ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, reduce_of_mem2 h, RingHom.ext_int (RingHom.comp _ _) ((limitForm W).comp (Int.castRingHom W)),
      ← Polynomial.hom_eval₂, W.subtype_injective (a₂ := 0) ((Polynomial.hom_eval₂ _ _ W.subtype _).trans (by
        rw [RingHom.ext_int (RingHom.comp _ _) (algebraMap ℤ 𝕜)]; exact Polynomial.aeval_primPart_eq_zero n e)), map_zero]⟩
  exact Algebra.IsAlgebraic.perfectField (ZMod p)
theorem exists_residue_map_of_comap {α : K →+* K'} (e : W'.comap α = W) : ∃ β, CompatibleReduction W W' α β := by
  subst e
  refine ⟨Ideal.Quotient.lift _ ((limitForm W').comp ((α.comp (W'.comap α).subtype).codRestrict W' fun a => a.2)) fun a h =>
    (reduce_of_mem2 (W := W') (a := α a) a.2).symm.trans ((reduce_eq_zero_iff_inv_not_mem2 (W := W') (a := α a) a.2).2 (((reduce_eq_zero_iff_inv_not_mem2 a.2).1 ((reduce_coe2 a).trans ((residue_eq_zero_iff a).2 h))).imp
      (fun z => by rw [z, map_zero]) fun z t => z (show α _ ∈ W' by rwa [map_inv₀]))), rfl, fun a => ?_⟩
  by_cases h : a ∈ W'.comap α
  · rw [reduce_of_mem2 h, reduce_of_mem2 (show α a ∈ W' from h)]; rfl
  · rw [reduce_of_not_mem2 h, reduce_of_not_mem2 (show α a ∉ W' from h)]; exact RingHom.map_zero _
variable [Algebra K K'] [o : Corresponds W W'] {g : K'} {U : Submodule K K'}
theorem algebraMap_mem_iff2 : algebraMap K K' a ∈ W' ↔ a ∈ W := by rw [← o.bounded_of_le9.1]; rfl
theorem reduce_algebraMap2 (a : K) : residueImage2 W' (algebraMap K K' a) = algebraMap (upperThreshold W) (upperThreshold W') (residueImage2 W a) := (o.bounded_of_le9.2 a).symm
theorem smul_mem7 (h : a ∈ W) (k : g ∈ W') : a • g ∈ W' := (Algebra.smul_def a g).symm ▸ mul_mem (algebraMap_mem_iff2.2 h) k
theorem reduce_smul4 (h : a ∈ W) (k : g ∈ W') : residueImage2 W' (a • g) = residueImage2 W a • residueImage2 W' g := by
  rw [Algebra.smul_def, Algebra.smul_def, reduce_mul4 (algebraMap_mem_iff2.2 h) k, reduce_algebraMap2 (W := W)]
theorem mem_reduceSpan_iff {x : upperThreshold W'} : x ∈ residueImageSpan W W' U ↔ ∃ g ∈ U, g ∈ W' ∧ residueImage2 W' g = x := by
  refine ⟨fun h => ?_, fun ⟨g, a, _, e⟩ => subset_span ⟨g, a, e⟩⟩
  induction h using span_induction with
  | mem x h =>
    obtain ⟨g, a, rfl⟩ := h
    by_cases k : g ∈ W'
    exacts [⟨g, a, k, rfl⟩, ⟨0, zero_mem _, zero_mem _, reduce_zero3.trans (reduce_of_not_mem2 k).symm⟩]
  | zero => exact ⟨0, zero_mem _, zero_mem _, reduce_zero3⟩
  | add x y _ _ a b =>
    obtain ⟨g, a, c, rfl⟩ := a
    obtain ⟨g', b, d, rfl⟩ := b
    exact ⟨_, add_mem a b, add_mem c d, reduce_add4 c d⟩
  | smul c x _ a =>
    obtain ⟨g, a, b, rfl⟩ := a
    obtain ⟨t, d, rfl⟩ := reduce_surjective2 c
    exact ⟨_, U.smul_mem t a, smul_mem7 d b, reduce_smul4 d b⟩
variable {ι : Type} {f : ι → K'}
theorem reduce_linear_combination (s : Finset ι) (h : ∀ i, f i ∈ W') {c : ι → K} (k : ∀ i, c i ∈ W) :
    ∑ i ∈ s, c i • f i ∈ W' ∧ residueImage2 W' (∑ i ∈ s, c i • f i) = ∑ i ∈ s, residueImage2 W (c i) • residueImage2 W' (f i) :=
  ⟨sum_mem fun i _ => smul_mem7 (k i) (h i), (reduce_sum3 s fun i => smul_mem7 (k i) (h i)).trans
    (Finset.sum_congr rfl fun i _ => reduce_smul4 (k i) (h i))⟩
theorem binaryEquiv [Fintype ι] (h : ∀ i, f i ∈ W') (l : LinearIndependent (upperThreshold W) (residueImage2 W' ∘ f)) (c : ι → K) (z : c ≠ 0) :
    ∃ j, c j ≠ 0 ∧ (∀ i, (c j)⁻¹ * c i ∈ W) ∧ residueImage2 W' (∑ i, ((c j)⁻¹ * c i) • f i) ≠ 0 := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 z
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, m⟩ := Finite.exists_max fun i => W.valuation (c i)
  have hcNe7 : c j ≠ 0 := fun e => n (by simpa [e] using m i)
  have k : ∀ i, (c j)⁻¹ * c i ∈ W := fun i => (W.valuation_le_one_iff _).1 (by
    rw [map_mul, map_inv₀]; exact inv_mul_le_one_of_le₀ (m i) zero_le)
  refine ⟨j, hcNe7, k, fun e => ?_⟩
  have := Fintype.linearIndependent_iff.1 l _ ((reduce_linear_combination _ h k).2.symm.trans e) j
  rw [inv_mul_cancel₀ hcNe7, reduce_one3] at this
  exact one_ne_zero this
theorem co [Fintype ι] (h : ∀ i, f i ∈ W') (l : LinearIndependent (upperThreshold W) (residueImage2 W' ∘ f)) {c : ι → K} (k : ∑ i, c i • f i ∈ W') :
    (∀ i, c i ∈ W) ∧ (residueImage2 W' (∑ i, c i • f i) = 0 → ∀ i, residueImage2 W (c i) = 0) := by
  suffices t : ∀ i, c i ∈ W from ⟨t, fun e => Fintype.linearIndependent_iff.1 l _ ((reduce_linear_combination _ h t).2.symm.trans e)⟩
  by_cases z : c = 0
  · simp [z]
  obtain ⟨j, hcNe7, a, b⟩ := binaryEquiv h l c z
  have : c j ∈ W := by_contra fun n => b (by
    simp only [mul_smul, ← Finset.smul_sum]
    rw [reduce_smul4 ((W.mem_or_inv_mem _).resolve_left n) k, reduce_inv2, reduce_of_not_mem2 n, inv_zero, zero_smul])
  exact fun i => mul_inv_cancel_left₀ hcNe7 (c i) ▸ mul_mem this (a i)
theorem reduceSpan_le_span [Fintype ι] (h : ∀ i, f i ∈ W') (l : LinearIndependent (upperThreshold W) (residueImage2 W' ∘ f)) :
    residueImageSpan W W' (span K (Set.range f)) ≤ span _ (Set.range (residueImage2 W' ∘ f)) := fun x k => by
  obtain ⟨g, a, b, rfl⟩ := mem_reduceSpan_iff.1 k
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun K).1 a
  rw [(reduce_linear_combination _ h (co h l b).1).2]
  exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
theorem gauss_norm_mul (h : ∀ i, f i ∈ W') (l : AlgebraicIndependent (upperThreshold W) (residueImage2 W' ∘ f)) (k : g ∈ adjoin K (Set.range f)) :
    residueImage2 W' g ∈ adjoin (upperThreshold W) (Set.range (residueImage2 W' ∘ f)) := by
  have m : ∀ μ : ι →₀ ℕ, (μ.prod fun i n => f i ^ n) ∈ W' ∧ residueImage2 W' (μ.prod fun i n => f i ^ n) = μ.prod fun i n => residueImage2 W' (f i) ^ n := fun μ =>
    ⟨prod_mem fun i _ => pow_mem (h i) _, (reduce_prod2 _ fun i => pow_mem (h i) _).trans (Finset.prod_congr rfl fun i _ => reduce_pow3 (h i) _)⟩
  have t : ∀ P : MvPolynomial ι K, ∃ c : K, ∃ u ∈ W', residueImage2 W' u ≠ 0 ∧ residueImage2 W' u ∈ adjoin (upperThreshold W) (Set.range (residueImage2 W' ∘ f)) ∧
      MvPolynomial.aeval f P = algebraMap K K' c * u := fun P => by
    by_cases z : P = 0
    · exact ⟨0, 1, one_mem _, reduce_one3 (W := W') ▸ one_ne_zero, reduce_one3 (W := W') ▸ one_mem _, by simp [z]⟩
    obtain ⟨μ, n⟩ := MvPolynomial.support_nonempty.2 z
    obtain ⟨j, hcNe7, a, b⟩ := binaryEquiv (W := W) (fun μ : P.support => (m μ.1).1) (by
      convert ((MvPolynomial.basisMonomials ι (upperThreshold W)).linearIndependent.map' (MvPolynomial.aeval (residueImage2 W' ∘ f)).toLinearMap
        (LinearMap.ker_eq_bot.2 l)).comp _ (Subtype.val_injective (p := (· ∈ P.support))) using 1
      exact funext fun μ => by simp [(m μ.1).2, MvPolynomial.aeval_monomial]) (fun μ => P.coeff μ.1)
      (Function.ne_iff.2 ⟨⟨μ, n⟩, MvPolynomial.mem_support_iff.1 n⟩)
    have := reduce_linear_combination Finset.univ (fun μ : P.support => (m μ.1).1) a
    refine ⟨P.coeff j.1, _, this.1, b, this.2 ▸ sum_mem fun μ _ => IntermediateField.smul_mem _ ((m μ.1).2 ▸ prod_mem fun i _ =>
      pow_mem (subset_adjoin _ _ (Set.mem_range_self i)) _), ?_⟩
    rw [← Algebra.smul_def, Finset.smul_sum, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun μ _ => by rw [smul_smul, mul_inv_cancel_left₀ hcNe7, Algebra.smul_def]; rfl
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_range_iff K f g).1 k
  obtain ⟨c, u, u1, hcSpec, hcBound, e⟩ := t P
  obtain ⟨d, v, v1, v2, v3, e'⟩ := t Q
  have i := fun {u} (a : u ∈ W') (b : residueImage2 W' u ≠ 0) => not_or.1 (mt (reduce_eq_zero_iff_inv_not_mem2 a).2 b)
  rw [e, e', ← div_mul_div_comm, ← map_div₀, div_eq_mul_inv u]
  by_cases n : algebraMap K K' (c / d) ∈ W'
  · rw [reduce_mul4 n (mul_mem u1 (not_not.1 (i v1 v2).2)), reduce_mul4 u1 (not_not.1 (i v1 v2).2), reduce_inv2, reduce_algebraMap2 (W := W)]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (mul_mem hcBound (inv_mem v3))
  · rw [reduce_of_not_mem2 fun z => n (by
      have := (i u1 hcSpec).1
      have := (i v1 v2).1
      convert mul_mem (mul_mem z v1) (not_not.1 (i u1 hcSpec).2) using 1
      field_simp)]
    exact zero_mem _
omit o in
theorem weightedColumnBlocks (h : U.FG) : ∃ (n : ℕ) (f : Fin n → K'), LinearIndependent K f ∧ span K (Set.range f) = U :=
  have := Module.Finite.iff_fg.2 h
  ⟨_, U.subtype ∘ Module.finBasis K U, (Module.finBasis K U).linearIndependent.map' _ U.ker_subtype, by
    rw [Set.range_comp, ← map_span, Module.Basis.span_eq, map_subtype_top]⟩
end
instance instRegularSelf : boundedStrip 𝕜 𝕜 := ⟨⟨∅, Subsingleton.elim _ _⟩, fun a _ => (⊥ : IntermediateField 𝕜 𝕜).algebraMap_mem a⟩
theorem regular_of_fg_subfield {K : Type} [Field K] [Algebra 𝕜 K] [boundedStrip 𝕜 K] {E : IntermediateField 𝕜 K} (h : E.FG) : boundedStrip 𝕜 E :=
  have := algebraRat.charZero 𝕜
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap 𝕜 E).injective
  ⟨fg_top_iff.2 (essFiniteType_iff.2 h), fun a k => let ⟨q, e⟩ := IntermediateField.mem_bot.1 (boundedStrip.reg a.1 (k.algHom E.val))
    IntermediateField.mem_bot.2 ⟨q, Subtype.ext e⟩⟩
theorem x_transcendence_basis_of_generators (K : Type) [Field K] [Algebra 𝕜 K] [boundedStrip 𝕜 K] : ∃ (ι : Type) (_ : Finite ι) (z : ι → K), AlgebraicIndependent 𝕜 z ∧
    FiniteDimensional (adjoin 𝕜 (Set.range z)) K := by
  obtain ⟨s, e⟩ := boundedStrip.fg (k := 𝕜) (K := K)
  have : Algebra.IsAlgebraic (Algebra.adjoin 𝕜 (s : Set K)) K := isAlgebraic_adjoin_iff_top.1 ⟨fun a =>
    isAlgebraic_algebraMap (⟨a, e.ge trivial⟩ : adjoin 𝕜 (s : Set K))⟩
  obtain ⟨t, a, b⟩ := exists_isTranscendenceBasis_subset (R := 𝕜) (s : Set K)
  have := b.isAlgebraic_field
  have : Algebra.EssFiniteType 𝕜 K := fg_top_iff.1 boundedStrip.fg
  have := Algebra.EssFiniteType.of_comp 𝕜 (adjoin 𝕜 (Set.range ((↑) : t → K))) K
  exact ⟨t, s.finite_toSet.subset a, _, b.1, Algebra.finite_of_essFiniteType_of_isAlgebraic⟩
theorem eventually_prime3 : ∀ᶠ p in primesAtTop, p.Prime := eventually_inf_principal.2 (.of_forall fun _ h => h)
variable {W : ValuationFamily 𝕜} (r : IntegralChangeOfBasis W) {K K' : Type} [Field K] [Field K'] [Algebra 𝕜 K] [boundedStrip 𝕜 K] [Algebra 𝕜 K'] [boundedStrip 𝕜 K'] [Algebra K K']
  [IsScalarTower 𝕜 K K']
include r
variable (K K') in
theorem eventually_nonempty_corresponds2 : ∀ᶠ p in primesAtTop, Nonempty (Corresponds (W K p) (W K' p)) :=
  (r.map K K' (IsScalarTower.toAlgHom 𝕜 K K')).mono fun _ e => let ⟨β, h⟩ := exists_residue_map_of_comap e; ⟨β, h⟩
theorem eventually_mem_ring {ι : Type} [Finite ι] (f : ι → K') : ∀ᶠ p in primesAtTop, ∀ i, f i ∈ W K' p := eventually_all.2 fun i => r.mem K' (f i)
theorem tailWittPolynomial : ∀ᶠ p in primesAtTop, CharP (upperThreshold (W K p)) p ∧ PerfectField (upperThreshold (W 𝕜 p)) := by
  filter_upwards [eventually_prime3, r.tailWittPolynomial, eventually_nonempty_corresponds2 r 𝕜 K] with p hp l ⟨o⟩
  have e : (p : upperThreshold (W 𝕜 p)) = 0 := (map_natCast (limitForm _) p).symm.trans ((reduce_coe2 _).symm.trans ((reduce_eq_zero_iff_val_lt_one (natCast_mem _ p)).2 l))
  have := Fact.mk hp
  have := (CharP.charP_iff_prime_eq_zero hp).2 e
  exact ⟨(CharP.charP_iff_prime_eq_zero hp).2 (by rw [← map_natCast o.β, e, map_zero]), perfectField_residue (p := p)⟩
theorem eventually_reduceSpan_eq {s : Set K'} (h : s.Finite) :
    ∀ᶠ p in primesAtTop, ∀ [Corresponds (W K p) (W K' p)], residueImageSpan (W K p) (W K' p) (span K s) = span _ (residueImage2 _ '' s) := by
  obtain ⟨b, a, e, l⟩ := exists_linearIndependent K s
  have := (h.subset a).fintype
  filter_upwards [eventually_mem_ring r ((↑) : b → K'), r.ind K K' b _ l] with p m i o
  refine le_antisymm (.trans (by rw [Subtype.range_coe, e]) ((reduceSpan_le_span m i).trans (span_mono ?_))) (span_mono (Set.image_mono subset_span))
  rintro _ ⟨x, rfl⟩
  exact ⟨x, a x.2, rfl⟩
theorem adjoin_eq_ev {s : Set K'} {a : K'} (h : a ∈ adjoin K s) :
    ∀ᶠ p in primesAtTop, ∀ [Corresponds (W K p) (W K' p)], residueImage2 (W K' p) a ∈ adjoin (upperThreshold (W K p)) (residueImage2 (W K' p) '' s) := by
  induction h using adjoin_induction with
  | mem x h => exact .of_forall fun p o => subset_adjoin _ _ ⟨x, h, rfl⟩
  | algebraMap x => exact .of_forall fun p o => (reduce_algebraMap2 (W := W K p) (W' := W K' p) x).symm ▸ IntermediateField.algebraMap_mem _ _
  | add x y _ _ a b =>
    filter_upwards [a, b, r.mem K' x, r.mem K' y] with p a b c d o
    rw [reduce_add4 c d]; exact add_mem a b
  | inv x _ a =>
    filter_upwards [a] with p a o
    rw [reduce_inv2]; exact inv_mem a
  | mul x y _ _ a b =>
    filter_upwards [a, b, r.mem K' x, r.mem K' y] with p a b c d o
    rw [reduce_mul4 c d]; exact mul_mem a b
variable (K') in
theorem gen : ∃ (ι : Type) (_ : Finite ι) (f : ι → K'), ∀ᶠ p in primesAtTop, ∀ F : Subfield (upperThreshold (W K' p)), (∀ i, residueImage2 _ (f i) ∈ F) →
    (∀ c, residueImage2 _ (algebraMap 𝕜 K' c) ∈ F) → ∀ x, x ∈ F := by
  obtain ⟨ι, _, z, a, _⟩ := x_transcendence_basis_of_generators (𝕜 := 𝕜) K'
  have := regular_of_fg_subfield (fg_adjoin_of_finite (F := 𝕜) (Set.finite_range z))
  let b := Module.finBasis (adjoin 𝕜 (Set.range z)) K'
  refine ⟨_, inferInstance, Sum.elim z b, ?_⟩
  filter_upwards [eventually_nonempty_corresponds2 r 𝕜 K', eventually_nonempty_corresponds2 r (adjoin 𝕜 (Set.range z)) K', eventually_mem_ring r z, eventually_mem_ring r b, r.gauss_norm_mul K' ι z a, r.ind _ K' _ b b.linearIndependent]
    with p ⟨o⟩ ⟨o'⟩ m m' g i F h h' x
  obtain ⟨x, k, rfl⟩ := reduce_surjective2 x
  rw [← b.sum_repr x] at k ⊢
  rw [(reduce_linear_combination _ m' (co m' i k).1).2]
  refine sum_mem fun j _ => ?_
  rw [Algebra.smul_def, ← reduce_algebraMap2]
  refine mul_mem ((adjoin_le_iff (S := Set.range (residueImage2 (W K' p) ∘ z)) (T := F.toIntermediateField fun c : upperThreshold (W 𝕜 p) => ?_)).2
    (Set.range_subset_iff.2 fun i => h (.inl i)) (gauss_norm_mul m g (b.repr x j).2)) (h (.inr j))
  obtain ⟨c, -, rfl⟩ := reduce_surjective2 c
  exact (o.bounded_of_le9.2 c).symm ▸ h' c
theorem ratio_scalar_descends {U : Submodule K K'} (h : U.FG) (T : K' →ₗ[K] K') : ∀ᶠ p in primesAtTop, ∀ g ∈ U, g ∈ W K' p → (T g ∈ W K' p ∧
    (residueImage2 (W K' p) (T g) = 0 → ∃ g' ∈ U, T g' = 0 ∧ residueImage2 (W K' p) g' = residueImage2 _ g)) ∧ (residueImage2 (W K' p) g = 0 → residueImage2 (W K' p) (T g) = 0) := by
  obtain ⟨_, b, l', e'⟩ := weightedColumnBlocks (h.map T)
  choose c c1 c2 using fun i => e'.le (subset_span ⟨i, rfl⟩)
  obtain ⟨_, a, l, e⟩ := weightedColumnBlocks h
  filter_upwards [eventually_nonempty_corresponds2 r K K', eventually_mem_ring r a, eventually_mem_ring r (T ∘ a), eventually_mem_ring r b, eventually_mem_ring r c, r.ind K K' _ a l, r.ind K K' _ b l']
    with p ⟨o⟩ m1 hgMem10 hCoeff16 hCoeffMem51 i i' g u v
  obtain ⟨x, q⟩ := (mem_span_range_iff_exists_fun K).1 (e.ge u)
  obtain ⟨y, q'⟩ := (mem_span_range_iff_exists_fun K).1 (e'.ge ⟨g, u, rfl⟩)
  have t := co m1 i (q ▸ v)
  have t' := reduce_linear_combination Finset.univ hgMem10 t.1
  rw [show ∑ i, x i • (T ∘ a) i = T g by simp [← q]] at t'
  refine ⟨⟨t'.1, fun z => ?_⟩, fun z => by simp [t'.2, t.2 (q ▸ z)]⟩
  have s := co hCoeff16 i' (q' ▸ t'.1)
  have s' := reduce_linear_combination Finset.univ hCoeffMem51 s.1
  exact ⟨g - ∑ i, y i • c i, sub_mem u (sum_mem fun i _ => U.smul_mem _ (c1 i)), by simp [c2, q'], by
    simp [reduce_sub3 v s'.1, s'.2, s.2 (q' ▸ z)]⟩
theorem lift_step_zero_le {U U' : Submodule K K'} (h : U'.FG) :
    ∀ᶠ p in primesAtTop, ∀ [Corresponds (W K p) (W K' p)], residueImageSpan (W K p) (W K' p) U ≤ residueImageSpan _ _ U' → U ≤ U' := by
  by_cases n : U ≤ U'
  · exact .of_forall fun _ _ _ => n
  obtain ⟨g, u, v⟩ := SetLike.not_le_iff_exists.1 n
  obtain ⟨_, a, l, rfl⟩ := weightedColumnBlocks h
  filter_upwards [eventually_mem_ring r a, r.ind K K' _ (fun i => Option.elim i g a) (linearIndependent_option.2 ⟨l, v⟩)] with p m i o t
  have := linearIndependent_option.1 i
  exact (this.2 (reduceSpan_le_span m this.1 (t (subset_span ⟨g, u, rfl⟩)))).elim
end Preliminaries12
open Preliminaries12

theorem reductionAxioms_holds : ReductionAxioms 𝕜 := by
  intro W r K K' _ _ _ _ _ _ _ _
  refine ⟨(eventually_nonempty_corresponds2 r K K').and (tailWittPolynomial r), fun _ _ _ _ => mem_reduceSpan_iff, fun s h => ?_, fun U U' h h' => ⟨?_, fun T =>
    (ratio_scalar_descends r h T).mono fun _ k g a b => (k g a b).1⟩⟩
  · by_cases e : adjoin K s = ⊤
    · obtain ⟨ι, _, f, k⟩ := gen r K'
      filter_upwards [eventually_reduceSpan_eq (K := K) r h, k, eventually_all.2 fun i => adjoin_eq_ev r (e.ge (mem_top (x := f i)))] with p a b c o
      exact ⟨a, fun _ => eq_top_iff.2 fun x _ => b (adjoin (upperThreshold (W K p)) (residueImage2 (W K' p) '' s)).toSubfield (fun i => c i) (fun c => by
        rw [IsScalarTower.algebraMap_apply 𝕜 K K', ← o.bounded_of_le9.2]; exact IntermediateField.algebraMap_mem _ _) x⟩
    · filter_upwards [eventually_reduceSpan_eq (K := K) r h] with p a o
      exact ⟨a, fun z => (e z).elim⟩
  have k := lift_step_zero_le r (U := U) h'
  obtain ⟨s, a, rfl⟩ := Submodule.fg_def.1 h
  obtain ⟨t, b, rfl⟩ := Submodule.fg_def.1 h'
  have := a.to_subtype
  have := b.to_subtype
  filter_upwards [k, eventually_reduceSpan_eq (K := K) r a, eventually_reduceSpan_eq (K := K) r b, eventually_reduceSpan_eq (K := K) r (a.mul b), eventually_reduceSpan_eq (K := K) r (a.union b),
    eventually_mem_ring r ((↑) : s → K'), eventually_mem_ring r ((↑) : t → K')] with p k e1 e2 hMulLe63 hEvalEq58 m m' o
  refine ⟨?_, by rw [← span_union, hEvalEq58, e1, e2, Set.image_union, span_union], k⟩
  rw [span_mul_span, hMulLe63, e1, e2, span_mul_span, ← Set.image2_mul, ← Set.image2_mul, Set.image_image2, Set.image2_image_left,
    Set.image2_image_right, Set.image2_congr fun x u y v => reduce_mul4 (m ⟨x, u⟩) (m' ⟨y, v⟩)]
theorem cut2 : EquationHeightBound 𝕜 := by
  intro W r L σ _ _ _ _ _ z D s G I H _ _ _ _ M Ω _ _ _ _ _ U m u a b
  obtain ⟨τ, e⟩ := U.mkQ.exists_rightInverse_of_surjective U.range_mkQ
  obtain ⟨t, f, q⟩ := Submodule.fg_def.1 m
  have l : ∀ g ∈ M, g ∈ span Ω t := fun g h => span_subset_span 𝕜 Ω t (q.ge h)
  filter_upwards [a, b, ratio_scalar_descends r ((fg_span f).sup u) (τ ∘ₗ U.mkQ), ratio_scalar_descends r m ((τ ∘ₗ U.mkQ).restrictScalars 𝕜)]
    with p a b c d o C k j n i v g h
  obtain ⟨x, x1, hXSpec⟩ := a C k j n i v g h
  obtain ⟨y, hYSpec, y2⟩ := b C k j n i v g h
  by_cases z : C g = 0
  · exact ⟨0, ⟨zero_mem M, zero_mem U⟩, reduce_zero3.trans z.symm⟩
  have hXMem : x ∈ W L p := by_contra fun w => z (hXSpec.symm.trans (reduce_of_not_mem2 w))
  have hYMem : y ∈ W L p := by_contra fun w => z (y2.symm.trans (reduce_of_not_mem2 w))
  have := (c _ (sub_mem (mem_sup_left (l x x1)) (mem_sup_right hYSpec)) (sub_mem hXMem hYMem)).2 (by rw [reduce_sub3 hXMem hYMem, hXSpec, y2, sub_self])
  rw [map_sub, show (τ ∘ₗ U.mkQ) y = 0 from (congrArg τ ((Quotient.mk_eq_zero U).2 hYSpec)).trans (map_zero τ), sub_zero] at this
  obtain ⟨w, hWBound, hWDist, hWSpec⟩ := (d x x1 hXMem).1.2 this
  exact ⟨w, ⟨hWBound, (Quotient.mk_eq_zero U).1 ((LinearMap.congr_fun e _).symm.trans ((congrArg U.mkQ hWDist).trans (map_zero _)))⟩, hWSpec.trans hXSpec⟩

end
end DerivationHeights.ModPReduction
