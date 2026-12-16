/- Reading edition
Shows that reduction preserves basis coordinates, field degrees and traces for good
primes, lifts derivations to residue fields, and assembles trace compatibility for regular
extensions.
-/

import P.AdditionalResults.R.ResidueReductionMapProperties
set_option autoImplicit false

namespace DerivationHeights.ModPReduction.ResidueBasis
open DerivationHeights.Frame2 hiding boundedStrip ValuationFamily IntegralChangeOfBasis DefiningMatrixHeightBound ForAllFieldPairs ReductionAxioms degreeTraceAndFrameReduction ReductionPreservesFrame Good IsUniformizingCoord ForAllGaloisExtensions boundedRepresentatives DescendingChainBound EquationHeightBound LogDerivativeBound2 productSpaceJacobianBound cartierReductionImpliesProductBound stabilityAndProductBoundImplyMatrix
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter IntermediateField Module
noncomputable section
variable {k K K' ι σ : Type} [Field k] [Field K] [Field K'] {W : ValuationSubring K} {W' : ValuationSubring K'}

theorem right_independent_of_basis_change [Algebra K K'] [Corresponds W W'] [Fintype ι] (b : Basis ι K K') (li : LinearIndependent (upperThreshold W) (residueImage2 W' ∘ b)) {a : K'} (h : a ∈ W') :
    (∀ i, b.repr a i ∈ W) ∧ residueImage2 W' a = ∑ i, residueImage2 W (b.repr a i) • residueImage2 W' (b i) := by
  have c := coord2 b li Finset.univ (b.repr a) (by rwa [b.sum_repr])
  exact ⟨fun i => c i (Finset.mem_univ i), by rw [← reduce_sum_smul2 b li _ _ c, b.sum_repr]⟩
theorem translateWitt [Algebra K K'] [Corresponds W W'] [Fintype ι] (b : Basis ι K K') (li : LinearIndependent (upperThreshold W) (residueImage2 W' ∘ b)) :
    finrank (upperThreshold W) (upperThreshold W') = finrank K K' ∧ ∀ a ∈ W', Algebra.trace K K' a ∈ W ∧
      Algebra.trace (upperThreshold W) _ (residueImage2 W' a) = residueImage2 W (Algebra.trace K K' a) := by
  classical
  let b' : Basis ι (upperThreshold W) (upperThreshold W') := Basis.mk li fun x _ => by
    obtain ⟨a, h, rfl⟩ := reduce_surjective2 x
    rw [(right_independent_of_basis_change b li h).2]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have e : ∀ i, b' i = residueImage2 W' (b i) := fun i => Basis.mk_apply _ _ i
  have r : ∀ a ∈ W', ∀ i, b'.repr (residueImage2 W' a) i = residueImage2 W (b.repr a i) := fun a h i => by
    rw [(right_independent_of_basis_change b li h).2]
    simp only [← e]
    rw [b'.repr_sum_self]
  refine ⟨by rw [finrank_eq_card_basis b, finrank_eq_card_basis b'], fun a h => ?_⟩
  have m := fun i => mul_mem h (mem_of_linearIndependent b li i)
  simp only [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace b', Matrix.trace, Matrix.diag_apply,
    Algebra.leftMulMatrix_eq_repr_mul]
  refine ⟨sum_mem fun i _ => (right_independent_of_basis_change b li (m i)).1 i, ?_⟩
  rw [reduce_sum3 _ _ fun i _ => (right_independent_of_basis_change b li (m i)).1 i]
  exact Finset.sum_congr rfl fun i _ => by rw [e, ← reduce_mul4 h (mem_of_linearIndependent b li i), r _ (m i)]

theorem exists_residue_frame [Algebra k K] [Fintype σ] [DecidableEq σ] (z : σ → K) (D : σ → Derivation k K K)
    (du : ∀ a b, D a (z b) = if a = b then 1 else 0) (V : ValuationSubring k) [Corresponds V W] (U : ValuationSubring (adjoin k (Set.range z)))
    [Corresponds U W] {n : ℕ} (b : Basis (Fin n) (adjoin k (Set.range z)) K) (li : LinearIndependent (upperThreshold U) (residueImage2 W ∘ b))
    (hIndep72 : AlgebraicIndependent (upperThreshold V) (residueImage2 W ∘ z)) (hD : ∀ i j, D i (b j) ∈ W) (hn : residueImage2 W (n.factorial : ℕ) ≠ 0) :
    ∃ D', Frame2 (k := upperThreshold V) (residueImage2 W ∘ z) D' ∧ ∀ i, ∀ a ∈ W, D i a ∈ W ∧ D' i (residueImage2 W a) = residueImage2 W (D i a) := by
  have lb : ∀ i (x y : K), D i (x * y) = x * D i y + y * D i x := fun i x y => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  let S : Subsemiring K :=
    { carrier := {a | a ∈ W ∧ (∀ i, D i a ∈ W) ∧ residueImage2 W a ∈ adjoin (upperThreshold V) (Set.range (residueImage2 W ∘ z))}
      mul_mem' := fun x y => ⟨mul_mem x.1 y.1, fun i => by rw [lb]; exact add_mem (mul_mem x.1 (y.2.1 i)) (mul_mem y.1 (x.2.1 i)),
        by rw [reduce_mul4 x.1 y.1]; exact mul_mem x.2.2 y.2.2⟩
      one_mem' := ⟨one_mem W, fun i => by rw [Derivation.map_one_eq_zero]; exact zero_mem W, by rw [reduce_one3]; exact one_mem _⟩
      add_mem' := fun x y => ⟨add_mem x.1 y.1, fun i => by rw [map_add]; exact add_mem (x.2.1 i) (y.2.1 i),
        by rw [reduce_add4 x.1 y.1]; exact add_mem x.2.2 y.2.2⟩
      zero_mem' := ⟨zero_mem W, fun i => by rw [map_zero]; exact zero_mem W, by rw [reduce_zero3]; exact zero_mem _⟩ }
  have hzMemW : ∀ j, z j ∈ W := fun j => mem_of_reduce_ne_zero (hIndep72.linearIndependent.ne_zero j)
  have hzMemS : ∀ j, z j ∈ S := fun j => ⟨hzMemW j, fun i => by rw [du]; split_ifs; exacts [one_mem W, zero_mem W], subset_adjoin _ _ ⟨j, rfl⟩⟩
  have cS : ∀ q ∈ V, algebraMap k K q ∈ S := fun q h => ⟨algebraMap_mem_iff3.2 h, fun i => by rw [Derivation.map_algebraMap]; exact zero_mem W,
    by rw [← algebraMap_reduce (W := V)]; exact IntermediateField.algebraMap_mem _ _⟩
  have hInvMem : ∀ u ∈ S, residueImage2 W u ≠ 0 → u⁻¹ ∈ S := fun u h r => ⟨inv_mem_of_reduce_ne_zero r, fun i => by
    rw [Derivation.leibniz_inv, smul_eq_mul]; exact mul_mem (neg_mem (pow_mem (inv_mem_of_reduce_ne_zero r) 2)) (h.2.1 i), by rw [reduce_inv2 r]; exact inv_mem h.2.2⟩
  have lm : LinearIndependent (upperThreshold V) (residueImage2 W ∘ fun m : σ →₀ ℕ => ∏ j, z j ^ m j) := by
    have := (MvPolynomial.basisMonomials σ (upperThreshold V)).linearIndependent.map' (MvPolynomial.aeval (residueImage2 W ∘ z)).toLinearMap
      (LinearMap.ker_eq_bot.2 hIndep72)
    convert this using 1
    funext m
    rw [Function.comp_apply, reduce_prod2 _ _ fun j _ => pow_mem (hzMemW j) _]
    simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype, reduce_pow3 (hzMemW _)]
  have hAevalFactor : ∀ P : MvPolynomial σ k, ∃ q : k, ∃ u ∈ S, residueImage2 W u ≠ 0 ∧ MvPolynomial.aeval z P = algebraMap k K q * u := fun P => by
    obtain ⟨q, c, h, e, u⟩ := exists_normalized_scaling _ lm P.support fun m => P.coeff m
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    simp only [Algebra.smul_def] at e u
    rcases u with rfl | u
    · exact ⟨0, 1, one_mem S, by rw [reduce_one3]; exact one_ne_zero, by rw [e, map_zero, zero_mul, zero_mul]⟩
    · exact ⟨q, _, sum_mem fun m x => mul_mem (cS _ (h m x).1) (prod_mem fun j _ => pow_mem (hzMemS j) _), u, e⟩
  have fr : ∀ c : adjoin k (Set.range z), ∃ q : k, ∃ u ∈ S, residueImage2 W u ≠ 0 ∧ algebraMap _ K c = algebraMap k K q * u := fun c => by
    obtain ⟨P, Q, e⟩ := (mem_adjoin_range_iff k z c.1).1 c.2
    obtain ⟨q, u, h, r, x⟩ := hAevalFactor P
    obtain ⟨q', u', h', r', x'⟩ := hAevalFactor Q
    refine ⟨q / q', u * u'⁻¹, mul_mem h (hInvMem _ h' r'), ?_, e.trans ?_⟩
    · rw [reduce_mul4 h.1 (inv_mem_of_reduce_ne_zero r'), reduce_inv2 r']; exact mul_ne_zero r (inv_ne_zero r')
    · rw [x, x', map_div₀, mul_div_mul_comm, div_eq_mul_inv u]
  have hAlgMapMem : ∀ c ∈ U, algebraMap _ K c ∈ S := fun c h => by
    obtain ⟨q, u, m, r, e⟩ := fr c
    have := mul_mem ((algebraMap_mem_iff3 (W' := W)).2 h) (inv_mem_of_reduce_ne_zero r)
    rw [e, mul_inv_cancel_right₀ (ne_zero_of_reduce_ne_zero r)] at this
    rw [e]
    exact mul_mem (cS q (algebraMap_mem_iff3.1 this)) m
  have hDerivMem : ∀ i, ∀ a ∈ W, D i a ∈ W := fun i a h => by
    rw [← b.sum_repr a, map_sum]
    refine sum_mem fun j _ => ?_
    have := hAlgMapMem _ ((right_independent_of_basis_change b li h).1 j)
    rw [Algebra.smul_def, lb]
    exact add_mem (mul_mem this.1 (hD i j)) (mul_mem (mem_of_linearIndependent b li j) (this.2.1 i))
  have lc : ∀ i (q : k) (x : K), D i (algebraMap k K q * x) = algebraMap k K q * D i x := fun i q x => by
    rw [lb, Derivation.map_algebraMap, mul_zero, add_zero]
  have hDerivReduceZero : ∀ i, ∀ a ∈ W, residueImage2 W a = 0 → residueImage2 W (D i a) = 0 := fun i a h r => by
    obtain ⟨c, c', -, e, u⟩ := exists_normalized_scaling b li Finset.univ (b.repr a)
    rw [b.sum_repr] at e
    rcases u with rfl | u
    · rw [e, map_zero, zero_mul, map_zero, reduce_zero3]
    obtain ⟨q, u', m, r', e'⟩ := fr c
    rw [e', mul_assoc] at e
    rw [reduce_eq_zero_iff8 h, e, map_mul, map_mul, valuation_eq_one_of_reduce_ne_zero u, valuation_eq_one_of_reduce_ne_zero r', mul_one, mul_one] at r
    rw [reduce_eq_zero_iff8 (hDerivMem i a h), e, lc, map_mul]
    exact (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 (hDerivMem i _ (mul_mem m.1 (mem_of_reduce_ne_zero u))))).trans_lt r
  have ex : ∀ i, ∃ D' : Derivation (upperThreshold V) (upperThreshold W) (upperThreshold W), ∀ a ∈ W, D' (residueImage2 W a) = residueImage2 W (D i a) := fun i => by
    obtain ⟨T, t⟩ := exists_residue_addHom_lift2 (W := W) (W' := W) (D i).toLinearMap.toAddMonoidHom (hDerivMem i) (hDerivReduceZero i)
    replace t : ∀ a ∈ W, T (residueImage2 W a) = residueImage2 W (D i a) := t
    have t1 : ∀ (c : upperThreshold V) x, T (c • x) = c • T x := fun c x => by
      obtain ⟨c, hc, rfl⟩ := reduce_surjective2 c
      obtain ⟨x, hx, rfl⟩ := reduce_surjective2 x
      rw [← reduce_smul4 hc hx, t _ (smul_mem' hc hx), t _ hx, ← reduce_smul4 hc (hDerivMem i x hx), Derivation.map_smul]
    have t2 : ∀ x y, T (x * y) = x • T y + y • T x := fun x y => by
      obtain ⟨x, hx, rfl⟩ := reduce_surjective2 x
      obtain ⟨y, hy, rfl⟩ := reduce_surjective2 y
      rw [← reduce_mul4 hx hy, t _ (mul_mem hx hy), t _ hx, t _ hy, lb, reduce_add4 (mul_mem hx (hDerivMem i y hy)) (mul_mem hy (hDerivMem i x hx)),
        reduce_mul4 hx (hDerivMem i y hy), reduce_mul4 hy (hDerivMem i x hx), smul_eq_mul, smul_eq_mul]
    exact ⟨Derivation.mk' ⟨⟨T, map_add T⟩, t1⟩ t2, t⟩
  choose D' d using ex
  have sp : Submodule.span (adjoin (upperThreshold V) (Set.range (residueImage2 W ∘ z))) (Set.range (residueImage2 W ∘ b)) = ⊤ := top_unique fun x _ => by
    obtain ⟨a, h, rfl⟩ := reduce_surjective2 x
    rw [(right_independent_of_basis_change b li h).2]
    refine sum_mem fun j _ => ?_
    rw [Algebra.smul_def, algebraMap_reduce]
    exact Submodule.smul_mem _ (⟨_, (hAlgMapMem _ ((right_independent_of_basis_change b li h).1 j)).2.2⟩ : adjoin (upperThreshold V) (Set.range (residueImage2 W ∘ z)))
      (Submodule.subset_span ⟨j, rfl⟩)
  have fd : FiniteDimensional (adjoin (upperThreshold V) (Set.range (residueImage2 W ∘ z))) (upperThreshold W) :=
    ⟨Submodule.fg_def.2 ⟨_, Set.finite_range _, sp⟩⟩
  refine ⟨D', ⟨fun i j => ?_, hIndep72, fd, by_contra fun x => hn ?_⟩, fun i a h => ⟨hDerivMem i a h, d i a h⟩⟩
  · rw [Function.comp_apply, d i _ (hzMemW j), du]
    split_ifs
    exacts [reduce_one3, reduce_zero3]
  · have e := Algebra.trace_algebraMap (S := upperThreshold W) (1 : adjoin (upperThreshold V) (Set.range (residueImage2 W ∘ z)))
    rw [Algebra.trace_eq_zero_of_not_isSeparable x, LinearMap.zero_apply, nsmul_one] at e
    have e' := congrArg (algebraMap _ (upperThreshold W)) e
    rw [map_zero, map_natCast] at e'
    obtain ⟨j, y⟩ := Nat.dvd_factorial finrank_pos ((finrank_le_of_span_eq_top sp).trans_eq (Fintype.card_fin n))
    rw [reduce_natCast3, y, Nat.cast_mul, ← e', zero_mul]

theorem regular_adjoin [Algebra 𝕜 K] [boundedStrip 𝕜 K] [Finite σ] (z : σ → K) : boundedStrip 𝕜 (adjoin 𝕜 (Set.range z)) where
  toCharZero := charZero_of_injective_algebraMap (algebraMap 𝕜 _).injective
  reg a x := by
    obtain ⟨q, e⟩ := mem_bot.1 (boundedStrip.reg _ (x.algHom (adjoin 𝕜 (Set.range z)).val))
    exact mem_bot.2 ⟨q, Subtype.ext e⟩
  fg := by
    suffices h : adjoin 𝕜 (Set.range fun j => (⟨z j, subset_adjoin _ _ ⟨j, rfl⟩⟩ : adjoin 𝕜 (Set.range z))) = ⊤ from
      h ▸ fg_adjoin_of_finite (Set.finite_range _)
    refine top_unique ?_
    rintro ⟨a, h⟩ -
    induction h using adjoin_induction with
    | mem x m => obtain ⟨j, rfl⟩ := m; exact subset_adjoin _ _ ⟨j, rfl⟩
    | algebraMap q => exact IntermediateField.algebraMap_mem _ q
    | add x y _ _ hx hy => exact add_mem hx hy
    | inv x _ hx => exact inv_mem hx
    | mul x y _ _ hx hy => exact mul_mem hx hy

end
end DerivationHeights.ModPReduction.ResidueBasis
namespace DerivationHeights.ModPReduction
open DerivationHeights.Frame2 hiding boundedStrip ValuationFamily IntegralChangeOfBasis DefiningMatrixHeightBound ForAllFieldPairs ReductionAxioms degreeTraceAndFrameReduction ReductionPreservesFrame Good IsUniformizingCoord ForAllGaloisExtensions boundedRepresentatives DescendingChainBound EquationHeightBound LogDerivativeBound2 productSpaceJacobianBound cartierReductionImpliesProductBound stabilityAndProductBoundImplyMatrix
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open ResidueBasis Filter IntermediateField
theorem residue_degree_trace_compat : degreeTraceAndFrameReduction 𝕜 := fun W r K K' _ _ _ _ _ _ _ _ => by
  refine ⟨fun _ => (r.ind K K' _ _ (Module.finBasis K K').linearIndependent).mono fun p h _ => translateWitt _ h, fun σ _ _ z D f => ?_⟩
  haveI := regular_adjoin (𝕜 := 𝕜) z
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap 𝕜 K).injective
  haveI := f.fin
  let b := Module.finBasis (adjoin 𝕜 (Set.range z)) K
  filter_upwards [r.ind _ K _ _ b.linearIndependent, r.gauss_norm_mul K σ z f.ind, r.map _ K (IsScalarTower.toAlgHom 𝕜 (adjoin 𝕜 (Set.range z)) K),
    eventually_all.2 fun i => eventually_all.2 fun j => r.mem K (D i (b j)),
    eventually_reduce_ne_zero2 (K := K) r (Nat.cast_ne_zero.2 (Module.finrank (adjoin 𝕜 (Set.range z)) K).factorial_ne_zero)] with p h1 h2 h3 h4 h5 _
  obtain ⟨β, e⟩ := exists_matrixScaleBound_of_comap2 (algebraMap (adjoin 𝕜 (Set.range z)) K) h3
  letI : Corresponds (W _ p) (W K p) := ⟨β, e⟩
  exact exists_residue_frame z D f.dual _ _ b h1 h2 h4 h5
end DerivationHeights.ModPReduction
