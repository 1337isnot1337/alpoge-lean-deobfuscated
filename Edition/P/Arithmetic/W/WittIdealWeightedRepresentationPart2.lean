/- Reading edition
Proves Witt derivation vanishing and weighted homogeneity for embedded bivariate forms
along with prime-scaled degree identities, assembling them to establish a
weighted-homogeneous ideal representation statement.
-/

import P.Arithmetic.W.WittCoordinateRelationStatementsPart2

noncomputable section
namespace ArithmeticCore.D
open MvPolynomial

section Rename
variable {K : Type} [CommRing K] {σ τ : Type}

theorem deriv_rename_eq_zero (D : Derivation K (MvPolynomial τ K) (MvPolynomial τ K)) (f : σ → τ)
    (h : ∀ i, D (X (f i)) = 0) (φ : MvPolynomial σ K) : D (rename f φ) = 0 := by
  induction φ using MvPolynomial.induction_on
  · rename_i c
    rw [rename_C]
    exact MvPolynomial.derivation_C D c
  · rename_i hφ hψ
    rw [map_add, map_add, hφ, hψ, add_zero]
  · rename_i φ i hφ
    rw [map_mul, rename_X, Derivation.leibniz, hφ, h, smul_zero, smul_zero, add_zero]

theorem weight_mapDomain_of_comp (w : σ → ℕ) (w' : τ → ℕ) (f : σ → τ) (hw : ∀ i, w' (f i) = w i) (d : σ →₀ ℕ) :
    Finsupp.weight w' (d.mapDomain f) = Finsupp.weight w d := by
  refine Finsupp.induction_linear d ?_ ?_ ?_
  · simp
  · intro d e hd he
    rw [Finsupp.mapDomain_add, map_add, map_add, hd, he]
  · intro i k
    rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single, hw]

theorem WeightedDegree.isWeightedHomogeneous_rename_of_eq {w : σ → ℕ} {w' : τ → ℕ} (f : σ → τ) (hw : ∀ i, w' (f i) = w i)
    {φ : MvPolynomial σ K} {m : ℕ} (hφ : φ.IsWeightedHomogeneous w m) :
    (rename f φ).IsWeightedHomogeneous w' m := by
  classical
  rw [φ.as_sum, map_sum, ← mem_weightedHomogeneousSubmodule]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [rename_monomial, mem_weightedHomogeneousSubmodule]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [weight_mapDomain_of_comp w w' f hw, hφ (mem_support_iff.1 hd)]

end Rename

section hInitialBound3
variable (p : ℕ) (K : Type) [Field K]

theorem wittDeriv_X_zero_of_ne_one (j : Fin 3) (hj : j ≠ 1) : twistedDerivation p K (X (j, 0)) = 0 := by
  classical
  simp [twistedDerivation, pderiv_X, hj]

theorem wittDeriv_embedZero_rename_zero_two (Δ : MvPolynomial (Fin 2) K) :
    twistedDerivation p K (renameToZerothCoordinates K (rename ![(0 : Fin 3), 2] Δ)) = 0 := by
  have : renameToZerothCoordinates K (rename ![(0 : Fin 3), 2] Δ) = rename (fun i => ((![(0 : Fin 3), 2] i), (0 : Fin 2))) Δ := by
    simp only [renameToZerothCoordinates, rename_rename]
    rfl
  rw [this]
  refine deriv_rename_eq_zero _ _ (fun i => ?_) Δ
  fin_cases i
  · exact wittDeriv_X_zero_of_ne_one p K 0 (by decide)
  · exact wittDeriv_X_zero_of_ne_one p K 2 (by decide)

theorem wittDeriv_X_zero_zero_pow (k : ℕ) : twistedDerivation p K (X ((0 : Fin 3), (0 : Fin 2)) ^ k) = 0 := by
  rw [Derivation.leibniz_pow, wittDeriv_X_zero_of_ne_one p K 0 (by decide), smul_zero, smul_zero]

theorem isWeightedHomogeneous_embedZero_bivar (a : ℕ) {Δ : MvPolynomial (Fin 2) K} {δ : ℕ} (hΔ : Δ.IsHomogeneous δ) :
    (renameToZerothCoordinates K (rename ![(0 : Fin 3), 2] Δ)).IsWeightedHomogeneous (hWidth a p) δ := by
  have : renameToZerothCoordinates K (rename ![(0 : Fin 3), 2] Δ) = rename (fun i => ((![(0 : Fin 3), 2] i), (0 : Fin 2))) Δ := by
    simp only [renameToZerothCoordinates, rename_rename]
    rfl
  rw [this]
  refine WeightedDegree.isWeightedHomogeneous_rename_of_eq _ (fun i => ?_) hΔ
  fin_cases i <;> simp [hWidth, hMul7]

end hInitialBound3

section Arithmetic

theorem prime_le_four_mul_deg_mul_ceil (p N : ℕ) (hN : 1 ≤ N) : p ≤ 4 * N * k1_2 p N := by
  unfold k1_2
  have hpos : 0 < 4 * N := by omega
  have h1 := Nat.div_add_mod (p + 4 * N - 1) (4 * N)
  have h2 := Nat.mod_lt (p + 4 * N - 1) hpos
  generalize 4 * N * ((p + 4 * N - 1) / (4 * N)) = s at h1 ⊢
  generalize (p + 4 * N - 1) % (4 * N) = r at h1 h2
  omega

theorem prime_weight_degree_ineq (p a N : ℕ) (ha : 1 ≤ a) (hN : 1 ≤ N) :
    p * (degreeBound17 a N + 1) ≤ (wittDen p a N + k1_2 p N) * baseMultiplicity a N := by
  have hk := prime_le_four_mul_deg_mul_ceil p N hN
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  generalize k1_2 p (M + 1) = k at hk ⊢
  simp only [degreeBound17, wittDen, baseMultiplicity, Nat.add_sub_cancel]
  have h2 : p * (2 * a * M + 1) ≤ k * (8 * a * (M + 1) ^ 2) := by
    calc p * (2 * a * M + 1) ≤ p * (2 * a * (M + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ (4 * (M + 1) * k) * (2 * a * (M + 1)) := Nat.mul_le_mul_right _ hk
      _ = k * (8 * a * (M + 1) ^ 2) := by ring
  nlinarith [h2]

theorem prime_weight_degree_eq (p a N : ℕ) (hN : 1 ≤ N) :
    baseMultiplicity a N * wittDen p a N + 2 * p * (a * (N - 1)) = p * degreeBound17 a N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [degreeBound17, wittDen, Nat.add_sub_cancel]
  ring

end Arithmetic

theorem isWeightedHomogeneous_coe_int_iff {R σ : Type} [CommRing R] (w : σ → ℕ) (φ : MvPolynomial σ R) (n : ℕ) :
    φ.IsWeightedHomogeneous (fun i => (w i : ℤ)) (n : ℤ) ↔ φ.IsWeightedHomogeneous w n := by
  have hw : ∀ d : σ →₀ ℕ, Finsupp.weight (fun i => (w i : ℤ)) d = (Finsupp.weight w d : ℤ) := by
    intro d
    simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  constructor
  · intro h d hd
    exact_mod_cast (hw d).symm.trans (h hd)
  · intro h d hd
    rw [hw, h hd]

theorem isWeightedHomogeneous_pow {R σ : Type} [CommRing R] {w : σ → ℕ} {φ : MvPolynomial σ R} {m : ℕ}
    (hφ : φ.IsWeightedHomogeneous w m) (n : ℕ) : (φ ^ n).IsWeightedHomogeneous w (n * m) := by
  simpa [smul_eq_mul] using hφ.pow n

theorem witt_ideal_weighted_repr_holds : weightedRelationConstruction := by
  intro p _ K _ _ a N δ baseIndicator hWidthBound Q Δ hAux3 hTen hEleven ha hN hg hw1 hMain hw0 hLocalSpec hQ hΔ hmem
  obtain ⟨polyA, polyB, hdiff, hPolyRel⟩ := hAux3 p K (hInitialBound3 K) (twistedDerivation p K) (twistedDerivation p K baseIndicator) baseIndicator hWidthBound hg rfl hw1
  have hProjHomog : (proj p (twistedDerivation p K) (twistedDerivation p K baseIndicator) baseIndicator (Q ^ baseMultiplicity a N)).IsWeightedHomogeneous (hWidth a p) (p * degreeBound17 a N) := by
    have hBaseHomog : baseIndicator.IsWeightedHomogeneous (hWidth a p) (a * (N - 1) + a) := by
      have e : a * (N - 1) + a = a * N := by
        obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        ring
      rw [e]
      exact hw0
    have hMainInt := (isWeightedHomogeneous_coe_int_iff (hWidth a p) _ _).2 hMain
    have hAuxInt := (isWeightedHomogeneous_coe_int_iff (hWidth a p) _ _).2 hBaseHomog
    rw [Nat.cast_add] at hAuxInt
    have hPowInt := (isWeightedHomogeneous_coe_int_iff (hWidth a p) _ _).2 (isWeightedHomogeneous_pow hQ (baseMultiplicity a N))
    have h := hTen p K a _ _ _ baseIndicator _ hMainInt hAuxInt hPowInt
    have e : ((baseMultiplicity a N * wittDen p a N : ℕ) : ℤ) + 2 * p * ((a * (N - 1) : ℕ) : ℤ) = ((p * degreeBound17 a N : ℕ) : ℤ) := by
      rw [← prime_weight_degree_eq p a N hN]
      push_cast
      ring
    rw [e] at h
    exact (isWeightedHomogeneous_coe_int_iff (hWidth a p) _ _).1 h
  have hVanishImplies : ∀ ξ : Fin 3 × Fin 2 → K, eval ξ baseIndicator = 0 →
      eval ξ (proj p (twistedDerivation p K) (twistedDerivation p K baseIndicator) baseIndicator (Q ^ baseMultiplicity a N)) =
        eval ξ (twistedDerivation p K baseIndicator) ^ (2 * p) * eval ξ Q ^ baseMultiplicity a N := by
    intro ξ hξ
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (hdiff (Q ^ baseMultiplicity a N))
    have h := congrArg (eval ξ) hr
    rw [map_mul, hξ, mul_zero, map_sub, map_mul, map_pow, map_pow] at h
    exact sub_eq_zero.1 h.symm
  obtain ⟨α, z, hz, hMemEq⟩ := Ideal.mem_span_insert.1 hmem
  have hPowDiff : (renameToZerothCoordinates K (rename ![(0 : Fin 3), 2] Δ) ^ p * Q) ^ baseMultiplicity a N -
      (α * X ((0 : Fin 3), (0 : Fin 2)) ^ (wittDen p a N + k1_2 p N)) ^ baseMultiplicity a N ∈ Ideal.span {baseIndicator, hWidthBound} := by
    rw [← Ideal.Quotient.eq, hMemEq]
    simp only [map_pow, map_add, (Ideal.Quotient.eq_zero_iff_mem).2 hz, add_zero]
  obtain ⟨E, E', hCombo⟩ := Ideal.mem_span_pair.1 hPowDiff
  have hc : twistedDerivation p K (renameToZerothCoordinates K (rename ![(0 : Fin 3), 2] Δ) ^ (p * baseMultiplicity a N)) = 0 := by
    rw [Derivation.leibniz_pow, wittDeriv_embedZero_rename_zero_two, smul_zero, smul_zero]
  have hProjEq : renameToZerothCoordinates K (rename ![(0 : Fin 3), 2] Δ) ^ (p * baseMultiplicity a N) * proj p (twistedDerivation p K) (twistedDerivation p K baseIndicator) baseIndicator (Q ^ baseMultiplicity a N) =
      X ((0 : Fin 3), (0 : Fin 2)) ^ ((wittDen p a N + k1_2 p N) * baseMultiplicity a N) * proj p (twistedDerivation p K) (twistedDerivation p K baseIndicator) baseIndicator (α ^ baseMultiplicity a N) +
        (proj p (twistedDerivation p K) (twistedDerivation p K baseIndicator) baseIndicator (baseIndicator * E) + proj p (twistedDerivation p K) (twistedDerivation p K baseIndicator) baseIndicator (hWidthBound * E')) := by
    rw [← polyA _ _ hc]
    have e : renameToZerothCoordinates K (rename ![(0 : Fin 3), 2] Δ) ^ (p * baseMultiplicity a N) * Q ^ baseMultiplicity a N =
        X ((0 : Fin 3), (0 : Fin 2)) ^ ((wittDen p a N + k1_2 p N) * baseMultiplicity a N) * α ^ baseMultiplicity a N + (baseIndicator * E + hWidthBound * E') := by
      rw [pow_mul, ← mul_pow, pow_mul]
      linear_combination -hCombo
    rw [e, polyB, polyB, polyA _ _ (wittDeriv_X_zero_zero_pow p K _)]
  have hle := prime_weight_degree_ineq p a N ha hN
  have hProjMem : renameToZerothCoordinates K (rename ![(0 : Fin 3), 2] Δ) ^ (p * baseMultiplicity a N) * proj p (twistedDerivation p K) (twistedDerivation p K baseIndicator) baseIndicator (Q ^ baseMultiplicity a N) ∈
      Ideal.span (Set.range ![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (degreeBound17 a N + 1)), baseIndicator ^ p, hWidthBound]) := by
    have hsub : Ideal.span {baseIndicator ^ p, hWidthBound} ≤
        Ideal.span (Set.range ![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (degreeBound17 a N + 1)), baseIndicator ^ p, hWidthBound]) := by
      refine Ideal.span_le.2 ?_
      rintro x (rfl | rfl)
      · exact Ideal.subset_span ⟨1, rfl⟩
      · exact Ideal.subset_span ⟨2, rfl⟩
    rw [hProjEq]
    refine Ideal.add_mem _ ?_ (Ideal.add_mem _ (hsub (hPolyRel E).1) (hsub (hPolyRel E').2))
    rw [← Nat.add_sub_cancel' hle, pow_add, mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩)
  have hGensHomog : ∀ i, (![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (degreeBound17 a N + 1)), baseIndicator ^ p, hWidthBound] i).IsWeightedHomogeneous (hWidth a p)
      (![p * (degreeBound17 a N + 1), p * (a * N), p * (a * N)] i) := by
    intro i
    fin_cases i
    · have h := isWeightedHomogeneous_pow (isWeightedHomogeneous_X K (hWidth a p) ((0 : Fin 3), (0 : Fin 2)))
        (p * (degreeBound17 a N + 1))
      simpa [hWidth, hMul7] using h
    · exact isWeightedHomogeneous_pow hw0 p
    · exact hLocalSpec
  have hPe : (renameToZerothCoordinates K (rename ![(0 : Fin 3), 2] Δ) ^ (p * baseMultiplicity a N) * proj p (twistedDerivation p K) (twistedDerivation p K baseIndicator) baseIndicator (Q ^ baseMultiplicity a N)).IsWeightedHomogeneous
      (hWidth a p) (p * (baseMultiplicity a N * δ + degreeBound17 a N)) := by
    have h := (isWeightedHomogeneous_pow (isWeightedHomogeneous_embedZero_bivar p K a hΔ) (p * baseMultiplicity a N)).mul hProjHomog
    have e : p * (baseMultiplicity a N * δ + degreeBound17 a N) = p * baseMultiplicity a N * δ + p * degreeBound17 a N := by ring
    rw [e]
    exact h
  obtain ⟨c, hc, hCoeffSpec⟩ := hEleven K (hWidth a p) _ _ _ _ hGensHomog hPe hProjMem
  refine ⟨proj p (twistedDerivation p K) (twistedDerivation p K baseIndicator) baseIndicator (Q ^ baseMultiplicity a N), c 0, c 1, c 2, hProjHomog, hVanishImplies, ?_, (hCoeffSpec 0).1, (hCoeffSpec 1).1,
    (hCoeffSpec 2).1⟩
  rw [hc, Fin.sum_univ_three]
  rfl

end ArithmeticCore.D
