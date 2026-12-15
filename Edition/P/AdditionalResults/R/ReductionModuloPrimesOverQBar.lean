/- Reading edition
Reduces ideals and polynomials over the algebraic closure of ℚ modulo valuation rings and
shows that for all primes avoiding some modulus the integrality, independence and degree
conditions survive reduction.
-/

import Mathlib
import P.AdditionalResults.P.PrimeNonDivisibilityOfProduct

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext
open MvPolynomial ArithmeticBackground
noncomputable section

def reducedIdeal (V : ValuationSubring Qbar) {σ : Type} (I : Ideal (MvPolynomial σ Qbar)) : Ideal (MvPolynomial σ (ResidueField6 V)) :=
  Ideal.span (reducePoly V '' {P | P ∈ I ∧ ∀ m, P.coeff m ∈ V})

structure IntegralFiniteCondition {k : Type} [Field k] (n M d : ℕ) (I : Ideal (MvPolynomial (Fin n ⊕ Fin M) k))
    (F : Fin n ⊕ Fin M → MvPolynomial (Fin n ⊕ Fin M) k) : Prop where
  mapFilt : ∀ i, (F (Sum.inl i)).IsHomogeneous d
  homogeneousWitness : ∀ j : Fin M, ∃ (e : ℕ) (a : ℕ → MvPolynomial (Fin n) k), (∀ l, (a l).IsHomogeneous l) ∧
    (X (Sum.inr j : Fin n ⊕ Fin M) : MvPolynomial (Fin n ⊕ Fin M) k) ^ e +
      ∑ l ∈ Finset.range e, rename (Sum.inl : Fin n → Fin n ⊕ Fin M) (a (e - l)) * X (Sum.inr j : Fin n ⊕ Fin M) ^ l ∈ I
  null : ∃ N : ℕ, d ≤ N ∧ ∀ i : Fin n, ∃ c : Fin n → MvPolynomial (Fin n ⊕ Fin M) k,
    (∀ j, (c j).IsHomogeneous (N - d)) ∧
    (X (Sum.inl i : Fin n ⊕ Fin M) : MvPolynomial (Fin n ⊕ Fin M) k) ^ N - ∑ j, c j * F (Sum.inl j) ∈ I

theorem mem_valuation_of_integral (V : ValuationSubring Qbar) {x : Qbar} (hx : IsIntegral ℤ x) :
    x ∈ V := by
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.tower_top (A := V))
  rw [← hy]
  exact y.2

theorem nat_cast_unit_of_not_dvd {p : ℕ} (hp : p.Prime) (V : ValuationSubring Qbar)
    (hV : V.valuation (p : Qbar) < 1) {n : ℕ} (hn : ¬ p ∣ n) : IsUnit (n : V) := by
  have hcop : IsCoprime (p : V) (n : V) := by
    have h := (Nat.isCoprime_iff_coprime.mpr
      ((Nat.coprime_or_dvd_of_prime hp n).resolve_right hn)).map (Int.castRingHom V)
    simpa using h
  by_contra hu
  obtain ⟨a, b, hab⟩ := hcop
  have hMapMonic4 : (p : V) ∈ IsLocalRing.maximalIdeal V :=
    (V.valuation_lt_one_iff _).mpr (by simpa using hV)
  have hnm : (n : V) ∈ IsLocalRing.maximalIdeal V := (IsLocalRing.mem_maximalIdeal _).mpr hu
  have h1 : (1 : V) ∈ IsLocalRing.maximalIdeal V := by
    rw [← hab]
    exact add_mem (Ideal.mul_mem_left _ _ hMapMonic4) (Ideal.mul_mem_left _ _ hnm)
  exact (IsLocalRing.mem_maximalIdeal _).mp h1 isUnit_one

theorem mem_of_integral_multiple {p m : ℕ} (hp : p.Prime) (V : ValuationSubring Qbar)
    (hV : V.valuation (p : Qbar) < 1) (hm : ¬ p ∣ m) {x : Qbar} (hx : IsIntegral ℤ ((m : ℤ) • x)) :
    x ∈ V := by
  obtain ⟨u, hu⟩ := nat_cast_unit_of_not_dvd hp V hV hm
  have hinv : ((↑u⁻¹ : V) : Qbar) * (m : Qbar) = 1 := by
    have h := congrArg (fun z : V => (z : Qbar)) u.inv_mul
    rw [hu] at h
    simpa using h
  have hx' : x = ((↑u⁻¹ : V) : Qbar) * ((m : ℤ) • x) := by
    rw [zsmul_eq_mul, Int.cast_natCast, ← mul_assoc, hinv, one_mul]
  rw [hx']
  exact V.mul_mem _ _ (↑u⁻¹ : V).2 (mem_valuation_of_integral V hx)

theorem exists_modulus_integral_coeffs {σ ι : Type} [Finite ι] (F : ι → MvPolynomial σ Qbar) : ∃ m : ℕ, 0 < m ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ m →
    ∀ V : ValuationSubring Qbar, V.valuation (p : Qbar) < 1 → ∀ i m', (F i).coeff m' ∈ V := by
  classical
  have := Fintype.ofFinite ι
  have : Algebra.IsAlgebraic ℤ Qbar :=
    (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ)).mpr inferInstance
  obtain ⟨y, hy0, hy⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ
    (Finset.univ.biUnion fun i => (F i).support.image (F i).coeff)
  refine ⟨y.natAbs, Int.natAbs_pos.mpr hy0, fun p hp hMapMonic4 V hV i m' => ?_⟩
  by_cases hm : m' ∈ (F i).support
  · apply mem_of_integral_multiple hp V hV hMapMonic4
    have hint := hy _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩)
    rcases Int.natAbs_eq y with h | h
    · rw [← h]
      exact hint
    · have h' : (y.natAbs : ℤ) = -y := by omega
      rw [h', neg_smul]
      exact hint.neg
  · rw [MvPolynomial.notMem_support_iff.mp hm]
    exact V.zero_mem

theorem coeff_reduce_poly {σ : Type} (V : ValuationSubring Qbar) (P : MvPolynomial σ Qbar) (e : σ →₀ ℕ) :
    (reducePoly V P).coeff e = residueOf V (P.coeff e) := by
  classical
  rw [reducePoly, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h]
    simp only [residueOf, V.zero_mem, ↓reduceDIte]
    exact (map_zero (IsLocalRing.residue V)).symm

theorem reduce_poly_map_subtype {σ : Type} (V : ValuationSubring Qbar) (Q : MvPolynomial σ V) :
    reducePoly V (map V.subtype Q) = map (IsLocalRing.residue V) Q := by
  ext e
  rw [coeff_reduce_poly, coeff_map, coeff_map]
  have h : V.subtype (Q.coeff e) ∈ V := (Q.coeff e).2
  simp only [residueOf, h, ↓reduceDIte]
  rfl

theorem exists_lift_of_integral_coeffs3 {σ : Type} (V : ValuationSubring Qbar) (P : MvPolynomial σ Qbar)
    (hP : ∀ e, P.coeff e ∈ V) : ∃ Q : MvPolynomial σ V, map V.subtype Q = P := by
  classical
  refine ⟨∑ e ∈ P.support, monomial e ⟨P.coeff e, hP e⟩, ?_⟩
  rw [map_sum]
  simp only [map_monomial]
  exact (support_sum_monomial_coeff P)

theorem reduced_ideal_le_map {σ : Type} (V : ValuationSubring Qbar) (I : Ideal (MvPolynomial σ Qbar)) :
    reducedIdeal V I ≤ (I.comap (map V.subtype)).map (map (IsLocalRing.residue V)) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨P, ⟨hPMem, hPc⟩, rfl⟩
  obtain ⟨Q, rfl⟩ := exists_lift_of_integral_coeffs3 V P hPc
  rw [reduce_poly_map_subtype]
  exact Ideal.mem_map_of_mem _ hPMem

theorem reduced_rename_inl_eq_zero_of_integral (V : ValuationSubring Qbar) {n M : ℕ} (J : Ideal (MvPolynomial (Fin n ⊕ Fin M) V))
    (hind : ∀ a : MvPolynomial (Fin n) V, rename Sum.inl a ∈ J → a = 0)
    (hint : ((Ideal.Quotient.mk J).comp
      (rename Sum.inl : MvPolynomial (Fin n) V →ₐ[V] MvPolynomial (Fin n ⊕ Fin M) V).toRingHom).IsIntegral)
    (P : MvPolynomial (Fin n) (ResidueField6 V))
    (hP : rename Sum.inl P ∈ J.map (map (IsLocalRing.residue V))) : P = 0 := by
  set f := (Ideal.Quotient.mk J).comp
    (rename Sum.inl : MvPolynomial (Fin n) V →ₐ[V] MvPolynomial (Fin n ⊕ Fin M) V).toRingHom with hf
  let _ : Algebra (MvPolynomial (Fin n) V) (MvPolynomial (Fin n ⊕ Fin M) V ⧸ J) := f.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin n) V) (MvPolynomial (Fin n ⊕ Fin M) V ⧸ J) := ⟨hint⟩
  obtain ⟨liftPoly, rfl⟩ := MvPolynomial.map_surjective _ IsLocalRing.residue_surjective P
  set 𝔭 := RingHom.ker (map (IsLocalRing.residue V) : MvPolynomial (Fin n) V →+* MvPolynomial (Fin n) (ResidueField6 V))
  have : 𝔭.IsPrime := RingHom.ker_isPrime _
  have hbot : (⊥ : Ideal (MvPolynomial (Fin n ⊕ Fin M) V ⧸ J)).under (MvPolynomial (Fin n) V) ≤ 𝔭 := by
    intro a ha
    have h0 : f a = 0 := ha
    have : a = 0 := hind a (Ideal.Quotient.eq_zero_iff_mem.1 h0)
    simp [this]
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral 𝔭 ⊥ hbot
  have hQ' : ∀ a, a ∈ 𝔭 ↔ f a ∈ Q := fun a => by
    rw [← hQP]
    rfl
  rw [← map_rename, ← Ideal.mem_comap, Ideal.comap_map_of_surjective _
    (MvPolynomial.map_surjective _ IsLocalRing.residue_surjective), ← RingHom.ker_eq_comap_bot,
    Submodule.mem_sup] at hP
  obtain ⟨a, ha, b, hb, hab⟩ := hP
  rw [ker_map] at hb
  have hMemQ : Ideal.Quotient.mk J b ∈ Q := by
    have hle : Ideal.map (C : V →+* MvPolynomial (Fin n ⊕ Fin M) V) (RingHom.ker (IsLocalRing.residue V)) ≤
        Q.comap (Ideal.Quotient.mk J) := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      have hC : f (C r) ∈ Q := (hQ' (C r)).1 (by simpa [𝔭, RingHom.mem_ker] using hr)
      simpa [hf] using hC
    exact hle hb
  have hfMem : f liftPoly ∈ Q := by
    have : f liftPoly = Ideal.Quotient.mk J b := by
      rw [hf, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ← hab, map_add,
        Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_add]
    rw [this]
    exact hMemQ
  exact (hQ' liftPoly).2 hfMem

theorem reduced_base_independent_of_monic (V : ValuationSubring Qbar) {n M : ℕ} (I : Ideal (MvPolynomial (Fin n ⊕ Fin M) Qbar))
    (hind : ∀ P : MvPolynomial (Fin n) Qbar, rename Sum.inl P ∈ I → P = 0)
    (χ : Fin M → Polynomial (MvPolynomial (Fin n) Qbar)) (hMonic54 : ∀ j, (χ j).Monic)
    (hχ : ∀ j, (χ j).eval₂ (rename Sum.inl : _ →ₐ[Qbar] MvPolynomial (Fin n ⊕ Fin M) Qbar).toRingHom
      (X (Sum.inr j)) ∈ I)
    (hc : ∀ j i e, ((χ j).coeff i).coeff e ∈ V)
    (P : MvPolynomial (Fin n) (ResidueField6 V)) (hP : rename Sum.inl P ∈ reducedIdeal V I) : P = 0 := by
  set J : Ideal (MvPolynomial (Fin n ⊕ Fin M) V) := I.comap (map V.subtype)
  have hcomm : (map V.subtype : MvPolynomial (Fin n ⊕ Fin M) V →+* _).comp
      (rename Sum.inl : MvPolynomial (Fin n) V →ₐ[V] MvPolynomial (Fin n ⊕ Fin M) V).toRingHom =
      (rename Sum.inl : MvPolynomial (Fin n) Qbar →ₐ[Qbar] MvPolynomial (Fin n ⊕ Fin M) Qbar).toRingHom.comp
        (map V.subtype) := by
    apply MvPolynomial.ringHom_ext <;> intros <;> simp
  have hlift : ∀ j, ∃ ψ : Polynomial (MvPolynomial (Fin n) V), ψ.Monic ∧
      ψ.eval₂ (rename Sum.inl : MvPolynomial (Fin n) V →ₐ[V] MvPolynomial (Fin n ⊕ Fin M) V).toRingHom
        (X (Sum.inr j)) ∈ J := by
    intro j
    have hl : χ j ∈ Polynomial.lifts (map V.subtype : MvPolynomial (Fin n) V →+* _) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro i
      obtain ⟨Q, hQ⟩ := exists_lift_of_integral_coeffs3 V ((χ j).coeff i) (hc j i)
      exact ⟨Q, hQ⟩
    obtain ⟨ψ, hψ, -, hMonic⟩ := Polynomial.lifts_and_degree_eq_and_monic hl (hMonic54 j)
    refine ⟨ψ, hMonic, ?_⟩
    change _ ∈ I
    rw [Polynomial.hom_eval₂, hcomm, ← Polynomial.eval₂_map, hψ, map_X]
    exact hχ j
  choose ψ hMonic hψ using hlift
  refine reduced_rename_inl_eq_zero_of_integral V J ?_ ?_ P (reduced_ideal_le_map V I hP)
  · intro a ha
    have h1 : rename Sum.inl (map V.subtype a) ∈ I := by
      have : map V.subtype (rename Sum.inl a) ∈ I := ha
      rwa [map_rename] at this
    have h2 := hind _ h1
    exact map_injective _ (Subtype.val_injective) (by simpa using h2)
  · intro x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction z using MvPolynomial.induction_on with
    | C a =>
      have : Ideal.Quotient.mk J (C a) = ((Ideal.Quotient.mk J).comp
          (rename Sum.inl : MvPolynomial (Fin n) V →ₐ[V] MvPolynomial (Fin n ⊕ Fin M) V).toRingHom) (C a) := by
        simp
      rw [this]
      exact RingHom.isIntegralElem_map _
    | add p q hp hq =>
      rw [map_add]
      exact RingHom.IsIntegralElem.add _ hp hq
    | mul_X p v hp =>
      rw [map_mul]
      refine RingHom.IsIntegralElem.mul _ hp ?_
      rcases v with i | j
      · have : Ideal.Quotient.mk J (X (Sum.inl i)) = ((Ideal.Quotient.mk J).comp
            (rename Sum.inl : MvPolynomial (Fin n) V →ₐ[V] MvPolynomial (Fin n ⊕ Fin M) V).toRingHom) (X i) := by
          simp
        rw [this]
        exact RingHom.isIntegralElem_map _
      · refine ⟨ψ j, hMonic j, ?_⟩
        rw [← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
        exact hψ j

theorem exists_modulus_reduced_independence (n M : ℕ) (I : Ideal (MvPolynomial (Fin n ⊕ Fin M) Qbar))
    (hind : ∀ P : MvPolynomial (Fin n) Qbar, rename Sum.inl P ∈ I → P = 0)
    (hint : ∀ j, ∃ χ : Polynomial (MvPolynomial (Fin n) Qbar), χ.Monic ∧
      χ.eval₂ (rename Sum.inl : _ →ₐ[Qbar] MvPolynomial (Fin n ⊕ Fin M) Qbar).toRingHom (X (Sum.inr j)) ∈ I) :
    ∃ m : ℕ, 0 < m ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ m → ∀ V : ValuationSubring Qbar, V.valuation (p : Qbar) < 1 →
      ∀ P : MvPolynomial (Fin n) (ResidueField6 V), rename Sum.inl P ∈ reducedIdeal V I → P = 0 := by
  choose χ hMonic54 hχ using hint
  obtain ⟨m, hm, hmSpec⟩ := exists_modulus_integral_coeffs (ι := Σ j : Fin M, Fin ((χ j).natDegree + 1)) (σ := Fin n)
    (fun k => (χ k.1).coeff k.2)
  refine ⟨m, hm, fun p hp hMapMonic4 V hV P hP => reduced_base_independent_of_monic V I hind χ hMonic54 hχ ?_ P hP⟩
  intro j i e
  by_cases hi : i ≤ (χ j).natDegree
  · exact hmSpec p hp hMapMonic4 V hV ⟨j, ⟨i, Nat.lt_succ_of_le hi⟩⟩ e
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hi)]
    simp

theorem reduce_poly_map_subtype_eq {ι : Type} (V : ValuationSubring Qbar) (Q : MvPolynomial ι V) :
    reducePoly V (map V.subtype Q) = map (IsLocalRing.residue V) Q := by
  classical
  ext m
  have hR : ∀ a : V, residueOf V (V.subtype a) = IsLocalRing.residue V a := fun a => by
    unfold residueOf
    split_ifs with h
    · rfl
    · exact absurd a.2 h
  rw [coeff_map, reducePoly, coeff_sum, Finset.sum_eq_single m]
  · rw [coeff_monomial, coeff_map, hR]
    simp
  · intro b _ hb
    rw [coeff_monomial]
    simp [hb]
  · intro hm
    rw [mem_support_iff, not_not, coeff_map] at hm
    have h0 : Q.coeff m = 0 := V.subtype_injective (by rw [hm, map_zero])
    rw [coeff_monomial, coeff_map, hR, h0, map_zero]
    simp

theorem exists_monic_lift2 {σ : Type} (V : ValuationSubring Qbar)
    (χ : Polynomial (MvPolynomial σ Qbar)) (hχ : χ.Monic) (hc : ∀ k m, (χ.coeff k).coeff m ∈ V) :
    ∃ χ' : Polynomial (MvPolynomial σ V), χ'.map (map V.subtype) = χ ∧ χ'.Monic := by
  have hl : χ ∈ Polynomial.lifts (map V.subtype : MvPolynomial σ V →+* MvPolynomial σ Qbar) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    rw [mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp ha
    exact ⟨⟨_, hc k m⟩, rfl⟩
  obtain ⟨q, hq, -, hMonic54⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hχ
  exact ⟨q, hq, hMonic54⟩

theorem map_eval_rename_eq {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {σ τ : Type}
    (e : σ → τ) (χ : Polynomial (MvPolynomial σ R)) (x : MvPolynomial τ R) :
    map f (χ.eval₂ (rename e : MvPolynomial σ R →ₐ[R] MvPolynomial τ R).toRingHom x) =
      (χ.map (map f)).eval₂ (rename e : MvPolynomial σ S →ₐ[S] MvPolynomial τ S).toRingHom (map f x) := by
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_map]
  congr 1
  apply ringHom_ext
  · intro r
    simp
  · intro i
    simp

theorem exists_modulus_reduced_integral (n M : ℕ) (I : Ideal (MvPolynomial (Fin n ⊕ Fin M) Qbar))
    (hint : ∀ j, ∃ χ : Polynomial (MvPolynomial (Fin n) Qbar), χ.Monic ∧
      χ.eval₂ (rename Sum.inl : _ →ₐ[Qbar] MvPolynomial (Fin n ⊕ Fin M) Qbar).toRingHom (X (Sum.inr j)) ∈ I) :
    ∃ m : ℕ, 0 < m ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ m → ∀ V : ValuationSubring Qbar, V.valuation (p : Qbar) < 1 →
      ∀ j, ∃ χ : Polynomial (MvPolynomial (Fin n) (ResidueField6 V)), χ.Monic ∧
        χ.eval₂ (rename Sum.inl : _ →ₐ[ResidueField6 V] MvPolynomial (Fin n ⊕ Fin M) (ResidueField6 V)).toRingHom (X (Sum.inr j)) ∈ reducedIdeal V I := by
  choose χ hMonic54 hmem using hint
  obtain ⟨m, hm, hmSpec2⟩ := exists_modulus_integral_coeffs (σ := Fin n) (ι := Σ j : Fin M, Fin ((χ j).natDegree + 1))
    (fun q => (χ q.1).coeff q.2)
  refine ⟨m, hm, fun p hp hMapMonic4 V hV j => ?_⟩
  have hc : ∀ k m', ((χ j).coeff k).coeff m' ∈ V := by
    intro k m'
    by_cases hk : k ≤ (χ j).natDegree
    · exact hmSpec2 p hp hMapMonic4 V hV ⟨j, ⟨k, Nat.lt_succ_of_le hk⟩⟩ m'
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hk)]
      simp
  obtain ⟨χ', hχ', hChiSpec⟩ := exists_monic_lift2 V (χ j) (hMonic54 j) hc
  refine ⟨χ'.map (map (IsLocalRing.residue V)), hChiSpec.map _, ?_⟩
  set Q := χ'.eval₂ (rename Sum.inl : MvPolynomial (Fin n) V →ₐ[V] MvPolynomial (Fin n ⊕ Fin M) V).toRingHom
    (X (Sum.inr j)) with hQ
  have hMapQ : map V.subtype Q =
      (χ j).eval₂ (rename Sum.inl : _ →ₐ[Qbar] MvPolynomial (Fin n ⊕ Fin M) Qbar).toRingHom (X (Sum.inr j)) := by
    rw [hQ, map_eval_rename_eq, hχ', map_X]
  have hResQ : map (IsLocalRing.residue V) Q =
      (χ'.map (map (IsLocalRing.residue V))).eval₂
        (rename Sum.inl : _ →ₐ[ResidueField6 V] MvPolynomial (Fin n ⊕ Fin M) (ResidueField6 V)).toRingHom (X (Sum.inr j)) := by
    rw [hQ, map_eval_rename_eq, map_X]
  rw [← hResQ, ← reduce_poly_map_subtype_eq]
  refine Ideal.subset_span ⟨map V.subtype Q, ⟨hMapQ ▸ hmem j, fun m' => ?_⟩, rfl⟩
  rw [coeff_map]
  exact (Q.coeff m').2

theorem coeff_reduce_poly_eq (V : ValuationSubring Qbar) {σ : Type} (P : MvPolynomial σ Qbar) (m : σ →₀ ℕ) :
    (reducePoly V P).coeff m = residueOf V (P.coeff m) := by
  classical
  unfold reducePoly
  rw [coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.mp h]
    simp only [residueOf, V.zero_mem, dite_true]
    exact (map_zero (IsLocalRing.residue V)).symm

theorem reduce_poly_of_integral (V : ValuationSubring Qbar) {σ : Type} (P : MvPolynomial σ V) :
    reducePoly V (map V.subtype P) = map (IsLocalRing.residue V) P := by
  ext m
  rw [coeff_reduce_poly_eq, coeff_map, coeff_map, ValuationSubring.subtype_apply]
  simp [residueOf]

theorem exists_integral_lift3 (V : ValuationSubring Qbar) {σ : Type} (P : MvPolynomial σ Qbar)
    (hP : ∀ m, P.coeff m ∈ V) : ∃ P' : MvPolynomial σ V, map V.subtype P' = P := by
  have h : P ∈ Set.range (map V.subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp ha
    exact ⟨⟨_, hP m⟩, rfl⟩
  exact h

theorem reduced_ideal_bind_mem (V : ValuationSubring Qbar) {σ : Type} (I : Ideal (MvPolynomial σ Qbar)) (F : σ → MvPolynomial σ Qbar)
    (hc : ∀ i m, (F i).coeff m ∈ V) (hF : ∀ P ∈ I, bind₁ F P ∈ I) :
    ∀ P ∈ reducedIdeal V I, bind₁ (fun i => reducePoly V (F i)) P ∈ reducedIdeal V I := by
  choose F' hF' using fun i => exists_integral_lift3 V (F i) (hc i)
  have key : reducedIdeal V I ≤ Ideal.comap (bind₁ fun i => reducePoly V (F i)) (reducedIdeal V I) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨Q, ⟨hQMem, hQCoeff⟩, rfl⟩
    obtain ⟨Q', rfl⟩ := exists_integral_lift3 V Q hQCoeff
    have hFEq : F = fun i => map V.subtype (F' i) := funext fun i => (hF' i).symm
    have hmem := hF _ hQMem
    rw [hFEq, ← map_bind₁] at hmem
    have h1 : bind₁ (fun i => reducePoly V (F i)) (reducePoly V (map V.subtype Q')) =
        reducePoly V (map V.subtype (bind₁ F' Q')) := by
      have hR : (fun i => reducePoly V (F i)) = fun i => map (IsLocalRing.residue V) (F' i) :=
        funext fun i => by rw [← hF' i, reduce_poly_of_integral]
      rw [reduce_poly_of_integral, reduce_poly_of_integral, map_bind₁, hR]
    rw [SetLike.mem_coe, Ideal.mem_comap, h1]
    refine Ideal.subset_span ⟨_, ⟨hmem, fun m => ?_⟩, rfl⟩
    rw [coeff_map, ValuationSubring.subtype_apply]
    exact ((bind₁ F' Q').coeff m).2
  intro P hP
  exact key hP

theorem valuation_aeval_homogeneous_le_bound {k σ Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    (O : ValuationSubring Ω) (hO : Over k O) {m : ℕ} {P : MvPolynomial σ k} (hP : P.IsHomogeneous m)
    (z : σ → Ω) (B : O.ValueGroup) (hz : ∀ s, O.valuation (z s) ≤ B) :
    O.valuation (aeval z P) ≤ B ^ m := by
  rw [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Valuation.map_sum_le _ fun u hu => ?_
  have hc : O.valuation (algebraMap k Ω (P.coeff u)) ≤ 1 := (O.valuation_le_one_iff _).2 (hO _)
  have hDegSum : ∑ s ∈ u.support, u s = m := by
    rw [← Finsupp.degree_apply, Finsupp.degree_eq_weight_one]
    exact hP (mem_support_iff.1 hu)
  rw [map_mul, map_prod, ← hDegSum, ← Finset.prod_pow_eq_pow_sum, ← one_mul (∏ s ∈ u.support, B ^ u s)]
  refine mul_le_mul' hc (Finset.prod_le_prod fun s _ => ?_)
  rw [map_pow]
  exact pow_le_pow_left' (hz s) _

theorem valuation_root_le_of_relation {Ω : Type} [Field Ω] (O : ValuationSubring Ω) {x : Ω}
    {e : ℕ} (b : ℕ → Ω) (T : O.ValueGroup) (hb : ∀ l < e, O.valuation (b (e - l)) ≤ T ^ (e - l))
    (hx : x ^ e + ∑ l ∈ Finset.range e, b (e - l) * x ^ l = 0) : O.valuation x ≤ T := by
  by_contra h'
  have h := not_le.1 h'
  have hx0 : O.valuation x ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  have hsum : O.valuation (∑ l ∈ Finset.range e, b (e - l) * x ^ l) < O.valuation x ^ e := by
    refine Valuation.map_sum_lt _ (pow_ne_zero _ hx0) fun l hl => ?_
    have hl' := Finset.mem_range.1 hl
    rw [map_mul, map_pow]
    calc O.valuation (b (e - l)) * O.valuation x ^ l ≤ T ^ (e - l) * O.valuation x ^ l :=
          by gcongr; exact hb l hl'
      _ < O.valuation x ^ (e - l) * O.valuation x ^ l :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h zero_le (Nat.sub_ne_zero_of_lt hl'))
            (pow_pos (zero_lt_iff.2 hx0) _)
      _ = O.valuation x ^ e := by rw [← pow_add, Nat.sub_add_cancel hl'.le]
  have hxe : x ^ e = -∑ l ∈ Finset.range e, b (e - l) * x ^ l := eq_neg_of_add_eq_zero_left hx
  rw [← Valuation.map_neg, ← hxe, map_pow] at hsum
  exact lt_irrefl _ hsum

theorem max_one_valuation_eq_pow_of_condition {k : Type} [Field k] (n M d : ℕ) (hd : 1 ≤ d) (I : Ideal (MvPolynomial (Fin n ⊕ Fin M) k))
    (F : Fin n ⊕ Fin M → MvPolynomial (Fin n ⊕ Fin M) k) (hC : IntegralFiniteCondition n M d I F) :
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : Fin n ⊕ Fin M → Ω) (O : ValuationSubring Ω), Over k O →
      I ≤ defectIdeal k y → max 1 (maxValuation2 O fun i => aeval y (F (.inl i))) = max 1 (maxValuation2 O fun i => y (.inl i)) ^ d := by
  intro Ω _ _ y O hO hI
  set T := maxValuation2 O fun i => y (.inl i) with hTDef
  have hEvalZero : ∀ P ∈ I, aeval y P = 0 := fun P hP => RingHom.mem_ker.1 (hI hP)
  have hleft : ∀ i, O.valuation (y (.inl i)) ≤ T := fun i =>
    Finset.le_sup (f := fun i => O.valuation (y (.inl i))) (Finset.mem_univ i)
  have hValLe : ∀ s, O.valuation (y s) ≤ T := by
    rintro (i | j)
    · exact hleft i
    · obtain ⟨e, a, ha, hmem⟩ := hC.homogeneousWitness j
      have h0 := hEvalZero _ hmem
      simp only [map_add, map_pow, map_sum, map_mul, aeval_X, aeval_rename] at h0
      exact valuation_root_le_of_relation O (fun l => aeval (y ∘ Sum.inl) (a l)) T
        (fun l _ => valuation_aeval_homogeneous_le_bound O hO (ha _) _ T hleft) h0
  have hF : ∀ i, O.valuation (aeval y (F (.inl i))) ≤ maxValuation2 O fun i => aeval y (F (.inl i)) := fun i =>
    Finset.le_sup (f := fun i => O.valuation (aeval y (F (.inl i)))) (Finset.mem_univ i)
  apply le_antisymm
  · refine max_le (one_le_pow_of_one_le' (le_max_left _ _) d) ?_
    refine le_trans (Finset.sup_le fun i _ => ?_) (pow_le_pow_left' (le_max_right 1 T) d)
    exact valuation_aeval_homogeneous_le_bound O hO (hC.mapFilt _) y T hValLe
  · rcases le_or_gt T 1 with hT | hT
    · rw [max_eq_left hT, one_pow]
      exact le_max_left _ _
    rw [max_eq_right hT.le]
    refine le_trans ?_ (le_max_right _ _)
    obtain ⟨i, -, hi⟩ : ∃ i ∈ (Finset.univ : Finset (Fin n)), T = O.valuation (y (.inl i)) := by
      rcases (Finset.univ : Finset (Fin n)).eq_empty_or_nonempty with he | hNonzero
      · rw [hTDef, maxValuation2, he, Finset.sup_empty] at hT
        exact absurd hT not_lt_bot
      · exact Finset.exists_mem_eq_sup _ hNonzero _
    obtain ⟨N, hDegLe63, hN⟩ := hC.null
    obtain ⟨c, hc, hmem⟩ := hN i
    have h0 := hEvalZero _ hmem
    simp only [map_sub, map_pow, map_sum, map_mul, aeval_X] at h0
    have hle : T ^ (N - d) * T ^ d ≤ T ^ (N - d) * maxValuation2 O fun i => aeval y (F (.inl i)) := by
      rw [← pow_add, Nat.sub_add_cancel hDegLe63, hi, ← map_pow, sub_eq_zero.1 h0, ← hi]
      refine Valuation.map_sum_le _ fun j _ => ?_
      rw [map_mul]
      exact mul_le_mul' (valuation_aeval_homogeneous_le_bound O hO (hc j) y T hValLe) (hF j)
    exact le_of_mul_le_mul_left hle (pow_pos (zero_lt_one.trans hT) _)

theorem homogeneous_component_mul_top {σ R : Type} [CommSemiring R] {P Q : MvPolynomial σ R}
    {d N : ℕ} (hQ : Q.IsHomogeneous d) (hDegLe63 : d ≤ N) :
    homogeneousComponent N (P * Q) = homogeneousComponent (N - d) P * Q := by
  classical
  conv_lhs => rw [← sum_homogeneousComponent P, Finset.sum_mul, map_sum]
  have key : ∀ m ∈ Finset.range (P.totalDegree + 1),
      homogeneousComponent N (homogeneousComponent m P * Q) =
        if m = N - d then homogeneousComponent m P * Q else 0 := by
    intro m _
    rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous m P).mul hQ)]
    split_ifs with h1 h2 h2 <;> first | rfl | omega
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    have h0 : homogeneousComponent (N - d) P = 0 := homogeneousComponent_eq_zero _ _ (by omega)
    rw [h0, zero_mul]

theorem aeval_smul_homogeneous7 {σ R A : Type} [CommSemiring R] [CommSemiring A]
    [Algebra R A] {P : MvPolynomial σ R} {m : ℕ} (hP : P.IsHomogeneous m) (c : A) (g : σ → A) :
    aeval (fun i => c * g i) P = c ^ m * aeval g P := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' : ∑ i ∈ u.support, u i = m := by
    have := hP (mem_support_iff.mp hu)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hu']
  ring

theorem exists_monic_homogeneous_relation (S : Scheme2 Qbar) (j : Fin S.M) :
    ∃ (e : ℕ) (a : ℕ → MvPolynomial (Fin S.n) Qbar), (∀ l, (a l).IsHomogeneous l) ∧
      (X (Sum.inr j : Fin S.n ⊕ Fin S.M) : MvPolynomial (Fin S.n ⊕ Fin S.M) Qbar) ^ e +
        ∑ l ∈ Finset.range e, rename (Sum.inl : Fin S.n → Fin S.n ⊕ Fin S.M) (a (e - l)) *
          X (Sum.inr j : Fin S.n ⊕ Fin S.M) ^ l ∈ S.I := by
  obtain ⟨χ, hχ, hI⟩ := S.integral j
  refine ⟨χ.natDegree, fun m => homogeneousComponent m (χ.coeff (χ.natDegree - m)),
    fun l => homogeneousComponent_isHomogeneous _ _, ?_⟩
  have h := S.hom _ hI χ.natDegree
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hχ.coeff_natDegree, map_one, one_mul,
    map_add, map_sum, homogeneousComponent_eq_self (isHomogeneous_X_pow _ _), add_comm] at h
  convert h using 2
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_range] at hl
  rw [homogeneous_component_mul_top (isHomogeneous_X_pow _ _) hl.le]
  dsimp only
  rw [Nat.sub_sub_self hl.le]
  simp [rename_homogeneousComponent]

theorem base_coord_eq_zero_of_common_zero (S : Scheme2 Qbar) (y : Fin S.n ⊕ Fin S.M → Qbar)
    (hy : ∀ P ∈ S.I, aeval y P = 0) (hF : ∀ j, aeval y (S.F (Sum.inl j)) = 0) (i : Fin S.n) :
    y (Sum.inl i) = 0 := by
  classical
  by_contra ht
  let O : ValuationSubring (RatFunc Qbar) := (RatFunc.inftyValuation Qbar).valuationSubring
  have hC : Over Qbar O := by
    intro c
    rw [Valuation.mem_valuationSubring_iff, RatFunc.algebraMap_eq_C]
    by_cases hc : c = 0
    · simp [hc]
    · rw [RatFunc.inftyValuation.C _ hc]
  have hX : (RatFunc.X : RatFunc Qbar) ∉ O := by
    rw [Valuation.mem_valuationSubring_iff, RatFunc.inftyValuation.X, not_le]
    simp
  let z : Fin S.n ⊕ Fin S.M → RatFunc Qbar :=
    fun a => RatFunc.X * algebraMap Qbar (RatFunc Qbar) (y a)
  have hz : ∀ (P : MvPolynomial (Fin S.n ⊕ Fin S.M) Qbar) (m : ℕ), P.IsHomogeneous m →
      aeval y P = 0 → aeval z P = 0 := by
    intro P m hP h0
    rw [aeval_smul_homogeneous7 hP]
    have h1 : aeval (fun a => algebraMap Qbar (RatFunc Qbar) (y a)) P =
        algebraMap Qbar (RatFunc Qbar) (aeval y P) := aeval_algebraMap_apply (RatFunc Qbar) y P
    rw [h1, h0, map_zero, mul_zero]
  have hISub : S.I ≤ defectIdeal Qbar z := by
    intro P hP
    show aeval z P = 0
    rw [← sum_homogeneousComponent P, map_sum]
    exact Finset.sum_eq_zero fun m _ =>
      hz _ m (homogeneousComponent_isHomogeneous m P) (hy _ (S.hom P hP m))
  have hEvalF : ∀ j, aeval z (S.F (Sum.inl j)) = 0 := fun j => hz _ _ (S.mapFilt _) (hF j)
  have hPole := S.pole (RatFunc Qbar) z O hC hISub
  have hleft : max 1 (maxValuation2 O fun j => aeval z (S.F (Sum.inl j))) = 1 := by
    refine max_eq_left (Finset.sup_le fun j _ => ?_)
    dsimp only
    rw [hEvalF j, map_zero]
    exact zero_le
  have hlt : 1 < O.valuation (z (Sum.inl i)) := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]
    intro hmem
    apply hX
    have hinv : algebraMap Qbar (RatFunc Qbar) (y (Sum.inl i))⁻¹ ∈ O := hC _
    convert O.mul_mem _ _ hmem hinv using 1
    simp only [z, mul_assoc, ← map_mul, mul_inv_cancel₀ ht, map_one, mul_one]
  have hgt : 1 < max 1 (maxValuation2 O fun j => z (Sum.inl j)) :=
    lt_max_of_lt_right (lt_of_lt_of_le hlt
      (Finset.le_sup (f := fun j => O.valuation (z (Sum.inl j))) (Finset.mem_univ i)))
  rw [hleft] at hPole
  exact (one_lt_pow₀ hgt (by have := S.two_le; omega)).ne hPole

theorem exists_pow_mem_ideal_sup_span (S : Scheme2 Qbar) (i : Fin S.n) : ∃ N : ℕ,
    (X (Sum.inl i) : MvPolynomial (Fin S.n ⊕ Fin S.M) Qbar) ^ N ∈
      S.I ⊔ Ideal.span (Set.range fun j => S.F (Sum.inl j)) := by
  have h : (X (Sum.inl i) : MvPolynomial (Fin S.n ⊕ Fin S.M) Qbar) ∈
      (S.I ⊔ Ideal.span (Set.range fun j => S.F (Sum.inl j))).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := Qbar), mem_vanishingIdeal_iff]
    intro y hy
    rw [mem_zeroLocus_iff] at hy
    rw [aeval_X]
    refine base_coord_eq_zero_of_common_zero S y (fun P hP => ?_) (fun j => ?_) i
    · exact hy P (Ideal.mem_sup_left hP)
    · exact hy _ (Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩))
  exact h

theorem scheme_satisfies_condition (S : Scheme2 Qbar) : IntegralFiniteCondition S.n S.M S.d S.I S.F where
  mapFilt _ := S.mapFilt _
  homogeneousWitness j := exists_monic_homogeneous_relation S j
  null := by
    choose N hN using exists_pow_mem_ideal_sup_span S
    refine ⟨S.d + ∑ i, N i, Nat.le_add_right _ _, fun i => ?_⟩
    have hle : N i ≤ S.d + ∑ i, N i :=
      le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
        (Nat.le_add_left _ _)
    have hmem : (X (Sum.inl i) : MvPolynomial (Fin S.n ⊕ Fin S.M) Qbar) ^ (S.d + ∑ i, N i) ∈
        S.I ⊔ Ideal.span (Set.range fun j => S.F (Sum.inl j)) := by
      rw [← Nat.sub_add_cancel hle, pow_add]
      exact Ideal.mul_mem_left _ _ (hN i)
    obtain ⟨h, hh, g, hg, hsum⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨b, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hg
    refine ⟨fun j => homogeneousComponent (S.d + ∑ i, N i - S.d) (b j),
      fun j => homogeneousComponent_isHomogeneous _ _, ?_⟩
    have hcomp := congrArg (homogeneousComponent (S.d + ∑ i, N i)) hsum
    rw [map_add, map_sum, homogeneousComponent_eq_self (isHomogeneous_X_pow _ _)] at hcomp
    simp only [homogeneous_component_mul_top (S.mapFilt _) (Nat.le_add_right _ _)] at hcomp
    rw [← hcomp, add_sub_cancel_right]
    exact S.hom h hh _

theorem residue_algebra_map (V : ValuationSubring Qbar) (x : V) :
    residueOf V (algebraMap V Qbar x) = IsLocalRing.residue V x := by
  simp [residueOf]

theorem coeff_reduce_poly_residue (V : ValuationSubring Qbar) {ι : Type} (P : MvPolynomial ι Qbar)
    (m : ι →₀ ℕ) : (reducePoly V P).coeff m = residueOf V (P.coeff m) := by
  classical
  by_cases h : m ∈ P.support
  · simp [reducePoly, coeff_monomial, h]
  · have h0 : P.coeff m = 0 := notMem_support_iff.mp h
    have hz : residueOf V 0 = 0 := by
      simpa using residue_algebra_map V 0
    simp [reducePoly, coeff_monomial, h, h0, hz]

theorem reduce_poly_is_homogeneous (V : ValuationSubring Qbar) {ι : Type} {P : MvPolynomial ι Qbar}
    {k : ℕ} (h : P.IsHomogeneous k) : (reducePoly V P).IsHomogeneous k := by
  intro m hm
  apply h
  intro h0
  apply hm
  rw [coeff_reduce_poly_residue, h0]
  simpa using residue_algebra_map V 0

theorem reduce_poly_map_algebra_map (V : ValuationSubring Qbar) {ι : Type} (Q : MvPolynomial ι V) :
    reducePoly V (map (algebraMap V Qbar) Q) = map (IsLocalRing.residue V) Q := by
  ext m
  rw [coeff_reduce_poly_residue, coeff_map, coeff_map, residue_algebra_map]

theorem exists_lift_algebra_map (V : ValuationSubring Qbar) {ι : Type} (P : MvPolynomial ι Qbar)
    (h : ∀ m, P.coeff m ∈ V) : ∃ Q : MvPolynomial ι V, map (algebraMap V Qbar) Q = P := by
  have hP : P ∈ Set.range (map (algebraMap V Qbar)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hx
    exact ⟨⟨_, h m⟩, rfl⟩
  exact hP

theorem reduce_mem_reduced_ideal (V : ValuationSubring Qbar) {σ : Type} (I : Ideal (MvPolynomial σ Qbar))
    (Q : MvPolynomial σ V) (h : map (algebraMap V Qbar) Q ∈ I) : map (IsLocalRing.residue V) Q ∈ reducedIdeal V I := by
  rw [← reduce_poly_map_algebra_map]
  refine Ideal.subset_span ⟨_, ⟨h, fun m => ?_⟩, rfl⟩
  rw [coeff_map]
  exact (Q.coeff m).2

theorem exists_modulus_condition_reduces {n M d : ℕ} (I : Ideal (MvPolynomial (Fin n ⊕ Fin M) Qbar))
    (F : Fin n ⊕ Fin M → MvPolynomial (Fin n ⊕ Fin M) Qbar) (hC : IntegralFiniteCondition n M d I F) : ∃ m : ℕ, 0 < m ∧
    ∀ p : ℕ, p.Prime → ¬ p ∣ m → ∀ V : ValuationSubring Qbar, V.valuation (p : Qbar) < 1 →
      IntegralFiniteCondition n M d (reducedIdeal V I) (fun i => reducePoly V (F i)) := by
  classical
  obtain ⟨hF, hI, N, hDegLe63, hN⟩ := hC
  choose e a ha hae using hI
  choose c hc hce using hN
  obtain ⟨m₁, hm₁, h₁⟩ := exists_modulus_integral_coeffs (Sum.elim F (fun x : Fin n × Fin n => c x.1 x.2))
  obtain ⟨m₂, hm₂, h₂⟩ := exists_modulus_integral_coeffs (fun x : Σ j : Fin M, Fin (e j + 1) => a x.1 x.2)
  refine ⟨m₁ * m₂, Nat.mul_pos hm₁ hm₂, fun p hp hMapMonic4 V hV => ?_⟩
  obtain ⟨hp₁, hp₂⟩ := not_dvd_of_not_dvd_mul hMapMonic4
  have hFCoeff : ∀ i m, (F i).coeff m ∈ V := fun i => h₁ p hp hp₁ V hV (Sum.inl i)
  have hcCoeff : ∀ i k m, (c i k).coeff m ∈ V := fun i k => h₁ p hp hp₁ V hV (Sum.inr (i, k))
  have haCoeff : ∀ j l, l ≤ e j → ∀ m, (a j l).coeff m ∈ V := fun j l hl =>
    h₂ p hp hp₂ V hV ⟨j, ⟨l, Nat.lt_succ_of_le hl⟩⟩
  refine ⟨fun i => reduce_poly_is_homogeneous V (hF i), fun j => ?_, ⟨N, hDegLe63, fun i => ?_⟩⟩
  · have hlift : ∀ l, ∃ Q : MvPolynomial (Fin n) V, l ≤ e j → map (algebraMap V Qbar) Q = a j l := by
      intro l
      by_cases hl : l ≤ e j
      · obtain ⟨Q, hQ⟩ := exists_lift_algebra_map V _ (haCoeff j l hl)
        exact ⟨Q, fun _ => hQ⟩
      · exact ⟨0, fun h => absurd h hl⟩
    choose A hA using hlift
    refine ⟨e j, fun l => reducePoly V (a j l), fun l => reduce_poly_is_homogeneous V (ha j l), ?_⟩
    have hmem := reduce_mem_reduced_ideal V I
      (X (Sum.inr j) ^ e j + ∑ l ∈ Finset.range (e j), rename Sum.inl (A (e j - l)) * X (Sum.inr j) ^ l)
      (by
        simp only [map_add, map_sum, map_mul, map_pow, map_X, map_rename]
        convert hae j using 2
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hA _ (Nat.sub_le _ _)])
    simp only [map_add, map_sum, map_mul, map_pow, map_X, map_rename] at hmem
    rw [Finset.sum_congr rfl fun l _ => by rw [← reduce_poly_map_algebra_map, hA (e j - l) (Nat.sub_le _ _)]]
      at hmem
    exact hmem
  · choose C hC' using fun k => exists_lift_algebra_map V _ (hcCoeff i k)
    choose G hG using fun k => exists_lift_algebra_map V _ (hFCoeff (Sum.inl k))
    refine ⟨fun k => reducePoly V (c i k), fun k => reduce_poly_is_homogeneous V (hc i k), ?_⟩
    have hmem := reduce_mem_reduced_ideal V I (X (Sum.inl i) ^ N - ∑ k, C k * G k)
      (by
        simp only [map_sub, map_sum, map_mul, map_pow, map_X, hC', hG]
        exact hce i)
    simp only [map_sub, map_sum, map_mul, map_pow, map_X] at hmem
    rw [Finset.sum_congr rfl fun k _ => by rw [← reduce_poly_map_algebra_map, ← reduce_poly_map_algebra_map, hC', hG]]
      at hmem
    exact hmem
