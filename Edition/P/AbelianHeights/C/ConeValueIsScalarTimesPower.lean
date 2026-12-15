/- Reading edition
Proves that the cone's distinguished element equals a field scalar times T raised to the
cone weight, using that positive naturals with aʲbʷ = bʲaʷ and j ≠ w must coincide.
-/

module
public import P.AbelianHeights.C.ConeModelInterfaceStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ModelFromCone

open MvPolynomial Fintype ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.primalityImpliesLift

theorem aeval_mul_of_isHomogeneous4 {ι S : Type} [CommRing S] [Algebra ℤ S] {φ : MvPolynomial ι ℤ} {d : ℕ}
    (hφ : φ.IsHomogeneous d) (c : ι → S) (x : S) :
    aeval (fun j => x * c j) φ = x ^ d * aeval c φ := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hφ.degree_eq_sum_deg_support hm]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

theorem eq_of_pow_mul_pow_swap {a b j w : ℕ} (ha : 0 < a) (hb : 0 < b) (hj : j ≠ w)
    (h : a ^ j * b ^ w = b ^ j * a ^ w) : a = b := by
  wlog hlt : j < w generalizing j w
  · exact this (Ne.symm hj) (by rw [mul_comm (a ^ w), mul_comm (b ^ w)]; exact h.symm)
      (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hj))
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have hpos : 0 < a ^ j * b ^ j := by positivity
  have h2 : a ^ j * b ^ j * b ^ (e + 1) = a ^ j * b ^ j * a ^ (e + 1) := by
    calc a ^ j * b ^ j * b ^ (e + 1) = a ^ j * b ^ (j + e + 1) := by ring
      _ = b ^ j * a ^ (j + e + 1) := h
      _ = a ^ j * b ^ j * a ^ (e + 1) := by ring
  exact (Nat.pow_left_injective (Nat.succ_ne_zero e) (Nat.eq_of_mul_eq_mul_left hpos h2)).symm

public theorem lossWeight : ConeValueMonomial := by
  intro K L _ _ _ _ s ρ n ι α β _ _ w θ u T hT C
  classical
  haveI : CharZero K := RingHom.charZero (algebraMap K L)
  set c : Fin (n + 2) → K := fun j => ∑ q, (C.ℓ j q : K) * (w (u q.1) * w (θ q.2.1) ^ ρ * w (θ q.2.2)) with hc
  have hEvalT : ∀ j, forms2 C.ℓ ρ θ u (transcendentalExtension T w) j = T * algebraMap K L (c j) := by
    intro j
    simp only [forms2, weightedTripleMonomial, transcendentalExtension, hc, map_sum, map_mul, map_pow, map_intCast, Finset.mul_sum, Option.elim]
    exact Finset.sum_congr rfl fun q _ => by ring
  set ψ : MvPolynomial (Fin (n + 2)) ℤ →ₐ[ℤ] Polynomial K :=
    aeval fun j => Polynomial.X * Polynomial.C (c j) with hψ
  have hAevalT : ∀ p, Polynomial.aeval T (ψ p) = aeval (coneCoordinates C) p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C z => simp
    | add p r hp hr => rw [map_add, map_add, map_add, hp, hr]
    | mul_X p j hp =>
      rw [map_mul, map_mul, map_mul, hp]
      simp only [hψ, aeval_X, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, coneCoordinates, hEvalT]
  have hAevalComp : ∀ p : MvPolynomial (Option ι) ℤ,
      Polynomial.aeval T (aeval (fun o : Option ι => o.elim Polynomial.X fun i => Polynomial.C (w i)) p) =
        aeval (transcendentalExtension T w) p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C z => simp
    | add p r hp hr => rw [map_add, map_add, map_add, hp, hr]
    | mul_X p o hp =>
      rw [map_mul, map_mul, map_mul, hp]
      cases o <;> simp [transcendentalExtension]
  have hDenNe : (aeval w C.den : K) ≠ 0 := C.ne_zero.2.2
  set R : Polynomial K := Polynomial.C (aeval w C.den : K)⁻¹ *
    aeval (fun o : Option ι => o.elim Polynomial.X fun i => Polynomial.C (w i)) C.Y with hR
  have hAevalR : Polynomial.aeval T R = C.y := by
    rw [hR, map_mul, hAevalComp, Polynomial.aeval_C, ← C.primal.1, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hDenNe,
      map_one, one_mul]
  clear_value R
  set G : Polynomial (Polynomial K) := C.F.map ψ.toRingHom with hG
  have hGMonic : G.Monic := C.monic.map _
  have hGDeg : G.natDegree = C.F.natDegree := C.monic.natDegree_map _
  have hGNe : G ≠ 0 := hGMonic.ne_zero
  have hGEvalR : G.eval R = 0 := by
    apply (transcendental_iff_injective.mp hT)
    have h1 := Polynomial.hom_eval₂ C.F ψ.toRingHom (Polynomial.aeval T : Polynomial K →ₐ[K] L).toRingHom R
    have h2 : (Polynomial.aeval T : Polynomial K →ₐ[K] L).toRingHom.comp ψ.toRingHom =
        (aeval (coneCoordinates C)).toRingHom := RingHom.ext fun p => hAevalT p
    rw [h2] at h1
    rw [map_zero, hG, Polynomial.eval_map]
    refine h1.trans ?_
    rw [show (Polynomial.aeval T : Polynomial K →ₐ[K] L).toRingHom R = C.y from hAevalR]
    exact (C.minimal C.F).2 dvd_rfl
  have hGEvalScale : ∀ a : K, a ≠ 0 →
      G.eval (Polynomial.C (a⁻¹ ^ C.wt) * Polynomial.aeval (Polynomial.C a * Polynomial.X) R) = 0 := by
    intro a ha
    set σa : Polynomial K →ₐ[K] Polynomial K := Polynomial.aeval (Polynomial.C a * Polynomial.X) with hAnalytic
    have hSigma : ∀ p, σa (ψ p) = aeval (fun j => Polynomial.C a * (Polynomial.X * Polynomial.C (c j))) p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C z => simp [hAnalytic, hψ]
      | add p r hp hr => rw [map_add, map_add, map_add, hp, hr]
      | mul_X p j hp =>
        rw [map_mul, map_mul, map_mul, hp]
        simp only [hψ, hAnalytic, aeval_X, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.algebraMap_eq]
        ring
    have key : Polynomial.C (a ^ (C.F.natDegree * C.wt)) *
        G.eval (Polynomial.C (a⁻¹ ^ C.wt) * σa R) = σa (G.eval R) := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum, Finset.mul_sum, hGDeg]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ C.F.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hs : a ^ (C.F.natDegree * C.wt) * (a⁻¹ ^ C.wt) ^ i = a ^ ((C.F.natDegree - i) * C.wt) := by
        have h : C.F.natDegree * C.wt = (C.F.natDegree - i) * C.wt + i * C.wt := by
          rw [← add_mul, Nat.sub_add_cancel hi']
        rw [h, pow_add, ← pow_mul, inv_pow, mul_assoc, mul_comm i C.wt, mul_inv_cancel₀ (pow_ne_zero _ ha),
          mul_one]
      have hcoeff : σa (G.coeff i) = Polynomial.C (a ^ ((C.F.natDegree - i) * C.wt)) * G.coeff i := by
        rw [hG, Polynomial.coeff_map]
        change σa (ψ (C.F.coeff i)) = _ * ψ (C.F.coeff i)
        have hh := aeval_mul_of_isHomogeneous4 (C.homogeneous i hi')
          (fun j => Polynomial.X * Polynomial.C (c j)) (Polynomial.C a)
        beta_reduce at hh
        rw [hSigma, hh, map_pow]
      rw [map_mul σa (G.coeff i) (R ^ i), map_pow σa R i, hcoeff, ← hs,
        map_mul Polynomial.C (a ^ (C.F.natDegree * C.wt)) ((a⁻¹ ^ C.wt) ^ i), mul_pow,
        ← map_pow Polynomial.C (a⁻¹ ^ C.wt) i]
      ring
    have h0 := key
    rw [hGEvalR, map_zero] at h0
    exact (mul_eq_zero.1 h0).resolve_left (by simp [ha])
  have hCastNe : ∀ k : ℕ, ((k : K) + 1) ≠ 0 := fun k => Nat.cast_add_one_ne_zero k
  let scaledPoly : ℕ → Polynomial K := fun k => Polynomial.C (((k : K) + 1)⁻¹ ^ C.wt) *
    Polynomial.aeval (Polynomial.C ((k : K) + 1) * Polynomial.X) R
  have hmaps : ∀ k ∈ Finset.range (C.F.natDegree + 1), scaledPoly k ∈ G.roots.toFinset := by
    intro k _
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hGNe]
    exact hGEvalScale _ (hCastNe k)
  have hcard : G.roots.toFinset.card < (Finset.range (C.F.natDegree + 1)).card := by
    rw [Finset.card_range]
    calc G.roots.toFinset.card ≤ Multiset.card G.roots := Multiset.toFinset_card_le _
      _ ≤ G.natDegree := Polynomial.card_roots' G
      _ < C.F.natDegree + 1 := by rw [hGDeg]; omega
  obtain ⟨firstIdx, _, secondIdx, _, hk, hMapEq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hCoeffZero : ∀ j, j ≠ C.wt → R.coeff j = 0 := by
    intro j hj
    by_contra hr
    have h := congrArg (fun p => Polynomial.coeff p j) hMapEq
    simp only [scaledPoly, Polynomial.coeff_C_mul, ← Polynomial.comp_eq_aeval, Polynomial.comp_C_mul_X_coeff] at h
    have e1 : ((firstIdx : K) + 1)⁻¹ ^ C.wt * ((firstIdx : K) + 1) ^ C.wt = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (hCastNe firstIdx), one_pow]
    have e2 : ((secondIdx : K) + 1)⁻¹ ^ C.wt * ((secondIdx : K) + 1) ^ C.wt = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (hCastNe secondIdx), one_pow]
    have h3 : R.coeff j * (((firstIdx : K) + 1) ^ j * ((secondIdx : K) + 1) ^ C.wt - ((secondIdx : K) + 1) ^ j * ((firstIdx : K) + 1) ^ C.wt)
        = 0 := by
      linear_combination (((firstIdx : K) + 1) ^ C.wt * ((secondIdx : K) + 1) ^ C.wt) * h -
        (R.coeff j * ((firstIdx : K) + 1) ^ j * ((secondIdx : K) + 1) ^ C.wt) * e1 +
        (R.coeff j * ((secondIdx : K) + 1) ^ j * ((firstIdx : K) + 1) ^ C.wt) * e2
    have h4 := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hr)
    have hN : (firstIdx + 1) ^ j * (secondIdx + 1) ^ C.wt = (secondIdx + 1) ^ j * (firstIdx + 1) ^ C.wt := by exact_mod_cast h4
    have := eq_of_pow_mul_pow_swap (Nat.succ_pos firstIdx) (Nat.succ_pos secondIdx) hj hN
    omega
  refine ⟨R.coeff C.wt, ?_⟩
  have hRMonomial : R = Polynomial.C (R.coeff C.wt) * Polynomial.X ^ C.wt := by
    ext j
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · rw [h]
    · exact hCoeffZero j h
  calc C.y = Polynomial.aeval T R := hAevalR.symm
    _ = Polynomial.aeval T (Polynomial.C (R.coeff C.wt) * Polynomial.X ^ C.wt) := congrArg _ hRMonomial
    _ = algebraMap K L (R.coeff C.wt) * T ^ C.wt := by simp

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ModelFromCone
