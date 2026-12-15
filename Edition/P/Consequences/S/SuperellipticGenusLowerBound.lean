/- Reading edition
Combines valuation estimates for differentials with basis and trace duality hypotheses to
establish genus at least two for the specified superelliptic models.
-/

module
public import P.Consequences.I.IntegralPointAndThueBoundStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Integral
open NumberField Height Module Polynomial ArithmeticCore.V StatementData ArithmeticResults.Curves2

section Local
variable {k K : Type} [Field k] [Field K] [Algebra k K] {O : ValuationSubring K}

private theorem aeval_mem_of_coeffs_mem (hk : ∀ c : k, algebraMap k K c ∈ O) {u : K} (hu : u ∈ O) (p : k[X]) :
    aeval u p ∈ O := by
  induction p using Polynomial.induction_on with
  | C a => simpa using hk a
  | add p q hp hq => simpa using add_mem hp hq
  | monomial j a ih => simpa [pow_succ, ← mul_assoc] using mul_mem ih hu

private theorem valuation_algebra_map_eq_one_of_ne_zero (hk : ∀ c : k, algebraMap k K c ∈ O) {c : k} (hc : c ≠ 0) :
    O.valuation (algebraMap k K c) = 1 := by
  have : IsUnit (⟨algebraMap k K c, hk c⟩ : O) :=
    isUnit_iff_exists_inv.2 ⟨⟨algebraMap k K c⁻¹, hk _⟩, Subtype.ext (by simp [hc])⟩
  exact (O.valuation_eq_one_iff _).1 this

private theorem valuation_aeval_eq_one_of_const_ne (hk : ∀ c : k, algebraMap k K c ∈ O) {u : K} (hu : O.valuation u < 1)
    {p : k[X]} (hp : p.coeff 0 ≠ 0) : O.valuation (aeval u p) = 1 := by
  obtain ⟨q, hq⟩ := X_dvd_sub_C (p := p)
  have hpq : aeval u p = algebraMap k K (p.coeff 0) + u * aeval u q := by
    have := congrArg (aeval u) hq
    simp only [map_sub, map_mul, aeval_C, aeval_X] at this
    linear_combination this
  have hValLe := (O.valuation_le_one_iff _).2 (aeval_mem_of_coeffs_mem hk ((O.valuation_le_one_iff u).1 hu.le) q)
  rw [hpq, Valuation.map_add_eq_of_lt_left, valuation_algebra_map_eq_one_of_ne_zero hk hp]
  rw [valuation_algebra_map_eq_one_of_ne_zero hk hp, map_mul]
  exact (mul_le_of_le_one_right' hValLe).trans_lt hu

private theorem scaled_differential_integral (hk : ∀ c : k, algebraMap k K c ∈ O) {m : k} (hm : m ≠ 0) {n : ℕ} (hn : n ≠ 0)
    {P : k[X]} {u z : K} (hu : u ∈ O) (hz : z ≠ 0) (hrel : algebraMap k K m * z ^ n = aeval u P)
    (h : O.valuation (aeval u P) = 1 ∨ O.valuation (aeval u (derivative P)) = 1) :
    ∃ c ∈ O, ∃ w ∈ O,
      (z ^ (n - 1))⁻¹ • KaehlerDifferential.D k K u = c • KaehlerDifferential.D k K w := by
  have hValPowEq : O.valuation z ^ n = O.valuation (aeval u P) := by
    rw [← hrel, map_mul, valuation_algebra_map_eq_one_of_ne_zero hk hm, one_mul, map_pow]
  have hValPLe := (O.valuation_le_one_iff _).2 (aeval_mem_of_coeffs_mem hk hu P)
  have hzMem : z ∈ O := by
    refine (O.valuation_le_one_iff z).1 (not_lt.1 fun h1 => ?_)
    exact (one_lt_pow₀ h1 hn).not_ge (hValPowEq ▸ hValPLe)
  rcases h with h | h
  · have hValOne : O.valuation z = 1 := by
      refine ((O.valuation_le_one_iff z).2 hzMem).antisymm (not_lt.1 fun h1 => ?_)
      exact (pow_lt_one₀ zero_le h1 hn).ne (hValPowEq.trans h)
    refine ⟨(z ^ (n - 1))⁻¹, (O.valuation_le_one_iff _).1 (by simp [hValOne]), u, hu, rfl⟩
  · set w := aeval u (derivative P)
    have hw : w ≠ 0 := fun h0 => by simp [h0] at h
    have hd : w • KaehlerDifferential.D k K u =
        (algebraMap k K m * n * z ^ (n - 1)) • KaehlerDifferential.D k K z := by
      have := congrArg (KaehlerDifferential.D k K) hrel
      rw [Derivation.map_aeval, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
        Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, smul_smul, smul_smul] at this
      rw [← this, mul_comm (algebraMap k K m), mul_assoc, mul_comm (n : K)]
    have hDuEq : KaehlerDifferential.D k K u =
        w⁻¹ • (algebraMap k K m * n * z ^ (n - 1)) • KaehlerDifferential.D k K z := by
      rw [← hd, smul_smul, inv_mul_cancel₀ hw, one_smul]
    refine ⟨w⁻¹ * (algebraMap k K m * n), ?_, z, hzMem, ?_⟩
    · exact mul_mem ((O.valuation_le_one_iff _).1 (by simp [w, h])) (mul_mem (hk m) (by simp))
    · have hz' : z ^ (n - 1) ≠ 0 := pow_ne_zero _ hz
      rw [hDuEq, smul_smul, smul_smul]
      congr 1
      field_simp
end Local

section Derivations5
variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]

private theorem superelliptic_differential_regular {n : ℕ} {φ : k[X]} {m : k} {t y : K} (hm : m ≠ 0) (hφ : IsSquarefreeBinaryForm n φ)
    (ht : t ≠ 0) (hy : y ≠ 0) (hrel : algebraMap k K m * y ^ n = aeval t φ) {j : ℕ} (hj : j + 3 ≤ n) :
    Curves2.IsRegularDifferentialCoeff k t (t ^ j * (y ^ (n - 1))⁻¹) := by
  have hn : n ≠ 0 := by omega
  simp only [Curves2.IsRegularDifferentialCoeff, regularDifferentials, Submodule.mem_iInf]
  intro O hk
  apply Submodule.subset_span
  have hle {x : K} (hx : x ∈ O) : O.valuation x ≤ 1 := (O.valuation_le_one_iff x).2 hx
  by_cases htMem24 : t ∈ O
  · have hloc : O.valuation (aeval t φ) = 1 ∨ O.valuation (aeval t (derivative φ)) = 1 := by
      obtain ⟨a, b, hab⟩ := (PerfectField.separable_iff_squarefree.2 hφ.1 : φ.Separable)
      have hab' := congrArg (aeval t) hab
      simp only [map_add, map_mul, map_one] at hab'
      rcases (hle (aeval_mem_of_coeffs_mem hk htMem24 φ)).lt_or_eq with h1 | h1
      · right
        have hb : O.valuation (aeval t b * aeval t (derivative φ)) = 1 := by
          rw [eq_sub_of_add_eq' hab', sub_eq_add_neg, Valuation.map_add_eq_of_lt_left, map_one]
          rw [map_one, Valuation.map_neg, map_mul]
          exact (mul_le_of_le_one_left' (hle (aeval_mem_of_coeffs_mem hk htMem24 a))).trans_lt h1
        rw [map_mul] at hb
        refine le_antisymm (hle (aeval_mem_of_coeffs_mem hk htMem24 _)) ?_
        rw [← hb]
        exact mul_le_of_le_one_left' (hle (aeval_mem_of_coeffs_mem hk htMem24 b))
      · exact Or.inl h1
    obtain ⟨c, hc, w, hw, he⟩ := scaled_differential_integral hk hm hn htMem24 hy hrel hloc
    exact ⟨t ^ j * c, mul_mem (pow_mem htMem24 j) hc, w, hw, by rw [mul_smul, he, smul_smul]⟩
  · have hInvMem : t⁻¹ ∈ O := (O.mem_or_inv_mem t).resolve_left htMem24
    have hu1 : O.valuation t⁻¹ < 1 := by
      refine (hle hInvMem).lt_of_ne fun h1 => htMem24 ?_
      rw [← O.valuation_le_one_iff, ← inv_inv t, map_inv₀, h1, inv_one]
    have hReverseEval : aeval t⁻¹ φ.reverse * t ^ φ.natDegree = aeval t φ := by
      let _ : Invertible t := invertibleOfNonzero ht
      simpa [aeval_def, invOf_eq_inv] using eval₂_reverse_mul_pow (algebraMap k K) t φ
    have hc0 : φ.reverse.coeff 0 ≠ 0 := by simpa [coeff_zero_reverse] using hφ.1.ne_zero
    obtain ⟨P, hP, hPc⟩ : ∃ P : k[X], algebraMap k K m * (y * t⁻¹) ^ n = aeval t⁻¹ P ∧
        (P.coeff 0 ≠ 0 ∨ (derivative P).coeff 0 ≠ 0) := by
      rcases hφ.2 with hd | hd
      · refine ⟨φ.reverse, ?_, Or.inl hc0⟩
        rw [mul_pow, ← mul_assoc, hrel, ← hReverseEval, hd, mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one]
      · refine ⟨X * φ.reverse, ?_, Or.inr ?_⟩
        · rw [mul_pow, ← mul_assoc, hrel, ← hReverseEval, ← hd, map_mul, aeval_X, pow_succ, ← mul_assoc,
            mul_assoc (aeval t⁻¹ φ.reverse) (t ^ _), ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one, mul_comm]
        · simpa [coeff_derivative, coeff_X_mul] using hc0
    have hloc : O.valuation (aeval t⁻¹ P) = 1 ∨ O.valuation (aeval t⁻¹ (derivative P)) = 1 :=
      hPc.imp (valuation_aeval_eq_one_of_const_ne hk hu1) (valuation_aeval_eq_one_of_const_ne hk hu1)
    obtain ⟨c, hc, w, hw, he⟩ :=
      scaled_differential_integral hk hm hn hInvMem (mul_ne_zero hy (inv_ne_zero ht)) hP hloc
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hj
    refine ⟨-t⁻¹ ^ e * c, mul_mem (neg_mem (pow_mem hInvMem e)) hc, w, hw, ?_⟩
    have hDtEq : KaehlerDifferential.D k K t = -(t ^ 2) • KaehlerDifferential.D k K t⁻¹ := by
      rw [Derivation.leibniz_inv, smul_smul, neg_mul_neg, ← mul_pow, mul_inv_cancel₀ ht, one_pow, one_smul]
    rw [mul_smul (-t⁻¹ ^ e) c, ← he, smul_smul, hDtEq, smul_smul, show j + 3 + e - 1 = j + 2 + e by omega]
    congr 1
    simp only [mul_pow, mul_inv, inv_pow, inv_inv]
    field_simp
    ring
end Derivations5

theorem superelliptic_genus_of_form_bounds : FormBoundsImplySuperellipticGenus := by
  intro hHomogeneous hSpanAux _ k K _ _ _ _ n φ m t y hn hm hφ hK hTrans
  obtain ⟨𝓑, rfl, hBasisProp⟩ := hHomogeneous k K hK t hTrans.transcendental
  obtain ⟨-, hSpan, -, hGenus, -⟩ := hSpanAux k K 𝓑
  rw [hGenus hBasisProp]
  have hrel : algebraMap k K m * y ^ n = aeval 𝓑.t φ := by
    have := hTrans.root
    simp only [eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      aeval_C] at this
    exact sub_eq_zero.1 this
  have hTranscend : Transcendental k 𝓑.t := hTrans.transcendental
  have ht : 𝓑.t ≠ 0 := fun h => hTranscend (h ▸ isAlgebraic_zero)
  have hy : y ≠ 0 := by
    rintro rfl
    refine hTranscend ⟨φ, hφ.1.ne_zero, ?_⟩
    rw [← hrel, zero_pow (by omega), mul_zero]
  have hw : (y ^ (n - 1))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hy)
  have hli : LinearIndependent k ![(y ^ (n - 1))⁻¹, 𝓑.t * (y ^ (n - 1))⁻¹] := by
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have h0 : aeval 𝓑.t (C a + C b * X) = 0 := by
      rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← add_mul] at hab
      simpa [hw] using hab
    have hp : C a + C b * X = 0 := by
      by_contra hNonzero
      exact hTranscend ⟨_, hNonzero, h0⟩
    exact ⟨by simpa using congrArg (coeff · 0) hp, by simpa using congrArg (coeff · 1) hp⟩
  have hle : Submodule.span k (Set.range ![(y ^ (n - 1))⁻¹, 𝓑.t * (y ^ (n - 1))⁻¹]) ≤
      Submodule.span k (Set.range 𝓑.s) := by
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun i => hSpan _ ?_)
    fin_cases i
    · simpa using superelliptic_differential_regular hm hφ ht hy hrel (j := 0) (by omega)
    · simpa using superelliptic_differential_regular hm hφ ht hy hrel (j := 1) (by omega)
  have : Module.Finite k (Submodule.span k (Set.range 𝓑.s)) := .span_of_finite k (Set.finite_range _)
  calc 2 = finrank k (Submodule.span k (Set.range ![(y ^ (n - 1))⁻¹, 𝓑.t * (y ^ (n - 1))⁻¹])) := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
    _ ≤ finrank k (Submodule.span k (Set.range 𝓑.s)) := Submodule.finrank_mono hle
    _ ≤ Fintype.card 𝓑.Index2 := finrank_range_le_card _

end ArithmeticResults.Integral
