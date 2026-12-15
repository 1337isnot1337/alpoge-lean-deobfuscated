/- Reading edition
Shows that a nonzero full logarithmic Jacobian yields a transcendence basis with
logarithmically dual derivations and obtains dual derivations for algebraically
independent families.
-/

module
public import P.Vojta.F.FirstIntegralVolumeExcessAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AbcCriteria.FirstIntegralHeightBound.DerivationCriterion
open TensorValuationExtension

section Field
variable {K : Type} [Field K] [CharZero K]

def derivationOverSubalgebra {R : Type} [CommRing R] [Algebra R K] (A : Subalgebra R K) (d : Derivation ℚ K K)
    (h : ∀ a ∈ A, d a = 0) : Derivation A K K where
  toFun := d
  map_add' := d.map_add
  map_smul' a x := by
    change d ((a : K) * x) = (a : K) * d x
    rw [d.leibniz, h _ a.2, smul_zero, add_zero, smul_eq_mul]
  map_one_eq_zero' := d.map_one_eq_zero
  leibniz' a b := d.leibniz a b

theorem derivation_eq_zero_on_adjoin2 (κ : IntermediateField ℚ K) (d : Derivation ℚ K K) (hκ : ∀ x ∈ κ, d x = 0)
    (S : Set K) (hS : ∀ x ∈ S, d x = 0) : ∀ x ∈ Algebra.adjoin κ S, d x = 0 := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r => exact hκ _ r.2
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [d.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

theorem sum_smul_derivations_apply {ι : Type} (s : Finset ι) (c : ι → K) (d : ι → Derivation ℚ K K) (x : K) :
    (∑ a ∈ s, c a • d a) x = ∑ a ∈ s, c a * d a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, Derivation.smul_apply, ih, smul_eq_mul]

theorem algebraic_independent_of_log_dual {ι : Type} [DecidableEq ι] (κ : IntermediateField ℚ K)
    {E : ι → Derivation ℚ K K} {ξ : ι → K} (h : relativeDerivationSpace κ E ξ) : AlgebraicIndependent κ ξ := by
  have hξ : ∀ i, ξ i ≠ 0 := fun i hi => by
    have h1 := h.2 i i
    rw [hi, div_zero] at h1
    simp at h1
  have hE : ∀ i j, E i (ξ j) = if i = j then ξ j else 0 := fun i j => by
    have h1 := h.2 i j
    rw [div_eq_iff (hξ j)] at h1
    rw [h1]
    split_ifs <;> simp
  refine algebraicIndependent_of_finite_type' (algebraMap κ K).injective fun t _ _ i hi haLe4 => ?_
  have hA : ∀ x ∈ Algebra.adjoin κ (ξ '' t), E i x = 0 :=
    derivation_eq_zero_on_adjoin2 κ (E i) (h.1 i) _ (by
      rintro _ ⟨j, hj, rfl⟩
      have hij : i ≠ j := fun e => hi (by rw [e]; exact hj)
      simp [hE, hij])
  let d := derivationOverSubalgebra (Algebra.adjoin κ (ξ '' t)) (E i) hA
  have hd : d (ξ i) = ξ i := by
    change E i (ξ i) = ξ i
    simp [hE]
  have hex : ∃ n, ∃ p : Polynomial (Algebra.adjoin κ (ξ '' t)), p ≠ 0 ∧ Polynomial.aeval (ξ i) p = 0 ∧
      p.natDegree = n := by
    obtain ⟨p, hp, hp0⟩ := haLe4
    exact ⟨_, p, hp, hp0, rfl⟩
  classical
  obtain ⟨p, hp, hp0, hdeg⟩ := Nat.find_spec hex
  have hDerivative : Polynomial.aeval (ξ i) (Polynomial.derivative p) = 0 := by
    have h1 := congrArg d hp0
    rw [Derivation.map_aeval, map_zero, hd, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_right (hξ i)
  have hn : p.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.aeval_C] at hp0
    have hc : p.coeff 0 = 0 := Subtype.ext hp0
    apply hp
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
  have hNonzero : Polynomial.derivative p ≠ 0 := Polynomial.derivative_ne_zero.mpr hn
  exact Nat.find_min hex ((Polynomial.natDegree_derivative_lt hn).trans_eq hdeg) ⟨_, hNonzero, hDerivative, rfl⟩

end Field

end ArithmeticCore.V.AbcCriteria.FirstIntegralHeightBound.DerivationCriterion

namespace ArithmeticCore.V.AbcCriteria.FirstIntegralHeightBound
open TensorValuationExtension DerivationCriterion

theorem lift_of_basis_and_expansion : DerivationDetCriterionStep := by
  intro dual 𝒮 X
  refine ⟨fun ξ hξ => ?_, fun b t ht => ?_⟩
  · set M : Matrix (Fin X.s) (Fin X.s) X.K := Matrix.of fun a i => X.D a (ξ i) / ξ i with hM
    have hDetAux4 : M.det ≠ 0 := hξ
    let E : Fin X.s → Derivation ℚ X.K X.K := fun c => ∑ a, M⁻¹ c a • X.D a
    have hE : relativeDerivationSpace X.κ E ξ := by
      refine ⟨fun c x hx => ?_, fun c j => ?_⟩
      · change (∑ a, M⁻¹ c a • X.D a) x = 0
        rw [sum_smul_derivations_apply]
        exact Finset.sum_eq_zero fun a _ => by rw [X.vertical a x hx, mul_zero]
      · change (∑ a, M⁻¹ c a • X.D a) (ξ j) / ξ j = _
        have h2 := congrFun (congrFun (Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hDetAux4)) c) j
        rw [Matrix.mul_apply, Matrix.one_apply] at h2
        rw [sum_smul_derivations_apply, Finset.sum_div]
        simp_rw [mul_div_assoc]
        exact h2
    refine ⟨(algebraic_independent_of_log_dual X.κ hE).isTranscendenceBasis_of_trdeg_le_of_finite ?_, E, hE⟩
    rw [← X.basis.cardinalMk_eq_trdeg]
  · classical
    obtain ⟨B, hsub, hB⟩ := exists_isTranscendenceBasis_superset (R := X.κ) (s := Set.range t) ht.to_subtype_range
    obtain ⟨D', hD'⟩ := dual X.K X.κ B Subtype.val hB
    refine ⟨fun k => D' ⟨t k, hsub ⟨k, rfl⟩⟩, fun k => hD'.1 _, fun k l => ?_⟩
    have h := hD'.2 ⟨t k, hsub ⟨k, rfl⟩⟩ ⟨t l, hsub ⟨l, rfl⟩⟩
    by_cases hkLeLam : k = l
    · subst hkLeLam
      simpa using h
    · have hNonzero : (⟨t k, hsub ⟨k, rfl⟩⟩ : B) ≠ ⟨t l, hsub ⟨l, rfl⟩⟩ :=
        fun e => hkLeLam (ht.injective (congrArg Subtype.val e))
      simpa [hkLeLam, hNonzero] using h

end ArithmeticCore.V.AbcCriteria.FirstIntegralHeightBound
