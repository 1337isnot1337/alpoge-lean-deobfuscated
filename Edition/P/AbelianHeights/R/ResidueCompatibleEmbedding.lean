/- Reading edition
Packages valuation, integrality and residue compatibility data for coordinate families,
proves integral polynomial evaluations reduce compatibly, and uses rescaling to establish
the residue embedding statement.
-/

module
public import P.AbelianHeights.R.ReductionStepStatementsPart2

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2.ResidueEmbeddingExtension
open Dual Polynomial
open scoped NNReal

private lemma is_unit_iff_valuation_eq_one3 {K : Type*} [Field K] (w : Valuation K ℝ≥0)
    (a : w.valuationSubring) : IsUnit a ↔ w a = 1 := by
  have ha : w a ≤ 1 := a.2
  constructor
  · rintro ha'
    obtain ⟨b, hb⟩ := ha'.exists_right_inv
    have hK : (a : K) * (b : K) = 1 := by
      have := congrArg (fun x : w.valuationSubring => (x : K)) hb
      simpa using this
    have hb1 : w b ≤ 1 := b.2
    by_contra hNonzero
    have hlt := mul_lt_one_of_nonneg_of_lt_one_left zero_le (lt_of_le_of_ne ha hNonzero) hb1
    rw [← map_mul, hK, map_one] at hlt
    exact lt_irrefl _ hlt
  · intro h
    have hNonzero : (a : K) ≠ 0 := fun h0 => by rw [h0, map_zero] at h; exact zero_ne_one h
    let b : w.valuationSubring := ⟨(a : K)⁻¹, by
      show w (a : K)⁻¹ ≤ 1
      rw [map_inv₀, h, inv_one]⟩
    have hab : a * b = 1 := Subtype.ext (by simp [b, mul_inv_cancel₀ hNonzero])
    exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, rfl⟩

private lemma residue_eq_zero_iff_valuation_lt_one8 {K : Type*} [Field K] (w : Valuation K ℝ≥0) (a : w.valuationSubring) :
    IsLocalRing.residue _ a = 0 ↔ w a < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    is_unit_iff_valuation_eq_one3]
  exact ⟨fun h => lt_of_le_of_ne a.2 h, ne_of_lt⟩

private lemma residue_ne_zero_iff_valuation_eq_one {K : Type*} [Field K] (w : Valuation K ℝ≥0) (a : w.valuationSubring) :
    IsLocalRing.residue _ a ≠ 0 ↔ w a = 1 := by
  rw [Ne, residue_eq_zero_iff_valuation_lt_one8]
  exact ⟨fun h => le_antisymm a.2 (not_lt.1 h), fun h => by rw [h]; exact lt_irrefl 1⟩

private lemma exists_eq_prod_linear_factors_of_monic {K : Type*} [Field K] [IsAlgClosed K] (A : ValuationSubring K)
    (q : A[X]) (hq : q.Monic) : ∃ s : Multiset A, q = (s.map fun a => X - C a).prod := by
  classical
  set p := q.map (algebraMap A K) with hp
  have pm : p.Monic := hq.map _
  have hroots : ∀ α ∈ p.roots, ∃ a : A, algebraMap A K a = α := by
    intro α hα
    have hint : IsIntegral A α :=
      ⟨q, hq, by rw [← Polynomial.eval_map]; exact (Polynomial.mem_roots pm.ne_zero).1 hα⟩
    exact IsIntegrallyClosed.isIntegral_iff.1 hint
  let lift : K → A := fun α => if h : ∃ a : A, algebraMap A K a = α then h.choose else 0
  obtain ⟨rootsLift, hs⟩ : ∃ rootsLift : Multiset A, rootsLift.map (algebraMap A K) = p.roots := by
    refine ⟨p.roots.map lift, ?_⟩
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id p.roots]
    refine Multiset.map_congr rfl fun α hα => ?_
    simp only [Function.comp_apply, lift, dif_pos (hroots α hα), id]
    exact (hroots α hα).choose_spec
  refine ⟨rootsLift, Polynomial.map_injective (algebraMap A K) (fun a b h => Subtype.ext h) ?_⟩
  calc q.map (algebraMap A K) = (p.roots.map fun a => X - C a).prod :=
        (prod_multiset_X_sub_C_of_monic_of_roots_card_eq pm IsAlgClosed.card_roots_eq_natDegree).symm
    _ = _ := by
        rw [← hs, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
        congr 1
        refine Multiset.map_congr rfl fun a _ => ?_
        simp

private lemma exists_root_of_residue_eval_eq_zero {K : Type*} [Field K] [IsAlgClosed K] (A : ValuationSubring K)
    (q : A[X]) (hq : IsUnit q.leadingCoeff) (e : A) (he : IsLocalRing.residue A (q.eval e) = 0) :
    ∃ z, q.eval z = 0 ∧ IsLocalRing.residue A z = IsLocalRing.residue A e := by
  obtain ⟨u, hu⟩ := hq
  have hm : (C ((u⁻¹ : Aˣ) : A) * q).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  obtain ⟨s, hs⟩ := exists_eq_prod_linear_factors_of_monic A _ hm
  have key : ∀ x, (C ((u⁻¹ : Aˣ) : A) * q).eval x = (s.map fun a => x - a).prod := by
    intro x
    rw [hs, eval_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    simp
  have h0 : IsLocalRing.residue A ((s.map fun a => e - a).prod) = 0 := by
    rw [← key, eval_mul, eval_C, map_mul, he, mul_zero]
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map, Multiset.mem_map] at h0
  obtain ⟨a, ha, hae⟩ := h0
  refine ⟨a, ?_, ?_⟩
  · have h := key a
    rw [eval_mul, eval_C, Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨a, ha, sub_self a⟩)] at h
    exact (mul_eq_zero.1 h).resolve_left (Units.ne_zero _)
  · simp only [Function.comp_apply, map_sub] at hae
    exact (sub_eq_zero.1 hae).symm

variable {F Ω : Type} [Field F] [Field Ω] [Algebra AlgebraicNumbers3 F] [Algebra AlgebraicNumbers3 Ω] {g : ℕ} {s : FinitePlace5}
  {v : Valuation F ℝ≥0} {w : Valuation Ω ℝ≥0} {ι : v.valuationSubring →+* IsLocalRing.ResidueField w.valuationSubring}
  {T : Fin g → F} {t : Fin g → Ω}

private structure ReductionCompatible (s : FinitePlace5) (v : Valuation F ℝ≥0) (w : Valuation Ω ℝ≥0)
    (ι : v.valuationSubring →+* IsLocalRing.ResidueField w.valuationSubring) (T : Fin g → F) (t : Fin g → Ω) :
    Prop where
  valBase : ∀ c, v (algebraMap AlgebraicNumbers3 F c) = s.v c
  targetValBase : ∀ c, w (algebraMap AlgebraicNumbers3 Ω c) = s.v c
  parameterSpec : ∀ i, v (T i) ≤ 1
  liftMem : ∀ i, w (t i) ≤ 1
  res_const : ∀ c h h', ι ⟨algebraMap AlgebraicNumbers3 F c, h⟩ = IsLocalRing.residue _ ⟨algebraMap AlgebraicNumbers3 Ω c, h'⟩
  residueLift2 : ∀ i h h', ι ⟨T i, h⟩ = IsLocalRing.residue _ ⟨t i, h'⟩
  zero_iff : ∀ x, ι x = 0 ↔ v x < 1
  auxiliaryValue2 : IsGaussValuation s.v v T

private lemma exists_lift_of_coeff_valuation_le_one (P : MvPolynomial (Fin g) AlgebraicNumbers3) (hP : ∀ d, s.v (P.coeff d) ≤ 1) :
    ∃ P' : MvPolynomial (Fin g) s.v.valuationSubring, MvPolynomial.map s.v.valuationSubring.subtype P' = P := by
  classical
  refine ⟨∑ d ∈ P.support, MvPolynomial.monomial d ⟨P.coeff d, (Valuation.mem_valuationSubring_iff _ _).2 (hP d)⟩,
    ?_⟩
  rw [map_sum]
  conv_rhs => rw [P.as_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.map_monomial]
  rfl

private lemma ReductionCompatible.map_aeval_eq_residue (D : ReductionCompatible s v w ι T t) (P : MvPolynomial (Fin g) AlgebraicNumbers3)
    (hP : ∀ d, s.v (P.coeff d) ≤ 1) :
    ∃ h h', ι ⟨MvPolynomial.aeval T P, h⟩ = IsLocalRing.residue _ ⟨MvPolynomial.aeval t P, h'⟩ := by
  obtain ⟨P', rfl⟩ := exists_lift_of_coeff_valuation_le_one P hP
  let φv : s.v.valuationSubring →+* v.valuationSubring := (algebraMap AlgebraicNumbers3 F).restrict _ _ fun c hc => by
    rw [Valuation.mem_valuationSubring_iff] at hc ⊢; rw [D.valBase]; exact hc
  let phiW : s.v.valuationSubring →+* w.valuationSubring := (algebraMap AlgebraicNumbers3 Ω).restrict _ _ fun c hc => by
    rw [Valuation.mem_valuationSubring_iff] at hc ⊢; rw [D.targetValBase]; exact hc
  let tValV : Fin g → v.valuationSubring := fun i => ⟨T i, D.parameterSpec i⟩
  let tValW : Fin g → w.valuationSubring := fun i => ⟨t i, D.liftMem i⟩
  have eT : ((MvPolynomial.eval₂ φv tValV P' : v.valuationSubring) : F) =
      MvPolynomial.aeval T (MvPolynomial.map s.v.valuationSubring.subtype P') := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact MvPolynomial.eval₂_comp_left v.valuationSubring.subtype φv tValV P'
  have hEvalCoe : ((MvPolynomial.eval₂ phiW tValW P' : w.valuationSubring) : Ω) =
      MvPolynomial.aeval t (MvPolynomial.map s.v.valuationSubring.subtype P') := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact MvPolynomial.eval₂_comp_left w.valuationSubring.subtype phiW tValW P'
  have hAevalMem : MvPolynomial.aeval T (MvPolynomial.map s.v.valuationSubring.subtype P') ∈ v.valuationSubring :=
    eT ▸ (MvPolynomial.eval₂ φv tValV P').2
  have hw : MvPolynomial.aeval t (MvPolynomial.map s.v.valuationSubring.subtype P') ∈ w.valuationSubring :=
    hEvalCoe ▸ (MvPolynomial.eval₂ phiW tValW P').2
  refine ⟨hAevalMem, hw, ?_⟩
  have hEvalV : (⟨_, hAevalMem⟩ : v.valuationSubring) = MvPolynomial.eval₂ φv tValV P' := Subtype.ext eT.symm
  have kw : (⟨_, hw⟩ : w.valuationSubring) = MvPolynomial.eval₂ phiW tValW P' := Subtype.ext hEvalCoe.symm
  rw [hEvalV, kw, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
  congr 1
  · exact RingHom.ext fun c => D.res_const c.1 _ _
  · funext i
    exact D.residueLift2 i _ _

private lemma ReductionCompatible.aeval_valuation_eq_one_and_residue_eq (D : ReductionCompatible s v w ι T t) (P : MvPolynomial (Fin g) AlgebraicNumbers3)
    (hP : ∀ d, s.v (P.coeff d) ≤ 1) (h1 : v (MvPolynomial.aeval T P) = 1) :
    w (MvPolynomial.aeval t P) = 1 ∧
      ∃ h h', ι ⟨MvPolynomial.aeval T P, h⟩ = IsLocalRing.residue _ ⟨MvPolynomial.aeval t P, h'⟩ := by
  obtain ⟨h, h', e⟩ := D.map_aeval_eq_residue P hP
  refine ⟨?_, h, h', e⟩
  have hNonzero : ι ⟨_, h⟩ ≠ 0 := fun h0 => (ne_of_lt ((D.zero_iff _).1 h0)) h1
  rw [e] at hNonzero
  exact (residue_ne_zero_iff_valuation_eq_one w _).1 hNonzero

private lemma exists_normalization_aeval_valuation_eq_one (hG : IsGaussValuation s.v v T) (P : MvPolynomial (Fin g) AlgebraicNumbers3) (hP : P ≠ 0) :
    ∃ c : AlgebraicNumbers3, c ≠ 0 ∧ (∀ d, s.v ((MvPolynomial.C c⁻¹ * P).coeff d) ≤ 1) ∧
      v (MvPolynomial.aeval T (MvPolynomial.C c⁻¹ * P)) = 1 := by
  classical
  obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_max_image P.support (fun d => s.v (P.coeff d))
    (MvPolynomial.support_nonempty.2 hP)
  have hc : P.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hd₀
  have hScaled8 : s.v (P.coeff d₀) ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  have hCoeffLe19 : ∀ d, s.v ((MvPolynomial.C (P.coeff d₀)⁻¹ * P).coeff d) ≤ 1 := by
    intro d
    rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
    by_cases hd : d ∈ P.support
    · rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 hScaled8), mul_one]
      exact hmax d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero, mul_zero]
      exact zero_le_one
  refine ⟨P.coeff d₀, hc, hCoeffLe19, ?_⟩
  rw [hG]
  refine le_antisymm (Finset.sup_le fun d _ => hCoeffLe19 d) ?_
  have h1 : (MvPolynomial.C (P.coeff d₀)⁻¹ * P).coeff d₀ = 1 := by
    rw [MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc]
  have hm : d₀ ∈ (MvPolynomial.C (P.coeff d₀)⁻¹ * P).support := by
    rw [MvPolynomial.mem_support_iff, h1]
    exact one_ne_zero
  calc (1 : ℝ≥0) = s.v ((MvPolynomial.C (P.coeff d₀)⁻¹ * P).coeff d₀) := by rw [h1, map_one]
    _ ≤ _ := Finset.le_sup (f := fun d => s.v ((MvPolynomial.C (P.coeff d₀)⁻¹ * P).coeff d)) hm

private lemma coeff_valuation_le_one_of_aeval_le_one (hG : IsGaussValuation s.v v T) (P : MvPolynomial (Fin g) AlgebraicNumbers3) (hP : v (MvPolynomial.aeval T P) ≤ 1)
    (d) : s.v (P.coeff d) ≤ 1 := by
  classical
  by_cases hd : d ∈ P.support
  · rw [hG] at hP
    exact le_trans (Finset.le_sup (f := fun d => s.v (P.coeff d)) hd) hP
  · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
    exact zero_le_one

private lemma ReductionCompatible.valuation_le_one_and_residue_eq_of_fraction (D : ReductionCompatible s v w ι T t) (p q : MvPolynomial (Fin g) AlgebraicNumbers3) (hq : q ≠ 0) {x : F} {z : Ω}
    (hx : x * MvPolynomial.aeval T q = MvPolynomial.aeval T p) (hxv : v x ≤ 1)
    (hz : z * MvPolynomial.aeval t q = MvPolynomial.aeval t p) :
    w z ≤ 1 ∧ ∀ h h', ι ⟨x, h⟩ = IsLocalRing.residue _ ⟨z, h'⟩ := by
  obtain ⟨c, -, hcSpec, hv1⟩ := exists_normalization_aeval_valuation_eq_one D.auxiliaryValue2 q hq
  have hx1 : x * MvPolynomial.aeval T (MvPolynomial.C c⁻¹ * q) =
      MvPolynomial.aeval T (MvPolynomial.C c⁻¹ * p) := by
    rw [map_mul, map_mul, MvPolynomial.aeval_C, ← hx]
    ring
  have hzMulEq : z * MvPolynomial.aeval t (MvPolynomial.C c⁻¹ * q) =
      MvPolynomial.aeval t (MvPolynomial.C c⁻¹ * p) := by
    rw [map_mul, map_mul, MvPolynomial.aeval_C, ← hz]
    ring
  have hp1 : ∀ d, s.v ((MvPolynomial.C c⁻¹ * p).coeff d) ≤ 1 :=
    coeff_valuation_le_one_of_aeval_le_one D.auxiliaryValue2 _ (by rw [← hx1, map_mul, hv1, mul_one]; exact hxv)
  obtain ⟨hw1, hqv, hqw, eq⟩ := D.aeval_valuation_eq_one_and_residue_eq _ hcSpec hv1
  obtain ⟨hqvMem, hqwMem, hResidueEq⟩ := D.map_aeval_eq_residue _ hp1
  have hzw : w z ≤ 1 := by
    have h := congrArg w hzMulEq
    rw [map_mul, hw1, mul_one] at h
    rw [h]
    exact (Valuation.mem_valuationSubring_iff _ _).1 hqwMem
  refine ⟨hzw, fun h h' => ?_⟩
  have ev : (⟨x, h⟩ : v.valuationSubring) * ⟨_, hqv⟩ = ⟨_, hqvMem⟩ := Subtype.ext hx1
  have hProdEq29 : (⟨z, h'⟩ : w.valuationSubring) * ⟨_, hqw⟩ = ⟨_, hqwMem⟩ := Subtype.ext hzMulEq
  have hNonzero : IsLocalRing.residue _ (⟨_, hqw⟩ : w.valuationSubring) ≠ 0 := (residue_ne_zero_iff_valuation_eq_one w _).2 hw1
  apply mul_right_cancel₀ hNonzero
  calc ι ⟨x, h⟩ * IsLocalRing.residue _ ⟨_, hqw⟩ = ι (⟨x, h⟩ * ⟨_, hqv⟩) := by rw [map_mul ι, eq]
    _ = IsLocalRing.residue _ (⟨z, h'⟩ * ⟨_, hqw⟩) := by rw [ev, hResidueEq, hProdEq29]
    _ = _ := map_mul _ _ _

end ArithmeticCore.AbelianHeights2.Semistable2.ResidueEmbeddingExtension

namespace ArithmeticCore.AbelianHeights2.Semistable2
open Dual Polynomial ResidueEmbeddingExtension
open scoped NNReal

public theorem residue_embedding_compatible_holds : ResidueLiftStep := by
  intro _ hFracRep hAux F _ _ s v g Ω _ _ _ w ι ⟨T, hch⟩ hw hHyp hSpec
  have hT : ∀ i, v (T i) ≤ 1 := hch.frame.mem
  have hind : AlgebraicIndependent AlgebraicNumbers3 T := hch.frame.basis.1
  have hvw : isValueCompatible s v := (hAux F s v).1 hch.place
  choose t' ht' using fun i => IsLocalRing.residue_surjective (ι ⟨T i, hT i⟩)
  let t : Fin g → Ω := fun i => (t' i : Ω)
  have D : ReductionCompatible s v w ι T t :=
    { valBase := hch.place.const
      targetValBase := hw.1
      parameterSpec := hT
      liftMem := fun i => (t' i).2
      res_const := hSpec
      residueLift2 := fun i _ _ => (ht' i).symm
      zero_iff := hHyp
      auxiliaryValue2 := hch.auxiliaryValue2 }
  have hAlgIndepT : AlgebraicIndependent AlgebraicNumbers3 t := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro P hP0
    by_contra hP
    obtain ⟨c, -, hCoeffLe19, hv1⟩ := exists_normalization_aeval_valuation_eq_one D.auxiliaryValue2 P hP
    have h := (D.aeval_valuation_eq_one_and_residue_eq _ hCoeffLe19 hv1).1
    rw [map_mul, MvPolynomial.aeval_C, hP0, mul_zero, map_zero] at h
    exact zero_ne_one h
  have hAevalInj := algebraicIndependent_iff_injective_aeval.1 hind
  have hAevalInjT := algebraicIndependent_iff_injective_aeval.1 hAlgIndepT
  set K := IntermediateField.adjoin AlgebraicNumbers3 (Set.range T)
  let a₀ : K →ₐ[AlgebraicNumbers3] Ω :=
    (IsFractionRing.liftAlgHom (K := FractionRing (MvPolynomial (Fin g) AlgebraicNumbers3)) hAevalInjT).comp hind.reprField
  have hK : ∀ k : K, v (k : F) ≤ 1 →
      w (a₀ k) ≤ 1 ∧ ∀ h h', ι ⟨(k : F), h⟩ = IsLocalRing.residue _ ⟨a₀ k, h'⟩ := by
    intro k hk
    obtain ⟨p, q, hq, hf⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin g) AlgebraicNumbers3) (hind.reprField k)
    have hqNeZero : q ≠ 0 := nonZeroDivisors.ne_zero hq
    have hkEqDiv : (k : F) = MvPolynomial.aeval T p / MvPolynomial.aeval T q := by
      have hk' : k = hind.aevalEquivField (hind.reprField k) := (hind.aevalEquivField.apply_symm_apply k).symm
      rw [hk', AlgebraicIndependent.aevalEquivField_apply_coe, ← hf, map_div₀]
      erw [IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
      rfl
    have haEqDiv : a₀ k = MvPolynomial.aeval t p / MvPolynomial.aeval t q := by
      show IsFractionRing.liftAlgHom hAevalInjT (hind.reprField k) = _
      rw [← hf, map_div₀, IsFractionRing.liftAlgHom_apply, IsFractionRing.liftAlgHom_apply]
      erw [IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
      rfl
    refine D.valuation_le_one_and_residue_eq_of_fraction p q hqNeZero ?_ hk ?_
    · rw [hkEqDiv]
      exact div_mul_cancel₀ _ fun h => hqNeZero (hAevalInj (h.trans (map_zero _).symm))
    · rw [haEqDiv]
      exact div_mul_cancel₀ _ fun h => hqNeZero (hAevalInjT (h.trans (map_zero _).symm))
  obtain ⟨y, hy⟩ := hch.etale
  obtain ⟨hyIntegral, hAdjoinTop, hyMinpoly, -⟩ := id hy
  have hqm : (minpoly K y).Monic := minpoly.monic hyIntegral
  have hLiftsV : (minpoly K y).map (algebraMap K F) ∈ Polynomial.lifts (algebraMap v.valuationSubring F) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, (Valuation.mem_valuationSubring_iff _ _).2 (hyMinpoly n)⟩, rfl⟩
  obtain ⟨liftPolyV, hLiftMapV, -, hFirstLiftMonic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hLiftsV (hqm.map _)
  have hValYLeOne : v y ≤ 1 := by
    have hint : IsIntegral v.valuationSubring y := ⟨liftPolyV, hFirstLiftMonic, by
      rw [← Polynomial.eval_map, hLiftMapV, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]⟩
    obtain ⟨ySub, hyA⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    rw [← hyA]
    exact ySub.2
  let yVal : v.valuationSubring := ⟨y, hValYLeOne⟩
  have hLiftEvalZero : liftPolyV.eval yVal = 0 := by
    apply Subtype.ext
    change algebraMap v.valuationSubring F (liftPolyV.eval yVal) = 0
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, hLiftMapV, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval K y
  have hLiftsW : (minpoly K y).map (a₀ : K →+* Ω) ∈ Polynomial.lifts (algebraMap w.valuationSubring Ω) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, (Valuation.mem_valuationSubring_iff _ _).2 (hK _ (hyMinpoly n)).1⟩, rfl⟩
  obtain ⟨liftPolyW, hLiftMapW, -, hSecondLiftMonic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hLiftsW (hqm.map _)
  obtain ⟨e, he⟩ := IsLocalRing.residue_surjective (ι yVal)
  have hResPolyEq : liftPolyW.map (IsLocalRing.residue w.valuationSubring) = liftPolyV.map ι := by
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    have h1 := congrArg (fun p => p.coeff n) hLiftMapW
    have h2 := congrArg (fun p => p.coeff n) hLiftMapV
    simp only [Polynomial.coeff_map] at h1 h2
    have e1 : liftPolyW.coeff n = ⟨a₀ ((minpoly K y).coeff n),
        (Valuation.mem_valuationSubring_iff _ _).2 (hK _ (hyMinpoly n)).1⟩ := Subtype.ext h1
    have e2 : liftPolyV.coeff n = ⟨algebraMap K F ((minpoly K y).coeff n),
        (Valuation.mem_valuationSubring_iff _ _).2 (hyMinpoly n)⟩ := Subtype.ext h2
    rw [e1, e2]
    exact ((hK _ (hyMinpoly n)).2 _ _).symm
  have hResEvalZero : IsLocalRing.residue _ (liftPolyW.eval e) = 0 := by
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, hResPolyEq, he, Polynomial.eval_map, Polynomial.eval₂_hom, hLiftEvalZero,
      map_zero]
  obtain ⟨z, hzRoot, hzr⟩ :=
    exists_root_of_residue_eval_eq_zero w.valuationSubring liftPolyW (by rw [hSecondLiftMonic.leadingCoeff]; exact isUnit_one) e hResEvalZero
  have hMinpolyEvalZero : (minpoly K y).eval₂ (a₀ : K →+* Ω) (z : Ω) = 0 := by
    rw [← Polynomial.eval_map, ← hLiftMapW, Polynomial.eval_map]
    change liftPolyW.eval₂ (algebraMap w.valuationSubring Ω) (algebraMap w.valuationSubring Ω z) = 0
    rw [Polynomial.eval₂_hom, hzRoot, map_zero]
  letI : Algebra K Ω := (a₀ : K →+* Ω).toAlgebra
  let pb := IntermediateField.adjoin.powerBasis hyIntegral
  have hgen : Polynomial.aeval (z : Ω) (minpoly K pb.gen) = 0 := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen, Polynomial.aeval_def]
    exact hMinpolyEvalZero
  let adjoinEquiv : F ≃ₐ[K] IntermediateField.adjoin K {y} :=
    IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hAdjoinTop.symm)
  let liftHom : F →ₐ[K] Ω := (pb.lift _ hgen).comp adjoinEquiv.toAlgHom
  have hHomCommutes : ∀ k : K, liftHom (algebraMap K F k) = a₀ k := fun k => liftHom.commutes k
  have hby : liftHom y = z := by
    have h : adjoinEquiv y = pb.gen := by
      apply Subtype.ext
      simp [adjoinEquiv, pb]
    show pb.lift _ hgen (adjoinEquiv y) = z
    rw [h, PowerBasis.lift_gen]
  let a : F →ₐ[AlgebraicNumbers3] Ω :=
    { liftHom.toRingHom with
      commutes' := fun c => by
        show liftHom (algebraMap AlgebraicNumbers3 F c) = algebraMap AlgebraicNumbers3 Ω c
        rw [IsScalarTower.algebraMap_apply AlgebraicNumbers3 K F c, hHomCommutes]
        exact a₀.commutes c }
  have haK : ∀ k : K, a (algebraMap K F k) = a₀ k := hHomCommutes
  have hay : a y = z := hby
  have hClosure : ∀ x ∈ Subring.closure (insert y {x ∈ Set.range (algebraMap K F) | v x ≤ 1}),
      ∃ (xInt : v.valuationSubring) (imageInt : w.valuationSubring), (xInt : F) = x ∧ (imageInt : Ω) = a x ∧
        ι xInt = IsLocalRing.residue _ imageInt := by
    intro x hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rcases hx with hxy | ⟨⟨k, rfl⟩, hk⟩
      · rw [hxy]
        exact ⟨yVal, z, rfl, hay.symm, by rw [hzr, he]⟩
      · exact ⟨⟨_, (Valuation.mem_valuationSubring_iff _ _).2 hk⟩,
          ⟨a₀ k, (Valuation.mem_valuationSubring_iff _ _).2 (hK k hk).1⟩, rfl, (haK k).symm, (hK k hk).2 _ _⟩
    | zero => exact ⟨0, 0, by simp, by simp, by rw [map_zero, map_zero]⟩
    | one => exact ⟨1, 1, by simp, by simp, by rw [map_one, map_one]⟩
    | add x₁ x₂ _ _ h₁ h₂ =>
      obtain ⟨v₁, w₁, hv₁, hw₁, e₁⟩ := h₁
      obtain ⟨v₂, w₂, hv₂, hw₂, e₂⟩ := h₂
      exact ⟨v₁ + v₂, w₁ + w₂, by simp [hv₁, hv₂], by simp [hw₁, hw₂], by rw [map_add, map_add, e₁, e₂]⟩
    | neg x₁ _ h₁ =>
      obtain ⟨v₁, w₁, hv₁, hw₁, e₁⟩ := h₁
      exact ⟨-v₁, -w₁, by simp [hv₁], by simp [hw₁], by rw [map_neg, map_neg, e₁]⟩
    | mul x₁ x₂ _ _ h₁ h₂ =>
      obtain ⟨v₁, w₁, hv₁, hw₁, e₁⟩ := h₁
      obtain ⟨v₂, w₂, hv₂, hw₂, e₂⟩ := h₂
      exact ⟨v₁ * v₂, w₁ * w₂, by simp [hv₁, hv₂], by simp [hw₁, hw₂], by rw [map_mul, map_mul, e₁, e₂]⟩
  have hF : ∀ x, v x ≤ 1 → w (a x) ≤ 1 ∧ ∀ h h', ι ⟨x, h⟩ = IsLocalRing.residue _ ⟨a x, h'⟩ := by
    intro x hx
    obtain ⟨p, hp, d, hd, hdSpec, hxd⟩ := hFracRep K F v y hy x hx
    obtain ⟨pValV, pValW, hqvMem, hqwMem, hResidueEq⟩ := hClosure p hp
    obtain ⟨dValV, dValW, hdValV, hdValW, hdCompat⟩ := hClosure d hd
    have hNonzero : ι dValV ≠ 0 := fun h0 => (ne_of_lt ((hHyp _).1 h0)) (by rw [hdValV]; exact hdSpec)
    rw [hdCompat] at hNonzero
    have hwDEqOne : w (dValW : Ω) = 1 := (residue_ne_zero_iff_valuation_eq_one w _).1 hNonzero
    have hax : a x * (dValW : Ω) = pValW := by rw [hdValW, hqwMem, ← map_mul, hxd]
    have hwx : w (a x) ≤ 1 := by
      have h := congrArg w hax
      rw [map_mul, hwDEqOne, mul_one] at h
      rw [h]
      exact pValW.2
    refine ⟨hwx, fun h h' => ?_⟩
    have ev : (⟨x, h⟩ : v.valuationSubring) * dValV = pValV := Subtype.ext (by simp [hdValV, hqvMem, hxd])
    have hProdEq29 : (⟨a x, h'⟩ : w.valuationSubring) * dValW = pValW := Subtype.ext (by simp [hax])
    apply mul_right_cancel₀ hNonzero
    calc ι ⟨x, h⟩ * IsLocalRing.residue _ dValW = ι (⟨x, h⟩ * dValV) := by rw [map_mul ι, hdCompat]
      _ = IsLocalRing.residue _ (⟨a x, h'⟩ * dValW) := by rw [ev, hResidueEq, hProdEq29]
      _ = _ := map_mul _ _ _
  refine ⟨a, ?_, fun x h h' => (hF x h).2 h h'⟩
  refine Valuation.ext fun x => ?_
  change w (a x) = v x
  by_cases hx0 : x = 0
  · rw [hx0, map_zero, map_zero, map_zero]
  obtain ⟨c, hc⟩ := hvw.2 x
  have hvx : v x ≠ 0 := (Valuation.ne_zero_iff v).2 hx0
  have hc0 : c ≠ 0 := fun h => hvx (by rw [hc, h, map_zero])
  have hcF : algebraMap AlgebraicNumbers3 F c ≠ 0 := (_root_.map_ne_zero _).2 hc0
  have hScaled8 : s.v c ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
  have hu1 : v (x / algebraMap AlgebraicNumbers3 F c) = 1 := by rw [map_div₀, hc, D.valBase, div_self hScaled8]
  obtain ⟨hwu, hres⟩ := hF _ (le_of_eq hu1)
  have hNonzero : ι ⟨x / algebraMap AlgebraicNumbers3 F c, (Valuation.mem_valuationSubring_iff _ _).2 (le_of_eq hu1)⟩ ≠ 0 := fun h0 => (ne_of_lt ((hHyp _).1 h0)) hu1
  rw [hres _ hwu] at hNonzero
  have hwDivEqOne : w (a (x / algebraMap AlgebraicNumbers3 F c)) = 1 := (residue_ne_zero_iff_valuation_eq_one w _).1 hNonzero
  calc w (a x) = w (a (x / algebraMap AlgebraicNumbers3 F c * algebraMap AlgebraicNumbers3 F c)) := by rw [div_mul_cancel₀ x hcF]
    _ = v x := by rw [map_mul, map_mul, hwDivEqOne, a.commutes, D.targetValBase, one_mul,    ← hc]

end ArithmeticCore.AbelianHeights2.Semistable2
