/- Reading edition
Proves that an integral point of a polynomial system with unit leading coefficient
specializes to an algebraic point over ℚ-closure by lifting coefficients, using residues
and root lifting in algebraically closed valuation rings.
-/

module
public import P.AbelianHeights.S.SpecializationAndHenselStatements

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual.IntegralSpecialization
open Polynomial
open scoped NNReal

private lemma is_unit_iff_val_eq_one {K : Type*} [Field K] (w : Valuation K ℝ≥0)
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

private lemma residue_eq_zero_iff_valuation_lt_one5 {K : Type*} [Field K] (w : Valuation K ℝ≥0) (a : w.valuationSubring) :
    IsLocalRing.residue _ a = 0 ↔ w a < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    is_unit_iff_val_eq_one]
  exact ⟨fun h => lt_of_le_of_ne a.2 h, ne_of_lt⟩

private lemma residue_ne_zero_iff {K : Type*} [Field K] (w : Valuation K ℝ≥0) (a : w.valuationSubring) :
    IsLocalRing.residue _ a ≠ 0 ↔ w a = 1 := by
  rw [Ne, residue_eq_zero_iff_valuation_lt_one5]
  exact ⟨fun h => le_antisymm a.2 (not_lt.1 h), fun h => by rw [h]; exact lt_irrefl 1⟩

private lemma monic_splits_over_valuation_ring {K : Type*} [Field K] [IsAlgClosed K] (A : ValuationSubring K)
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

private lemma isAlgClosed_residueField {K : Type*} [Field K] [IsAlgClosed K] (A : ValuationSubring K) :
    IsAlgClosed (IsLocalRing.ResidueField A) := by
  refine IsAlgClosed.of_exists_root (k := IsLocalRing.ResidueField A) fun p hp hirr => ?_
  obtain ⟨q, hqp, -, hq⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective IsLocalRing.residue_surjective p) hp
  obtain ⟨s, rfl⟩ := monic_splits_over_valuation_ring A q hq
  rw [Polynomial.map_multiset_prod, Multiset.map_map] at hqp
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero] at hqp
    subst hqp
    exact absurd hirr not_irreducible_one
  | cons a s _ =>
    refine ⟨IsLocalRing.residue A a, ?_⟩
    rw [← hqp, eval_multiset_prod]
    apply Multiset.prod_eq_zero
    simp

private lemma exists_root_lifting_residue_root {K : Type*} [Field K] [IsAlgClosed K] (A : ValuationSubring K)
    (q : A[X]) (hq : IsUnit q.leadingCoeff) (e : A) (he : IsLocalRing.residue A (q.eval e) = 0) :
    ∃ z, q.eval z = 0 ∧ IsLocalRing.residue A z = IsLocalRing.residue A e := by
  obtain ⟨u, hu⟩ := hq
  have hm : (C ((u⁻¹ : Aˣ) : A) * q).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  obtain ⟨s, hs⟩ := monic_splits_over_valuation_ring A _ hm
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

private lemma ring_hom_eval2_bivariate {R B D : Type*} [CommRing R] [CommRing B] [CommRing D] {n : ℕ}
    (ψ : B →+* D) (f : R →+* B) (t : Fin n → B) (e : B) (P : (MvPolynomial (Fin n) R)[X]) :
    ψ (P.eval₂ (MvPolynomial.eval₂Hom f t) e) = P.eval₂ (MvPolynomial.eval₂Hom (ψ.comp f) (ψ ∘ t)) (ψ e) := by
  rw [Polynomial.hom_eval₂, MvPolynomial.comp_eval₂Hom]
  rfl

private lemma map_eval_eval {R D : Type*} [CommRing R] [CommRing D] {n : ℕ}
    (ψ : R →+* D) (t : Fin n → R) (e : R) (P : (MvPolynomial (Fin n) R)[X]) :
    ψ ((P.map (MvPolynomial.eval t)).eval e) = P.eval₂ (MvPolynomial.eval₂Hom ψ (ψ ∘ t)) (ψ e) := by
  rw [Polynomial.eval_map]
  have h := ring_hom_eval2_bivariate ψ (RingHom.id R) t e P
  rw [RingHom.comp_id] at h
  exact h

private lemma eval2_option_equiv_left {R B : Type*} [CommRing R] [CommRing B] {n : ℕ}
    (f : R →+* B) (x : Option (Fin n) → B) (P : MvPolynomial (Option (Fin n)) R) :
    MvPolynomial.eval₂Hom f x P =
      (MvPolynomial.optionEquivLeft R (Fin n) P).eval₂ (MvPolynomial.eval₂Hom f (x ∘ some)) (x none) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.eval₂_add]
  | mul_X p i hp =>
    rw [MvPolynomial.coe_eval₂Hom] at hp
    cases i <;> simp [hp, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some]

private lemma val_lt_one_of_residue_map_zero {F : Type} [Field F] [Algebra AlgebraicNumbers3 F] (s : FinitePlace5) (v : Valuation F ℝ≥0)
    (hWitness : ∀ c, v (algebraMap AlgebraicNumbers3 F c) = s.v c) {σ : Type*} (x : σ → F) (hx : ∀ i, v (x i) ≤ 1)
    (P : MvPolynomial σ s.v.valuationSubring) (hP : MvPolynomial.map (IsLocalRing.residue _) P = 0) :
    v (MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers3 F).comp (algebraMap s.v.valuationSubring AlgebraicNumbers3)) x P) < 1 := by
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine Valuation.map_sum_lt _ one_ne_zero fun d _ => ?_
  have hc : s.v (P.coeff d) < 1 := by
    have h : (MvPolynomial.map (IsLocalRing.residue _) P).coeff d = (0 : MvPolynomial σ _).coeff d := by
      rw [hP]
    rw [MvPolynomial.coeff_map] at h
    exact (residue_eq_zero_iff_valuation_lt_one5 s.v _).1 h
  rw [map_mul, RingHom.comp_apply, hWitness, map_prod]
  refine mul_lt_one_of_nonneg_of_lt_one_left zero_le hc
    (Finset.prod_le_one fun i _ => ?_)
  rw [map_pow]
  exact pow_le_one₀ zero_le (hx i)

private lemma exists_integral_coeff_lift (s : FinitePlace5) {g : ℕ} (P : (MvPolynomial (Fin g) AlgebraicNumbers3)[X])
    (h : ∀ k d, s.v ((P.coeff k).coeff d) ≤ 1) :
    ∃ liftPoly10 : (MvPolynomial (Fin g) s.v.valuationSubring)[X],
      liftPoly10.map (MvPolynomial.map (algebraMap s.v.valuationSubring AlgebraicNumbers3)) = P := by
  have hc : ∀ k, P.coeff k ∈ Set.range (MvPolynomial.map (σ := Fin g) (algebraMap s.v.valuationSubring AlgebraicNumbers3)) := by
    intro k
    refine ⟨∑ d ∈ (P.coeff k).support, MvPolynomial.monomial d ⟨(P.coeff k).coeff d, h k d⟩, ?_⟩
    rw [map_sum]
    simp only [MvPolynomial.map_monomial]
    exact MvPolynomial.support_sum_monomial_coeff _
  exact (Polynomial.mem_lifts P).1 ((Polynomial.lifts_iff_coeff_lifts P).2 hc)

public theorem integral_point_specialization_holds : integralPointSpecializes := by
  classical
  intro F _ _ s v g T y Q G hWitness hT hy hQInt hGInt hQ hL hG
  obtain ⟨liftQ, rfl⟩ := exists_integral_coeff_lift s Q hQInt
  obtain ⟨liftG, rfl⟩ := exists_integral_coeff_lift s G hGInt
  have hinj : Function.Injective (MvPolynomial.map (σ := Fin g) (algebraMap s.v.valuationSubring AlgebraicNumbers3)) :=
    MvPolynomial.map_injective (f := algebraMap s.v.valuationSubring AlgebraicNumbers3) (fun a b h => Subtype.ext h)
  have hMapPoly : ∀ P : (MvPolynomial (Fin g) s.v.valuationSubring)[X],
      (P.map (MvPolynomial.map (algebraMap s.v.valuationSubring AlgebraicNumbers3))).eval₂ (MvPolynomial.aeval T).toRingHom y =
        P.eval₂ (MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers3 F).comp (algebraMap s.v.valuationSubring AlgebraicNumbers3)) T) y := by
    intro P
    rw [Polynomial.eval₂_map]
    congr 1
    exact RingHom.ext fun p => by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_def,
        MvPolynomial.eval₂_map, MvPolynomial.coe_eval₂Hom]
  rw [hMapPoly] at hQ hG
  rw [Polynomial.leadingCoeff_map_of_injective hinj, MvPolynomial.aeval_def, MvPolynomial.eval₂_map] at hL
  have hL' : v (MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers3 F).comp (algebraMap s.v.valuationSubring AlgebraicNumbers3)) T
      liftQ.leadingCoeff) = 1 := hL
  haveI : IsAlgClosed (IsLocalRing.ResidueField s.v.valuationSubring) := isAlgClosed_residueField _
  let Φ : (MvPolynomial (Fin g) s.v.valuationSubring)[X] →+*
      MvPolynomial (Option (Fin g)) (IsLocalRing.ResidueField s.v.valuationSubring) :=
    (MvPolynomial.map (IsLocalRing.residue s.v.valuationSubring)).comp
      (MvPolynomial.optionEquivLeft s.v.valuationSubring (Fin g)).symm.toRingEquiv.toRingHom
  have hΦ : Function.Surjective Φ :=
    (MvPolynomial.map_surjective (f := IsLocalRing.residue s.v.valuationSubring)
      IsLocalRing.residue_surjective).comp (MvPolynomial.optionEquivLeft s.v.valuationSubring (Fin g)).symm.surjective
  have hResidueEval : ∀ (x : Option (Fin g) → IsLocalRing.ResidueField s.v.valuationSubring) P,
      MvPolynomial.eval x (Φ P) =
        P.eval₂ (MvPolynomial.eval₂Hom (IsLocalRing.residue s.v.valuationSubring) (x ∘ some)) (x none) := by
    intro x P
    show MvPolynomial.eval x (MvPolynomial.map (IsLocalRing.residue s.v.valuationSubring)
      ((MvPolynomial.optionEquivLeft s.v.valuationSubring (Fin g)).symm P)) = _
    rw [MvPolynomial.eval_map, ← MvPolynomial.coe_eval₂Hom, eval2_option_equiv_left,
      AlgEquiv.apply_symm_apply]
  have hExistsX : ∃ x : Option (Fin g) → IsLocalRing.ResidueField s.v.valuationSubring,
      MvPolynomial.eval x (Φ liftQ) = 0 ∧ MvPolynomial.eval x (Φ (C liftQ.leadingCoeff * liftG)) ≠ 0 := by
    by_contra! H
    have hmem : Φ (C liftQ.leadingCoeff * liftG) ∈ (Ideal.span {Φ liftQ}).radical := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical
        (K := IsLocalRing.ResidueField s.v.valuationSubring), MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      rw [MvPolynomial.mem_zeroLocus_iff] at hx
      exact H x (hx _ (Ideal.subset_span rfl))
    obtain ⟨m, hm⟩ := hmem
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hm
    obtain ⟨c', rfl⟩ := hΦ c
    have hP : MvPolynomial.map (IsLocalRing.residue s.v.valuationSubring)
        ((MvPolynomial.optionEquivLeft s.v.valuationSubring (Fin g)).symm
          ((C liftQ.leadingCoeff * liftG) ^ m - c' * liftQ)) = 0 := by
      show Φ ((C liftQ.leadingCoeff * liftG) ^ m - c' * liftQ) = 0
      rw [map_sub, map_mul Φ c' liftQ, map_pow, hc, sub_self]
    have hlt := val_lt_one_of_residue_map_zero s v hWitness (fun o => Option.elim o y T)
      (fun o => by cases o <;> simp [hy, hT]) _ hP
    rw [eval2_option_equiv_left, AlgEquiv.apply_symm_apply] at hlt
    have hlt' : v (((C liftQ.leadingCoeff * liftG) ^ m - c' * liftQ).eval₂
        (MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers3 F).comp (algebraMap s.v.valuationSubring AlgebraicNumbers3)) T) y) < 1 := hlt
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C] at hlt'
    rw [hQ, mul_zero, sub_zero, map_pow, map_mul, hL', hG, mul_one, one_pow] at hlt'
    exact lt_irrefl _ hlt'
  obtain ⟨x, hx0, hx1⟩ := hExistsX
  choose t ht using fun i => IsLocalRing.residue_surjective (R := s.v.valuationSubring) (x (some i))
  obtain ⟨e, he⟩ := IsLocalRing.residue_surjective (R := s.v.valuationSubring) (x none)
  have hxP : ∀ P, MvPolynomial.eval x (Φ P) =
      IsLocalRing.residue s.v.valuationSubring ((P.map (MvPolynomial.eval t)).eval e) := by
    intro P
    rw [map_eval_eval, hResidueEval, he,
      show x ∘ some = IsLocalRing.residue s.v.valuationSubring ∘ t from funext fun i => (ht i).symm]
  rw [hxP, Polynomial.map_mul, Polynomial.map_C, eval_mul, eval_C, map_mul] at hx1
  obtain ⟨hLeftNe, hRightNe⟩ := mul_ne_zero_iff.1 hx1
  rw [hxP] at hx0
  have hLeadUnit : IsUnit (MvPolynomial.eval t liftQ.leadingCoeff) :=
    (is_unit_iff_val_eq_one s.v _).2 ((residue_ne_zero_iff s.v _).1 hLeftNe)
  obtain ⟨z, hz, hzRoot⟩ := exists_root_lifting_residue_root _ (liftQ.map (MvPolynomial.eval t))
    (by rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ hLeadUnit.ne_zero]; exact hLeadUnit) e hx0
  have hResidueNe : IsLocalRing.residue s.v.valuationSubring ((liftG.map (MvPolynomial.eval t)).eval z) ≠ 0 := by
    rw [map_eval_eval, hzRoot, ← map_eval_eval]
    exact hRightNe
  have hconv : ∀ (P : (MvPolynomial (Fin g) s.v.valuationSubring)[X]) (e' : s.v.valuationSubring),
      ((P.map (MvPolynomial.map (algebraMap s.v.valuationSubring AlgebraicNumbers3))).map
        (MvPolynomial.eval fun i => (t i : AlgebraicNumbers3))).eval (e' : AlgebraicNumbers3) =
        algebraMap s.v.valuationSubring AlgebraicNumbers3 ((P.map (MvPolynomial.eval t)).eval e') := by
    intro P e'
    have hc : (MvPolynomial.eval fun i => (t i : AlgebraicNumbers3)).comp
        (MvPolynomial.map (algebraMap s.v.valuationSubring AlgebraicNumbers3)) =
        MvPolynomial.eval₂Hom (algebraMap s.v.valuationSubring AlgebraicNumbers3) (algebraMap s.v.valuationSubring AlgebraicNumbers3 ∘ t) :=
      RingHom.ext fun p => by rw [RingHom.comp_apply, MvPolynomial.eval_map]; rfl
    rw [map_eval_eval, Polynomial.map_map, Polynomial.eval_map, hc]
    rfl
  refine ⟨fun i => (t i : AlgebraicNumbers3), (z : AlgebraicNumbers3), fun i => (t i).2, z.2, ?_, ?_, ?_⟩
  · rw [hconv, hz, map_zero]
  · rw [Polynomial.leadingCoeff_map_of_injective hinj, MvPolynomial.eval_map]
    have h3 : algebraMap s.v.valuationSubring AlgebraicNumbers3 (MvPolynomial.eval t liftQ.leadingCoeff) =
        MvPolynomial.eval₂ (algebraMap s.v.valuationSubring AlgebraicNumbers3) (fun i => (t i : AlgebraicNumbers3)) liftQ.leadingCoeff := by
      rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, RingHom.comp_id]
      rfl
    rw [← h3]
    exact (is_unit_iff_val_eq_one s.v _).1 hLeadUnit
  · rw [hconv]
    exact (residue_ne_zero_iff s.v _).1 hResidueNe

end ArithmeticCore.AbelianHeights2.Dual.IntegralSpecialization
