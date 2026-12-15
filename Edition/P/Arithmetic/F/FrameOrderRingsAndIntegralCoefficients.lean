/- Reading edition
Defines the frame order ring by integral closure, characterizes membership through monic
equations, and proves local integrality of trace and characteristic polynomial
coefficients.
-/

module
public import P.Arithmetic.F.FrameCharacteristicPolynomialIdentities

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

def HasIntegralCoeffs (l : HeightOneSpectrum (𝓞 F)) (Q : F[X]) : Prop := ∀ i, l.valuation F (Q.coeff i) ≤ 1

namespace Frame

variable {η : Frame F K} {l : HeightOneSpectrum (𝓞 F)}

variable (η l) in
def localParameterRing : Subring K := Subring.closure (algebraMap F K '' {c | l.valuation F c ≤ 1} ∪ {η.T})

variable (η l) in
def localIntegralClosure : Subring K := (integralClosure (η.localParameterRing l) K).toSubring

theorem mem_local_integral_closure {u : K} : u ∈ η.localIntegralClosure l ↔ IsIntegral (η.localParameterRing l) u := Iff.rfl

private theorem integral_coeffs_iff_mem_lifts {Q : F[X]} :
    HasIntegralCoeffs l Q ↔ Q ∈ lifts (l.valuation F).integer.subtype := by
  simp [lifts_iff_coeff_lifts, HasIntegralCoeffs, Valuation.mem_integer_iff]

variable (η l) in
private def localPolynomialEval : (l.valuation F).integer[X] →+* K :=
  (aeval η.T).toRingHom.comp (mapRingHom (l.valuation F).integer.subtype)

private theorem local_parameter_ring_eq_range : η.localParameterRing l = (localPolynomialEval η l).range := by
  apply le_antisymm
  · refine Subring.closure_le.2 (Set.union_subset ?_ ?_)
    · rintro _ ⟨c, hc, rfl⟩
      exact ⟨C ⟨c, hc⟩, by simp [localPolynomialEval]⟩
    · rintro _ rfl
      exact ⟨X, by simp [localPolynomialEval]⟩
  · rintro _ ⟨p, rfl⟩
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa using add_mem hp hq
    | monomial n a =>
      simp only [localPolynomialEval, RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, map_monomial,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_monomial]
      refine mul_mem ?_ (pow_mem ?_ _)
      · exact Subring.subset_closure (Or.inl ⟨a, a.2, rfl⟩)
      · exact Subring.subset_closure (Or.inr rfl)

variable (η l) in
private def integralPolynomialMap : (l.valuation F).integer[X] →+* η.localParameterRing l :=
  (localPolynomialEval η l).codRestrict _ fun p => local_parameter_ring_eq_range (η := η) ▸ ⟨p, rfl⟩

private theorem local_parameter_eval_surjective : Function.Surjective (integralPolynomialMap η l) := by
  rintro ⟨u, hu⟩
  rw [local_parameter_ring_eq_range] at hu
  obtain ⟨p, rfl⟩ := hu
  exact ⟨p, rfl⟩

private theorem algebraMap_comp_local_parameter_eval :
    (algebraMap (η.localParameterRing l) K).comp (integralPolynomialMap η l) = localPolynomialEval η l := rfl

omit [NumberField F] in
private theorem aeval_aeval_eq_eval_two2 (x y : K) (P : F[X][Y]) :
    aevalAeval x y P = P.eval₂ (aeval x).toRingHom y := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, eval₂_add, hp, hq]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial]

theorem mem_local_parameter_ring_iff {u : K} : u ∈ η.localParameterRing l ↔ ∃ Q : F[X], HasIntegralCoeffs l Q ∧ aeval η.T Q = u := by
  rw [local_parameter_ring_eq_range]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.map (l.valuation F).integer.subtype, integral_coeffs_iff_mem_lifts.2 (mem_lifts _ |>.2 ⟨p, rfl⟩), rfl⟩
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨p, rfl⟩ := (mem_lifts _).1 (integral_coeffs_iff_mem_lifts.1 hQ)
    exact ⟨p, rfl⟩

theorem mem_order_ring_iff_monic_equation {u : K} : u ∈ η.localIntegralClosure l ↔
    ∃ P : F[X][Y], P.Monic ∧ (∀ j, HasIntegralCoeffs l (P.coeff j)) ∧ aevalAeval η.T u P = 0 := by
  constructor
  · rintro ⟨p, hp, homogeneousEvaluation⟩
    have hl : p ∈ lifts (integralPolynomialMap η l) :=
      (lifts_iff_coeff_lifts _).2 fun n => local_parameter_eval_surjective _
    obtain ⟨q, hqp, -, hq⟩ := lifts_and_natDegree_eq_and_monic hl hp
    refine ⟨q.map (mapRingHom (l.valuation F).integer.subtype), hq.map _, fun j => ?_, ?_⟩
    · rw [coeff_map]
      exact integral_coeffs_iff_mem_lifts.2 ((mem_lifts _).2 ⟨_, rfl⟩)
    · rw [aeval_aeval_eq_eval_two2, eval₂_map, ← homogeneousEvaluation, ← hqp, eval₂_map]
      rfl
  · rintro ⟨P, hP, hc, h0⟩
    have hl : P ∈ lifts (mapRingHom (l.valuation F).integer.subtype) :=
      (lifts_iff_coeff_lifts _).2 fun n => (mem_lifts _).1 (integral_coeffs_iff_mem_lifts.1 (hc n))
    obtain ⟨q, hLifts4, -, hq⟩ := lifts_and_natDegree_eq_and_monic hl hP
    refine ⟨q.map (integralPolynomialMap η l), hq.map _, ?_⟩
    rw [eval₂_map, algebraMap_comp_local_parameter_eval, ← h0, aeval_aeval_eq_eval_two2, ← hLifts4, eval₂_map]
    rfl

private theorem local_parameter_ring_le_order_ring : η.localParameterRing l ≤ η.localIntegralClosure l :=
  fun u hu => isIntegral_algebraMap (x := (⟨u, hu⟩ : η.localParameterRing l))

theorem aeval_mem_order_ring {Q : F[X]} (hQ : HasIntegralCoeffs l Q) : aeval η.T Q ∈ η.localIntegralClosure l :=
  local_parameter_ring_le_order_ring (mem_local_parameter_ring_iff.2 ⟨Q, hQ, rfl⟩)

theorem smul_mem_order_ring {c : F} (hc : l.valuation F c ≤ 1) {u : K} (hu : u ∈ η.localIntegralClosure l) :
    c • u ∈ η.localIntegralClosure l := by
  rw [Algebra.smul_def]
  exact mul_mem (local_parameter_ring_le_order_ring (Subring.subset_closure (Or.inl ⟨c, hc, rfl⟩))) hu

private theorem local_parameter_ring_le_adjoin : η.localParameterRing l ≤ (Algebra.adjoin F {η.T}).toSubring := by
  refine Subring.closure_le.2 (Set.union_subset ?_ ?_)
  · rintro _ ⟨c, -, rfl⟩
    exact Subalgebra.algebraMap_mem _ c
  · rintro _ rfl
    exact Algebra.self_mem_adjoin_singleton F η.T

private theorem mem_adjoin_field_of_mem_local_ring {a : K} (ha : a ∈ η.localParameterRing l) : a ∈ F⟮η.T⟯ := by
  refine (Subring.closure_le (t := F⟮η.T⟯.toSubalgebra.toSubring)).2 (Set.union_subset ?_ ?_) ha
  · rintro _ ⟨c, -, rfl⟩
    exact IntermediateField.algebraMap_mem _ c
  · rintro _ rfl
    exact mem_adjoin_simple_self F η.T

omit [NumberField F] in
private theorem coe_aeval_gen_eq_aeval (Q : F[X]) : (aeval (AdjoinSimple.gen F η.T) Q : K) = aeval η.T Q :=
  (aeval_algHom_apply F⟮η.T⟯.val (AdjoinSimple.gen F η.T) Q).symm

theorem integral_of_mem_order_ring {u : K} (hu : u ∈ η.localIntegralClosure l) : η.IsIntegralOverParameter u := by
  obtain ⟨p, hp, homogeneousEvaluation⟩ := hu
  exact ⟨p.map (Subring.inclusion local_parameter_ring_le_adjoin), hp.map _, by rw [eval₂_map]; exact homogeneousEvaluation⟩

theorem integral_coeffs_of_aeval_mem_order {Q : F[X]} (h : aeval η.T Q ∈ η.localIntegralClosure l) : HasIntegralCoeffs l Q := by
  have homogeneousEvaluation (P : F[X][Y]) : aeval η.T (P.eval Q) = P.eval₂ (aeval η.T).toRingHom (aeval η.T Q) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [eval_add, map_add, eval₂_add, hp, hq]
    | monomial n a => simp
  obtain ⟨P, hP, hc, h0⟩ := mem_order_ring_iff_monic_equation.1 h
  have hEvalZero : P.eval Q = 0 :=
    transcendental_iff_injective.1 η.transcendental (by rw [homogeneousEvaluation, ← aeval_aeval_eq_eval_two2, h0, map_zero])
  have hl : P ∈ lifts (mapRingHom (l.valuation F).integer.subtype) :=
    (lifts_iff_coeff_lifts _).2 fun n => (mem_lifts _).1 (integral_coeffs_iff_mem_lifts.1 (hc n))
  obtain ⟨q, hLifts4, -, hq⟩ := lifts_and_natDegree_eq_and_monic hl hP
  let := Polynomial.algebra (R := (l.valuation F).integer) (A := F)
  have hint : IsIntegral (l.valuation F).integer[X] Q :=
    ⟨q, hq, by rw [← hEvalZero, ← hLifts4, eval_map]; rfl⟩
  exact fun i => (Valuation.integer.integers _).mem_of_integral (hint.coeff i)

theorem trace_integral_coeffs {u : K} (hu : u ∈ η.localIntegralClosure l) : HasIntegralCoeffs l (η.tracePoly u) := by
  refine integral_coeffs_of_aeval_mem_order (η := η) ?_
  have h : IsIntegral (η.localParameterRing l) (Algebra.trace F⟮η.T⟯ K u : K) :=
    isIntegral_trace3 _ (fun _ ha => mem_adjoin_field_of_mem_local_ring ha) hu
  rwa [(integral_of_mem_order_ring hu).trace_eq_aeval_trace_poly, coe_aeval_gen_eq_aeval] at h

theorem charpoly_coeff_integral_coeffs {u : K} (hu : u ∈ η.localIntegralClosure l) (j : ℕ) :
    HasIntegralCoeffs l ((η.charPoly u).coeff j) := by
  refine integral_coeffs_of_aeval_mem_order (η := η) ?_
  have h : IsIntegral (η.localParameterRing l) ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j : K) :=
    isIntegral_lmul_charpoly_coeff _ (fun _ ha => mem_adjoin_field_of_mem_local_ring ha) hu j
  rwa [← (integral_of_mem_order_ring hu).map_charPoly_eq_lmul_charpoly, coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    coe_aeval_gen_eq_aeval] at h

end Frame

end ArithmeticCore.FrobeniusProjectiveFiltration
