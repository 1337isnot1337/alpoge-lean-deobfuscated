/- Reading edition
Proves residues of a sharp frame together with p-th powers generate the residue field, by
showing the preimage of such a subfield contains integral polynomials and fractions in the
frame.
-/

module
public import P.AbelianHeights.R.ResidueReductionStatements

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual.DifferentialFrameExchange
open Polynomial
open scoped NNReal

namespace residueFrameGenerates

variable {F : Type} [Field F] {v : Valuation F ℝ≥0}

private lemma reduce_eq_zero_iff4 {x : F} (hx : v x ≤ 1) : residueEmbed2 v x hx = 0 ↔ v x < 1 := by
  unfold residueEmbed2
  rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]

private lemma residue_mul3 {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (hxy : v (x * y) ≤ 1) :
    residueEmbed2 v (x * y) hxy = residueEmbed2 v x hx * residueEmbed2 v y hy :=
  map_mul (IsLocalRing.residue v.valuationSubring) ⟨x, hx⟩ ⟨y, hy⟩

private lemma reduce_congr2 {x y : F} (e : x = y) (hx : v x ≤ 1) (hy : v y ≤ 1) :
    residueEmbed2 v x hx = residueEmbed2 v y hy := by
  subst e; rfl

private def residuePreimageSubring (v : Valuation F ℝ≥0) (K : Subfield (ValuationResidueField v)) : Subring F :=
  (K.toSubring.comap (IsLocalRing.residue v.valuationSubring)).map v.valuationSubring.subtype

private lemma mem_residue_preimage_iff {K : Subfield (ValuationResidueField v)} {x : F} (hx : v x ≤ 1) :
    x ∈ residuePreimageSubring v K ↔ residueEmbed2 v x hx ∈ K := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro h
    exact ⟨⟨x, hx⟩, h, rfl⟩

variable [Algebra AlgebraicNumbers3 F]

private lemma algebra_map_mem_residue_preimage (hLift49 : ScaledPointProperties) {s : FinitePlace5} (hPlace11 : IsLocallyDiscreteExtension s v) (K : Subfield (ValuationResidueField v))
    (hK : ∀ y : ValuationResidueField v, y ^ s.p ∈ K) (c : AlgebraicNumbers3) (hc : s.v c ≤ 1) : algebraMap AlgebraicNumbers3 F c ∈ residuePreimageSubring v K := by
  have hc' : v (algebraMap AlgebraicNumbers3 F c) ≤ 1 := by rw [hPlace11.const]; exact hc
  rw [mem_residue_preimage_iff hc']
  obtain ⟨n, hn, hlt⟩ := (hLift49 s).2.1 c hc
  have h0 : IsLocalRing.residue v.valuationSubring
      ((⟨algebraMap AlgebraicNumbers3 F c, hc'⟩ : v.valuationSubring) ^ s.p ^ n - ⟨algebraMap AlgebraicNumbers3 F c, hc'⟩) = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
    have e1 : (((⟨algebraMap AlgebraicNumbers3 F c, hc'⟩ : v.valuationSubring) ^ s.p ^ n - ⟨algebraMap AlgebraicNumbers3 F c, hc'⟩ :
        v.valuationSubring) : F) = algebraMap AlgebraicNumbers3 F (c ^ s.p ^ n - c) := by
      rw [map_sub, map_pow]; rfl
    rw [e1, hPlace11.const]
    exact hlt
  rw [map_sub, map_pow, sub_eq_zero] at h0
  have e : residueEmbed2 v (algebraMap AlgebraicNumbers3 F c) hc' = residueEmbed2 v (algebraMap AlgebraicNumbers3 F c) hc' ^ s.p ^ n := h0.symm
  rw [e]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ, pow_mul]
  exact hK _

private lemma aeval_mem_residue_preimage (hLift49 : ScaledPointProperties) {s : FinitePlace5} (hPlace11 : IsLocallyDiscreteExtension s v) {K : Subfield (ValuationResidueField v)}
    (hK : ∀ y : ValuationResidueField v, y ^ s.p ∈ K) {g : ℕ} (T : Fin g → F) (hT : ∀ i, T i ∈ residuePreimageSubring v K)
    (P : MvPolynomial (Fin g) AlgebraicNumbers3) (hP : ∀ d, s.v (P.coeff d) ≤ 1) : MvPolynomial.aeval T P ∈ residuePreimageSubring v K := by
  rw [P.as_sum, map_sum]
  refine Subring.sum_mem _ fun d _ => ?_
  rw [MvPolynomial.aeval_monomial]
  exact mul_mem (algebra_map_mem_residue_preimage hLift49 hPlace11 K hK _ (hP d)) (Subring.prod_mem _ fun i _ => pow_mem (hT i) _)

private lemma exists_bounded_aeval_of_mem_closure (s : FinitePlace5) {g : ℕ} {T : Fin g → F} {y : F} (hy : y ∈ Subring.closure (Set.range T)) :
    ∃ P : MvPolynomial (Fin g) AlgebraicNumbers3, (∀ d, s.v (P.coeff d) ≤ 1) ∧ MvPolynomial.aeval T P = y := by
  induction hy using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨MvPolynomial.X i, fun d => ?_, MvPolynomial.aeval_X _ _⟩
    rw [MvPolynomial.coeff_X']
    split_ifs <;> simp
  | zero => exact ⟨0, fun d => by simp, map_zero _⟩
  | one => exact ⟨1, fun d => by rw [MvPolynomial.coeff_one]; split_ifs <;> simp, map_one _⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, fun d => by rw [MvPolynomial.coeff_add]; exact s.v.map_add_le (hP d) (hQ d), map_add _ _ _⟩
  | neg x _ hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    exact ⟨-P, fun d => by rw [MvPolynomial.coeff_neg, Valuation.map_neg]; exact hP d, map_neg _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    refine ⟨P * Q, fun d => ?_, map_mul _ _ _⟩
    rw [MvPolynomial.coeff_mul]
    exact s.v.map_sum_le fun p _ => by rw [map_mul]; exact mul_le_one' (hP _) (hQ _)

private lemma mem_preimage_of_mem_closure (hLift49 : ScaledPointProperties) {s : FinitePlace5} (hPlace11 : IsLocallyDiscreteExtension s v) {K : Subfield (ValuationResidueField v)}
    (hK : ∀ y : ValuationResidueField v, y ^ s.p ∈ K) {g : ℕ} {T : Fin g → F} (hT : ∀ i, T i ∈ residuePreimageSubring v K)
    (hG : IsGaussValuation s.v v T) {y : F} (hy : y ∈ Subfield.closure (Set.range T)) (hWitness : v y ≤ 1) :
    y ∈ residuePreimageSubring v K := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.1 hy
  obtain ⟨P, -, rfl⟩ := exists_bounded_aeval_of_mem_closure s ha
  obtain ⟨Q, -, rfl⟩ := exists_bounded_aeval_of_mem_closure s hb
  by_cases h0 : MvPolynomial.aeval T Q = 0
  · rw [h0, div_zero]
    exact zero_mem _
  have hQNe : Q ≠ 0 := fun h => h0 (by rw [h, map_zero])
  obtain ⟨d₀, hd₀, hmax⟩ := Q.support.exists_max_image (fun d => s.v (Q.coeff d))
    (Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hQNe))
  have hc : Q.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hd₀
  have hle : ∀ d, s.v (Q.coeff d) ≤ s.v (Q.coeff d₀) := fun d => by
    by_cases hd : d ∈ Q.support
    · exact hmax d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
      exact zero_le
  have hAevalScale : ∀ R : MvPolynomial (Fin g) AlgebraicNumbers3, MvPolynomial.aeval T (MvPolynomial.C (Q.coeff d₀)⁻¹ * R) =
      algebraMap AlgebraicNumbers3 F (Q.coeff d₀)⁻¹ * MvPolynomial.aeval T R := fun R => by
    rw [map_mul, MvPolynomial.aeval_C]
  have hQ' : ∀ d, s.v ((MvPolynomial.C (Q.coeff d₀)⁻¹ * Q).coeff d) ≤ 1 := fun d => by
    rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀, inv_mul_eq_div]
    exact div_le_one_of_le₀ (hle d) (zero_le)
  have hNormValOne : v (MvPolynomial.aeval T (MvPolynomial.C (Q.coeff d₀)⁻¹ * Q)) = 1 := by
    rw [hG]
    apply le_antisymm (Finset.sup_le fun d _ => hQ' d)
    have hD0Mem : d₀ ∈ (MvPolynomial.C (Q.coeff d₀)⁻¹ * Q).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul]
      exact mul_ne_zero (inv_ne_zero hc) hc
    refine le_trans (le_of_eq ?_)
      (Finset.le_sup (f := fun d => s.v ((MvPolynomial.C (Q.coeff d₀)⁻¹ * Q).coeff d)) hD0Mem)
    rw [MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc, map_one]
  have hy' : MvPolynomial.aeval T P / MvPolynomial.aeval T Q =
      MvPolynomial.aeval T (MvPolynomial.C (Q.coeff d₀)⁻¹ * P) /
        MvPolynomial.aeval T (MvPolynomial.C (Q.coeff d₀)⁻¹ * Q) := by
    rw [hAevalScale, hAevalScale, mul_div_mul_left _ _ ((_root_.map_ne_zero _).2 (inv_ne_zero hc))]
  rw [hy'] at hWitness ⊢
  set P' := MvPolynomial.C (Q.coeff d₀)⁻¹ * P
  set Q' := MvPolynomial.C (Q.coeff d₀)⁻¹ * Q
  have hQEvalNe : MvPolynomial.aeval T Q' ≠ 0 := fun h => by
    rw [h, map_zero] at hNormValOne
    exact zero_ne_one hNormValOne
  have hPLe : v (MvPolynomial.aeval T P') ≤ 1 := by
    rw [← div_mul_cancel₀ (MvPolynomial.aeval T P') hQEvalNe, map_mul, hNormValOne, mul_one]
    exact hWitness
  have hP' : ∀ d, s.v (P'.coeff d) ≤ 1 := fun d => by
    by_cases hd : d ∈ P'.support
    · rw [hG] at hPLe
      exact le_trans (Finset.le_sup (f := fun d => s.v (P'.coeff d)) hd) hPLe
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
      exact zero_le
  have hPMem := aeval_mem_residue_preimage hLift49 hPlace11 hK T hT P' hP'
  have hQMem := aeval_mem_residue_preimage hLift49 hPlace11 hK T hT Q' hQ'
  have hQLe : v (MvPolynomial.aeval T Q') ≤ 1 := hNormValOne.le
  rw [mem_residue_preimage_iff hPLe] at hPMem
  rw [mem_residue_preimage_iff hQLe] at hQMem
  rw [mem_residue_preimage_iff hWitness]
  have hr : residueEmbed2 v (MvPolynomial.aeval T Q') hQLe ≠ 0 := by
    rw [Ne, reduce_eq_zero_iff4, hNormValOne]
    exact lt_irrefl 1
  have hm := residue_mul3 hWitness hQLe (by rw [div_mul_cancel₀ _ hQEvalNe]; exact hPLe)
  rw [reduce_congr2 (div_mul_cancel₀ _ hQEvalNe) _ hPLe] at hm
  rw [eq_div_of_mul_eq hr hm.symm]
  exact div_mem hPMem hQMem

end residueFrameGenerates

open residueFrameGenerates in
public theorem residue_frame_generates : residueFrameGenerates := by
  intro hLift49 F _ _ s v g T h
  classical
  set K := Subfield.closure (Set.range (fun y : ValuationResidueField v => y ^ s.p) ∪
    Set.range fun i => residueEmbed2 v (T i) (h.frame.mem i)) with hKDef
  have hK : ∀ y : ValuationResidueField v, y ^ s.p ∈ K := fun y => Subfield.subset_closure (Or.inl ⟨y, rfl⟩)
  have hT : ∀ i, T i ∈ residuePreimageSubring v K := fun i =>
    (mem_residue_preimage_iff (h.frame.mem i)).2 (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))
  haveI : Fact s.p.Prime := ⟨s.prime⟩
  haveI : CharP (ValuationResidueField v) s.p := by
    refine (CharP.charP_iff_prime_eq_zero s.prime).2 ?_
    have h1 : v ((s.p : ℕ) : F) < 1 := by
      rw [← map_natCast (algebraMap AlgebraicNumbers3 F), h.place.const]
      exact s.lt
    have h2 : ((s.p : ℕ) : ValuationResidueField v) = residueEmbed2 v ((s.p : ℕ) : F) h1.le := by
      rw [← map_natCast (IsLocalRing.residue v.valuationSubring)]
      rfl
    rw [h2, reduce_eq_zero_iff4]
    exact h1
  rw [eq_top_iff]
  rintro z -
  obtain ⟨⟨x, hx⟩, rfl⟩ := IsLocalRing.residue_surjective z
  have hx' : v x ≤ 1 := hx
  change residueEmbed2 v x hx' ∈ K
  obtain ⟨q, hq, hqRoot, hqSeparable⟩ := h.unitLift x hx'
  obtain ⟨qLift, hqLiftMap⟩ := (Polynomial.mem_lifts q).1
    ((Polynomial.lifts_iff_coeff_lifts q).2 fun n => ⟨⟨q.coeff n, (hq n).2⟩, rfl⟩ :
      q ∈ Polynomial.lifts v.valuationSubring.subtype)
  have hResidueMem : ∀ n, IsLocalRing.residue v.valuationSubring (qLift.coeff n) ∈ K := fun n => by
    have e0 := congrArg (fun p => Polynomial.coeff p n) hqLiftMap
    simp only [Polynomial.coeff_map] at e0
    have e : qLift.coeff n = ⟨q.coeff n, (hq n).2⟩ := Subtype.ext e0
    have hCoeffMem := mem_preimage_of_mem_closure hLift49 h.place hK hT h.auxiliaryValue2 (hq n).1 (hq n).2
    rw [mem_residue_preimage_iff (hq n).2] at hCoeffMem
    rw [e]
    exact hCoeffMem
  obtain ⟨liftPoly, hLiftMap⟩ := (Polynomial.mem_lifts _).1
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, hResidueMem n⟩, by rw [Polynomial.coeff_map]; rfl⟩ :
      qLift.map (IsLocalRing.residue v.valuationSubring) ∈ Polynomial.lifts (algebraMap K (ValuationResidueField v)))
  have hEvalCoe : ∀ r : (v.valuationSubring)[X],
      ((r.eval (⟨x, hx'⟩ : v.valuationSubring) : v.valuationSubring) : F) =
        (r.map v.valuationSubring.subtype).eval x := fun r => by
    rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_hom v.valuationSubring.subtype (⟨x, hx'⟩ : v.valuationSubring)).symm
  set xResidue := residueEmbed2 v x hx' with hxb
  have hAevalZero10 : Polynomial.aeval xResidue liftPoly = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hLiftMap, Polynomial.eval_map]
    change Polynomial.eval₂ (IsLocalRing.residue v.valuationSubring)
      (IsLocalRing.residue v.valuationSubring ⟨x, hx'⟩) qLift = 0
    rw [Polynomial.eval₂_hom, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff, hEvalCoe, hqLiftMap]
    exact hqRoot
  have hDerivNe : Polynomial.aeval xResidue (Polynomial.derivative liftPoly) ≠ 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.derivative_map, hLiftMap,
      Polynomial.derivative_map, Polynomial.eval_map]
    change Polynomial.eval₂ (IsLocalRing.residue v.valuationSubring)
      (IsLocalRing.residue v.valuationSubring ⟨x, hx'⟩) (Polynomial.derivative qLift) ≠ 0
    rw [Polynomial.eval₂_hom, Ne, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff, hEvalCoe,
      ← Polynomial.derivative_map, hqLiftMap, hqSeparable]
    exact lt_irrefl 1
  have hint : IsIntegral K xResidue := ⟨Polynomial.X ^ s.p - Polynomial.C ⟨xResidue ^ s.p, hK xResidue⟩,
    Polynomial.monic_X_pow_sub_C _ s.prime.ne_zero, by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero]
      rfl⟩
  have hsep : IsSeparable K xResidue := by
    unfold IsSeparable
    rw [Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)]
    intro h0
    obtain ⟨r, hr⟩ := minpoly.dvd K xResidue hAevalZero10
    apply hDerivNe
    rw [hr, Polynomial.derivative_mul, h0, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]
  have hpc : xResidue ∈ perfectClosure K (ValuationResidueField v) :=
    (mem_perfectClosure_iff_pow_mem s.p).2 ⟨1, by rw [pow_one]; exact ⟨⟨xResidue ^ s.p, hK xResidue⟩, rfl⟩⟩
  have hmem : xResidue ∈ separableClosure K (ValuationResidueField v) ⊓ perfectClosure K (ValuationResidueField v) :=
    ⟨mem_separableClosure_iff.2 hsep, hpc⟩
  rw [separableClosure_inf_perfectClosure] at hmem
  obtain ⟨k, hk⟩ := IntermediateField.mem_bot.1 hmem
  rw [← hk]
  exact k.2

end ArithmeticCore.AbelianHeights2.Dual.DifferentialFrameExchange
