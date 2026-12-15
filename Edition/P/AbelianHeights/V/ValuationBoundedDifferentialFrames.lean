/- Reading edition
Defines a subring of elements with bounded values and differentials, then uses polynomial
representations and simple root conditions to construct and extend differential frames.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open Polynomial KaehlerDifferential
open scoped NNReal

namespace FrameCriteria

variable {F : Type} [Field F] [Algebra AlgebraicNumbers3 F] {g : ℕ} (v : Valuation F ℝ≥0) (T : Fin g → F)

def HasBoundedDifferentialCoefficients (ω : Ω[F⁄AlgebraicNumbers3]) : Prop :=
  ∃ a : Fin g → F, (∀ i, v (a i) ≤ 1) ∧ ω = ∑ i, a i • D AlgebraicNumbers3 F (T i)

variable {v T}

theorem bounded_differential_zero : HasBoundedDifferentialCoefficients v T 0 := ⟨0, fun i => by simp, by simp⟩

theorem HasBoundedDifferentialCoefficients.add {ω ω' : Ω[F⁄AlgebraicNumbers3]} (h : HasBoundedDifferentialCoefficients v T ω) (h' : HasBoundedDifferentialCoefficients v T ω') : HasBoundedDifferentialCoefficients v T (ω + ω') := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := h'
  refine ⟨a + b, fun i => v.map_add_le (ha i) (hb i), ?_⟩
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem HasBoundedDifferentialCoefficients.smul {ω : Ω[F⁄AlgebraicNumbers3]} (h : HasBoundedDifferentialCoefficients v T ω) {c : F} (hc : v c ≤ 1) : HasBoundedDifferentialCoefficients v T (c • ω) := by
  obtain ⟨a, ha, rfl⟩ := h
  refine ⟨fun i => c * a i, fun i => ?_, ?_⟩
  · rw [map_mul]
    exact mul_le_one' hc (ha i)
  · simp only [Finset.smul_sum, mul_smul]

theorem HasBoundedDifferentialCoefficients.neg2 {ω : Ω[F⁄AlgebraicNumbers3]} (h : HasBoundedDifferentialCoefficients v T ω) : HasBoundedDifferentialCoefficients v T (-ω) := by
  simpa using h.smul (c := -1) (by simp)

theorem bounded_differential_sum {ι : Type} (s : Finset ι) {ω : ι → Ω[F⁄AlgebraicNumbers3]} (h : ∀ i ∈ s, HasBoundedDifferentialCoefficients v T (ω i)) :
    HasBoundedDifferentialCoefficients v T (∑ i ∈ s, ω i) :=
  Finset.sum_induction _ _ (fun _ _ => HasBoundedDifferentialCoefficients.add) bounded_differential_zero h

variable (v T) in
def boundedDifferentialSubring : Subring F where
  carrier := {f | v f ≤ 1 ∧ HasBoundedDifferentialCoefficients v T (D AlgebraicNumbers3 F f)}
  zero_mem' := ⟨by simp, by simpa using bounded_differential_zero⟩
  one_mem' := ⟨by simp, by simpa using bounded_differential_zero⟩
  add_mem' := fun ha hb => ⟨v.map_add_le ha.1 hb.1, by rw [map_add]; exact ha.2.add hb.2⟩
  mul_mem' := fun ha hb => ⟨by rw [map_mul]; exact mul_le_one' ha.1 hb.1, by
    rw [Derivation.leibniz]; exact (hb.2.smul ha.1).add (ha.2.smul hb.1)⟩
  neg_mem' := fun ha => ⟨by rw [Valuation.map_neg]; exact ha.1, by rw [map_neg]; exact ha.2.neg2⟩

theorem mem_bounded_differential_subring {f : F} : f ∈ boundedDifferentialSubring v T ↔ v f ≤ 1 ∧ HasBoundedDifferentialCoefficients v T (D AlgebraicNumbers3 F f) := Iff.rfl

theorem mem_of_mul_mem_of_value_one {f b : F} (hf : v f ≤ 1) (hb : b ∈ boundedDifferentialSubring v T) (hb1 : v b = 1)
    (hfb : f * b ∈ boundedDifferentialSubring v T) : f ∈ boundedDifferentialSubring v T := by
  refine ⟨hf, ?_⟩
  have hBNeZero : b ≠ 0 := by
    rintro rfl
    simp at hb1
  have hD : D AlgebraicNumbers3 F f = b⁻¹ • (D AlgebraicNumbers3 F (f * b) - f • D AlgebraicNumbers3 F b) := by
    rw [Derivation.leibniz, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hBNeZero, one_smul]
  rw [hD, sub_eq_add_neg]
  exact (hfb.2.add (hb.2.smul hf).neg2).smul (by rw [map_inv₀, hb1, inv_one])

theorem coord_mem_of_value_le_one {i : Fin g} (h : v (T i) ≤ 1) : T i ∈ boundedDifferentialSubring v T := by
  refine ⟨h, Pi.single i 1, fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj
      simp
    · simp [Pi.single_apply, hj]
  · simp [Pi.single_apply]

theorem algebra_map_mem_bounded_differential_subring {c : AlgebraicNumbers3} (h : v (algebraMap AlgebraicNumbers3 F c) ≤ 1) : algebraMap AlgebraicNumbers3 F c ∈ boundedDifferentialSubring v T :=
  ⟨h, by rw [Derivation.map_algebraMap]; exact bounded_differential_zero⟩

theorem aeval_mem_bounded_differential_subring {E : Type} [Field E] [Algebra E F] {p : E[X]} {y : F} (hy : y ∈ boundedDifferentialSubring v T)
    (hp : ∀ i, algebraMap E F (p.coeff i) ∈ boundedDifferentialSubring v T) : aeval y p ∈ boundedDifferentialSubring v T := by
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hp i) (Subring.pow_mem _ hy _)

theorem mv_aeval_mem_of_coeff_mem {P : MvPolynomial (Fin g) AlgebraicNumbers3} (hT : ∀ i, T i ∈ boundedDifferentialSubring v T)
    (hP : ∀ d, algebraMap AlgebraicNumbers3 F (P.coeff d) ∈ boundedDifferentialSubring v T) : MvPolynomial.aeval T P ∈ boundedDifferentialSubring v T := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact Subring.sum_mem _ fun d _ =>
    Subring.mul_mem _ (hP d) (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hT i) _)

theorem deriv_eval_eq_derivative_add_sum (p : F[X]) (y : F) : D AlgebraicNumbers3 F (p.eval y) =
    (p.derivative.eval y) • D AlgebraicNumbers3 F y + p.sum fun i c => y ^ i • D AlgebraicNumbers3 F c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval_add, map_add, hp, hq, derivative_add, eval_add, add_smul, Polynomial.sum_add_index]
    · abel
    · intro i
      simp
    · intro i a b
      rw [map_add, smul_add]
  | monomial n c =>
    rw [eval_monomial, derivative_monomial, eval_monomial, Polynomial.sum_monomial_index]
    · rw [Derivation.leibniz, Derivation.leibniz_pow]
      congr 1
      simp only [← Nat.cast_smul_eq_nsmul F, smul_smul, mul_assoc]
    · simp

theorem is_frame_of_rational_representation {s : FinitePlace5} (hDominates5 : IsLocallyDiscreteExtension s v)
    (hrep : ∀ x, v x ≤ 1 → ∃ a b : MvPolynomial (Fin g) AlgebraicNumbers3, (∀ d, s.v (a.coeff d) ≤ 1 ∧ s.v (b.coeff d) ≤ 1) ∧
      v (MvPolynomial.aeval T b) = 1 ∧ x * MvPolynomial.aeval T b = MvPolynomial.aeval T a)
    (htop : IntermediateField.adjoin AlgebraicNumbers3 (Set.range T) = ⊤) (hG : IsGaussValuation s.v v T) : IsBoundedDifferentialFrame v T := by
  have hmem : ∀ i, v (T i) ≤ 1 := fun i => by
    have := hG (MvPolynomial.X i)
    simp only [MvPolynomial.aeval_X, MvPolynomial.support_X, Finset.sup_singleton, MvPolynomial.coeff_X,
      ↓reduceIte, map_one] at this
    exact this.le
  refine ⟨⟨?_, ?_⟩, hmem, fun x hx => ?_⟩
  · rw [algebraicIndependent_iff]
    intro p hp
    by_contra hNonzero
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hNonzero
    have h1 := hG p
    rw [hp, map_zero] at h1
    have h2 : s.v (p.coeff d) ≤ p.support.sup fun d => s.v (p.coeff d) :=
      Finset.le_sup (f := fun d => s.v (p.coeff d)) (MvPolynomial.mem_support_iff.2 hd)
    rw [← h1, nonpos_iff_eq_zero, Valuation.zero_iff] at h2
    exact hd h2
  · exact Module.Finite.of_equiv_equiv
      ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toRingEquiv.symm (RingEquiv.refl F)
      (by ext y; rfl)
  · have hT : ∀ i, T i ∈ boundedDifferentialSubring v T := fun i => coord_mem_of_value_le_one (hmem i)
    have hc : ∀ c : AlgebraicNumbers3, s.v c ≤ 1 → algebraMap AlgebraicNumbers3 F c ∈ boundedDifferentialSubring v T := fun c hc =>
      algebra_map_mem_bounded_differential_subring (by rw [hDominates5.const]; exact hc)
    obtain ⟨a, b, hab, hb1, hxb⟩ := hrep x hx
    have hb := mv_aeval_mem_of_coeff_mem hT fun d => hc _ (hab d).2
    have ha := mv_aeval_mem_of_coeff_mem hT fun d => hc _ (hab d).1
    exact (mem_of_mul_mem_of_value_one hx hb hb1 (hxb ▸ ha)).2

theorem is_frame_of_simple_root_extension {E : Type} [Field E] [Algebra AlgebraicNumbers3 E] [Algebra E F] [IsScalarTower AlgebraicNumbers3 E F]
    {v : Valuation F ℝ≥0} {y : F} {T : Fin g → E}
    (hrep : ∀ x, v x ≤ 1 → ∃ a b : E[X], (∀ i, v (algebraMap E F (a.coeff i)) ≤ 1 ∧
      v (algebraMap E F (b.coeff i)) ≤ 1) ∧ v (aeval y b) = 1 ∧ x * aeval y b = aeval y a)
    (hy : IsUnramifiedPrimitiveElement E v y) (hT : IsBoundedDifferentialFrame (v.comap (algebraMap E F)) T) : IsBoundedDifferentialFrame v (algebraMap E F ∘ T) := by
  obtain ⟨hyIntegral, hAdjoinTop, hcoeff, hDerivative⟩ := hy
  set S := boundedDifferentialSubring v (algebraMap E F ∘ T)
  have hMemS : ∀ e : E, v (algebraMap E F e) ≤ 1 → algebraMap E F e ∈ S := by
    intro e he
    obtain ⟨a, ha, hD⟩ := hT.span e he
    refine ⟨he, fun i => algebraMap E F (a i), fun i => ha i, ?_⟩
    have := congrArg (KaehlerDifferential.map AlgebraicNumbers3 AlgebraicNumbers3 E F) hD
    rw [KaehlerDifferential.map_D, map_sum] at this
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.map_smul, KaehlerDifferential.map_D, algebraMap_smul]
    rfl
  have hvy : v y ≤ 1 := by
    by_contra hlt
    push_neg at hlt
    have hMonic := minpoly.monic hyIntegral
    have hn := minpoly.natDegree_pos hyIntegral
    have h0 : aeval y (minpoly E y) = 0 := minpoly.aeval E y
    rw [aeval_eq_sum_range, Finset.sum_range_succ, hMonic.coeff_natDegree, one_smul] at h0
    have h1 := eq_neg_of_add_eq_zero_right h0
    have h2 : v (y ^ (minpoly E y).natDegree) ≤ v y ^ ((minpoly E y).natDegree - 1) := by
      rw [h1, Valuation.map_neg]
      refine v.map_sum_le fun i hi => ?_
      rw [Algebra.smul_def, map_mul, map_pow]
      have hi' : i ≤ (minpoly E y).natDegree - 1 := by
        have := Finset.mem_range.1 hi
        omega
      calc v (algebraMap E F ((minpoly E y).coeff i)) * v y ^ i ≤ 1 * v y ^ ((minpoly E y).natDegree - 1) :=
            mul_le_mul' (hcoeff i) (pow_le_pow_right₀ hlt.le hi')
        _ = _ := one_mul _
    rw [map_pow] at h2
    exact absurd h2 (not_le.2 (pow_lt_pow_right₀ hlt (by omega)))
  have hSpanBound : HasBoundedDifferentialCoefficients v (algebraMap E F ∘ T) (D AlgebraicNumbers3 F y) := by
    have h := deriv_eval_eq_derivative_add_sum ((minpoly E y).map (algebraMap E F)) y
    rw [eval_map_algebraMap, minpoly.aeval, map_zero, derivative_map, eval_map_algebraMap] at h
    have hu : aeval y (derivative (minpoly E y)) ≠ 0 := by
      intro h'
      rw [h'] at hDerivative
      simp at hDerivative
    have h' := eq_neg_of_add_eq_zero_left h.symm
    have hDFormula : D AlgebraicNumbers3 F y = (aeval y (derivative (minpoly E y)))⁻¹ •
        -(((minpoly E y).map (algebraMap E F)).sum fun i c => y ^ i • D AlgebraicNumbers3 F c) := by
      rw [← h', smul_smul, inv_mul_cancel₀ hu, one_smul]
    rw [hDFormula]
    refine HasBoundedDifferentialCoefficients.smul (HasBoundedDifferentialCoefficients.neg2 ?_) (by rw [map_inv₀, hDerivative, inv_one])
    rw [Polynomial.sum_def]
    refine bounded_differential_sum _ fun i _ => ?_
    rw [coeff_map]
    exact (hMemS _ (hcoeff i)).2.smul (by rw [map_pow]; exact pow_le_one' hvy _)
  have hyS : y ∈ S := ⟨hvy, hSpanBound⟩
  refine ⟨⟨hT.basis.1.map' (f := IsScalarTower.toAlgHom AlgebraicNumbers3 E F) (algebraMap E F).injective, ?_⟩,
    fun i => hT.mem i, fun x hx => ?_⟩
  · haveI : FiniteDimensional E F := by
      have := IntermediateField.adjoin.finiteDimensional hyIntegral
      rw [hAdjoinTop] at this
      exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
    set K := IntermediateField.adjoin AlgebraicNumbers3 (Set.range T)
    haveI : FiniteDimensional K E := hT.basis.2
    have hK : K.map (IsScalarTower.toAlgHom AlgebraicNumbers3 E F) =
        IntermediateField.adjoin AlgebraicNumbers3 (Set.range (algebraMap E F ∘ T)) := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    haveI : Module.Finite K F := Module.Finite.trans E F
    rw [← hK]
    exact Module.Finite.of_equiv_equiv (IntermediateField.equivMap K (IsScalarTower.toAlgHom AlgebraicNumbers3 E F)).toRingEquiv
      (RingEquiv.refl F) (by ext k; rfl)
  · obtain ⟨a, b, hab, hb1, hxb⟩ := hrep x hx
    have hb := aeval_mem_bounded_differential_subring hyS fun i => hMemS _ (hab i).2
    have ha := aeval_mem_bounded_differential_subring hyS fun i => hMemS _ (hab i).1
    exact (mem_of_mul_mem_of_value_one hx hb hb1 (hxb ▸ ha)).2

end FrameCriteria

public theorem frame_criteria_of_representation : frameCriteriaStep := by
  intro _ hCP hG2 hESpec
  refine ⟨?_, ?_⟩
  · intro E F _ _ _ _ _ _ s v y g T hDominates5 hy hT
    exact FrameCriteria.is_frame_of_simple_root_extension (hESpec E F s v y hDominates5 hy).2 hy hT
  · intro F _ _ s v g T htop hG
    obtain ⟨hDominates5, hrep⟩ := hG2 AlgebraicNumbers3 F g T s s.v v (hCP s).1 htop hG
    exact FrameCriteria.is_frame_of_rational_representation hDominates5 hrep htop hG

end ArithmeticCore.AbelianHeights2.Dual
