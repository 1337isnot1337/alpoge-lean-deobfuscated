/- Reading edition
Shows that when a modular-function field element splits into weight-graded pieces, each
piece vanishes beyond four growth iterates and inherits algebraic size bounds, using a
subring of weight-compatible polynomials.
-/

module
public import P.AbelianHeights.T.ThetaGeneratorsAndWeights
public import P.Vojta.B.BoundedIntegerPolynomialClosure
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 ArithmeticCore.VarietyChartAndMorphismExistence Fintype
open scoped Nat

variable {g M : ℕ}

private theorem one_hasWeight_zero : isHomogeneousInScale 0 (1 : SiegelChartAlgebra g) := by
  simpa using is_homogeneous_in_scale_const (g := g) 1

private theorem zero_hasWeight (d : ℕ) : IsHomogeneousFraction d (0 : FunctionField3 g) :=
  ⟨0, 0, 1, one_ne_zero, is_homogeneous_in_scale_zero _, one_hasWeight_zero, by rw [zero_mul, map_zero]⟩

private theorem finset_sum_hasWeight {ι : Type*} (t : Finset ι) {d : ℕ} {x : ι → FunctionField3 g}
    (hx : ∀ i ∈ t, IsHomogeneousFraction d (x i)) : IsHomogeneousFraction d (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero_hasWeight d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).add (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private def weightCoefficientSubring (g : ℕ) : Subring (Polynomial (FunctionField3 g)) where
  carrier := {P | ∀ n, IsHomogeneousFraction n (P.coeff n)}
  mul_mem' {P Q} hP hQ n := by
    rw [Polynomial.coeff_mul]
    refine finset_sum_hasWeight _ fun p hp => ?_
    have h := (hP p.1).mul (hQ p.2)
    rwa [Finset.HasAntidiagonal.mem_antidiagonal.mp hp] at h
  one_mem' n := by
    rw [Polynomial.coeff_one]
    split_ifs with h
    · subst h
      have h1 := homogeneous_fraction_of_algebra_map (g := g) one_hasWeight_zero
      rwa [map_one] at h1
    · exact zero_hasWeight n
  add_mem' {P Q} hP hQ n := by
    rw [Polynomial.coeff_add]
    exact (hP n).add (hQ n)
  zero_mem' n := by
    rw [Polynomial.coeff_zero]
    exact zero_hasWeight n
  neg_mem' {P} hP n := by
    rw [Polynomial.coeff_neg]
    have h := (hP n).int_cast_mul2 (-1)
    rwa [Int.cast_neg, Int.cast_one, neg_one_mul] at h

private theorem mem_weightCoefficientSubring_iff {P : Polynomial (FunctionField3 g)} :
    P ∈ weightCoefficientSubring g ↔ ∀ n, IsHomogeneousFraction n (P.coeff n) :=
  ⟨fun h => h, fun h => h⟩

private theorem C_mul_X_pow_mem_subring {k : ℕ} {c : FunctionField3 g} (hc : IsHomogeneousFraction k c) :
    Polynomial.C c * Polynomial.X ^ k ∈ weightCoefficientSubring g := mem_weightCoefficientSubring_iff.mpr fun n => by
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · subst h
    exact hc
  · exact zero_hasWeight n

private theorem aeval_mem_weightCoefficientSubring {σ : Type*} {f : σ → Polynomial (FunctionField3 g)}
    (hf : ∀ i, f i ∈ weightCoefficientSubring g) (p : MvPolynomial σ ℤ) : aeval f p ∈ weightCoefficientSubring g := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, eq_intCast]
    exact intCast_mem _ a
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp (hf i)

private theorem eq_zero_of_eval_one_eq_zero {P : Polynomial (FunctionField3 g)}
    (hP : P ∈ weightCoefficientSubring g) (h : P.eval 1 = 0) : P = 0 := by
  rw [Polynomial.eval_eq_sum_range] at h
  simp only [one_pow, mul_one] at h
  have hz := IsHomogeneousFraction.eq_zero_of_sum_eq_zero (fun d _ => mem_weightCoefficientSubring_iff.mp hP d) h
  ext n
  rw [Polynomial.coeff_zero]
  by_cases hn : n < P.natDegree + 1
  · exact hz n (Finset.mem_range.mpr hn)
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private theorem aeval_comp_ring_hom9 {σ K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) (v : σ → K)
    (p : MvPolynomial σ ℤ) : aeval (fun i => f (v i)) p = f (aeval v p) := by
  rw [aeval_def, aeval_def, eval₂_comp_left, RingHom.ext_int (f.comp (algebraMap ℤ K)) (algebraMap ℤ L)]
  rfl

private theorem aeval_aeval_scaled_vars {σ K : Type*} [CommRing K] (c : σ → ℤ) (v : σ → K) (p : MvPolynomial σ ℤ) :
    aeval v (aeval (fun i => C (c i) * X i) p) = aeval (fun i => (c i : K) * v i) p := by
  rw [show aeval (fun i => C (c i) * X i) p = bind₁ (fun i => C (c i) * X i) p from rfl, aeval_bind₁]
  refine congrArg (fun f => aeval f p) (funext fun i => ?_)
  simp

private theorem nat_degree_aeval_le_total_degree_mul {σ R : Type*} [CommRing R] {f : σ → Polynomial R} {K : ℕ}
    (hf : ∀ i, (f i).natDegree ≤ K) (p : MvPolynomial σ ℤ) : (aeval f p).natDegree ≤ p.totalDegree * K := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [aeval_monomial, Finsupp.prod]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [eq_intCast, Polynomial.natDegree_intCast, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i ∈ m.support, (f i ^ m i).natDegree ≤ ∑ i ∈ m.support, m i * K :=
        Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hf i))
    _ = (m.sum fun _ e => e) * K := by rw [Finsupp.sum, Finset.sum_mul]
    _ ≤ p.totalDegree * K := Nat.mul_le_mul_right _ (le_totalDegree hm)

private theorem generator_hasWeight
    (o : Option (ThetaCharacteristic g M ⊕ Frame g M ⊕ (Fin g → ThetaCharacteristic g M))) :
    IsHomogeneousFraction (extendedFrameWeight g M o) (thetaGenerator2 g M o) := by
  rcases o with _ | a | f | E
  · exact homogeneous_fraction_of_algebra_map (is_homogeneous_in_scale_const _)
  · exact homogeneous_fraction_of_algebra_map (scaled_theta_constant_homogeneous M a)
  · exact homogeneous_fraction_of_algebra_map (theta_frame_homogeneous M f)
  · exact homogeneous_fraction_of_algebra_map (scaled_gradient_det_homogeneous M E)

private theorem bounded_mono185 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : a ≤ b) (hP : Bounded2 a P) :
    Bounded2 b P :=
  (polynomial_bound_properties2 σ σ a b P 0).1 h hP

private theorem bounded_X_one2 {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ 0 0 0 0).2.2.1 i

private theorem bounded_C_of_nat_abs_le5 {σ : Type} {a : ℕ} {m : ℤ} (h : m.natAbs ≤ 2 ^ a) : Bounded2 a (C m : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ a a 0 0).2.2.2.1 m h

private theorem bounded_mul51 {σ : Type} {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 a P) (hQ : Bounded2 b Q) :
    Bounded2 (a + b) (P * Q) :=
  (polynomial_bound_properties2 σ σ a b P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded_aeval_comp {σ τ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 a P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, Bounded2 b (f i)) : Bounded2 (a + a * b) (aeval f P) :=
  (polynomial_bound_properties2 σ τ a b P 0).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

private theorem bounded_finset_sum6 {σ ι : Type} {a : ℕ} (t : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ t, Bounded2 a (f i)) : Bounded2 (a + t.card) (∑ i ∈ t, f i) :=
  ((polynomial_bound_properties2 σ ι a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 t f hf).1

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {z : K} {a b : ℕ} (h : AlgOfSize2 a y z)
    (hab : a ≤ b) : AlgOfSize2 b y z := by
  obtain ⟨H, hH, hHBound, hHRest⟩ := h
  exact ⟨H, hH, bounded_mono185 hab hHBound, hHRest⟩

private theorem composite_size_le_tower (L : ℕ) (hL : 7 ≤ L) :
    L + L * ((L * L + 1 + L * L) * L + 1) ≤ (L + 2) ^ (L + 2) ∧
      (L * L + 1) * (L * L + 1) + (L * L + 1 + L * L) * (L * L + 1) * (L * L + 1) + 1 + (L * L + 1) ≤
        (L + 2) ^ (L + 2) := by
  have h7 : (L + 2) ^ 7 ≤ (L + 2) ^ (L + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 7 := ⟨L - 7, by omega⟩
  constructor <;> refine le_trans ?_ h7 <;> ring_nf <;> nlinarith [Nat.zero_le k, Nat.zero_le (k ^ 2), Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 4),
    Nat.zero_le (k ^ 5), Nat.zero_le (k ^ 6), Nat.zero_le (k ^ 7)]

theorem weight_components_bounded_size {G : ℕ → ℕ} (hS : TranscendenceBasisAlgSize G) (hG : Good G) (E : IndependentParameterField) (ψ : FunctionField3 g →+* E.K) {s : ℕ}
    (hs : g + M ≤ s) (hw : E.StructuralData s fun o => ψ (thetaGenerator2 g M o)) {x : FunctionField3 g}
    (hx : x ∈ thetaGeneratorField g M) (hxs : AlgOfSize2 s E.y (ψ x)) {D : ℕ} {xs : ℕ → FunctionField3 g}
    (hxd : ∀ d, IsHomogeneousFraction d (xs d) ∧ xs d ∈ thetaGeneratorField g M) (hsum : x = ∑ d ∈ Finset.range D, xs d) :
    (∀ d < D, G^[4] s ≤ d → xs d = 0) ∧ ∀ d < D, AlgOfSize2 (G^[4] s) E.y (ψ (xs d)) := by
  classical
  obtain ⟨⟨-, hSAux, -, -, hSRest, -⟩, -⟩ := hS
  have hs1 : 1 ≤ s := by
    have h := hw.2.1
    rw [Fintype.card_option] at h
    omega
  set L := G s with hL
  have hLBound : (s + 2) ^ (s + 2) ≤ L := hG.2 s
  have h27LeL : 27 ≤ L := by
    have h3 : 27 ≤ (s + 2) ^ 3 := by
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ (s + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    exact h3.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans hLBound)
  have hPowLeIterTwo : (L + 2) ^ (L + 2) ≤ G^[2] s := hG.2 L
  have hIterTwoLtThree : G^[2] s < G^[3] s := Good.lowerTail hG (G^[2] s)
  have hIterThreeLtFour : G^[3] s < G^[4] s := Good.lowerTail hG (G^[3] s)
  have hSqLePow : L * L ≤ (L + 2) ^ (L + 2) := by
    calc L * L ≤ (L + 2) ^ 2 := by nlinarith
      _ ≤ (L + 2) ^ (L + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsL : s ≤ G^[2] s := (Good.lowerTail hG s).le.trans ((Nat.le_mul_self L).trans (hSqLePow.trans hPowLeIterTwo))
  set m0 := L * L with hm0
  have hK : thetaFrameExponent g + g + 2 ≤ L := by
    have hgs : g ≤ s := by omega
    have h1 : g * (g + 1) / 2 ≤ s * (s + 1) := (Nat.div_le_self _ _).trans (Nat.mul_le_mul hgs (by omega))
    have h2 : s * (s + 1) + 3 * s + 5 ≤ (s + 2) ^ (s + 2) := by
      calc s * (s + 1) + 3 * s + 5 ≤ (s + 2) ^ 3 := by ring_nf; nlinarith
        _ ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    unfold thetaFrameExponent
    generalize g * (g + 1) / 2 = q at h1 ⊢
    generalize s * (s + 1) = r at h1 h2
    generalize (s + 2) ^ (s + 2) = e at h2 hLBound
    omega
  have hwt : ∀ o, extendedFrameWeight g M o ≤ L := by
    rintro (_ | _ | _ | _) <;> simp only [extendedFrameWeight, Option.elim, Sum.elim] <;> omega
  set w := thetaGenerator2 g M with hwInv
  set W : Option (ThetaCharacteristic g M ⊕ Frame g M ⊕ (Fin g → ThetaCharacteristic g M)) → E.K := fun o => ψ (w o)
    with hWDef2
  have hPsiMemGen : ψ x ∈ gen W := by
    have hle : thetaGeneratorField g M ≤ (gen W).toSubfield.comap ψ :=
      Subfield.closure_le.mpr (by
        rintro _ ⟨o, rfl⟩
        exact Subfield.mem_comap.mpr (IntermediateField.subset_adjoin ℚ (Set.range W) ⟨o, rfl⟩))
    exact hle hx
  obtain ⟨a, b, ha, hb, hEvalSpec, hab⟩ := hSRest E s _ W (ψ x) hw hxs hPsiMemGen
  have hW : ∀ p : MvPolynomial _ ℤ, aeval W p = ψ (aeval w p) := fun p => aeval_comp_ring_hom9 ψ w p
  have hEvalBNeZero2 : aeval w b ≠ 0 := fun h => hEvalSpec (by rw [hW, h, map_zero])
  have hab' : aeval w b * x = aeval w a := ψ.injective (by rw [map_mul, ← hW, ← hW, hab])
  set lift : Option (ThetaCharacteristic g M ⊕ Frame g M ⊕ (Fin g → ThetaCharacteristic g M)) → Polynomial (FunctionField3 g) :=
    fun o => Polynomial.C (w o) * Polynomial.X ^ extendedFrameWeight g M o with hLiftDef4
  have hlift : ∀ o, lift o ∈ weightCoefficientSubring g := fun o =>
    C_mul_X_pow_mem_subring (generator_hasWeight o)
  have hLiftEval : ∀ (t : FunctionField3 g) (p : MvPolynomial _ ℤ),
      (aeval lift p).eval t = aeval (fun o => w o * t ^ extendedFrameWeight g M o) p := by
    intro t p
    rw [← Polynomial.coe_evalRingHom]
    refine (aeval_comp_ring_hom9 (Polynomial.evalRingHom t) lift p).symm.trans ?_
    refine congrArg (fun f => aeval f p) (funext fun o => ?_)
    simp [hLiftDef4]
  have hEvalOne2 : ∀ p : MvPolynomial _ ℤ, (aeval lift p).eval 1 = aeval w p := fun p => by
    rw [hLiftEval]
    simp only [one_pow, mul_one]
  set coeffPoly : Polynomial (FunctionField3 g) := ∑ d ∈ Finset.range D, Polynomial.C (xs d) * Polynomial.X ^ d with hPolyDef2
  have hPolyMem : coeffPoly ∈ weightCoefficientSubring g := sum_mem fun d _ => C_mul_X_pow_mem_subring (hxd d).1
  have hPolyEvalOne : coeffPoly.eval 1 = x := by simp [coeffPoly, hsum, Polynomial.eval_finsetSum]
  have hPolyMulEq : coeffPoly * aeval lift b = aeval lift a := by
    have h0 := eq_zero_of_eval_one_eq_zero
      (sub_mem (mul_mem hPolyMem (aeval_mem_weightCoefficientSubring hlift b)) (aeval_mem_weightCoefficientSubring hlift a))
      (by rw [Polynomial.eval_sub, Polynomial.eval_mul, hPolyEvalOne, hEvalOne2, hEvalOne2, mul_comm, hab', sub_self])
    exact sub_eq_zero.mp h0
  have hDegLift : ∀ o, (lift o).natDegree ≤ L := fun o => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (hwt o)
  have hDegALe : (aeval lift a).natDegree ≤ m0 := (nat_degree_aeval_le_total_degree_mul hDegLift a).trans (Nat.mul_le_mul_right _ ha.1)
  have hDegBLe : (aeval lift b).natDegree ≤ m0 := (nat_degree_aeval_le_total_degree_mul hDegLift b).trans (Nat.mul_le_mul_right _ hb.1)
  have hB0 : aeval lift b ≠ 0 := fun h => hEvalBNeZero2 (by rw [← hEvalOne2, h, Polynomial.eval_zero])
  have hDegLe11 : coeffPoly.natDegree ≤ m0 := by
    by_cases hX : coeffPoly = 0
    · rw [hX, Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · have h := Polynomial.natDegree_mul hX hB0
      rw [hPolyMulEq] at h
      omega
  have hcoeff : ∀ d < D, coeffPoly.coeff d = xs d := by
    intro d hd
    simp [coeffPoly, Polynomial.finsetSum_coeff, hd]
  have hCoeffZeroAbove : ∀ d, m0 < d → coeffPoly.coeff d = 0 := fun d hd =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨fun d hd hDLt => by rw [← hcoeff d hd]; exact hCoeffZeroAbove d (by omega), fun d hd => ?_⟩
  by_cases hdn : m0 < d
  · rw [← hcoeff d hd, hCoeffZeroAbove d hdn, map_zero]
    refine ⟨X none, X_ne_zero _, bounded_mono185 (by omega) (bounded_X_one2 none), by simp⟩
  push Not at hdn
  have : CharZero (FunctionField3 g) := RingHom.charZero ψ
  set n := m0 + 1 with hn
  set T := m0 + 1 + m0 with hT
  set B := aeval lift b with hB
  set S := (Finset.range T).filter (fun t : ℕ => B.eval (t : FunctionField3 g) ≠ 0) with hSDef
  have hNLeCard : n ≤ S.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.range T)
      (fun t : ℕ => B.eval (t : FunctionField3 g) ≠ 0)
    have h2 : ((Finset.range T).filter (fun t : ℕ => ¬ B.eval (t : FunctionField3 g) ≠ 0)).card ≤ m0 := by
      calc _ ≤ B.roots.toFinset.card :=
            Finset.card_le_card_of_injOn (fun t : ℕ => (t : FunctionField3 g))
              (fun t ht => by
                rw [Finset.mem_coe, Finset.mem_filter, not_not] at ht
                rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hB0, Polynomial.IsRoot.def]
                exact ht.2)
              (fun t _ t' _ h => Nat.cast_injective h)
        _ ≤ Multiset.card B.roots := Multiset.toFinset_card_le _
        _ ≤ B.natDegree := Polynomial.card_roots' _
        _ ≤ m0 := hDegBLe
    rw [Finset.card_range, ← hSDef] at h1
    omega
  obtain ⟨S', hSubS, hCardEq⟩ := Finset.exists_subset_card_eq hNLeCard
  set sampleIndex : Fin n → ℕ := fun i => S'.orderEmbOfFin hCardEq i with htSpec
  have hInjective13 : Function.Injective sampleIndex := (S'.orderEmbOfFin hCardEq).injective
  have hIndexMem : ∀ i, sampleIndex i ∈ S := fun i => hSubS (Finset.orderEmbOfFin_mem S' hCardEq i)
  have hLtT : ∀ i, sampleIndex i < T := fun i => Finset.mem_range.mp (Finset.mem_filter.mp (hIndexMem i)).1
  have hEvalBNeZero : ∀ i, B.eval (sampleIndex i : FunctionField3 g) ≠ 0 := fun i => (Finset.mem_filter.mp (hIndexMem i)).2
  have hEvalLift : ∀ (t : ℕ) (p : MvPolynomial _ ℤ),
      aeval W (aeval (fun o => C ((t : ℤ) ^ extendedFrameWeight g M o) * X o) p) = ψ ((aeval lift p).eval (t : FunctionField3 g)) := by
    intro t p
    rw [aeval_aeval_scaled_vars, hLiftEval, ← aeval_comp_ring_hom9]
    refine congrArg (fun f => aeval f p) (funext fun o => ?_)
    simp [hWDef2, mul_comm]
  have hPowBound : ∀ t < T, ∀ o, ((t : ℤ) ^ extendedFrameWeight g M o).natAbs ≤ 2 ^ (T * L) := by
    intro t ht o
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    calc t ^ extendedFrameWeight g M o ≤ T ^ L :=
          (Nat.pow_le_pow_left ht.le _).trans (Nat.pow_le_pow_right (by omega) (hwt o))
      _ ≤ (2 ^ T) ^ L := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (T * L) := (pow_mul _ _ _).symm
  have hBoundedEval2 : ∀ t < T, ∀ p : MvPolynomial _ ℤ, Bounded2 L p →
      Bounded2 (G^[2] s) (aeval (fun o => C ((t : ℤ) ^ extendedFrameWeight g M o) * X o) p) := by
    intro t ht p hp
    have h1 := bounded_aeval_comp hp _ fun o => bounded_mul51 (bounded_C_of_nat_abs_le5 (hPowBound t ht o)) (bounded_X_one2 o)
    exact bounded_mono185 ((composite_size_le_tower L (by omega)).1.trans hPowLeIterTwo) h1
  have hxt : ∀ i, AlgOfSize2 (G^[3] s) E.y (ψ (coeffPoly.eval (sampleIndex i : FunctionField3 g))) := by
    intro i
    have hq : QuotOfSize2 (G^[2] s) W (ψ (coeffPoly.eval (sampleIndex i : FunctionField3 g))) := by
      refine ⟨_, _, hBoundedEval2 _ (hLtT i) a ha, hBoundedEval2 _ (hLtT i) b hb, ?_, ?_⟩
      · rw [hEvalLift]
        exact (map_ne_zero ψ).mpr (hEvalBNeZero i)
      · rw [hEvalLift, hEvalLift, ← map_mul, ← Polynomial.eval_mul, mul_comm, hPolyMulEq]
    exact (hSAux E (G^[2] s) _).1 W _ (fun l => alg_of_size_mono2 (hw.2.2 l) hsL) hq
  set V : Matrix (Fin n) (Fin n) ℤ := Matrix.vandermonde fun i => (sampleIndex i : ℤ) with hV
  have hDetVNeZero : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr fun i j h => hInjective13 (by exact_mod_cast h)
  have hEntryBound : ∀ i k, |V i k| ≤ 2 ^ (T * n) := by
    intro i k
    rw [hV, Matrix.vandermonde_apply]
    have h : sampleIndex i ^ (k : ℕ) ≤ 2 ^ (T * n) :=
      calc sampleIndex i ^ (k : ℕ) ≤ T ^ n := (Nat.pow_le_pow_left (hLtT i).le _).trans (Nat.pow_le_pow_right (by omega) k.2.le)
        _ ≤ (2 ^ T) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
        _ = 2 ^ (T * n) := (pow_mul _ _ _).symm
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast h
  have hBoundedMatrix : ∀ A : Matrix (Fin n) (Fin n) ℤ, (∀ i k, |A i k| ≤ 2 ^ (T * n)) →
      A.det.natAbs ≤ 2 ^ (n * n + T * n * n) := by
    intro A hA
    have h := Matrix.det_le (abv := AbsoluteValue.abs) hA
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply, Int.abs_eq_natAbs] at h
    have h' : A.det.natAbs ≤ n ! * (2 ^ (T * n)) ^ n := by exact_mod_cast h
    calc A.det.natAbs ≤ n ! * (2 ^ (T * n)) ^ n := h'
      _ ≤ (2 ^ n) ^ n * (2 ^ (T * n)) ^ n :=
          Nat.mul_le_mul_right _ ((Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
      _ = 2 ^ (n * n + T * n * n) := by rw [← pow_mul, ← pow_mul, ← pow_add]
  have hAdjEntryBound : ∀ j i, (V.adjugate j i).natAbs ≤ 2 ^ (n * n + T * n * n) := by
    intro j i
    rw [Matrix.adjugate_apply]
    refine hBoundedMatrix _ fun i' k => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · rw [abs_one]
        exact one_le_pow₀ (by norm_num)
      · rw [abs_zero]
        positivity
    · exact hEntryBound _ _
  set vandermondeK : Matrix (Fin n) (Fin n) E.K := (Int.castRingHom E.K).mapMatrix V with hVK
  set coeffVec : Fin n → E.K := fun k => ψ (coeffPoly.coeff k) with hcSpec
  set evalVec : Fin n → E.K := fun i => ψ (coeffPoly.eval (sampleIndex i : FunctionField3 g)) with hGuardedPhiDef
  have hMulVecEq5 : evalVec = vandermondeK.mulVec coeffVec := by
    funext i
    simp only [hGuardedPhiDef, Matrix.mulVec, dotProduct, hVK, RingHom.mapMatrix_apply, Matrix.map_apply, hV,
      Matrix.vandermonde_apply, hcSpec]
    rw [Polynomial.eval_eq_sum_range' (n := n) (by omega), map_sum, Finset.sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  have hAdjMulVec : vandermondeK.adjugate.mulVec evalVec = vandermondeK.det • coeffVec := by
    rw [hMulVecEq5, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hAdjugateMap : vandermondeK.adjugate = (Int.castRingHom E.K).mapMatrix V.adjugate := (RingHom.map_adjugate _ _).symm
  have hDetCast : vandermondeK.det = (V.det : E.K) := (RingHom.map_det _ _).symm
  set j : Fin n := ⟨d, by omega⟩ with hj
  have hq : QuotOfSize2 (G^[3] s) evalVec (ψ (xs d)) := by
    refine ⟨∑ i : Fin n, C (V.adjugate j i) * X i, C V.det, ?_, ?_, ?_, ?_⟩
    · have h := bounded_finset_sum6 (a := n * n + T * n * n + 1) Finset.univ
        (fun i : Fin n => (C (V.adjugate j i) * X i : MvPolynomial (Fin n) ℤ))
        fun i _ => bounded_mul51 (bounded_C_of_nat_abs_le5 (hAdjEntryBound j i)) (bounded_X_one2 i)
      refine bounded_mono185 ?_ h
      rw [Finset.card_univ, Fintype.card_fin]
      exact (composite_size_le_tower L (by omega)).2.trans (hPowLeIterTwo.trans hIterTwoLtThree.le)
    · refine bounded_mono185 ?_ (bounded_C_of_nat_abs_le5 (hBoundedMatrix V hEntryBound))
      have := (composite_size_le_tower L (by omega)).2
      exact ((Nat.le_add_right _ 1).trans (Nat.le_add_right _ n)).trans (this.trans (hPowLeIterTwo.trans hIterTwoLtThree.le))
    · rw [aeval_C, eq_intCast]
      exact Int.cast_ne_zero.mpr hDetVNeZero
    · have h := congrFun hAdjMulVec j
      rw [hAdjugateMap, hDetCast] at h
      simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, Pi.smul_apply,
        smul_eq_mul, hcSpec, eq_intCast] at h
      rw [aeval_C, map_sum, eq_intCast, ← hcoeff d hd]
      simp only [map_mul, aeval_X, eq_intCast, map_intCast]
      have hJEqD : (j : ℕ) = d := rfl
      rw [hJEqD] at h
      exact h.symm
  exact (hSAux E (G^[3] s) (Fin n)).1 evalVec _ hxt hq

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
