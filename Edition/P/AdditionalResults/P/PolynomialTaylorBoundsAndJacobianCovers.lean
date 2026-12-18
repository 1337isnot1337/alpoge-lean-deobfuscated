/- Reading edition
Derives valuation bounds from univariate Taylor expansions and constructs finitely many
polynomial tuples whose Jacobians avoid suitable prime ideals containing a homogeneous
family without common prime factors.
-/

import P.AdditionalResults.P.PolarizedDynamicalSystemDefinitions
import P.AdditionalResults.H.HomogeneousMapsAndJacobianIteration
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext
open MvPolynomial IntermediateField ArithmeticBackground
noncomputable section

section
variable {k Ω : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω] {n t : ℕ}
omit [CharZero k] in
theorem eval_aeval_polynomial {τ : Type} (g : τ → Polynomial Ω) (t : Ω) (P : MvPolynomial τ k) :
    (aeval g P).eval t = aeval (fun j => (g j).eval t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

omit [CharZero k] in
theorem derivative_aeval_coordinate_shift {τ : Type} [DecidableEq τ] (s : τ → Ω) (i : τ)
    (P : MvPolynomial τ k) :
    Polynomial.derivative
        (aeval (Function.update (fun j => Polynomial.C (s j)) i (Polynomial.X + Polynomial.C (s i))) P) =
      aeval (Function.update (fun j => Polynomial.C (s j)) i (Polynomial.X + Polynomial.C (s i)))
        (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    by_cases hj : j = i
    · subst hj
      simp [hp, Polynomial.derivative_mul]
      ring
    · simp [hp, Polynomial.derivative_mul, pderiv_X_of_ne hj, Function.update_of_ne hj]
      ring

omit [CharZero k] in
theorem iterate_derivative_aeval_shift {τ : Type} [DecidableEq τ] (s : τ → Ω) (i : τ) (m : ℕ)
    (P : MvPolynomial τ k) :
    Polynomial.derivative^[m]
        (aeval (Function.update (fun j => Polynomial.C (s j)) i (Polynomial.X + Polynomial.C (s i))) P) =
      aeval (Function.update (fun j => Polynomial.C (s j)) i (Polynomial.X + Polynomial.C (s i)))
        ((pderiv i)^[m] P) := by
  induction m generalizing P with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivative_aeval_coordinate_shift, ih]

omit [CharZero k] in
theorem eval_aeval_coordinate_shift {τ : Type} [DecidableEq τ] (s : τ → Ω) (i : τ) (t : Ω)
    (P : MvPolynomial τ k) :
    (aeval (Function.update (fun j => Polynomial.C (s j)) i (Polynomial.X + Polynomial.C (s i))) P).eval t =
      aeval (Function.update s i (s i + t)) P := by
  have hUpdateEq : (fun j => (Function.update (fun j => Polynomial.C (s j)) i
      (Polynomial.X + Polynomial.C (s i)) j).eval t) = Function.update s i (s i + t) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp [add_comm]
    · simp [Function.update_of_ne hj]
  rw [eval_aeval_polynomial, hUpdateEq]

omit [CharZero k] in
theorem factorial_mul_shift_coeff_eq_pderiv {τ : Type} [DecidableEq τ] (s : τ → Ω) (i : τ) (m : ℕ)
    (P : MvPolynomial τ k) :
    (m.factorial : Ω) *
        (aeval (Function.update (fun j => Polynomial.C (s j)) i (Polynomial.X + Polynomial.C (s i))) P).coeff m =
      aeval s ((pderiv i)^[m] P) := by
  have hc := Polynomial.coeff_iterate_derivative (k := m)
    (aeval (Function.update (fun j => Polynomial.C (s j)) i (Polynomial.X + Polynomial.C (s i))) P) 0
  rw [zero_add, Nat.descFactorial_self, nsmul_eq_mul, iterate_derivative_aeval_shift,
    Polynomial.coeff_zero_eq_eval_zero, eval_aeval_coordinate_shift, add_zero, Function.update_eq_self] at hc
  exact hc.symm

omit [CharZero k] in
theorem natDegree_aeval_le_totalDegree {τ : Type} (g : τ → Polynomial Ω) (hg : ∀ j, (g j).natDegree ≤ 1)
    (P : MvPolynomial τ k) : (aeval g P).natDegree ≤ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [Polynomial.algebraMap_apply]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  refine le_trans ?_ (le_totalDegree hd)
  refine Finset.sum_le_sum fun j _ => (Polynomial.natDegree_pow_le).trans ?_
  simpa using Nat.mul_le_mul_left (d j) (hg j)

theorem exists_pderiv_valuation_bound_of_root {τ : Type} [DecidableEq τ] (O : ValuationSubring Ω) (hO : Over k O) (β : MvPolynomial τ k) (s : τ → Ω) (i : τ)
    (δ : Ω) (h : aeval (Function.update s i (s i - δ)) β = 0) (h0 : aeval s β ≠ 0) : ∃ a, 0 < a ∧ a ≤ β.totalDegree ∧
      O.valuation (aeval s β) ≤ O.valuation δ ^ a * O.valuation (aeval s ((pderiv i)^[a] β)) := by
  set q := aeval (Function.update (fun j => Polynomial.C (s j)) i (Polynomial.X + Polynomial.C (s i))) β
    with hq
  have hIndexWeightEq : q.natDegree < β.totalDegree + 1 := by
    refine Nat.lt_succ_of_le (natDegree_aeval_le_totalDegree _ (fun j => ?_) β)
    by_cases hj : j = i
    · subst hj
      simp
    · simp [Function.update_of_ne hj]
  have hsum : ∑ m ∈ Finset.range (β.totalDegree + 1), q.coeff m * (-δ) ^ m = 0 := by
    rw [← Polynomial.eval_eq_sum_range' hIndexWeightEq, hq, eval_aeval_coordinate_shift, ← sub_eq_add_neg, h]
  have hcoeff : ∀ m, q.coeff m = ((m.factorial : Ω))⁻¹ * aeval s ((pderiv i)^[m] β) := by
    intro m
    have hNonzero : (m.factorial : Ω) ≠ 0 := by
      rw [← map_natCast (algebraMap k Ω)]
      exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 m.factorial_ne_zero)
    rw [← factorial_mul_shift_coeff_eq_pderiv, inv_mul_cancel_left₀ hNonzero]
  have hunit : ∀ m : ℕ, O.valuation ((m.factorial : Ω))⁻¹ ≤ 1 := by
    intro m
    rw [← map_natCast (algebraMap k Ω), ← map_inv₀]
    exact (O.valuation_le_one_iff _).2 (hO _)
  rw [Finset.sum_range_succ', hcoeff 0] at hsum
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, Function.iterate_zero, id, pow_zero,
    mul_one] at hsum
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have hValNe : O.valuation (aeval s β) ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  have hlt : O.valuation (∑ m ∈ Finset.range β.totalDegree, q.coeff (m + 1) * (-δ) ^ (m + 1)) <
      O.valuation (aeval s β) := by
    refine Valuation.map_sum_lt _ hValNe fun m hm => ?_
    have ha := hcon (m + 1) m.succ_pos (Finset.mem_range.1 hm)
    rw [map_mul, map_pow, Valuation.map_neg, hcoeff, map_mul]
    calc O.valuation ((m + 1).factorial : Ω)⁻¹ * O.valuation (aeval s ((pderiv i)^[m + 1] β)) *
          O.valuation δ ^ (m + 1)
        ≤ 1 * O.valuation (aeval s ((pderiv i)^[m + 1] β)) * O.valuation δ ^ (m + 1) := by
          gcongr
          exact hunit _
      _ = O.valuation δ ^ (m + 1) * O.valuation (aeval s ((pderiv i)^[m + 1] β)) := by
          rw [one_mul, mul_comm]
      _ < O.valuation (aeval s β) := ha
  rw [eq_neg_of_add_eq_zero_right hsum, Valuation.map_neg] at hlt
  exact lt_irrefl _ hlt
omit [CharZero k] in
theorem adjoin_ratios_eq_adjoin_chart {s : Fin (t + 1) → Ω} {j : Fin (t + 1)} (hj : s j ≠ 0) :
    adjoin k (embed2 s) = adjoin k (Set.range fun i : Fin t => s (j.succAbove i) / s j) := by
  apply le_antisymm
  · rw [adjoin_le_iff]
    rintro _ ⟨a, b, rfl⟩
    have mem : ∀ a, s a / s j ∈ adjoin k (Set.range fun i : Fin t => s (j.succAbove i) / s j) := by
      intro a
      rcases Fin.eq_self_or_eq_succAbove j a with rfl | ⟨i, rfl⟩
      · rw [div_self hj]; exact one_mem _
      · exact subset_adjoin _ _ ⟨i, rfl⟩
    by_cases hb : s b = 0
    · rw [hb, div_zero]; exact zero_mem _
    · rw [show s a / s b = (s a / s j) / (s b / s j) by field_simp]
      exact div_mem (mem a) (mem b)
  · rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact subset_adjoin _ _ ⟨_, _, rfl⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
omit [CharZero k] in
theorem algebraicIndependent_of_trdeg_eq_card {y : Fin t → Ω}
    (h : Algebra.trdeg k (adjoin k (Set.range y)) = t) : AlgebraicIndependent k y := by
  set L := adjoin k (Set.range y)
  let x : Fin t → L := fun i => ⟨y i, subset_adjoin k _ ⟨i, rfl⟩⟩
  have htop : adjoin k (Set.range x) = ⊤ := by
    apply IntermediateField.map_injective L.val
    rw [IntermediateField.adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
    rfl
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) L := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, htop, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  have hb : IsTranscendenceBasis k x :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k x (by rw [h, Cardinal.mk_fin])
  exact hb.1.map' (f := L.val) Subtype.val_injective

omit [CharZero k] in
theorem aeval_smul_of_homogeneous10 {A σ : Type} [CommRing A] [Algebra k A] [Fintype σ]
    {G : MvPolynomial σ k} {e : ℕ} (hG : G.IsHomogeneous e) (c : A) (y : σ → A) :
    aeval (c • y) G = c ^ e * aeval y G := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : d.degree = e := by
    rw [Finsupp.degree_eq_weight_one]
    exact hG (mem_support_iff.mp hd)
  rw [← hd', Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  ring

omit [CharZero k] in
theorem aeval_homogeneous_eq_chart_eval {A : Type} [Field A] [Algebra k A]
    {G : MvPolynomial (Fin (t + 1)) k} {e : ℕ} (hG : G.IsHomogeneous e) (z : Fin (t + 1) → A)
    (j : Fin (t + 1)) (hj : z j ≠ 0) :
    aeval z G = z j ^ e * aeval (fun i => z (j.succAbove i) / z j)
      (aeval (Fin.insertNth (α := fun _ => MvPolynomial (Fin t) k) j 1 X) G) := by
  have hz : z = z j • fun i => z i / z j := by
    funext i
    simp [mul_div_cancel₀ _ hj]
  conv_lhs => rw [hz]
  rw [aeval_smul_of_homogeneous10 hG, ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun w => z j ^ e * aeval w G) (funext fun i => ?_)
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨i, rfl⟩
  · simp [div_self hj]
  · simp

theorem aeval_ne_zero_of_full_ratio_trdeg {s : Fin (t + 1) → Ω} (h : translateWitt k (embed2 s) = t) (h0 : s ≠ 0) {G : MvPolynomial (Fin (t + 1)) k} {e : ℕ}
    (hG : G.IsHomogeneous e) (hGNonzero : G ≠ 0) : aeval s G ≠ 0 := by
  obtain ⟨j, hj⟩ : ∃ j, s j ≠ 0 := by
    by_contra! hc
    exact h0 (funext hc)
  have hind : AlgebraicIndependent k fun i : Fin t => s (j.succAbove i) / s j := by
    apply algebraicIndependent_of_trdeg_eq_card
    rw [← adjoin_ratios_eq_adjoin_chart hj]
    exact h
  set Q := aeval (Fin.insertNth (α := fun _ => MvPolynomial (Fin t) k) j 1 X) G with hQDef
  have hQ : Q ≠ 0 := by
    intro hQ
    let K := FractionRing (MvPolynomial (Fin (t + 1)) k)
    have hX : ∀ i, algebraMap (MvPolynomial (Fin (t + 1)) k) K (X i) ≠ 0 := fun i h =>
      X_ne_zero i (IsFractionRing.to_map_eq_zero_iff.mp h)
    have h1 := aeval_homogeneous_eq_chart_eval (A := K) hG
      (fun i => algebraMap (MvPolynomial (Fin (t + 1)) k) K (X i)) j (hX j)
    rw [← hQDef, hQ, map_zero, mul_zero] at h1
    have h2 : aeval (fun i => algebraMap (MvPolynomial (Fin (t + 1)) k) K (X i)) G =
        algebraMap (MvPolynomial (Fin (t + 1)) k) K G := by
      rw [show (fun i => algebraMap (MvPolynomial (Fin (t + 1)) k) K (X i)) =
        fun i => IsScalarTower.toAlgHom k (MvPolynomial (Fin (t + 1)) k) K (X i) from rfl,
        ← comp_aeval, AlgHom.comp_apply, aeval_X_left_apply]
      rfl
    rw [h2] at h1
    exact hGNonzero ((IsFractionRing.to_map_eq_zero_iff).mp h1)
  rw [aeval_homogeneous_eq_chart_eval hG s j hj, ← hQDef]
  refine mul_ne_zero (pow_ne_zero _ hj) fun h' => hQ ?_
  exact (injective_iff_map_eq_zero _).mp hind _ h'
theorem exists_fraction_ring_pderiv (τ : Type) : ∃ D : τ → Derivation k (FractionRing (MvPolynomial τ k)) (FractionRing (MvPolynomial τ k)),
    ∀ i (P : MvPolynomial τ k), D i (algebraMap _ _ P) = algebraMap _ _ (pderiv i P) := by
  have : Algebra.FormallyEtale (MvPolynomial τ k) (FractionRing (MvPolynomial τ k)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (MvPolynomial τ k))
  refine ⟨fun i => (((((Algebra.linearMap (MvPolynomial τ k) (FractionRing (MvPolynomial τ k))).compDer
    (pderiv i)).liftKaehlerDifferential).liftBaseChange (FractionRing (MvPolynomial τ k))).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (MvPolynomial τ k)
      (FractionRing (MvPolynomial τ k))).symm.toLinearMap).compDer
    (KaehlerDifferential.D k (FractionRing (MvPolynomial τ k))), fun i P => ?_⟩
  simp [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
theorem derivation_aeval_eq_sum_pderiv41 {τ : Type} [Fintype τ] (D : Derivation k Ω Ω) (y : τ → Ω) (P : MvPolynomial τ k) :
    D (aeval y P) = ∑ i, aeval y (pderiv i P) * D (y i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have key : ∀ i, aeval y (pderiv i (p * X j)) * D (y i) =
        y j * (aeval y (pderiv i p) * D (y i)) + if i = j then aeval y p * D (y j) else 0 := by
      intro i
      rw [Derivation.leibniz, pderiv_X]
      by_cases h : i = j
      · subst h
        simp
        ring
      · simp [Ne.symm h, h]
        ring
    rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib, ← Finset.mul_sum, ← hp,
      Finset.sum_ite_eq']
    simp [Derivation.leibniz]
    ring
theorem exists_finite_prime_cover2 {R X : Type} [CommRing R] [IsNoetherianRing R] (Φ : X → Ideal R → Prop) (I : Ideal R)
    (h : ∀ p : Ideal R, p.IsPrime → I ≤ p → ∃ x, ∃ j ∉ p, ∀ p' : Ideal R, p'.IsPrime → p ≤ p' → j ∉ p' → Φ x p') :
    ∃ s : Finset X, ∀ p : Ideal R, p.IsPrime → I ≤ p → ∃ x ∈ s, Φ x p := by
  classical
  suffices key : ∀ J : Ideal R, I ≤ J →
      ∃ s : Finset X, ∀ p : Ideal R, p.IsPrime → J ≤ p → ∃ x ∈ s, Φ x p from key I le_rfl
  refine IsNoetherian.induction (R := R) (M := R)
    (P := fun J => I ≤ J → ∃ s : Finset X, ∀ p : Ideal R, p.IsPrime → J ≤ p → ∃ x ∈ s, Φ x p) ?_
  intro (J : Ideal R) ih hIJ
  have hMinPrimes : ∀ p ∈ J.minimalPrimes,
      ∃ t : Finset X, ∀ q : Ideal R, q.IsPrime → p ≤ q → ∃ x ∈ t, Φ x q := by
    intro p hp
    have hpp : p.IsPrime := hp.1.1
    have hJLe : J ≤ p := hp.1.2
    obtain ⟨x, j, hj, hΦ⟩ := h p hpp (hIJ.trans hJLe)
    have hlt : J < p ⊔ Ideal.span {j} := by
      refine lt_of_le_of_ne (hJLe.trans le_sup_left) fun heq => hj (hJLe ?_)
      rw [heq]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self j)
    obtain ⟨t, ht⟩ := ih _ hlt (hIJ.trans hlt.le)
    refine ⟨insert x t, fun q hq hpq => ?_⟩
    by_cases hjMem10 : j ∈ q
    · obtain ⟨y, hy, hyPhi⟩ := ht q hq (sup_le hpq ((Ideal.span_singleton_le_iff_mem q).2 hjMem10))
      exact ⟨y, Finset.mem_insert_of_mem hy, hyPhi⟩
    · exact ⟨x, Finset.mem_insert_self x t, hΦ q hq hpq hjMem10⟩
  choose! t ht using hMinPrimes
  refine ⟨(Ideal.finite_minimalPrimes_of_isNoetherianRing R J).toFinset.biUnion t, fun q hq hJLeQ => ?_⟩
  obtain ⟨p, hp, hpq⟩ := Ideal.exists_minimalPrimes_le (J := q) hJLeQ
  obtain ⟨x, hx, hPhi⟩ := ht p hp q hq hpq
  exact ⟨x, Finset.mem_biUnion.2 ⟨p, (Set.Finite.mem_toFinset _).2 hp, hx⟩, hPhi⟩
theorem exists_polynomial_clear_denominators {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (p : Polynomial K) :
    ∃ d : R, d ≠ 0 ∧ ∃ q : Polynomial R,
      q.map (algebraMap R K) = Polynomial.C (algebraMap R K d) * p := by
  obtain ⟨b, hb, hq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) p
  refine ⟨b, nonZeroDivisors.ne_zero hb, IsLocalization.integerNormalization (nonZeroDivisors R) p, ?_⟩
  rw [hq, ← IsScalarTower.algebraMap_smul K b p, Polynomial.smul_eq_C_mul]

theorem primitive_of_prime_natDegree_ne_zero {R : Type*} [CommRing R] [IsDomain R] {F : Polynomial R}
    (hF : Prime F) (hd : F.natDegree ≠ 0) : F.IsPrimitive := by
  rintro r ⟨q, hq⟩
  have hr : r ≠ 0 := by
    rintro rfl
    exact hF.ne_zero (by simpa using hq)
  rcases hF.dvd_or_dvd (show F ∣ Polynomial.C r * q from hq ▸ dvd_rfl) with h | ⟨s, hs⟩
  · have := Polynomial.natDegree_le_of_dvd h (Polynomial.C_ne_zero.2 hr)
    rw [Polynomial.natDegree_C] at this
    omega
  · have h1 : F * (Polynomial.C r * s) = F * 1 := by
      rw [mul_one]
      calc F * (Polynomial.C r * s) = Polynomial.C r * (F * s) := by ring
        _ = F := by rw [← hs, ← hq]
    have h2 := mul_left_cancel₀ hF.ne_zero h1
    exact Polynomial.isUnit_C.1 (isUnit_of_dvd_one ⟨s, h2.symm⟩)

theorem exists_nonzero_constant_combination {R : Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R]
    {F G : Polynomial R} (hF : Prime F) (hG : ¬F ∣ G) :
    ∃ (A B : Polynomial R) (d : R), d ≠ 0 ∧ A * F + B * G = Polynomial.C d := by
  by_cases h0 : F.natDegree = 0
  · refine ⟨1, 0, F.coeff 0, fun hc => hF.ne_zero ?_, ?_⟩
    · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
    · rw [one_mul, zero_mul, add_zero]
      exact Polynomial.eq_C_of_natDegree_eq_zero h0
  set K := FractionRing R
  have hprim := primitive_of_prime_natDegree_ne_zero hF h0
  have hirr : Irreducible (F.map (algebraMap R K)) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map).1 hF.irreducible
  have hnd : ¬F.map (algebraMap R K) ∣ G.map (algebraMap R K) := fun h =>
    hG (hprim.dvd_of_fraction_map_dvd_fraction_map h)
  obtain ⟨u, v, huv⟩ := (hirr.coprime_iff_not_dvd).2 hnd
  obtain ⟨d₁, hd₁, U, hU⟩ := exists_polynomial_clear_denominators (R := R) (K := K) u
  obtain ⟨d₂, hd₂, V, hV⟩ := exists_polynomial_clear_denominators (R := R) (K := K) v
  refine ⟨Polynomial.C d₂ * U, Polynomial.C d₁ * V, d₁ * d₂, mul_ne_zero hd₁ hd₂, ?_⟩
  apply Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hU, hV, map_mul]
  linear_combination (Polynomial.C (algebraMap R K d₁) * Polynomial.C (algebraMap R K d₂)) * huv

theorem rename_optionEquivLeft_symm_C {S τ : Type*} [CommSemiring S] [DecidableEq τ]
    (i : τ) (d : MvPolynomial {j // j ≠ i} S) :
    rename (Equiv.optionSubtypeNe i) ((optionEquivLeft S {j // j ≠ i}).symm (Polynomial.C d)) =
      rename Subtype.val d := by
  induction d using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp [hp]

theorem pderiv_rename_excluding_self {S τ : Type*} [CommSemiring S] (i : τ)
    (d : MvPolynomial {j // j ≠ i} S) :
    pderiv i (rename Subtype.val d) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun hi => ?_
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (vars_rename _ d hi)
  exact j.2 hj

theorem exists_nonzero_combination_pderiv_zero {τ : Type} [Finite τ] {f g : MvPolynomial τ k} (hf : Prime f) (h : ¬ f ∣ g) (i : τ) :
    ∃ a b, a * f + b * g ≠ 0 ∧ pderiv i (a * f + b * g) = 0 := by
  classical
  let e : MvPolynomial τ k ≃ₐ[k] Polynomial (MvPolynomial {j // j ≠ i} k) :=
    (renameEquiv k (Equiv.optionSubtypeNe i).symm).trans (optionEquivLeft k {j // j ≠ i})
  have hF : Prime (e f) := (MulEquiv.prime_iff e).2 hf
  have hG : ¬e f ∣ e g := by rwa [map_dvd_iff]
  obtain ⟨A, B, d, hd, hAB⟩ := exists_nonzero_constant_combination hF hG
  have hsum : e.symm A * f + e.symm B * g = rename Subtype.val d := by
    rw [← rename_optionEquivLeft_symm_C i d, ← hAB]
    apply e.injective
    simp only [map_add, map_mul, AlgEquiv.apply_symm_apply]
    simp [e, AlgEquiv.trans_apply, renameEquiv_apply, rename_rename]
  refine ⟨e.symm A, e.symm B, ?_, ?_⟩
  · rw [hsum]
    exact (map_ne_zero_iff _ (rename_injective _ Subtype.val_injective)).2 hd
  · rw [hsum]
    exact pderiv_rename_excluding_self i d
omit [CharZero k] in
theorem pderiv_comm6 {σ : Type} (i l : σ) (g : MvPolynomial σ k) :
    pderiv i (pderiv l g) = pderiv l (pderiv i g) := by
  classical
  have hc : ⁅(pderiv i : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)),
      (pderiv l : Derivation k (MvPolynomial σ k) (MvPolynomial σ k))⁆ = 0 := by
    refine derivation_ext fun m => ?_
    rw [Derivation.commutator_apply, Derivation.zero_apply, pderiv_X, pderiv_X]
    simp only [Pi.single_apply]
    split_ifs <;> simp
  have := congrArg (fun D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k) => D g) hc
  simpa [Derivation.commutator_apply, sub_eq_zero] using this

omit [CharZero k] in
theorem pderiv_homogeneousComponent_eq_zero {σ : Type} {i : σ} {Q : MvPolynomial σ k}
    (hQ : pderiv i Q = 0) (n : ℕ) : pderiv i (homogeneousComponent n Q) = 0 := by
  ext m
  rw [coeff_pderiv, coeff_homogeneousComponent]
  split_ifs
  · rw [← coeff_pderiv, hQ]
  · simp

omit [CharZero k] in
theorem isUnit_of_ne_zero_totalDegree_zero2 {σ : Type} {c : MvPolynomial σ k} (hc : c ≠ 0)
    (h : c.totalDegree = 0) : IsUnit c := by
  rw [totalDegree_eq_zero_iff_eq_C] at h
  rw [h]
  exact (isUnit_iff_ne_zero.2 fun h' => hc (by rw [h, h', C_0])).map C

theorem exists_min_degree_pderiv_not_mem (S : MvPolynomial (Fin (t + 1)) k → Prop)
    (hS : ∀ l g, S g → S (pderiv l g)) (p : Ideal (MvPolynomial (Fin (t + 1)) k)) (hp : p.IsPrime)
    (h0 : X 0 ∉ p) (hex : ∃ g ∈ p, S g ∧ g ≠ 0 ∧ ∃ m, g.IsHomogeneous m) :
    ∃ g ∈ p, ∃ d, S g ∧ g ≠ 0 ∧ g.IsHomogeneous d ∧
      (∀ g' ∈ p, S g' → g' ≠ 0 → ∀ e, g'.IsHomogeneous e → d ≤ e) ∧
      ∃ l : Fin t, pderiv l.succ g ∉ p := by
  classical
  have hex' : ∃ d, ∃ g ∈ p, S g ∧ g ≠ 0 ∧ g.IsHomogeneous d := by
    obtain ⟨g, hg, hgHom, hg0, m, hm⟩ := hex
    exact ⟨m, g, hg, hgHom, hg0, hm⟩
  obtain ⟨g, hg, hgHom, hg0, hd⟩ := Nat.find_spec hex'
  have hBelowFind : ∀ g' ∈ p, S g' → g' ≠ 0 → ∀ e, g'.IsHomogeneous e → Nat.find hex' ≤ e :=
    fun g' hg' hS' hgProp e he => Nat.find_min' hex' ⟨g', hg', hS', hgProp, he⟩
  refine ⟨g, hg, Nat.find hex', hgHom, hg0, hd, hBelowFind, ?_⟩
  by_contra imported_bound_spec
  simp only [not_exists, not_not] at imported_bound_spec
  have hEuler := hd.sum_X_mul_pderiv
  rw [Fin.sum_univ_succ, nsmul_eq_mul] at hEuler
  have hX : X 0 * pderiv 0 g ∈ p := by
    have h1 : X 0 * pderiv 0 g =
        (Nat.find hex' : MvPolynomial (Fin (t + 1)) k) * g - ∑ l : Fin t, X l.succ * pderiv l.succ g := by
      rw [← hEuler]; ring
    rw [h1]
    exact p.sub_mem (p.mul_mem_left _ hg) (p.sum_mem fun l _ => p.mul_mem_left _ (imported_bound_spec l))
  have hPderivMem : ∀ l, pderiv l g ∈ p := fun l =>
    Fin.cases ((hp.mem_or_mem hX).resolve_left h0) (fun l => imported_bound_spec l) l
  have hDPos14 : Nat.find hex' ≠ 0 := by
    intro hDPos14
    rw [hDPos14, ← totalDegree_zero_iff_isHomogeneous] at hd
    exact hp.ne_top (Ideal.eq_top_of_isUnit_mem _ hg (isUnit_of_ne_zero_totalDegree_zero2 hg0 hd))
  have hz : ∀ l, pderiv l g = 0 := fun l => by
    by_contra hNonzero
    have := hBelowFind _ (hPderivMem l) (hS l g hgHom) hNonzero _ hd.pderiv
    omega
  simp only [hz, mul_zero, Finset.sum_const_zero, add_zero] at hEuler
  exact hg0 ((mul_eq_zero.1 hEuler.symm).resolve_left (by exact_mod_cast hDPos14))

omit [CharZero k] in
theorem prime_of_min_homogeneous_degree (p : Ideal (MvPolynomial (Fin (t + 1)) k)) (hp : p.IsPrime)
    {f : MvPolynomial (Fin (t + 1)) k} {d : ℕ} (hf : f ∈ p) (hFormNe : f ≠ 0) (hd : f.IsHomogeneous d)
    (hBelowFind : ∀ g ∈ p, g ≠ 0 → ∀ e, g.IsHomogeneous e → d ≤ e) : Prime f := by
  refine Irreducible.prime (irreducible_iff.2
    ⟨fun hu => hp.ne_top (Ideal.eq_top_of_isUnit_mem _ hf hu), fun a b hab => ?_⟩)
  have hF := (CoordDual.of_homogeneous_ne_zero hd hFormNe).1
  have ha := CoordDual.of_dvd3 hF ⟨b, hab⟩
  have hb := CoordDual.of_dvd3 hF ⟨a, by rw [hab, mul_comm]⟩
  have hIndexWeightEq : d = a.totalDegree + b.totalDegree :=
    hd.inj_right (hab ▸ ha.2.mul hb.2) hFormNe
  rcases hp.mem_or_mem (hab ▸ hf) with h | h
  · have := hBelowFind a h ha.1 _ ha.2
    exact Or.inr (isUnit_of_ne_zero_totalDegree_zero2 hb.1 (by omega))
  · have := hBelowFind b h hb.1 _ hb.2
    exact Or.inl (isUnit_of_ne_zero_totalDegree_zero2 ha.1 (by omega))

theorem exists_triangular_pderivs_mod_prime (A : Set (MvPolynomial (Fin (t + 1)) k)) (h1 : ∀ P ∈ A, ∃ m, P.IsHomogeneous m)
    (h2 : ∀ β, Prime β → ∃ P ∈ A, ¬ β ∣ P) (p : Ideal (MvPolynomial (Fin (t + 1)) k)) (hp : p.IsPrime) (hA : A ⊆ p)
    (h0 : X 0 ∉ p) : ∃ (i j : Fin t) (f h : MvPolynomial (Fin (t + 1)) k), i ≠ j ∧ f ∈ p ∧ h ∈ p ∧ pderiv i.succ f ∉ p ∧
      pderiv j.succ h ∉ p ∧ pderiv i.succ h = 0 := by
  classical
  obtain ⟨P, hPRel, hNotDvd2⟩ := h2 (X 0) X_prime
  have hP0 : P ≠ 0 := fun h => hNotDvd2 (h ▸ dvd_zero _)
  obtain ⟨f, hf, d, -, hFormNe, hfd, hBelowFind, i, hi⟩ := exists_min_degree_pderiv_not_mem (fun _ => True)
    (fun _ _ _ => trivial) p hp h0 ⟨P, hA hPRel, trivial, hP0, h1 P hPRel⟩
  have hfp : Prime f :=
    prime_of_min_homogeneous_degree p hp hf hFormNe hfd fun g hg hg0 e he => hBelowFind g hg trivial hg0 e he
  obtain ⟨P', hPolySpec3, hNotDvd⟩ := h2 f hfp
  have hPNe : P' ≠ 0 := fun h => hNotDvd (h ▸ dvd_zero _)
  obtain ⟨a, b, hab2, hQ⟩ := exists_nonzero_combination_pderiv_zero hfp hNotDvd i.succ
  obtain ⟨n, hn⟩ : ∃ n, homogeneousComponent n (a * f + b * P') ≠ 0 := by
    by_contra imported_bound_spec
    simp only [not_exists, not_not] at imported_bound_spec
    refine hab2 ?_
    rw [← sum_homogeneousComponent (a * f + b * P')]
    exact Finset.sum_eq_zero fun n _ => imported_bound_spec n
  have hcomp : ∀ {F : MvPolynomial (Fin (t + 1)) k} (G : MvPolynomial (Fin (t + 1)) k), CoordDual F → F ∈ p →
      homogeneousComponent n (G * F) ∈ p := fun G hF hGMem => by
    obtain ⟨c, hc⟩ := CoordDual.dvd_homogeneous_component hF (dvd_mul_left _ G) n
    rw [hc]
    exact p.mul_mem_right _ hGMem
  obtain ⟨m', hm'⟩ := h1 P' hPolySpec3
  have hnp : homogeneousComponent n (a * f + b * P') ∈ p := by
    rw [map_add]
    exact p.add_mem (hcomp a (CoordDual.of_homogeneous_ne_zero hfd hFormNe).1 hf)
      (hcomp b (CoordDual.of_homogeneous_ne_zero hm' hPNe).1 (hA hPolySpec3))
  obtain ⟨g, hg, -, hgHom, -, -, -, j, hj⟩ := exists_min_degree_pderiv_not_mem (fun g => pderiv i.succ g = 0)
    (fun l g hg => by rw [pderiv_comm6, hg, map_zero]) p hp h0
    ⟨_, hnp, pderiv_homogeneousComponent_eq_zero hQ n, hn, n, homogeneousComponent_isHomogeneous n _⟩
  have hij : i ≠ j := by
    rintro rfl
    exact hj (hgHom ▸ p.zero_mem)
  exact ⟨i, j, f, g, hij, hf, hg, hi, hj, hgHom⟩
def chartJacobian (f : Fin t → MvPolynomial (Fin (t + 1)) k) : MvPolynomial (Fin (t + 1)) k :=
  (Matrix.of fun (a i : Fin t) => pderiv a.succ (f i)).det
theorem det_one_updateCol {n R : Type} [Fintype n] [DecidableEq n] [CommRing R] (j : n)
    (v : n → R) : ((1 : Matrix n n R).updateCol j v).det = v j := by
  have h := Matrix.det_updateCol_sum (1 : Matrix n n R) j v
  have hSumOne : (fun k => ∑ i, v i • (1 : Matrix n n R) k i) = v := by
    ext k
    simp [Matrix.one_apply]
  rw [hSumOne] at h
  simpa using h

theorem det_one_updateCol_twice_of_zero {n R : Type} [Fintype n] [DecidableEq n] [CommRing R]
    {i j : n} (hij : i ≠ j) (v w : n → R) (hw : w i = 0) :
    (((1 : Matrix n n R).updateCol i v).updateCol j w).det = v i * w j := by
  have hmul : ((1 : Matrix n n R).updateCol i v).updateCol j w =
      (1 : Matrix n n R).updateCol i v * (1 : Matrix n n R).updateCol j w := by
    ext a c
    by_cases hc : c = j
    · subst hc
      simp only [Matrix.mul_apply, Matrix.updateCol_apply, Matrix.one_apply, ite_true, ite_mul, one_mul,
        zero_mul]
      rw [Finset.sum_eq_single a]
      · by_cases ha : a = i
        · subst ha
          simp [hw]
        · simp [ha]
      · intro b _ hb
        by_cases hbEq7 : b = i
        · subst hbEq7
          simp [hw]
        · simp [hbEq7, Ne.symm hb]
      · simp
    · simp [Matrix.mul_apply, Matrix.updateCol_apply, Matrix.one_apply, hc]
  rw [hmul, Matrix.det_mul, det_one_updateCol, det_one_updateCol]

omit [CharZero k] in
theorem pderiv_matrix_update_eq_updateCol (i : Fin t) (g : Fin t → MvPolynomial (Fin (t + 1)) k)
    (f : MvPolynomial (Fin (t + 1)) k) :
    Matrix.of (fun (a c : Fin t) => pderiv a.succ (Function.update g i f c)) =
      (Matrix.of fun (a c : Fin t) => pderiv a.succ (g c)).updateCol i (fun a => pderiv a.succ f) := by
  ext a c
  by_cases hc : c = i
  · subst hc
    simp
  · simp [Function.update_of_ne hc, Matrix.updateCol_ne hc]

omit [CharZero k] in
theorem pderiv_matrix_succ_vars_eq_one :
    Matrix.of (fun (a c : Fin t) => pderiv a.succ ((X c.succ : MvPolynomial (Fin (t + 1)) k))) = 1 := by
  ext a c
  simp [pderiv_X, Pi.single_apply, Matrix.one_apply, eq_comm]

theorem chartJacobian_update_vars (i j : Fin t) (f h : MvPolynomial (Fin (t + 1)) k) :
    chartJacobian (Function.update (fun a => X a.succ) i f) = pderiv i.succ f ∧ (i ≠ j → pderiv i.succ h = 0 →
      chartJacobian (Function.update (Function.update (fun a => X a.succ) i f) j h) = pderiv i.succ f * pderiv j.succ h) := by
  refine ⟨?_, fun hij hh => ?_⟩
  · rw [chartJacobian, pderiv_matrix_update_eq_updateCol, pderiv_matrix_succ_vars_eq_one, det_one_updateCol]
  · rw [chartJacobian, pderiv_matrix_update_eq_updateCol, pderiv_matrix_update_eq_updateCol, pderiv_matrix_succ_vars_eq_one,
      det_one_updateCol_twice_of_zero hij _ _ hh]
theorem exists_finite_jacobian_cover (A : Set (MvPolynomial (Fin (t + 1)) k)) (h1 : ∀ P ∈ A, ∃ m, P.IsHomogeneous m)
    (h2 : ∀ β, Prime β → ∃ P ∈ A, ¬ β ∣ P) : ∃ s : Finset (Fin t → MvPolynomial (Fin (t + 1)) k),
      ∀ p : Ideal (MvPolynomial (Fin (t + 1)) k), p.IsPrime → A ⊆ p → X 0 - 1 ∈ p →
        ∃ f ∈ s, chartJacobian f ∉ p ∧ ∃ i j, i ≠ j ∧ f i ∈ p ∧ f j ∈ p := by
  obtain ⟨s, hs⟩ := exists_finite_prime_cover2 (R := MvPolynomial (Fin (t + 1)) k)
    (fun (f : Fin t → MvPolynomial (Fin (t + 1)) k) p => chartJacobian f ∉ p ∧ ∃ i j, i ≠ j ∧ f i ∈ p ∧ f j ∈ p)
    (Ideal.span (insert (X 0 - 1) A)) (by
      intro p hp hI
      have hsub : insert (X 0 - 1) A ⊆ (p : Set _) := (Ideal.span_le).1 hI
      have hX1 : X 0 - 1 ∈ p := hsub (Set.mem_insert _ _)
      have hA : A ⊆ p := fun P hP => hsub (Set.mem_insert_of_mem _ hP)
      have hX0NotMem : X 0 ∉ p := by
        intro hX
        apply hp.ne_top
        rw [Ideal.eq_top_iff_one]
        have := p.sub_mem hX hX1
        simpa using this
      obtain ⟨i, j, f, h, hij, hf, hh, hfi, hfj, hhi⟩ := exists_triangular_pderivs_mod_prime A h1 h2 p hp hA hX0NotMem
      let g := Function.update (Function.update (fun a => (X a.succ : MvPolynomial (Fin (t + 1)) k)) i f) j h
      have hgi : g i = f := by
        simp only [g, Function.update_of_ne hij, Function.update_self]
      have hgj : g j = h := by simp only [g, Function.update_self]
      have hPderivProd : chartJacobian g = pderiv i.succ f * pderiv j.succ h := (chartJacobian_update_vars i j f h).2 hij hhi
      refine ⟨g, chartJacobian g, ?_, ?_⟩
      · rw [hPderivProd]
        exact fun hm => (hp.mem_or_mem hm).elim hfi hfj
      · intro p' _ hpp' hj'
        exact ⟨hj', i, j, hij, hgi ▸ hpp' hf, hgj ▸ hpp' hh⟩)
  refine ⟨s, fun p hp hA hX1 => hs p hp ?_⟩
  rw [Ideal.span_le]
  exact Set.insert_subset hX1 hA
end

end
end BoundContext
