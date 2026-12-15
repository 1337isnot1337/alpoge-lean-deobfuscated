/- Reading edition
Defines analytic germs algebraic over polynomials with coefficients in a subfield, shows
they form a subring closed under derivatives, and relates field derivations to Fréchet
derivatives at algebraically independent points.
-/

import Mathlib

set_option autoImplicit false

noncomputable section
namespace MixedShimura2.AnalyticUniformization.Q
open Filter Topology Polynomial

variable {d : Type}

def CoeffsIn3 (K : Subfield ℂ) (P : MvPolynomial d ℂ) : Prop := ∀ m, P.coeff m ∈ K
def coeffsInSubfield (K : Subfield ℂ) (P : Polynomial (MvPolynomial d ℂ)) : Prop := ∀ n, CoeffsIn3 K (P.coeff n)
def ev (P : Polynomial (MvPolynomial d ℂ)) (w : d → ℂ) (y : ℂ) : ℂ := (P.map (MvPolynomial.eval w)).eval y
def baseError [Fintype d] (K : Subfield ℂ) (a : d → ℂ) (ψ : (d → ℂ) → ℂ) : Prop :=
  AnalyticAt ℂ ψ a ∧ ∃ P, P ≠ 0 ∧ coeffsInSubfield K P ∧ ∀ᶠ w in 𝓝 a, ev P w (ψ w) = 0

variable {K : Subfield ℂ}
def up (d : Type) (K : Subfield ℂ) : MvPolynomial d K →+* MvPolynomial d ℂ := MvPolynomial.map K.subtype

theorem up_injective2 : Function.Injective (up d K) := MvPolynomial.map_injective _ K.subtype.injective

theorem isOver_iff_mem_range {P : MvPolynomial d ℂ} : CoeffsIn3 K P ↔ P ∈ Set.range (up d K) := by
  refine ⟨fun h => ⟨∑ m ∈ P.support, MvPolynomial.monomial m ⟨_, h m⟩, ?_⟩, ?_⟩
  · simp [up, MvPolynomial.map_monomial]
  · rintro ⟨P, rfl⟩ m
    rw [up, MvPolynomial.coeff_map]
    exact (P.coeff m).2

theorem coeffs_in_iff_exists_descent {P : Polynomial (MvPolynomial d ℂ)} : coeffsInSubfield K P ↔ ∃ P₀ : Polynomial (MvPolynomial d K), P₀.map (up d K) = P := by
  rw [← mem_lifts, lifts_iff_coeff_lifts]
  exact forall_congr' fun n => isOver_iff_mem_range

theorem eval_up_eq_aeval2 (w : d → ℂ) (p : MvPolynomial d K) : MvPolynomial.eval w (up d K p) = MvPolynomial.aeval w p := by
  rw [up, MvPolynomial.eval_map]
  rfl

theorem exists_squarefree_part {R : Type} [CommRing R] [IsDomain R] [CharZero R] (P : R[X]) (hP : P ≠ 0) :
    ∃ (Q u v : R[X]) (h : R) (n : ℕ), h ≠ 0 ∧ Q ≠ 0 ∧ 0 < n ∧ P ∣ Q ^ n ∧ u * Q + v * derivative Q = C h := by
  let F := FractionRing R
  have inj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  haveI : CharZero F := charZero_of_injective_algebraMap inj
  have matrix_map_injective := Polynomial.map_injective _ inj
  have cl : ∀ p : F[X], ∃ (b : R) (q : R[X]), b ≠ 0 ∧ q.map (algebraMap R F) = C (algebraMap R F b) * p := fun p => by
    obtain ⟨b, hb, e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) p
    exact ⟨b, _, nonZeroDivisors.ne_zero hb, by rw [e, Algebra.smul_def]; rfl⟩
  obtain ⟨q, n, sq, -, s, hs⟩ := exists_squarefree_dvd_pow_of_ne_zero ((Polynomial.map_ne_zero_iff inj).2 hP)
  obtain ⟨x, y, hxy⟩ := (separable_def' q).1 (PerfectField.separable_iff_squarefree.2 sq)
  obtain ⟨b, Q, hbNeZero, hQ⟩ := cl q
  obtain ⟨c, S, c0, hS⟩ := cl s
  obtain ⟨e, X', e0, hX⟩ := cl x
  obtain ⟨f, Y', hfNeZero, hY⟩ := cl y
  refine ⟨C c * Q, C f * X', C e * Y', e * f * c * b, n + 1, by simp [*], mul_ne_zero (C_ne_zero.2 c0) fun k => ?_,
    n.succ_pos, ⟨S * Q * C (c ^ n * b ^ n), matrix_map_injective ?_⟩, matrix_map_injective ?_⟩
  · rw [k, Polynomial.map_zero] at hQ
    exact mul_ne_zero (C_ne_zero.2 ((map_ne_zero_iff _ inj).2 hbNeZero)) sq.ne_zero hQ.symm
  · simp only [Polynomial.map_pow, Polynomial.map_mul, map_C, hQ, hS, map_mul, map_pow]
    linear_combination (C (algebraMap R F c) ^ (n + 1) * C (algebraMap R F b) ^ (n + 1) * q) * hs
  · simp only [Polynomial.map_add, Polynomial.map_mul, map_C, ← derivative_map, hQ, hX, hY, map_mul, derivative_C_mul]
    linear_combination (C (algebraMap R F e) * C (algebraMap R F f) * C (algebraMap R F c) *
      C (algebraMap R F b)) * hxy

theorem exists_squarefree_companions {ι : Type} [Fintype ι] (P : ι → Polynomial (MvPolynomial d ℂ)) (hP : ∀ j, P j ≠ 0 ∧ coeffsInSubfield K (P j)) :
    ∃ (Q : ι → Polynomial (MvPolynomial d ℂ)) (h : MvPolynomial d ℂ), h ≠ 0 ∧ CoeffsIn3 K h ∧ ∀ j, (Q j).leadingCoeff ∣ h ∧
      coeffsInSubfield K (Q j) ∧ (∃ n, 0 < n ∧ P j ∣ Q j ^ n) ∧
      ∃ u v, coeffsInSubfield K u ∧ coeffsInSubfield K v ∧ u * Q j + v * derivative (Q j) = C h := by
  choose P₀ e using fun j => coeffs_in_iff_exists_descent.1 (hP j).2
  choose Q u v h n h0 hMonic32 n0 coordWeight sp using fun j => exists_squarefree_part (P₀ j) fun k => (hP j).1 (by rw [← e, k, Polynomial.map_zero])
  refine ⟨fun j => (Q j).map (up d K), up d K (∏ j, h j * (Q j).leadingCoeff), (map_ne_zero_iff _ up_injective2).2
    (Finset.prod_ne_zero_iff.2 fun j _ => mul_ne_zero (h0 j) (leadingCoeff_ne_zero.2 (hMonic32 j))),
    isOver_iff_mem_range.2 ⟨_, rfl⟩, fun j => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun j => h j * (Q j).leadingCoeff) (Finset.mem_univ j)
  refine ⟨?_, coeffs_in_iff_exists_descent.2 ⟨_, rfl⟩, ⟨n j, n0 j, ?_⟩, _, _, coeffs_in_iff_exists_descent.2 ⟨C ((Q j).leadingCoeff * c) * u j, rfl⟩,
    coeffs_in_iff_exists_descent.2 ⟨C ((Q j).leadingCoeff * c) * v j, rfl⟩, ?_⟩
  · rw [leadingCoeff_map_of_injective up_injective2, hc]
    exact map_dvd _ ((dvd_mul_left _ _).mul_right _)
  · rw [← e, ← Polynomial.map_pow]
    exact Polynomial.map_dvd _ (coordWeight j)
  · rw [derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, ← map_C, hc, mul_assoc (h j),
      C_mul (a := h j), ← sp j]
    congr 1
    ring

def polyEval (P : Polynomial (MvPolynomial d K)) (w : d → ℂ) (y : ℂ) : ℂ :=
  P.eval₂ (MvPolynomial.aeval w : MvPolynomial d K →ₐ[K] ℂ) y

theorem ev_map_up (P : Polynomial (MvPolynomial d K)) (w : d → ℂ) (y : ℂ) : ev (P.map (up d K)) w y = polyEval P w y := by
  rw [ev, polyEval, Polynomial.map_map, eval_map]
  congr 1
  exact RingHom.ext (eval_up_eq_aeval2 w)

variable [Fintype d] {a : d → ℂ}

def hgZero2 (K : Subfield ℂ) (a : d → ℂ) : MvPolynomial d K →+* Germ (𝓝 a) ℂ :=
  (Germ.coeRingHom _).comp (RingHom.pi fun w => (MvPolynomial.aeval w : MvPolynomial d K →ₐ[K] ℂ))

theorem germ_algebraic_iff_descended {ψ : (d → ℂ) → ℂ} : baseError K a ψ ↔ AnalyticAt ℂ ψ a ∧ ∃ P : Polynomial (MvPolynomial d K), P ≠ 0 ∧
    ∀ᶠ w in 𝓝 a, polyEval P w (ψ w) = 0 := by
  refine and_congr_right fun _ => ⟨fun ⟨P, h0, h1, h2⟩ => ?_, fun ⟨P, h0, h2⟩ =>
    ⟨_, (Polynomial.map_ne_zero_iff up_injective2).2 h0, coeffs_in_iff_exists_descent.2 ⟨P, rfl⟩, by simpa only [ev_map_up] using h2⟩⟩
  obtain ⟨P, rfl⟩ := coeffs_in_iff_exists_descent.1 h1
  exact ⟨P, fun k => h0 (by rw [k, Polynomial.map_zero]), by simpa only [ev_map_up] using h2⟩

theorem germ_algebraic_iff_isAlgebraic {ψ : (d → ℂ) → ℂ} : baseError K a ψ ↔ AnalyticAt ℂ ψ a ∧
    @IsAlgebraic (MvPolynomial d K) _ _ _ (hgZero2 K a).toAlgebra (ψ : Germ (𝓝 a) ℂ) := by
  rw [germ_algebraic_iff_descended]
  refine and_congr_right fun _ => exists_congr fun P => and_congr_right fun _ => ?_
  show _ ↔ P.eval₂ (hgZero2 K a) (Germ.coeRingHom _ ψ) = Germ.coeRingHom (𝓝 a) 0
  rw [hgZero2, ← hom_eval₂]
  refine Iff.trans ?_ Germ.coe_eq.symm
  refine eventually_congr (Eventually.of_forall fun w => Eq.congr_left ?_)
  exact (hom_eval₂ P (RingHom.pi fun w => ((MvPolynomial.aeval w : MvPolynomial d K →ₐ[K] ℂ) : MvPolynomial d K →+* ℂ))
    (Pi.evalRingHom (fun _ => ℂ) w) ψ).symm

theorem analyticAt_aeval2 (p : MvPolynomial d K) (w : d → ℂ) : AnalyticAt ℂ (fun w : d → ℂ => MvPolynomial.aeval w p) w := by
  simp only [← eval_up_eq_aeval2]
  exact AnalyticOnNhd.eval_mvPolynomial _ w trivial

def algebraicGermRing (K : Subfield ℂ) (a : d → ℂ) : Subring ((d → ℂ) → ℂ) where
  carrier := {ψ | baseError K a ψ}
  mul_mem' h k := by
    letI := (hgZero2 K a).toAlgebra
    exact germ_algebraic_iff_isAlgebraic.2 ⟨h.1.mul k.1, (germ_algebraic_iff_isAlgebraic.1 h).2.mul (germ_algebraic_iff_isAlgebraic.1 k).2⟩
  add_mem' h k := by
    letI := (hgZero2 K a).toAlgebra
    exact germ_algebraic_iff_isAlgebraic.2 ⟨h.1.add k.1, (germ_algebraic_iff_isAlgebraic.1 h).2.add (germ_algebraic_iff_isAlgebraic.1 k).2⟩
  neg_mem' h := by
    letI := (hgZero2 K a).toAlgebra
    exact germ_algebraic_iff_isAlgebraic.2 ⟨h.1.neg, (germ_algebraic_iff_isAlgebraic.1 h).2.neg⟩
  one_mem' := by
    letI := (hgZero2 K a).toAlgebra
    exact germ_algebraic_iff_isAlgebraic.2 ⟨analyticAt_const, isAlgebraic_one⟩
  zero_mem' := by
    letI := (hgZero2 K a).toAlgebra
    exact germ_algebraic_iff_isAlgebraic.2 ⟨analyticAt_const, isAlgebraic_zero⟩

theorem poly_mem_algebraic_ring (p : MvPolynomial d K) : (fun w => MvPolynomial.aeval w p) ∈ algebraicGermRing K a := by
  letI := (hgZero2 K a).toAlgebra
  exact germ_algebraic_iff_isAlgebraic.2 ⟨analyticAt_aeval2 p a, isAlgebraic_algebraMap p⟩

theorem mem_of_eventuallyEq {φ ψ : (d → ℂ) → ℂ} (h : φ ∈ algebraicGermRing K a) (e : φ =ᶠ[𝓝 a] ψ) : ψ ∈ algebraicGermRing K a :=
  let ⟨h1, P, h2, h3, h4⟩ := h
  ⟨h1.congr e, P, h2, h3, (h4.and e).mono fun _ k => k.2 ▸ k.1⟩

theorem inv_mem6 {ψ : (d → ℂ) → ℂ} (h : ψ ∈ algebraicGermRing K a) (h0 : ψ a ≠ 0) : (fun w => (ψ w)⁻¹) ∈ algebraicGermRing K a := by
  obtain ⟨h1, P, h2, h3⟩ := germ_algebraic_iff_descended.1 h
  refine germ_algebraic_iff_descended.2 ⟨h1.inv h0, P.reverse, by simpa using h2, ?_⟩
  filter_upwards [h3, h1.continuousAt.eventually_ne h0] with w k1_2 k2
  letI := invertibleOfNonzero k2
  exact (eval₂_reverse_eq_zero_iff _ (ψ w) P).2 k1_2

theorem poly_comp_mem {ψ : (d → ℂ) → ℂ} (h : ψ ∈ algebraicGermRing K a) (P : Polynomial (MvPolynomial d K)) :
    (fun w => polyEval P w (ψ w)) ∈ algebraicGermRing K a := by
  have := sum_mem (S := algebraicGermRing K a) (t := P.support) fun n _ => mul_mem (poly_mem_algebraic_ring (P.coeff n)) (pow_mem h n)
  convert this using 1
  funext w
  simp [polyEval, eval₂_eq_sum, Polynomial.sum]

theorem eventually_zero_of_vanish (ha : AlgebraicIndependent K a) {ψ : (d → ℂ) → ℂ} (h : ψ ∈ algebraicGermRing K a) (h0 : ψ a = 0) :
    ∀ᶠ w in 𝓝 a, ψ w = 0 := by
  obtain ⟨-, P, h2, h3⟩ := germ_algebraic_iff_descended.1 h
  obtain ⟨R, e, hR⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P h2 0
  rw [C_0, sub_zero] at e hR
  have : polyEval R a (ψ a) ≠ 0 := by
    rw [h0, polyEval, eval₂_at_zero]
    exact fun k => hR (X_dvd_iff.2 (ha.eq_zero_of_aeval_eq_zero _ k))
  filter_upwards [h3, (poly_comp_mem h R).1.continuousAt.eventually_ne this] with w k1_2 k2
  rw [e, polyEval, eval₂_mul, eval₂_X_pow] at k1_2
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 k1_2).resolve_right k2)

theorem derivation_aeval_eq_fderiv (p : MvPolynomial d K) (z : d → ℂ) (D : Derivation ℚ ℂ ℂ) (hD : ∀ t ∈ K, D t = 0) :
    D (MvPolynomial.aeval z p) = fderiv ℂ (fun w : d → ℂ => MvPolynomial.aeval w p) z fun i => D (z i) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have : D (algebraMap K ℂ c) = 0 := hD c c.2
    simp [this]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    rw [fderiv_fun_add (analyticAt_aeval2 p z).differentiableAt (analyticAt_aeval2 q z).differentiableAt]
    rfl
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp]
    rw [fderiv_fun_mul (analyticAt_aeval2 p z).differentiableAt (differentiableAt_apply i z), (hasFDerivAt_apply i z).fderiv]
    rfl

theorem partial_deriv_poly_mem [DecidableEq d] (p : MvPolynomial d K) (i : d) :
    (fun z => fderiv ℂ (fun w : d → ℂ => MvPolynomial.aeval w p) z (Pi.single i 1)) ∈ algebraicGermRing K a := by
  induction p using MvPolynomial.induction_on with
  | C c => exact mem_of_eventuallyEq (zero_mem (algebraicGermRing K a)) (Eventually.of_forall fun z => by simp)
  | add p q hp hq =>
    refine mem_of_eventuallyEq (add_mem hp hq) (Eventually.of_forall fun z => ?_)
    simp only [map_add]
    rw [fderiv_fun_add (analyticAt_aeval2 p z).differentiableAt (analyticAt_aeval2 q z).differentiableAt]
    rfl
  | mul_X p j hp =>
    refine mem_of_eventuallyEq (add_mem (poly_mem_algebraic_ring (if j = i then p else 0)) (mul_mem (poly_mem_algebraic_ring (.X j)) hp))
      (Eventually.of_forall fun z => ?_)
    simp only [map_mul, MvPolynomial.aeval_X]
    rw [fderiv_fun_mul (analyticAt_aeval2 p z).differentiableAt (differentiableAt_apply j z), (hasFDerivAt_apply j z).fderiv]
    by_cases h : j = i <;> simp [h]

theorem chain_of_normal (P : Polynomial (MvPolynomial d K)) {ψ : (d → ℂ) → ℂ} {z : d → ℂ} (h : DifferentiableAt ℂ ψ z)
    (t : d → ℂ) : fderiv ℂ (fun w => polyEval P w (ψ w)) z t = polyEval (derivative P) z (ψ z) * fderiv ℂ ψ z t +
      ∑ n ∈ P.support, ψ z ^ n * fderiv ℂ (fun w : d → ℂ => MvPolynomial.aeval w (P.coeff n)) z t := by
  have e : (fun w => polyEval P w (ψ w)) = fun w => ∑ n ∈ P.support, MvPolynomial.aeval w (P.coeff n) * ψ w ^ n := by
    funext w
    simp [polyEval, eval₂_eq_sum, Polynomial.sum]
  rw [e, (HasFDerivAt.fun_sum fun n _ => (analyticAt_aeval2 (P.coeff n) z).differentiableAt.hasFDerivAt.fun_mul
    (h.hasFDerivAt.pow n)).fderiv]
  simp [polyEval, derivative_apply, Polynomial.sum, eval₂_finsetSum, Finset.sum_mul, Finset.sum_add_distrib, mul_assoc]

theorem derivation_aeval5 (P : Polynomial (MvPolynomial d K)) (z : d → ℂ) (y : ℂ) (D : Derivation ℚ ℂ ℂ) :
    D (polyEval P z y) = polyEval (derivative P) z y * D y + ∑ n ∈ P.support, y ^ n * D (MvPolynomial.aeval z (P.coeff n)) := by
  have e : polyEval P z y = ∑ n ∈ P.support, MvPolynomial.aeval z (P.coeff n) * y ^ n := by
    simp [polyEval, eval₂_eq_sum, Polynomial.sum]
  rw [e]
  simp [polyEval, derivative_apply, Polynomial.sum, eval₂_finsetSum, Finset.sum_mul, Finset.sum_add_distrib, mul_assoc]

theorem exists_separable_relation3 (ha : AlgebraicIndependent K a) {ψ : (d → ℂ) → ℂ} (h : ψ ∈ algebraicGermRing K a) :
    ∃ Q : Polynomial (MvPolynomial d K), polyEval (derivative Q) a (ψ a) ≠ 0 ∧ ∀ᶠ w in 𝓝 a, polyEval Q w (ψ w) = 0 := by
  obtain ⟨-, P, h2, h3⟩ := germ_algebraic_iff_descended.1 h
  obtain ⟨Q, u, v, c, n, c0, -, -, ⟨s, hs⟩, e⟩ := exists_squarefree_part P h2
  have k : ∀ᶠ w in 𝓝 a, polyEval Q w (ψ w) = 0 := h3.mono fun w k => by
    have := congrArg (fun R => polyEval R w (ψ w)) hs
    simp only [polyEval, eval₂_mul, eval₂_pow] at this k ⊢
    rw [k, zero_mul] at this
    exact eq_zero_of_pow_eq_zero this
  refine ⟨Q, fun hQZero => c0 (ha.eq_zero_of_aeval_eq_zero _ ?_), k⟩
  have k1_2 := k.self_of_nhds
  have := congrArg (fun R => polyEval R a (ψ a)) e
  simp only [polyEval, eval₂_mul, eval₂_add, eval₂_C] at this hQZero k1_2
  rw [hQZero, k1_2, mul_zero, mul_zero, add_zero] at this
  exact this.symm

theorem partial_deriv_mem [DecidableEq d] (ha : AlgebraicIndependent K a) {ψ : (d → ℂ) → ℂ} (h : ψ ∈ algebraicGermRing K a) (i : d) :
    (fun w => fderiv ℂ ψ w (Pi.single i 1)) ∈ algebraicGermRing K a := by
  obtain ⟨Q, q0, hQ9⟩ := exists_separable_relation3 ha h
  refine mem_of_eventuallyEq (mul_mem (neg_mem (inv_mem6 (poly_comp_mem h (derivative Q)) q0)) (sum_mem (t := Q.support) fun n _ =>
    mul_mem (pow_mem h n) (partial_deriv_poly_mem (Q.coeff n) i))) ?_
  filter_upwards [hQ9.eventually_nhds, h.1.eventually_analyticAt, (poly_comp_mem h _).1.continuousAt.eventually_ne q0]
    with w k1_2 k2 hLower8
  have := chain_of_normal Q k2.differentiableAt (Pi.single i 1)
  rw [(show (fun w => polyEval Q w (ψ w)) =ᶠ[𝓝 w] fun _ => 0 from k1_2).fderiv_eq] at this
  simp only [Pi.mul_apply, Pi.neg_apply, Finset.sum_apply, Pi.pow_apply]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply] at this
  field_simp
  linear_combination this

theorem derivation_eq_fderiv (ha : AlgebraicIndependent K a) {ψ : (d → ℂ) → ℂ} (h : ψ ∈ algebraicGermRing K a) (D : Derivation ℚ ℂ ℂ)
    (hD : ∀ t ∈ K, D t = 0) : D (ψ a) = fderiv ℂ ψ a fun i => D (a i) := by
  obtain ⟨Q, q0, hQ9⟩ := exists_separable_relation3 ha h
  have e1 := chain_of_normal Q h.1.differentiableAt fun i => D (a i)
  have e2 := derivation_aeval5 Q a (ψ a) D
  rw [(show (fun w => polyEval Q w (ψ w)) =ᶠ[𝓝 a] fun _ => 0 from hQ9).fderiv_eq] at e1
  rw [hQ9.self_of_nhds, map_zero] at e2
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, ← derivation_aeval_eq_fderiv _ a D hD] at e1
  exact mul_left_cancel₀ q0 (by linear_combination e1 - e2)

theorem const_mem8 {t : ℂ} (h : t ∈ K) : (fun _ => t) ∈ algebraicGermRing K a := by
  exact mem_of_eventuallyEq (poly_mem_algebraic_ring (MvPolynomial.C (⟨t, h⟩ : K))) (Eventually.of_forall fun z => MvPolynomial.aeval_C _ _)

theorem coord_mem (i : d) : (fun w => w i) ∈ algebraicGermRing K a := by simpa using poly_mem_algebraic_ring (K := K) (a := a) (MvPolynomial.X i)

end MixedShimura2.AnalyticUniformization.Q
