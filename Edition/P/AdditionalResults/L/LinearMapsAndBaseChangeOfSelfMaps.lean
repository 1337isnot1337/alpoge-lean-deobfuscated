/- Reading edition
Develops invertible linear self-maps of the projective line, scalar normalization of
matrices sending three points, and base change of homogeneous self-maps compatible with
composition and Jacobian determinants.
-/

import P.AdditionalResults.R.RationalCurveParametrization
import P.AdditionalResults.T.TranscendenceClosureAndGaloisConjugation
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConditions.LocalDivisibility2
open MvPolynomial IntermediateField ArithmeticBackground Matrix SupplementaryConditions.TraceForms SupplementaryConditions.W
open BoundContext (embed2 translateWitt defectIdeal)
open SupplementaryConditions.ThetaHeights (Support2 IsRelAlgClosed2 ConjugateDefinedOver Lift SpecializationProperty LiftDescentStatement IterateDescentStatement)
noncomputable section
variable {κ Ω W : Type} [Field κ] [Field Ω] [Field W] {N : ℕ}

theorem exists_eq_smul_of_mul_sub_mul_eq_zero {u v : Fin 2 → Ω} (hu : u ≠ 0) (h : v 0 * u 1 - v 1 * u 0 = 0) : ∃ ν : Ω, v = ν • u := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hu
  refine ⟨v k / u k, _root_.funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hk]
  clear hk
  revert k i
  exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, (sub_eq_zero.1 h).symm⟩, Fin.forall_fin_two.2 ⟨sub_eq_zero.1 h, rfl⟩⟩

theorem eval_map_comp4 {σ : Type} (e : Ω →+* W) (y : σ → Ω) (A : MvPolynomial σ Ω) : eval (e ∘ y) (map e A) = e (eval y A) :=
  (map_eval e y A).symm

def ratio_scalar_descends (M : Matrix (Fin 2) (Fin 2) Ω) (h : M.det ≠ 0) : HomogeneousSelfMap Ω 1 where
  F i := ∑ j, C (M i j) * X j
  d := 1
  d_pos := one_pos
  hom _ := .sum _ _ _ fun j _ => (isHomogeneous_X _ j).C_mul _
  hSolutions y e := eq_zero_of_mulVec_eq_zero h (_root_.funext fun i => by simpa [mulVec, dotProduct] using e i)
theorem map_eq_mulVec [Algebra Ω W] {M : Matrix (Fin 2) (Fin 2) Ω} (h : M.det ≠ 0) (t : Fin 2 → W) :
    (ratio_scalar_descends M h).map_mem2 t = M.map (algebraMap Ω W) *ᵥ t := _root_.funext fun i => by simp [ratio_scalar_descends, HomogeneousSelfMap.map_mem2, mulVec, dotProduct]
theorem linearMap_apply_self {M : Matrix (Fin 2) (Fin 2) Ω} (h : M.det ≠ 0) (t : Fin 2 → Ω) : (ratio_scalar_descends M h).map_mem2 t = M *ᵥ t := map_eq_mulVec h t
theorem eval_pull (f : HomogeneousSelfMap Ω N) (y : Fin (N + 1) → Ω) (A : ArithmeticCompatibleForms Ω N) : eval y (f.pull A) = eval (f.map_mem2 y) A := f.aeval_pull y A

def crossDetMatrix {R : Type} [CommRing R] (a b c : Fin 2 → R) : Matrix (Fin 2) (Fin 2) R :=
  !![b 1 * (a 0 * c 1 - a 1 * c 0), -b 0 * (a 0 * c 1 - a 1 * c 0);
    -a 1 * (c 0 * b 1 - c 1 * b 0), a 0 * (c 0 * b 1 - c 1 * b 0)]
theorem crossDetMatrix_map (e : Ω →+* W) (a b c : Fin 2 → Ω) : (crossDetMatrix a b c).map e = crossDetMatrix (e ∘ a) (e ∘ b) (e ∘ c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossDetMatrix]
theorem exists_normalizing_scalar4 {M : Matrix (Fin 2) (Fin 2) W} (hM : M.det ≠ 0) {a b c : Fin 2 → W} {α β γ : W}
    (h1 : M *ᵥ ![1, 0] = α • a) (h2 : M *ᵥ ![0, 1] = β • b) (h3 : M *ᵥ ![1, 1] = γ • c) : ∃ ν : W, ν • (crossDetMatrix a b c * M) = 1 := by
  have a0 : M 0 0 = α * a 0 := by simpa [mulVec, dotProduct] using congrFun h1 0
  have a1 : M 1 0 = α * a 1 := by simpa [mulVec, dotProduct] using congrFun h1 1
  have hM01 : M 0 1 = β * b 0 := by simpa [mulVec, dotProduct] using congrFun h2 0
  have b1 : M 1 1 = β * b 1 := by simpa [mulVec, dotProduct] using congrFun h2 1
  have c0 : M 0 0 + M 0 1 = γ * c 0 := by simpa [mulVec, dotProduct] using congrFun h3 0
  have c1 : M 1 0 + M 1 1 = γ * c 1 := by simpa [mulVec, dotProduct] using congrFun h3 1
  have D : M.det = α * β * (a 0 * b 1 - a 1 * b 0) := by rw [det_fin_two, a0, a1, hM01, b1]; ring
  have k : γ • (crossDetMatrix a b c * M) = (M.det * (a 0 * b 1 - a 1 * b 0)) • (1 : Matrix (Fin 2) (Fin 2) W) := by
    rw [a0, hM01] at c0
    rw [a1, b1] at c1
    rw [D, eta_fin_two M, a0, a1, hM01, b1, crossDetMatrix, mul_fin_two, one_fin_two]
    refine Matrix.ext (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩) <;>
      simp only [Matrix.smul_apply, smul_eq_mul, of_apply, cons_val_zero, cons_val_one, cons_val_fin_one]
    · linear_combination α * (a 0 * b 1 - a 1 * b 0) * (a 1 * c0 - a 0 * c1)
    · ring
    · ring
    · linear_combination β * (a 0 * b 1 - a 1 * b 0) * (b 0 * c1 - b 1 * c0)
  exact ⟨_, by rw [mul_smul, k, inv_smul_smul₀ (mul_ne_zero hM (right_ne_zero_of_mul (D ▸ hM)))]⟩

variable [IsAlgClosed Ω]

def baseChangeSelfMap (e : Ω →+* W) (f : HomogeneousSelfMap Ω N) : HomogeneousSelfMap W N := letI := e.toAlgebra; baseChange11 W f
theorem baseChange_F (e : Ω →+* W) (f : HomogeneousSelfMap Ω N) (i) : (baseChangeSelfMap e f).F i = map e (f.F i) := rfl
theorem baseChange_algebraMap_apply [Algebra Ω W] (f : HomogeneousSelfMap Ω N) (y : Fin (N + 1) → W) : (baseChangeSelfMap (algebraMap Ω W) f).map_mem2 y = f.map_mem2 y :=
  _root_.funext fun i => aeval_map_algebraMap W y (f.F i)
theorem baseChange_jacobian (e : Ω →+* W) (f : HomogeneousSelfMap Ω N) : (baseChangeSelfMap e f).base_scale_input = map e f.base_scale_input := by
  rw [HomogeneousSelfMap.base_scale_input, HomogeneousSelfMap.base_scale_input, RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => pderiv_map (f := f.F i))
theorem baseChange_comp (e : Ω →+* W) (f g : HomogeneousSelfMap Ω N) : baseChangeSelfMap e (f.comp2 g) = (baseChangeSelfMap e f).comp2 (baseChangeSelfMap e g) :=
  HomogeneousSelfMap.ext3 (_root_.funext fun _ => map_bind₁ _ _ _) rfl
theorem comp_baseChange (e : Ω →+* W) (φ : ℕ → HomogeneousSelfMap Ω 1) : ∀ n, comp (fun j => baseChangeSelfMap e (φ j)) n = baseChangeSelfMap e (comp φ n)
  | 0 => HomogeneousSelfMap.ext3 (_root_.funext fun _ => (map_X _ _).symm) rfl
  | n + 1 => (congrArg (HomogeneousSelfMap.comp2 · _) (comp_baseChange e φ n)).trans (baseChange_comp e _ _).symm
theorem algebraicIndependent_map [Algebra Ω W] (f : HomogeneousSelfMap Ω N) {w : Fin (N + 1) → W} (h : AlgebraicIndependent Ω w) :
    AlgebraicIndependent Ω (f.map_mem2 w) := algebraicIndependent_iff.2 fun A e =>
  (map_eq_zero_iff _ f.pull_injective).1 (h.eq_zero_of_aeval_eq_zero _ ((f.aeval_pull w A).trans e))
theorem F_ne_zero (f : HomogeneousSelfMap Ω N) (i) : f.F i ≠ 0 := f.pull_X i ▸ (map_ne_zero_iff _ f.pull_injective).2 (X_ne_zero i)

theorem exists_eq_C_mul_of_proportional (Θ : HomogeneousSelfMap Ω 1) {G : Fin 2 → ArithmeticCompatibleForms Ω 1} (hG : (G 0).IsHomogeneous Θ.d) (h : G 0 * Θ.F 1 = G 1 * Θ.F 0) :
    ∃ c, ∀ i, G i = C c * Θ.F i := by
  have hPullback := isRelPrime_map_of_integral Θ.pull.toRingHom Θ.pull_injective Θ.pull_is_integral
    ((X_prime (i := (0 : Fin 2)) (R := Ω)).irreducible.isRelPrime_iff_not_dvd.2 (mt X_dvd_X.1 zero_ne_one))
  obtain ⟨g, e⟩ : Θ.F 0 ∣ G 0 := (show IsRelPrime (Θ.F 0) (Θ.F 1) from Θ.pull_X 0 ▸ Θ.pull_X 1 ▸ hPullback
    ).dvd_of_dvd_mul_right (h ▸ dvd_mul_left _ _)
  obtain ⟨c, rfl⟩ : ∃ c, g = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.1 (by
    by_cases z : g = 0
    · rw [z, totalDegree_zero]
    have := hG.totalDegree_le
    rw [e, totalDegree_mul_of_isDomain (F_ne_zero Θ 0) z, (Θ.hom 0).totalDegree (F_ne_zero Θ 0)] at this
    omega)⟩
  refine ⟨c, Fin.forall_fin_two.2 ⟨e.trans (mul_comm _ _), mul_right_cancel₀ (F_ne_zero Θ 0) ?_⟩⟩
  rw [← h, e]; ring

theorem finite_zeros_up_to_scalar (g : Ω →+* W) {J : ArithmeticCompatibleForms Ω 1} {e : ℕ} (h : J.IsHomogeneous e) (h0 : J ≠ 0) : ∃ Z : Set (Fin 2 → Ω), Z.Finite ∧
    ∀ s : Fin 2 → W, eval s (map g J) = 0 → ∃ z ∈ Z, ∃ a : W, s = a • g ∘ z := by
  letI := g.toAlgebra
  have p : BoundContext.Wronskian3.affineLineEval (![0, 1] : Fin 2 → Ω) ![1, 0] J ≠ 0 := fun e => h0 (eq_zero_of_two_point h (by simp) e)
  refine ⟨_, ((Polynomial.finite_setOf_isRoot p).image fun r => ![r, 1]).insert ![1, 0], fun s hs => ?_⟩
  replace hs : aeval s J = 0 := (eval_map g s J).symm.trans hs
  by_cases z : s 1 = 0
  · exact ⟨_, .inl rfl, s 0, _root_.funext (Fin.forall_fin_two.2 ⟨by simp, by simp [z]⟩)⟩
  obtain ⟨r, hr⟩ := minpoly.mem_range_of_degree_eq_one Ω _ (IsAlgClosed.degree_eq_one_of_irreducible Ω
    (minpoly.irreducible (not_not.1 fun n => aeval_ne_zero_of_transcendental11 h h0 n hs : IsAlgebraic Ω (s 0 / s 1)).isIntegral))
  have e : s = s 1 • g ∘ ![r, 1] := _root_.funext (Fin.forall_fin_two.2
    ⟨(mul_div_cancel₀ _ z).symm.trans (congrArg (s 1 * ·) hr.symm), by simp⟩)
  refine ⟨_, .inr ⟨r, ?_, rfl⟩, _, e⟩
  rw [e, aeval_smul_of_is_homogeneous h] at hs
  refine (BoundContext.Wronskian3.aeval_lineEval _ _ r J).trans (Eq.trans (congrArg (eval · J) (_root_.funext ?_)) ((map_eq_zero g).1
    (((eval_map_comp4 g ![r, 1] J).symm.trans (eval_map _ _ _)).trans ((mul_eq_zero.1 hs).resolve_left (pow_ne_zero _ z)))))
  exact Fin.forall_fin_two.2 ⟨by simp, by simp⟩

theorem norm (g : Ω →+* W) {J : ArithmeticCompatibleForms Ω 1} {e : ℕ} (h : J.IsHomogeneous e) (h0 : J ≠ 0) :
    ∃ 𝓝 : Set (Matrix (Fin 2) (Fin 2) Ω), 𝓝.Finite ∧ ∀ M : Matrix (Fin 2) (Fin 2) W, M.det ≠ 0 →
      (∀ v ∈ ({![1, 0], ![0, 1], ![1, 1]} : Set (Fin 2 → W)), eval (M *ᵥ v) (map g J) = 0) →
      ∃ L ∈ 𝓝, L.det ≠ 0 ∧ ∃ ν : W, ν • (L.map g * M) = 1 := by
  obtain ⟨Z, f, hf⟩ := finite_zeros_up_to_scalar g h h0
  refine ⟨_, (f.prod (f.prod f)).image fun p => crossDetMatrix p.1 p.2.1 p.2.2, fun M hM r => ?_⟩
  obtain ⟨a, a1, α, a2⟩ := hf _ (r _ (.inl rfl))
  obtain ⟨b, b1, β, hBetaSpec⟩ := hf _ (r _ (.inr (.inl rfl)))
  obtain ⟨c, c1, γ, c2⟩ := hf _ (r _ (.inr (.inr rfl)))
  obtain ⟨ν, hν⟩ := exists_normalizing_scalar4 hM a2 hBetaSpec c2
  rw [← crossDetMatrix_map] at hν
  refine ⟨crossDetMatrix a b c, ⟨(a, b, c), ⟨a1, b1, c1⟩, rfl⟩, fun z => ?_, ν, hν⟩
  have := congrArg det hν
  rw [det_smul, det_mul, ← g.mapMatrix_apply, ← g.map_det, z, map_zero, zero_mul, mul_zero, det_one] at this
  exact zero_ne_one this

variable {m m' : ℕ} {ι ι' : Fin 3 → ArithmeticCompatibleForms Ω 1} {q q' r : ArithmeticCompatibleForms Ω 2}

omit [IsAlgClosed Ω] in
theorem eval_pointToModel_eq_bind [Algebra Ω W] (t : Fin 2 → W) (r : ArithmeticCompatibleForms Ω 2) : aeval t (bind₁ ι r) = aeval (point2 ι t) r := aeval_bind₁ _ _ _
omit [IsAlgClosed Ω] in
theorem pointToModel_smul2 [Algebra Ω W] (h : pairConsistencyIndicator m ι q) (c : W) (t : Fin 2 → W) : point2 ι (c • t) = c ^ m • point2 ι t :=
  _root_.funext fun i => aeval_smul_of_is_homogeneous (h.hom.1 i) c t
omit [IsAlgClosed Ω] in
theorem coordDual_and_totalDegree_eq (h : pairConsistencyIndicator m ι q) : CoordDual q ∧ q.totalDegree = m := CoordDual.of_homogeneous_ne_zero h.hom.2 h.prime.ne_zero
omit [IsAlgClosed Ω] in
theorem on (h : pairConsistencyIndicator m ι q) (d : q ∣ r) (t : Fin 2 → Ω) : eval (point2 ι t) r = 0 :=
  d.elim fun c e => (eval_pointToModel_eq_bind t r).symm.trans (by rw [e, map_mul, h.on, zero_mul, map_zero])

theorem dvd_of_bind_eq_zero (h : pairConsistencyIndicator m ι q) (e : bind₁ ι r = 0) : q ∣ r := by
  rw [← sum_homogeneousComponent r]
  refine Finset.dvd_sum fun k hk => (h.bind_eq_zero_iff_dvd2 (homogeneousComponent_isHomogeneous k r)).1 ?_
  have g : ∀ k, bind₁ ι (homogeneousComponent k r) ∈ homogeneousSubmodule _ Ω (m * k) := fun k =>
    (homogeneousComponent_isHomogeneous k r).aeval ι h.hom.1
  have := congrArg (homogeneousComponent (m * k)) ((congrArg (bind₁ ι) (sum_homogeneousComponent r)).trans e)
  rwa [map_sum, map_sum, map_zero, Finset.sum_eq_single_of_mem k hk fun j _ n => (homogeneousComponent_of_mem (g j)).trans
    (if_neg fun c => n (Nat.eq_of_mul_eq_mul_left h.scaled_adjoint_product_nonneg c).symm), homogeneousComponent_of_mem (g k), if_pos rfl] at this

theorem inj (h : pairConsistencyIndicator m ι q) : ∃ D : ArithmeticCompatibleForms Ω 1, D ≠ 0 ∧ ∀ (W : Type) [Field W] [Algebra Ω W] (s s' : Fin 2 → W) (a : W),
    a ≠ 0 → point2 ι s' = a • point2 ι s → aeval s D * (s' 0 * s 1 - s' 1 * s 0) = 0 := by
  obtain ⟨A, B, n, hA, hB, h1, h2⟩ := h.exists_ratio_forms
  refine ⟨_, mt (h.bind_eq_zero_iff_dvd2 hA).1 h1, fun W _ _ s s' a a0 e => mul_left_cancel₀ (pow_ne_zero n a0) ?_⟩
  have k := congrArg (aeval s) h2
  have k' := congrArg (aeval s') h2
  simp only [map_mul, aeval_X, eval_pointToModel_eq_bind] at k k' ⊢
  rw [e, aeval_smul_of_is_homogeneous hA, aeval_smul_of_is_homogeneous hB] at k'
  linear_combination s 1 * k' - a ^ n * s' 1 * k

variable [CharZero Ω]

theorem linearMap_jacobian_ne_zero {M : Matrix (Fin 2) (Fin 2) Ω} (h : M.det ≠ 0) (t : Fin 2 → Ω) : eval t (ratio_scalar_descends M h).base_scale_input ≠ 0 := by
  have e := totalDegree_eq_zero_iff_eq_C.1 ((ratio_scalar_descends M h).jacobian_det_is_homogeneous.totalDegree (ratio_scalar_descends M h).jacobian_det_ne_zero2)
  rw [e, eval_C]
  exact fun z => (ratio_scalar_descends M h).jacobian_det_ne_zero2 (e.trans (by rw [z, map_zero]))

theorem exists_matrix_of_dvd (ratio_mem_adjoin : CurveParamFacts) (h : pairConsistencyIndicator m ι q) (h' : pairConsistencyIndicator m' ι' q') (d : q ∣ q') :
    m = m' ∧ ∃ M : Matrix (Fin 2) (Fin 2) Ω, M.det ≠ 0 ∧ ∀ t : Fin 2 → Ω, point2 ι' t = point2 ι (M *ᵥ t) := by
  have d' := (h.prime.associated_of_dvd h'.prime d).symm.dvd
  obtain rfl : m = m' := by
    rw [← (coordDual_and_totalDegree_eq h).2, ← (coordDual_and_totalDegree_eq h').2]
    exact (totalDegree_le_of_dvd_of_isDomain d h'.prime.ne_zero).antisymm (totalDegree_le_of_dvd_of_isDomain d' h.prime.ne_zero)
  exact ⟨rfl, (ratio_mem_adjoin Ω m ι q h).2.2.1 ι' ⟨⟨h'.hom.1, h.hom.2⟩, h'.nz, h.prime, (h'.bind_eq_zero_iff_dvd2 h.hom.2).2 d'⟩⟩

theorem pairConsistent_map (ratio_mem_adjoin : CurveParamFacts) [IsAlgClosed W] (e : Ω →+* W) (h : pairConsistencyIndicator m ι q) : pairConsistencyIndicator m (fun i => map e (ι i)) (map e q) :=
  letI := e.toAlgebra; (ratio_mem_adjoin Ω m ι q h).2.2.2.1 W

end
end SupplementaryConditions.LocalDivisibility2
