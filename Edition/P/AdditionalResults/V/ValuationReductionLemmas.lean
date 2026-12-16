/- Reading edition
Studies reduction of elements modulo a valuation ring lying over a base field, proving
compatibility with polynomial evaluation, a first order difference expansion, and
proportionality of points with proportional images.
-/

import P.AdditionalResults.R.RationalCurveParametrization
import P.AdditionalResults.C.ChowFormsAndValuativeIncidence
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConditions.TraceForms
open MvPolynomial IntermediateField ArithmeticBackground Matrix
open BoundContext (embed2 translateWitt defectIdeal Over IsValuationCenter)
noncomputable section
open BoundContext.Wronskian3 (affineLineEval aeval_lineEval lineEval_natDegree_leadingCoeff)
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω] {O : ValuationSubring Ω} {a a' : Ω} {c c' : κ}

def ReducesTo (O : ValuationSubring Ω) (a : Ω) (c : κ) : Prop := O.valuation (a - algebraMap κ Ω c) < 1

theorem algebraMap_reducesTo (O : ValuationSubring Ω) (c : κ) : ReducesTo O (algebraMap κ Ω c) c := by simp [ReducesTo]
theorem reducesTo_zero_iff : ReducesTo O a (0 : κ) ↔ O.valuation a < 1 := by simp [ReducesTo]
theorem ReducesTo.add (h : ReducesTo O a c) (h' : ReducesTo O a' c') : ReducesTo O (a + a') (c + c') := by
  rw [ReducesTo, map_add (algebraMap κ Ω), add_sub_add_comm]; exact O.valuation.map_add_lt h h'
theorem ReducesTo.sub2 (h : ReducesTo O a c) (h' : ReducesTo O a' c') : ReducesTo O (a - a') (c - c') := by
  rw [ReducesTo, map_sub (algebraMap κ Ω), sub_sub_sub_comm]; exact O.valuation.map_sub_lt h h'
theorem ReducesTo.mul (hO : Over κ O) (h : ReducesTo O a c) (h' : ReducesTo O a' c') : ReducesTo O (a * a') (c * c') := by
  have h1 := fun c => (O.valuation_le_one_iff _).2 (hO c)
  have h2 : O.valuation a ≤ 1 := by simpa using O.valuation.map_add_le h.le (h1 c)
  rw [ReducesTo, map_mul (algebraMap κ Ω), show a * a' - algebraMap κ Ω c * algebraMap κ Ω c' =
    a * (a' - algebraMap κ Ω c') + algebraMap κ Ω c' * (a - algebraMap κ Ω c) by ring]
  refine O.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
  exacts [(mul_le_of_le_one_left' h2).trans_lt h', (mul_le_of_le_one_left' (h1 c')).trans_lt h]
theorem ReducesTo.valuation_eq_one8 (hO : Over κ O) (h : ReducesTo O a c) (hc : c ≠ 0) : O.valuation a = 1 := by
  have h1 : O.valuation (algebraMap κ Ω c) = 1 := le_antisymm ((O.valuation_le_one_iff _).2 (hO c)) (by
    have := (O.valuation_le_one_iff _).2 (hO c⁻¹)
    rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).2 hc)))] at this)
  exact (O.valuation.map_eq_of_sub_lt (lt_of_lt_of_eq h h1.symm)).trans h1
theorem reduces_aeval {σ : Type} (hO : Over κ O) {Y : σ → Ω} {y : σ → κ} (h : ∀ i, ReducesTo O (Y i) (y i)) (P : MvPolynomial σ κ) :
    ReducesTo O (aeval Y P) (aeval y P) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C, aeval_C]; exact algebraMap_reducesTo O c
  | add P Q hP hQ => rw [map_add, map_add]; exact hP.add hQ
  | mul_X P i hP => rw [map_mul, map_mul, aeval_X, aeval_X]; exact hP.mul hO (h i)
theorem exists_difference_expansion {σ : Type} [Fintype σ] (hO : Over κ O) {Y Y' : σ → Ω} {y : σ → κ} (h : ∀ i, ReducesTo O (Y i) (y i))
    (h' : ∀ i, ReducesTo O (Y' i) (y i)) (P : MvPolynomial σ κ) : ∃ g : σ → Ω, aeval Y' P - aeval Y P = ∑ j, g j * (Y' j - Y j) ∧
      ∀ j, ReducesTo O (g j) (aeval y (pderiv j P)) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp, fun j => by simp [ReducesTo]⟩
  | add P Q hP hQ =>
    obtain ⟨g, e, n⟩ := hP
    obtain ⟨g', e', n'⟩ := hQ
    refine ⟨g + g', ?_, fun j => by rw [map_add, map_add]; exact (n j).add (n' j)⟩
    simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, ← e, ← e']
    ring
  | mul_X P i hP =>
    obtain ⟨g, e, n⟩ := hP
    refine ⟨fun j => aeval Y P * aeval Y (pderiv j (X i : MvPolynomial σ κ)) + Y' i * g j, ?_, fun j => ?_⟩
    · simp only [map_mul, aeval_X, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← e]
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [pderiv_X_of_ne hj.symm, map_zero, zero_mul]) (by simp),
        pderiv_X_self, map_one]
      ring
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      exact ((reduces_aeval hO h P).mul hO (reduces_aeval hO h _)).add ((h' i).mul hO (n j))

theorem exists_small_root2 [IsAlgClosed Ω] (h : Polynomial Ω) {ζ : Ω} (hζ : O.valuation ζ ≤ 1)
    (h0 : O.valuation (h.eval 0) < O.valuation (h.eval ζ)) : ∃ z, O.valuation z < 1 ∧ h.eval z = 0 := by
  by_contra hn
  refine h0.not_ge ?_
  rw [(IsAlgClosed.splits h).eval_eq_prod_roots, (IsAlgClosed.splits h).eval_eq_prod_roots, map_mul, map_mul,
    map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  refine mul_le_mul_right (Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => zero_le) fun z hz => ?_) _
  have : 1 ≤ O.valuation z := not_lt.1 fun h' => hn ⟨z, h', Polynomial.isRoot_of_mem_roots hz⟩
  simpa using O.valuation.map_sub_le (hζ.trans this) le_rfl

theorem exists_smul_of_cross_zero {u v : Fin 2 → Ω} (hu : u ≠ 0) (h : v 0 * u 1 - v 1 * u 0 = 0) : ∃ ν : Ω, v = ν • u := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hu
  refine ⟨v k / u k, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hk]
  clear hk
  revert k i
  exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, (sub_eq_zero.1 h).symm⟩, Fin.forall_fin_two.2 ⟨sub_eq_zero.1 h, rfl⟩⟩

theorem exists_valued_closure_with_transcendental (κ : Type) [Field κ] : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra κ Ω) (_ : IsAlgClosed Ω)
    (O : ValuationSubring Ω) (ε : Ω), Over κ O ∧ O.valuation ε < 1 ∧ Transcendental κ ε := by
  have hi := (algebraicIndependent_X Unit κ).map' (f := (IsScalarTower.toAlgHom κ (FractionRing (MvPolynomial Unit κ))
    (AlgebraicClosure (FractionRing (MvPolynomial Unit κ)))).comp (IsScalarTower.toAlgHom κ (MvPolynomial Unit κ) _))
    ((RingHom.injective (algebraMap (FractionRing (MvPolynomial Unit κ)) _)).comp (IsFractionRing.injective _ _))
  obtain ⟨y, hi⟩ : ∃ y : Unit → AlgebraicClosure (FractionRing (MvPolynomial Unit κ)), AlgebraicIndependent κ y :=
    ⟨_, hi⟩
  obtain ⟨O, hO⟩ := BoundContext.D.center2 y (RingHom.ker_isPrime (eval (0 : Unit → κ)))
    fun P hP => hi.eq_zero_of_aeval_eq_zero P hP ▸ zero_mem _
  exact ⟨_, _, _, inferInstance, O, y (), hO.1, by simpa using (hO.2.2 (X ())).1 (by simp), hi.transcendental ()⟩

variable [IsAlgClosed κ] {m : ℕ} {ι : Fin 3 → ArithmeticCompatibleForms κ 1} {q : ArithmeticCompatibleForms κ 2}

theorem exists_smul_of_map_proportional [IsAlgClosed Ω] (hO : Over κ O) (f : HomogeneousSelfMap κ 2) {Y Y' : Fin 3 → Ω} {y : Fin 3 → κ} (h : ∀ i, ReducesTo O (Y i) (y i))
    (h' : ∀ i, ReducesTo O (Y' i) (y i)) (hyPos : y ≠ 0) (hj : eval y f.base_scale_input ≠ 0) {l : Ω} (hl : f.map_mem2 Y' = l • f.map_mem2 Y) :
    ∃ μ : Ω, μ ≠ 0 ∧ Y' = μ • Y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (f.eval_ne_zero hyPos)
  have h1 := (reduces_aeval hO h' (f.F i)).sub2 (reduces_aeval hO h (f.F i))
  rw [sub_self, reducesTo_zero_iff, show aeval Y' (f.F i) = l * aeval Y (f.F i) from congrFun hl i, ← sub_one_mul, map_mul,
    (reduces_aeval hO h (f.F i)).valuation_eq_one8 hO hi, mul_one] at h1
  have h2 : O.valuation l = 1 := ReducesTo.valuation_eq_one8 (c := 1) hO (by rwa [ReducesTo, map_one]) one_ne_zero
  obtain ⟨z, hRoot26, topGram⟩ := exists_small_root2 (O := O) ((1 + Polynomial.X) ^ f.d - Polynomial.C l) (ζ := -1) (by simp) (by
    simpa [zero_pow f.d_pos.ne', h2, O.valuation.map_sub_swap 1 l] using h1)
  have h3 : ReducesTo O (1 + z) (1 : κ) := by simpa [ReducesTo] using hRoot26
  have h4 : f.map_mem2 ((1 + z) • Y) = f.map_mem2 Y' := by
    rw [f.eval_smul2, hl, show (1 + z) ^ f.d = l by simpa [sub_eq_zero] using topGram]
  choose g e n using fun i => exists_difference_expansion hO (Y := (1 + z) • Y) (fun i => by simpa using h3.mul hO (h i)) h' (f.F i)
  have h5 : ReducesTo O (Matrix.of g).det (eval y f.base_scale_input) := by
    rw [HomogeneousSelfMap.base_scale_input, RingHom.map_det, Matrix.det_fin_three, Matrix.det_fin_three]
    have hProdMem := fun i j k => ((n 0 i).mul hO (n 1 j)).mul hO (n 2 k)
    exact (((((hProdMem 0 1 2).sub2 (hProdMem 0 2 1)).sub2 (hProdMem 1 0 2)).add (hProdMem 1 2 0)).add (hProdMem 2 0 1)).sub2 (hProdMem 2 1 0)
  exact ⟨1 + z, fun e => by simpa [e] using h3.valuation_eq_one8 hO one_ne_zero, sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero
    (show (Matrix.of g).det ≠ 0 from fun e => by simpa [e] using h5.valuation_eq_one8 hO hj) (funext fun i => (e i).symm.trans (sub_eq_zero.2 (congrFun h4 i).symm)))⟩

theorem pairConsistencyIndicator.proportional_of_proportional_images (h : pairConsistencyIndicator m ι q) (f : HomogeneousSelfMap κ 2) (φ : HomogeneousSelfMap κ 1) (ι' : Fin 3 → ArithmeticCompatibleForms κ 1) (m' : ℕ) (c : κ)
    (hι : ∀ i, (ι' i).IsHomogeneous m') (hc : c ≠ 0) (hs : ∀ i, φ.pull (ι' i) = C c * bind₁ ι (f.F i)) (t t' : Fin 2 → κ)
    (a a' : κ) (h1 : φ.map_mem2 t' = a • φ.map_mem2 t) (h2 : point2 ι t' = a' • point2 ι t) (hj : eval (point2 ι t) f.base_scale_input ≠ 0) :
    ∃ a'' : κ, t' = a'' • t := by
  by_contra hn
  have p0 : point2 ι t' ≠ 0 := fun e => hn ⟨0, (h.nz t' (congrFun e)).trans (zero_smul _ _).symm⟩
  obtain ⟨a0, hyPos⟩ := smul_ne_zero_iff.1 (h2.symm.trans_ne p0)
  have t0 : t ≠ 0 := fun e => hyPos (funext fun j => by
    have := aeval_smul_of_is_homogeneous (h.hom.1 j) (0 : κ) t
    rwa [zero_smul, zero_pow h.scaled_adjoint_product_nonneg.ne', zero_mul, ← e] at this)
  have hD : t' 0 * t 1 - t' 1 * t 0 ≠ 0 := fun e => hn (exists_smul_of_cross_zero t0 e)
  obtain ⟨Ω, _, _, _, O, ε, hO, e1, e2⟩ := exists_valued_closure_with_transcendental κ
  have hFormAffine : ∀ (u v : Fin 2 → κ) (z : Ω) (ζ : κ), ReducesTo O z ζ → ∀ i, ReducesTo O (algebraMap κ Ω (u i) + algebraMap κ Ω (v i) * z)
      (u i + v i * ζ) := fun u v z ζ hz i => (algebraMap_reducesTo O _).add ((algebraMap_reducesTo O _).mul hO hz)
  obtain ⟨T, hTForm, hT⟩ : ∃ T : Fin 2 → Ω, (∀ i, ReducesTo O (T i) (t i)) ∧ ∀ (H : ArithmeticCompatibleForms κ 1) e, H.IsHomogeneous e → aeval T H = 0 →
      H = 0 := ⟨_, fun i => by simpa using hFormAffine t t' ε 0 (reducesTo_zero_iff.2 e1) i, fun H e hH h0 => by_contra fun hNonzero =>
    e2 ⟨affineLineEval t t' H, fun e => hNonzero (eq_zero_of_two_point hH (fun e => hD (by linear_combination -e)) e), (aeval_lineEval t t' ε H).trans h0⟩⟩
  obtain ⟨p, hp⟩ : ∃ p : Polynomial Ω, ∀ z, p.eval z =
      φ.map_mem2 (fun i => algebraMap κ Ω (t' i) + algebraMap κ Ω (t i) * z) 0 * φ.map_mem2 T 1 -
        φ.map_mem2 (fun i => algebraMap κ Ω (t' i) + algebraMap κ Ω (t i) * z) 1 * φ.map_mem2 T 0 :=
    ⟨(affineLineEval t' t (φ.F 0)).map (algebraMap κ Ω) * Polynomial.C (φ.map_mem2 T 1) -
      (affineLineEval t' t (φ.F 1)).map (algebraMap κ Ω) * Polynomial.C (φ.map_mem2 T 0), fun z => by
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_algebraMap, aeval_lineEval]
        rfl⟩
  have hEvalForm : ∀ ζ : κ, ReducesTo O (p.eval (algebraMap κ Ω ζ)) (φ.map_mem2 (fun i => t' i + t i * ζ) 0 * φ.map_mem2 t 1 -
      φ.map_mem2 (fun i => t' i + t i * ζ) 1 * φ.map_mem2 t 0) := fun ζ => by
    have := fun i j => (reduces_aeval hO (hFormAffine t' t _ ζ (algebraMap_reducesTo O ζ)) (φ.F i)).mul hO (reduces_aeval hO hTForm (φ.F j))
    rw [hp]
    exact (this 0 1).sub2 (this 1 0)
  obtain ⟨ζ, hζ⟩ : ∃ ζ : κ, φ.map_mem2 (fun i => t' i + t i * ζ) 0 * φ.map_mem2 t 1 -
      φ.map_mem2 (fun i => t' i + t i * ζ) 1 * φ.map_mem2 t 0 ≠ 0 := by
    by_contra hc
    have h3 := eq_zero_of_two_point (φ.pull_is_homogeneous (((isHomogeneous_X κ 0).C_mul (φ.map_mem2 t 1)).sub
      ((isHomogeneous_X κ 1).C_mul (φ.map_mem2 t 0)))) hD (Polynomial.funext fun ζ => by
        refine (aeval_lineEval t' t ζ _).trans ((φ.aeval_pull _ _).trans ?_)
        simpa [mul_comm] using not_not.1 fun h => hc ⟨ζ, h⟩)
    rw [map_eq_zero_iff _ φ.pull_injective] at h3
    exact φ.eval_ne_zero t0 (funext (Fin.forall_fin_two.2 ⟨by simpa using congrArg (eval ![0, 1]) h3,
      by simpa using congrArg (eval ![1, 0]) h3⟩))
  obtain ⟨z, hRoot26, topGram⟩ := exists_small_root2 (O := O) p ((O.valuation_le_one_iff _).2 (hO ζ)) (by
    have := hEvalForm 0
    simp only [mul_zero, add_zero, map_zero, h1, Pi.smul_apply, smul_eq_mul] at this
    rw [(hEvalForm ζ).valuation_eq_one8 hO hζ, ← reducesTo_zero_iff (κ := κ)]
    convert this using 1
    ring)
  have hAffineForm : ∀ i, ReducesTo O (algebraMap κ Ω (t' i) + algebraMap κ Ω (t i) * z) (t' i) := fun i => by
    simpa using hFormAffine t' t z 0 (reducesTo_zero_iff.2 hRoot26) i
  rw [hp] at topGram
  replace hAffineForm : ∀ i, ReducesTo O ((fun i => algebraMap κ Ω (t' i) + algebraMap κ Ω (t i) * z) i) (t' i) := hAffineForm
  generalize (fun i => algebraMap κ Ω (t' i) + algebraMap κ Ω (t i) * z) = T' at topGram hAffineForm
  obtain ⟨ν, hν⟩ := exists_smul_of_cross_zero (φ.eval_ne_zero fun e : T = 0 => X_ne_zero _ (hT (X 0) 1 (isHomogeneous_X κ 0) (by simp [e]))) topGram
  have h4 : ∀ (U : Fin 2 → Ω) i, aeval (φ.map_mem2 U) (ι' i) = algebraMap κ Ω c * f.map_mem2 (point2 ι U) i := fun U i => by
    rw [← φ.aeval_pull, hs, map_mul, aeval_C, aeval_bind₁]
    rfl
  obtain ⟨μ, hMuNonzero, hμ⟩ := exists_smul_of_map_proportional hO f (Y := point2 ι T) (Y' := algebraMap κ Ω a'⁻¹ • point2 ι T') (fun i => reduces_aeval hO hTForm (ι i))
    (fun i => by
      have := (algebraMap_reducesTo O a'⁻¹).mul hO (reduces_aeval hO hAffineForm (ι i))
      rwa [show aeval t' (ι i) = a' * point2 ι t i from congrFun h2 i, inv_mul_cancel_left₀ a0] at this) hyPos hj
    (l := algebraMap κ Ω a'⁻¹ ^ f.d * ν ^ m') (by
      rw [f.eval_smul2, mul_smul]
      refine congrArg _ (funext fun i => mul_left_cancel₀ ((map_ne_zero (algebraMap κ Ω)).2 hc) ?_)
      rw [← h4, hν, aeval_smul_of_is_homogeneous (hι i), h4]
      exact mul_left_comm _ _ _)
  rw [map_inv₀, inv_smul_eq_iff₀ ((map_ne_zero _).2 a0), smul_smul] at hμ
  obtain ⟨A, B, n, hA, hB, h5, hEq⟩ := h.exists_ratio_forms
  have h7 : ∀ U : Fin 2 → Ω, U 0 * aeval (point2 ι U) A = U 1 * aeval (point2 ι U) B := fun U => by
    have := congrArg (aeval U) hEq
    rwa [map_mul, map_mul, aeval_X, aeval_X, aeval_bind₁, aeval_bind₁] at this
  have hEvalT := h7 T'
  rw [hμ, aeval_smul_of_is_homogeneous hA, aeval_smul_of_is_homogeneous hB] at hEvalT
  have hAevalNe : aeval (point2 ι T) A ≠ 0 := fun e => h5 ((h.bind_eq_zero_iff_dvd2 hA).1 (hT _ _ (hA.aeval ι h.hom.1) ((aeval_bind₁ T ι A).trans e)))
  have := (((hAffineForm 0).mul hO (hTForm 1)).sub2 ((hAffineForm 1).mul hO (hTForm 0))).valuation_eq_one8 hO hD
  rw [show T' 0 * T 1 - T' 1 * T 0 = 0 from mul_right_cancel₀ (mul_ne_zero (pow_ne_zero n (mul_ne_zero
    ((map_ne_zero (algebraMap κ Ω)).2 a0) hMuNonzero)) hAevalNe) (by
      linear_combination T 1 * hEvalT - T' 1 * (algebraMap κ Ω a' * μ) ^ n * h7 T), map_zero] at this
  exact zero_ne_one this

theorem pairConsistencyIndicator.map (h : pairConsistencyIndicator m ι q) (Ω : Type) [Field Ω] [Algebra κ Ω] :
    pairConsistencyIndicator m (fun i => map (algebraMap κ Ω) (ι i)) (map (algebraMap κ Ω) q) := by
  refine ⟨⟨fun i => (h.hom.1 i).map _, h.hom.2.map _⟩, fun t ht => funext fun s => ?_,
    (BoundContext.ProjectiveIncidence.irreducible_map_of_isAlgClosed h.prime.irreducible).prime, by rw [← map_bind₁, h.on, map_zero]⟩
  obtain ⟨N, r, -, hr⟩ := exists_homogeneous_power_identity ι m h.hom.1 h.nz
  have := congrArg (fun P => eval t (MvPolynomial.map (algebraMap κ Ω) P)) (hr s)
  simp only [map_sum, map_mul, ht, mul_zero, Finset.sum_const_zero, map_pow, map_X, eval_X] at this
  exact (pow_eq_zero_iff'.1 this.symm).1

theorem ratio_mem_adjoin : CurveParamFacts := fun _ _ _ _ _ _ _ h => ⟨fun _ hG => h.bind_eq_zero_iff_dvd2 hG.2, fun _ _ _ _ ht => h.ratio_mem_adjoin ht, fun _ h' => h.exists_reparametrization2 h',
  fun Ω _ _ _ => h.map Ω, h.proportional_of_proportional_images⟩

end
end SupplementaryConditions.TraceForms
