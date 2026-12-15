/- Reading edition
Uses resultant degree bounds and linear interpolation of bivariate polynomials to prove
that a primitive curve model vanishing on enough subfield points descends up to a nonzero
scalar.
-/

module
public import P.Consequences.C.CurveSpecializationAndHeightReductions
public import P.Arithmetic.K.KernelLineDescentToSubfield

@[expose] public section

noncomputable section

namespace ArithmeticResults.Curves2

open Polynomial IntermediateField

namespace CoefficientDescentFromPoints

lemma nat_degree_det_le {k : Type} [Field k] {m e : ℕ} (M : Matrix (Fin m) (Fin m) k[X])
    (hM : ∀ i j, (M i j).natDegree ≤ e) : M.det.natDegree ≤ m * e := by
  rw [Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (natDegree_mul_le).trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin m, e := Finset.sum_le_sum fun i _ => hM _ _
    _ = m * e := by simp

lemma nat_degree_resultant_le2 {k : Type} [Field k] {e : ℕ} (f g : k[X][X]) (a b : ℕ)
    (hf : ∀ i, (f.coeff i).natDegree ≤ e) (hg : ∀ i, (g.coeff i).natDegree ≤ e) :
    (resultant f g a b).natDegree ≤ (a + b) * e := by
  refine nat_degree_det_le _ fun i j => ?_
  induction j using Fin.addCases <;> simp only [sylvester, Matrix.of_apply, Fin.addCases_left,
    Fin.addCases_right] <;> split_ifs <;> simp [hf, hg]

lemma eval_eval_eq_eval_map4 {k : Type} [Field k] (f : k[X][X]) (x y : k) :
    f.evalEval x y = (f.map (evalRingHom x)).eval y := by
  rw [evalEval, eval_map, ← coe_evalRingHom, eval, hom_eval₂]
  simp

lemma eval_resultant_eq_zero_of_common_root {k : Type} [Field k] (f g : k[X][X]) {a b : ℕ} (ha : a ≠ 0)
    (hfDeg : f.natDegree ≤ a) (hgb : g.natDegree ≤ b) {x y : k} (hf : f.evalEval x y = 0)
    (hg : g.evalEval x y = 0) : (resultant f g a b).eval x = 0 := by
  rw [← coe_evalRingHom, ← resultant_map_map]
  obtain ⟨u, v, -, -, huv⟩ := exists_mul_add_mul_eq_C_resultant (f.map (evalRingHom x)) (g.map (evalRingHom x))
    ((natDegree_map_le).trans hfDeg) ((natDegree_map_le).trans hgb) (Or.inl ha)
  have := congrArg (eval y) huv
  rw [eval_add, eval_mul, eval_mul, eval_C, ← eval_eval_eq_eval_map4, ← eval_eval_eq_eval_map4, hf, hg] at this
  simpa using this.symm

end CoefficientDescentFromPoints

namespace CoefficientDescentFromPoints

lemma eq_C_mul_of_primitive_proportional {k : Type} [Field k] {G H : k[X][X]} (hP : G.IsPrimitive) {d : ℕ}
    (hg0 : G.coeff d ≠ 0) (hGH : ∀ i, G.coeff d * H.coeff i = H.coeff d * G.coeff i) :
    ∃ s : k[X], H = C s * G := by
  classical
  obtain ⟨g', h', hg, hh, hu⟩ := extract_gcd (G.coeff d) (H.coeff d)
  have hq : gcd (G.coeff d) (H.coeff d) ≠ 0 := fun h0 => hg0 (by rw [hg, h0, zero_mul])
  have hcop : IsCoprime g' h' := (gcd_isUnit_iff_isRelPrime.mp hu).isCoprime
  have hCoeffProp : ∀ i, g' * H.coeff i = h' * G.coeff i := fun i => by
    apply mul_left_cancel₀ hq
    linear_combination hGH i - H.coeff i * hg + G.coeff i * hh
  have hunit : IsUnit g' := hP g' ((C_dvd_iff_dvd_coeff _ _).mpr fun i =>
    hcop.dvd_of_dvd_mul_left ⟨H.coeff i, (hCoeffProp i).symm⟩)
  refine ⟨↑hunit.unit⁻¹ * h', ext fun i => ?_⟩
  rw [coeff_C_mul, mul_assoc, ← hCoeffProp i, ← mul_assoc, IsUnit.val_inv_mul, one_mul]

lemma eq_scalar_mul_of_resultant_zero {k K : Type} [Field k] [Field K] [Algebra k K] {G H : k[X][X]} {t y : K}
    {e : ℕ} (hM : importedIsModel G t y) (hP : G.IsPrimitive) (hmax : ∃ i, G.coeff i ≠ 0 ∧ (G.coeff i).natDegree = e)
    (hH : H.natDegree ≤ G.natDegree) (hCoeffDeg7 : ∀ i, (H.coeff i).natDegree ≤ e)
    (hR : resultant G H G.natDegree G.natDegree = 0) : ∃ a : k, H = C (C a) * G := by
  set d := G.natDegree
  let φ : k[X] →+* k⟮t⟯ := (aeval (⟨t, mem_adjoin_simple_self k t⟩ : k⟮t⟯)).toRingHom
  have hCompEq : (algebraMap k⟮t⟯ K).comp φ = (aeval t : k[X] →ₐ[k] K).toRingHom :=
    ringHom_ext (fun a => by simp [φ]) (by simp [φ])
  have hinj : Function.Injective φ := fun a b hab => by
    apply transcendental_iff_injective.mp hM.transcendental
    have := congrArg (algebraMap k⟮t⟯ K) hab
    rwa [← RingHom.comp_apply, ← RingHom.comp_apply, hCompEq] at this
  have hGNe19 : G ≠ 0 := fun h => by simpa [h] using hM.natDegree_pos
  have hGMapDeg : (G.map φ).natDegree = d := natDegree_map_eq_of_injective hinj G
  have hlc : (G.map φ).coeff d ≠ 0 := by
    rw [coeff_map]; exact (map_ne_zero_iff φ hinj).mpr (leadingCoeff_ne_zero.mpr hGNe19)
  have hHMapDegLe : (H.map φ).natDegree ≤ d := natDegree_map_le.trans hH
  have hRE : resultant (G.map φ) (H.map φ) = 0 := by
    have h1 : resultant (G.map φ) (H.map φ) d ((H.map φ).natDegree + (d - (H.map φ).natDegree)) = 0 := by
      rw [Nat.add_sub_cancel' hHMapDegLe, resultant_map_map, hR, map_zero]
    rw [resultant_add_right_deg (hg := le_rfl)] at h1
    rw [hGMapDeg]
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hlc)
  have hnc : ¬ IsCoprime (G.map φ) (H.map φ) := (resultant_eq_zero_iff.mp hRE).2
  have hfin : Module.finrank k⟮t⟯ K = d := hM.natDegree_eq.symm
  have : FiniteDimensional k⟮t⟯ K := Module.finite_of_finrank_pos (hfin ▸ hM.natDegree_pos)
  have hint : IsIntegral k⟮t⟯ y := .of_finite _ y
  have htop : k⟮t⟯⟮y⟯ = ⊤ := by
    apply restrictScalars_injective k
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]
    exact hM.adjoin_eq
  have hMinpolyDeg : (minpoly k⟮t⟯ y).natDegree = d := by
    rw [← adjoin.finrank hint, htop, finrank_top', hfin]
  have hRootG : aeval y (G.map φ) = 0 := by
    rw [aeval_def, eval₂_map, hCompEq]; exact hM.root
  have hm0 := minpoly.ne_zero hint
  obtain ⟨r, hr⟩ := minpoly.dvd _ y hRootG
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact (Polynomial.map_ne_zero_iff hinj).mpr hGNe19 (by simpa using hr)
  have hrDegZero : r.natDegree = 0 := by
    have := congrArg natDegree hr
    rw [natDegree_mul hm0 hr0, hGMapDeg, hMinpolyDeg] at this
    omega
  have hdvd : minpoly k⟮t⟯ y ∣ H.map φ := by
    by_contra hnd
    apply hnc
    rw [hr, eq_C_of_natDegree_eq_zero hrDegZero, mul_comm, isCoprime_mul_unit_left_left]
    · exact ((Irreducible.coprime_iff_not_dvd (minpoly.irreducible hint)).mpr hnd)
    · rw [isUnit_C, isUnit_iff_ne_zero]
      intro h0
      exact hr0 (by rw [eq_C_of_natDegree_eq_zero hrDegZero, h0, map_zero])
  obtain ⟨s, hs⟩ := hdvd
  have hsDegZero : s.natDegree = 0 := by
    rcases eq_or_ne s 0 with rfl | hs0
    · simp
    · have := congrArg natDegree hs
      rw [natDegree_mul hm0 hs0, hMinpolyDeg] at this
      omega
  have hGH : ∀ i, G.coeff d * H.coeff i = H.coeff d * G.coeff i := fun i => by
    apply hinj
    have hrCoeffI := congrArg (coeff · i) hr
    have hrCoeffD := congrArg (coeff · d) hr
    have hsCoeffI := congrArg (coeff · i) hs
    have hCoeffEq27 := congrArg (coeff · d) hs
    rw [eq_C_of_natDegree_eq_zero hrDegZero] at hrCoeffI hrCoeffD
    rw [eq_C_of_natDegree_eq_zero hsDegZero] at hsCoeffI hCoeffEq27
    simp only [coeff_map, coeff_mul_C] at hrCoeffI hrCoeffD hsCoeffI hCoeffEq27
    rw [map_mul, map_mul, hrCoeffI, hrCoeffD, hsCoeffI, hCoeffEq27]
    ring
  obtain ⟨s', rfl⟩ := eq_C_mul_of_primitive_proportional hP (leadingCoeff_ne_zero.mpr hGNe19) hGH
  refine ⟨s'.coeff 0, ?_⟩
  suffices s'.natDegree = 0 by rw [← eq_C_of_natDegree_eq_zero this]
  obtain ⟨i, hiMem, hiMax⟩ := hmax
  rcases eq_or_ne s' 0 with rfl | hs0
  · simp
  · have := hCoeffDeg7 i
    rw [coeff_C_mul, natDegree_mul hs0 hiMem, hiMax] at this
    omega

end CoefficientDescentFromPoints

namespace CoefficientDescentFromPoints

variable {k : Type} [Field k] {d e : ℕ}

def bivariateOfCoeffs (d e : ℕ) (w : Fin ((d + 1) * (e + 1)) → k) : k[X][X] :=
  ∑ pairIdx14 : Fin (d + 1) × Fin (e + 1), monomial (pairIdx14.1 : ℕ) (monomial (pairIdx14.2 : ℕ) (w (finProdFinEquiv pairIdx14)))

lemma bivariate_poly_natDegree_le (w : Fin ((d + 1) * (e + 1)) → k) : (bivariateOfCoeffs d e w).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun pairIdx14 _ => (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp pairIdx14.1.2)

lemma bivariate_poly_coeff_natDegree_le (w : Fin ((d + 1) * (e + 1)) → k) (i : ℕ) :
    ((bivariateOfCoeffs d e w).coeff i).natDegree ≤ e := by
  rw [bivariateOfCoeffs, finsetSum_coeff]
  refine natDegree_sum_le_of_forall_le _ _ fun pairIdx14 _ => ?_
  rw [coeff_monomial]
  split_ifs
  · exact (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp pairIdx14.2.2)
  · simp

lemma bivariate_poly_coeff_coeff (w : Fin ((d + 1) * (e + 1)) → k) (i : Fin (d + 1)) (j : Fin (e + 1)) :
    ((bivariateOfCoeffs d e w).coeff i).coeff j = w (finProdFinEquiv (i, j)) := by
  simp [bivariateOfCoeffs, coeff_monomial, Fin.val_inj, Fintype.sum_prod_type]

lemma bivariate_poly_evalEval (w : Fin ((d + 1) * (e + 1)) → k) (x y : k) :
    (bivariateOfCoeffs d e w).evalEval x y =
      ∑ c, x ^ ((finProdFinEquiv.symm c).2 : ℕ) * y ^ ((finProdFinEquiv.symm c).1 : ℕ) * w c := by
  rw [bivariateOfCoeffs, evalEval_finsetSum, ← finProdFinEquiv.sum_comp]
  refine Finset.sum_congr rfl fun pairIdx14 _ => ?_
  simp [evalEval, eval_monomial]
  ring

end CoefficientDescentFromPoints

open CoefficientDescentFromPoints in
theorem coefficient_descent_from_points : CoefficientDescentFromPoints := by
  intro k K _ _ _ G t y n hM hP hD k₀ p hinj hp
  classical
  set d := G.natDegree
  have hGNe19 : G ≠ 0 := fun h => by simpa [h] using hM.natDegree_pos
  obtain ⟨i₀, hi₀, hmax⟩ :=
    G.support.exists_max_image (fun i => (G.coeff i).natDegree) (support_nonempty.mpr hGNe19)
  set e := (G.coeff i₀).natDegree
  have he : ∀ i, (G.coeff i).natDegree ≤ e := fun i => by
    by_cases hi : i ∈ G.support
    · exact hmax i hi
    · simp [notMem_support_iff.mp hi]
  have heLeN : e ≤ n := hD.2 i₀
  have hdn : d ≤ n := hD.1
  have hdNeZero : d ≠ 0 := hM.natDegree_pos.ne'
  let A : Matrix (Fin (2 * n ^ 2 + 1)) (Fin ((d + 1) * (e + 1))) k₀ := .of fun l c =>
    ⟨(p l).1, (hp l).1⟩ ^ ((finProdFinEquiv.symm c).2 : ℕ) * ⟨(p l).2, (hp l).2.1⟩ ^ ((finProdFinEquiv.symm c).1 : ℕ)
  have hA : ∀ w, (A.map k₀.subtype).mulVec w = fun l => (bivariateOfCoeffs d e w).evalEval (p l).1 (p l).2 := fun w => by
    ext l
    simp only [Matrix.mulVec, dotProduct, bivariate_poly_evalEval]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [A]
  let v : Fin ((d + 1) * (e + 1)) → k := fun c =>
    (G.coeff (finProdFinEquiv.symm c).1).coeff (finProdFinEquiv.symm c).2
  have hAsUnivariate : bivariateOfCoeffs d e v = G := by
    ext i j
    by_cases hi : i ≤ d
    · by_cases hj : j ≤ e
      · have := bivariate_poly_coeff_coeff v ⟨i, by omega⟩ ⟨j, by omega⟩
        simp only [v, Equiv.symm_apply_apply] at this
        exact this
      · rw [coeff_eq_zero_of_natDegree_lt ((bivariate_poly_coeff_natDegree_le v i).trans_lt (by omega)),
          coeff_eq_zero_of_natDegree_lt ((he i).trans_lt (by omega))]
    · rw [coeff_eq_zero_of_natDegree_lt ((bivariate_poly_natDegree_le v).trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (show d < i by omega)]
  have hvNeZero : v ≠ 0 := fun h => hGNe19 (by rw [← hAsUnivariate, h]; simp [bivariateOfCoeffs])
  have hAv : (A.map k₀.subtype).mulVec v = 0 := by
    rw [hA, hAsUnivariate]
    ext l
    exact (hp l).2.2
  have hKernelSpan : ∀ w, (A.map k₀.subtype).mulVec w = 0 → ∃ a : k, w = a • v := by
    intro w hw
    rw [hA] at hw
    have hR : resultant G (bivariateOfCoeffs d e w) d d = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj
        (fun l => eval_resultant_eq_zero_of_common_root _ _ hdNeZero le_rfl (bivariate_poly_natDegree_le w) (hp l).2.2 (congrFun hw l)) ?_
      calc (resultant G (bivariateOfCoeffs d e w) d d).natDegree ≤ (d + d) * e :=
            nat_degree_resultant_le2 _ _ _ _ he (bivariate_poly_coeff_natDegree_le w)
        _ ≤ 2 * n ^ 2 := by nlinarith
        _ < Fintype.card (Fin (2 * n ^ 2 + 1)) := by simp
    obtain ⟨a, ha⟩ := eq_scalar_mul_of_resultant_zero hM hP ⟨i₀, mem_support_iff.mp hi₀, rfl⟩
      (bivariate_poly_natDegree_le w) (bivariate_poly_coeff_natDegree_le w) hR
    refine ⟨a, funext fun c => ?_⟩
    have := bivariate_poly_coeff_coeff w (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2
    rw [Prod.mk.eta, Equiv.apply_symm_apply, ha] at this
    simpa [v, coeff_C_mul] using this.symm
  obtain ⟨c, hc0, hc⟩ := ArithmeticCore.UniformDegreeBound2.kernel_line_descends_to_subfield k k₀ _ _ A v hvNeZero hAv hKernelSpan
  refine ⟨c, hc0, fun i j => ?_⟩
  by_cases hi : i ≤ d
  · by_cases hj : j ≤ e
    · have := hc (finProdFinEquiv (⟨i, by omega⟩, ⟨j, by omega⟩))
      simp only [v, Equiv.symm_apply_apply] at this
      exact this
    · rw [coeff_eq_zero_of_natDegree_lt ((he i).trans_lt (by omega)), mul_zero]
      exact zero_mem _
  · rw [coeff_eq_zero_of_natDegree_lt (show d < i by omega), coeff_zero, mul_zero]
    exact zero_mem _

end ArithmeticResults.Curves2
