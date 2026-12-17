/- Reading edition
Chooses an exponent and a filtration degree depending only on the numbers of roots and
coordinates and on the weight bound. For every prime and field setup satisfying the stated
root and evaluation hypotheses, a Frobenius power of the constant coefficient of a sum of
root derivative product powers, times the common evaluation value, lies in the evaluated
filtration at the chosen degree.
-/

import P.ExplicitBounds.W.WittWeightArithmeticAndEvaluation
import P.ExplicitBounds.R.RecursiveSimpleWittRootBound
import P.ExplicitBounds.C.ClearingTeichmullerInverseDenominators
import P.ExplicitBounds.F.FilteredSumsOverPolynomialRoots
import P.ExplicitBounds.W.WittPolynomialCoefficientFormula

section

noncomputable section

namespace ArithBounds.WittChartReduction

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials Polynomial

section Roots

variable {p : ℕ} [Fact p.Prime] {Ω : Type} [CommRing Ω] {N : ℕ}

private theorem coeff_zero_pow {R : Type} [CommRing R] (a : WittVector p R) (m : ℕ) :
    (a ^ m).coeff 0 = a.coeff 0 ^ m := by
  rw [← WittVector.constantCoeff_apply, map_pow, WittVector.constantCoeff_apply]

private abbrev wittProjection (i : Fin N) : WittVector p (Fin N → Ω) →+* WittVector p Ω :=
  WittVector.map (Pi.evalRingHom (fun _ : Fin N => Ω) i)

private abbrev wittDiagonal : WittVector p Ω →+* WittVector p (Fin N → Ω) :=
  WittVector.map (Pi.constRingHom (Fin N) Ω)

private theorem coeff_apply_eq_coeff_proj (a : WittVector p (Fin N → Ω)) (j : ℕ) (i : Fin N) :
    a.coeff j i = (wittProjection i a).coeff j := by
  simp [WittVector.map_coeff]

private theorem witt_ext_of_projection_eq {a b : WittVector p (Fin N → Ω)}
    (h : ∀ i, wittProjection i a = wittProjection i b) : a = b :=
  WittVector.ext fun j => funext fun i => by rw [coeff_apply_eq_coeff_proj, coeff_apply_eq_coeff_proj, h]

private theorem witt_projection_diagonal (i : Fin N) (a : WittVector p Ω) :
    wittProjection i (wittDiagonal a) = a :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem witt_projection_mk_family (i : Fin N) (f : Fin N → WittVector p Ω) :
    wittProjection i (WittVector.mk p fun j i => (f i).coeff j) = f i :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem witt_projection_eval_diagonal (i : Fin N) (q : (WittVector p Ω)[X]) (t : WittVector p (Fin N → Ω)) :
    wittProjection i ((q.map wittDiagonal).eval t) = q.eval (wittProjection i t) := by
  rw [← eval₂_at_apply, ← eval_map, Polynomial.map_map]
  congr 1
  have : (wittProjection (p := p) (Ω := Ω) i).comp wittDiagonal = RingHom.id _ :=
    RingHom.ext (witt_projection_diagonal i)
  rw [this, Polynomial.map_id]

private theorem coeff_zero_sum_mul_pow_apply {M : ℕ} (c : Fin (M + 1) → WittVector p Ω)
    (I : WittVector p (Fin N → Ω)) (i : Fin N) :
    (∑ j : Fin (M + 1), wittDiagonal (c j) * I ^ (j : ℕ)).coeff 0 i =
      ∑ j : Fin (M + 1), (c j).coeff 0 * I.coeff 0 i ^ (j : ℕ) := by
  rw [← WittVector.constantCoeff_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, WittVector.constantCoeff_apply,
    WittVector.constantCoeff_apply, WittVector.map_coeff]
  rfl

end Roots

private theorem sum_mul_inv_pow_eq_of_reversed {F : Type} [Field F] {M : ℕ} {t z : F} (c : Fin (M + 1) → F)
    (ht : t ≠ 0) (h : t ^ M * z = ∑ j : Fin (M + 1), c j * t ^ (M - j)) :
    ∑ j : Fin (M + 1), c j * t⁻¹ ^ (j : ℕ) = z := by
  apply mul_left_cancel₀ (pow_ne_zero M ht)
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_sub₀ _ ht (Nat.lt_succ_iff.1 j.2), inv_pow]
  ring

theorem exists_uniform_root_filtration_bound (N M n k : ℕ) (hn : 0 < n) :
    ∃ E k' : ℕ, 0 < E ∧ ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type)
      [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
      (Z : Fin N → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η) (R : CoordPolynomial K fun _ : ζ => n) (y : Ω),
      (∀ i, (rootDerivativeProduct ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) → R ∈ weightAtMost p _ K 1 k →
      (∀ i, y = ev K _ (Z i) R) →
      (∑ i, rootDerivativeProduct ε i ^ E).coeff 0 ^ p ^ (n - 1) * y ∈ evaluatedFiltration p K n x k' := by
  obtain ⟨c₂, hc₂⟩ := simple_root_weight_bound N 2 n
  obtain ⟨c₄, hc₄⟩ := simple_root_weight_bound 1 (1 + M * c₂ + M * (N + 2)) n
  refine ⟨c₄ * k + 1, (N + 2 + 1) * (c₄ * k + 1), Nat.succ_pos _, ?_⟩
  intro p _ K _ _ η ζ Ω _ _ x ε Z a R y hw hx hZ hR hy
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have gen : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)) (l : ι),
      wittWeightAtMost p K n F ((1 : ℕ) : ℝ) (F l) := fun F l => by
    rw [Nat.cast_one]; exact witt_weight_at_most_one_generator K n F l
  obtain ⟨g, hg⟩ : ∃ g : (WittVector p Ω)[X], g = ∏ i, (X - C (ε i)) := ⟨_, rfl⟩
  have hgm : g.Monic := hg ▸ monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)
  have hDegG : g.natDegree = N := by
    rw [hg, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)]; simp
  obtain ⟨e, he⟩ : ∃ e : Fin N → Ω, e = fun i => (ε i).coeff 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin N → Ω, d = fun i => ((derivative g).eval (ε i)).coeff 0 := ⟨_, rfl⟩
  obtain ⟨v, hvEq⟩ : ∃ v : Fin N → Ω, v = fun i => (rootDerivativeProduct ε i).coeff 0 := ⟨_, rfl⟩
  have hvMul : ∀ i, v i = d i * e i := fun i => by
    simp only [hvEq, hd, he, rootDerivativeProduct, ← hg, WittVector.mul_coeff_zero]
  have hvNe : ∀ i, v i ≠ 0 := fun i => by rw [hvEq]; exact hw i
  have hdNeZero : ∀ i, d i ≠ 0 := fun i => left_ne_zero_of_mul (hvMul i ▸ hvNe i)
  have he0 : ∀ i, e i ≠ 0 := fun i => right_ne_zero_of_mul (hvMul i ▸ hvNe i)
  obtain ⟨u₀, hu0Def⟩ : ∃ u₀ : Fin N → Ω, u₀ = fun i => (v i)⁻¹ := ⟨_, rfl⟩
  have hvu : v * u₀ = 1 := funext fun i => by
    simp only [Pi.mul_apply, Pi.one_apply, hu0Def]; exact mul_inv_cancel₀ (hvNe i)
  have hGCoeffWeight : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, wittWeightAtMost p K n F ((1 : ℕ) : ℝ) (wittDiagonal (x l))) →
        ∀ m, wittWeightAtMost p K n F ((1 : ℕ) : ℝ) ((g.map wittDiagonal).coeff m) := by
    intro ι F hF m
    rw [coeff_map]
    rcases lt_trichotomy m N with hm | hm | hm
    · obtain ⟨l, hl⟩ := hx m hm
      rw [← hg] at hl; rw [hl]; exact hF l
    · rw [hm, show g.coeff N = 1 from hDegG ▸ hgm.coeff_natDegree, map_one]
      simpa using (witt_weight_at_most_zero_int_cast K n F 1).mono (Nat.cast_nonneg 1)
    · rw [coeff_eq_zero_of_natDegree_lt (hDegG ▸ hm), map_zero]; exact witt_weight_at_most_zero K n F _
  have hDerivCoeffWeight : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, wittWeightAtMost p K n F ((1 : ℕ) : ℝ) (wittDiagonal (x l))) →
        ∀ m, wittWeightAtMost p K n F ((1 : ℕ) : ℝ) (((derivative g).map wittDiagonal).coeff m) := by
    intro ι F hF m
    rw [← derivative_map, coeff_derivative]
    have h1 : wittWeightAtMost p K n F ((0 : ℕ) : ℝ) ((m : WittVector p (Fin N → Ω)) + 1) := by
      simpa using witt_weight_at_most_zero_int_cast K n F (m + 1)
    simpa using (hGCoeffWeight F hF (m + 1)).mul h1
  have hMapDegreeLe : (g.map (wittDiagonal (N := N))).natDegree ≤ N := natDegree_map_le.trans hDegG.le
  have hMapDerivativeDegreeLe : ((derivative g).map (wittDiagonal (N := N))).natDegree ≤ N :=
    natDegree_map_le.trans ((natDegree_derivative_le g).trans (by rw [hDegG]; exact Nat.sub_le N 1))
  have hDerivEvalWeight : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      wittWeightAtMost p K n F ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) →
        (∀ l, wittWeightAtMost p K n F ((1 : ℕ) : ℝ) (wittDiagonal (x l))) →
        wittWeightAtMost p K n F ((N + 1) * 1 : ℕ)
          (((derivative g).map wittDiagonal).eval (WittVector.teichmuller p e)) :=
    fun F hTeichEWeight hF => wittWeightAtMost.eval _ (hDerivCoeffWeight F hF) hTeichEWeight hMapDerivativeDegreeLe
  have hDerivEvalCoeffZero : (((derivative g).map wittDiagonal).eval (WittVector.teichmuller p e)).coeff 0 = d :=
    funext fun i => by
      rw [coeff_apply_eq_coeff_proj, witt_projection_eval_diagonal]
      simp only [wittProjection, WittVector.map_teichmuller, hd]
      exact ArithBounds.WittRootLifting.eval_coeff_zero_congr _ (by simp [WittVector.teichmuller_coeff_zero, he])
  have hΛ : (((derivative g).map wittDiagonal).eval (WittVector.teichmuller p e) *
      WittVector.teichmuller p e).coeff 0 = v := by
    rw [WittVector.mul_coeff_zero, hDerivEvalCoeffZero, WittVector.teichmuller_coeff_zero]
    funext i; exact (hvMul i).symm
  set F₁ : Option η → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p e) fun l => wittDiagonal (x l)
  set F₂ : Option (Option η) → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u₀) F₁
  have hFOneTeichE : wittWeightAtMost p K n F₁ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) := gen F₁ none
  have hFTwoTeichU : wittWeightAtMost p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p u₀) := gen F₂ none
  have hFTwoTeichE : wittWeightAtMost p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) := gen F₂ (some none)
  have hFOneMapX : ∀ l, wittWeightAtMost p K n F₁ ((1 : ℕ) : ℝ) (wittDiagonal (x l)) := fun l => gen F₁ (some l)
  have hFTwoMapX : ∀ l, wittWeightAtMost p K n F₂ ((1 : ℕ) : ℝ) (wittDiagonal (x l)) :=
    fun l => gen F₂ (some (some l))
  have hv₁ : wittWeightAtMost p K n F₁ ((N + 2 : ℕ) : ℝ) (WittVector.teichmuller p v) := by
    have h := ((hDerivEvalWeight F₁ hFOneTeichE hFOneMapX).mul hFOneTeichE).teichmuller_coeff_zero2
    rw [hΛ] at h
    exact h.mono (Nat.cast_le.2 (by omega))
  set derivEvalProd := ((derivative g).map wittDiagonal).eval (WittVector.teichmuller p e) *
    WittVector.teichmuller p u₀ with hIndicator
  have hI : wittWeightAtMost p K n F₂ ((N + 2 : ℕ) : ℝ) derivEvalProd :=
    ((hDerivEvalWeight F₂ hFTwoTeichE hFTwoMapX).mul hFTwoTeichU).mono (Nat.cast_le.2 (by omega))
  have hI0 : derivEvalProd.coeff 0 = fun i => (e i)⁻¹ := by
    rw [hIndicator, WittVector.mul_coeff_zero, hDerivEvalCoeffZero, WittVector.teichmuller_coeff_zero]
    funext i
    simp only [Pi.mul_apply, hu0Def]
    rw [hvMul i, mul_inv, ← mul_assoc, mul_inv_cancel₀ (hdNeZero i), one_mul]
  set epsWitt : WittVector p (Fin N → Ω) := WittVector.mk p fun j i => (ε i).coeff j with hEpsEq
  have hε0 : epsWitt.coeff 0 = e := by rw [hEpsEq, WittVector.coeff_mk, he]
  have hDerivEpsCoeffZero : (((derivative g).map wittDiagonal).eval epsWitt).coeff 0 = d := funext fun i => by
    rw [coeff_apply_eq_coeff_proj, witt_projection_eval_diagonal, hEpsEq, witt_projection_mk_family, hd]
  have hFTwoEpsWitt : wittWeightAtMost p K n F₂ c₂ epsWitt := by
    refine hc₂ p K _ _ F₂ (g.map wittDiagonal) epsWitt (e * u₀) hMapDegreeLe
      (fun m => (hGCoeffWeight F₂ hFTwoMapX m).mono (by norm_num)) ?_ ?_ ?_ ?_
    · refine witt_ext_of_projection_eq fun i => ?_
      rw [witt_projection_eval_diagonal, hEpsEq, witt_projection_mk_family, map_zero, hg, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    · rw [derivative_map, hDerivEpsCoeffZero]
      funext i
      simp only [Pi.mul_apply, Pi.one_apply, hu0Def]
      rw [hvMul i, mul_inv, mul_comm (d i)⁻¹, ← mul_assoc, mul_inv_cancel₀ (he0 i), one_mul,
        inv_mul_cancel₀ (hdNeZero i)]
    · rw [hε0]; exact hFTwoTeichE.mono (by norm_num)
    · rw [map_mul]; exact (hFTwoTeichE.mul hFTwoTeichU).mono (by norm_num)
  set zWitt : ζ → WittVector p (Fin N → Ω) := fun w => WittVector.mk p fun j i => (Z i w).coeff j
    with hZAux4
  have hSumCoeffZero : ∀ w, (∑ j : Fin (M + 1), wittDiagonal (x (a w j)) * derivEvalProd ^ (j : ℕ)).coeff 0 =
      (zWitt w).coeff 0 := fun w => by
    funext i
    rw [coeff_zero_sum_mul_pow_apply, hI0]
    simp only [hZAux4, WittVector.coeff_mk, he]
    have hz := congrArg WittVector.constantCoeff (hZ i w)
    simp only [map_mul, map_pow, map_sum, WittVector.constantCoeff_apply] at hz
    exact sum_mul_inv_pow_eq_of_reversed _ (by simpa [he] using he0 i) hz
  have hZc : ∀ w, wittWeightAtMost p K n F₂ c₄ (zWitt w) := fun w => by
    have hA : wittWeightAtMost p K n F₂ (M * c₂ : ℕ) (epsWitt ^ M) := hFTwoEpsWitt.pow M
    have hB : wittWeightAtMost p K n F₂ (1 + M * c₂ : ℕ)
        (-(∑ j : Fin (M + 1), wittDiagonal (x (a w j)) * epsWitt ^ (M - j))) :=
      wittWeightAtMost.neg2 <| witt_weight_at_most_sum _ _ fun j _ => ((hFTwoMapX _).mul (hFTwoEpsWitt.pow (M - j))).mono
        (Nat.cast_le.2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _))
    have hΨ : wittWeightAtMost p K n F₂ (1 + M * (N + 2) : ℕ)
        (∑ j : Fin (M + 1), wittDiagonal (x (a w j)) * derivEvalProd ^ (j : ℕ)) :=
      witt_weight_at_most_sum _ _ fun j _ => ((hFTwoMapX _).mul (hI.pow j)).mono (Nat.cast_le.2
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 j.2)) _))
    refine hc₄ p K _ _ F₂
      (C (epsWitt ^ M) * X + C (-(∑ j : Fin (M + 1), wittDiagonal (x (a w j)) * epsWitt ^ (M - j))))
      (zWitt w) ((derivEvalProd ^ M).coeff 0) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      refine wittWeightAtMost.add ?_ ?_
      · split_ifs
        · exact hA.mono (Nat.cast_le.2 ((Nat.le_add_left _ 1).trans (Nat.le_add_right _ _)))
        · exact witt_weight_at_most_zero K n F₂ _
      · split_ifs
        · exact hB.mono (Nat.cast_le.2 (Nat.le_add_right _ _))
        · exact witt_weight_at_most_zero K n F₂ _
    · refine witt_ext_of_projection_eq fun i => ?_
      rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
      simp only [map_add, map_mul, map_pow, map_neg, map_sum, map_zero, hEpsEq, hZAux4, witt_projection_mk_family,
        witt_projection_diagonal]
      rw [hZ i w, add_neg_cancel]
    · simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [coeff_zero_pow, coeff_zero_pow, hI0, hε0, ← mul_pow]
      have h1 : (fun i => (e i)⁻¹) * e = 1 := funext fun i => inv_mul_cancel₀ (he0 i)
      rw [h1, one_pow]
    · rw [← hSumCoeffZero w]
      exact hΨ.teichmuller_coeff_zero2.mono
        (Nat.cast_le.2 (Nat.add_le_add_right (Nat.le_add_right 1 _) _))
    · exact (hI.pow M).teichmuller_coeff_zero2.mono (Nat.cast_le.2 (Nat.le_add_left _ _))
  have hEvalEqConstY : ev K (fun _ : ζ => n) zWitt R = fun _ => y := funext fun i => by
    change Pi.evalAlgHom K (fun _ => Ω) i (ev K _ zWitt R) = y
    rw [hy i]
    unfold ev
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 1
  have hmem : (fun _ => y : Fin N → Ω) ∈ evaluatedFiltration p K n F₂ ((c₄ * k + 1 : ℕ) : ℝ) := by
    have h := evaluated_filtration_le_of_witt_weight hZc k (Submodule.mem_map_of_mem hR)
    rw [AlgHom.toLinearMap_apply, hEvalEqConstY] at h
    exact monotone4 p K n F₂ (by push_cast; linarith) h
  have hWittEstimate := clear_teichmuller_inverse_weight p K n (Option η) (Fin N → Ω) F₁ v u₀ (N + 2) (c₄ * k + 1) hn hvu hv₁ _
    hmem
  have hCoeffRep : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0 := by
    intro j hj
    obtain ⟨l, hl⟩ := hx j hj
    refine ⟨l, ?_⟩
    have h : ∏ i, (X - C (e i)) = (∏ i, (X - C (ε i))).map WittVector.constantCoeff := by
      simp [Polynomial.map_prod, he]
    rw [h, coeff_map, hl, WittVector.constantCoeff_apply]
  have h1 : (∑ i, rootDerivativeProduct ε i ^ (c₄ * k + 1)).coeff 0 = ∑ i, v i ^ (c₄ * k + 1) := by
    rw [← WittVector.constantCoeff_apply, map_sum]
    simp only [map_pow, WittVector.constantCoeff_apply, hvEq]
  rw [h1, sum_pow_char_pow (p := p), Finset.sum_mul]
  convert sum_mem_filtration_of_adjoined_root x e hn hCoeffRep hWittEstimate using 2 with i
  simp only [Pi.mul_apply, Pi.pow_apply, pow_mul]

end ArithBounds.WittChartReduction
