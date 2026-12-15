/- Reading edition
Proves countability of Hecke partners, continuity of bivariate evaluation, density of
algebraic numbers and openness of the j-map, deriving algebraicity and Q̄-definability of
modular relations from Galois equivariance.
-/

import Mathlib
import P.AdditionalResults.B.BivariateDescentToAlgebraicNumbers
import P.AdditionalResults.J.JInvariantAnalyticProperties
import P.AdditionalResults.L.LatticeJInvariantProperties
import P.AdditionalResults.M.ModularPolynomialFromNorms

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.C

open Polynomial UpperHalfPlane

noncomputable section

namespace Rho

theorem countable_SL2Z : Countable (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
  Function.Injective.countable
    (f := fun (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (i j : Fin 2) => (γ : Matrix (Fin 2) (Fin 2) ℤ) i j)
    (fun _a _b h => Subtype.ext (Matrix.ext fun i j => congrFun (congrFun h i) j))

theorem modular_partners_countable (hPeriodInput6 : ModularUnlikelyIntersections.P.JFiberIsOrbit) (N : ℕ) (x : ℂ) :
    {y | IsModularRelated N x y}.Countable := by
  have := countable_SL2Z
  by_cases h : ∃ tauPoint : ℍ, jScaled tauPoint = x
  · obtain ⟨tauPoint, hRelationCondition⟩ := h
    have hsub : {y | IsModularRelated N x y} ⊆
        Set.range (fun γ : Matrix.SpecialLinearGroup (Fin 2) ℤ => jComplex ((N : ℂ) * ((γ • tauPoint : ℍ) : ℂ))) := by
      rintro y ⟨τ, τ', hτ', hx, hy⟩
      obtain ⟨γ, hγ⟩ := hPeriodInput6 tauPoint τ (hRelationCondition.trans hx)
      refine ⟨γ, ?_⟩
      show jComplex ((N : ℂ) * ((γ • tauPoint : ℍ) : ℂ)) = y
      rw [← hγ, ← hτ', jComplex_coe, hy]
    exact (Set.countable_range _).mono hsub
  · have he : {y | IsModularRelated N x y} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨τ, τ', -, hx, -⟩
      exact h ⟨τ, hx.symm⟩
    rw [he]
    exact Set.countable_empty

theorem finite_modular_relation_fiber (hPeriodInput6 : ModularUnlikelyIntersections.P.JFiberIsOrbit) (hModularPoly : ModularUnlikelyIntersections.J.ModularPolynomialExists) (N : ℕ) (hN : 1 ≤ N) (x : ℂ) :
    {y | IsModularRelated N x y}.Finite := by
  obtain ⟨Φ, -, hΦ⟩ := hModularPoly N hN
  have hSetEqRoots : {y | IsModularRelated N x y} = {y | (Φ.map (evalRingHom x)).IsRoot y} := by
    ext y
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, map_evalRingHom_eval, hΦ]
  have hNonzero : Φ.map (evalRingHom x) ≠ 0 := by
    intro h0
    apply not_countable_complex
    have : (Set.univ : Set ℂ) = {y | IsModularRelated N x y} := by
      rw [hSetEqRoots]
      ext y
      simp [h0]
    rw [this]
    exact modular_partners_countable hPeriodInput6 N x
  rw [hSetEqRoots]
  exact Polynomial.finite_setOfPred_isRoot hNonzero

end Rho

theorem modular_relation_algebraic_of_galois
    (hGaloisInvariant : ∀ (σ : ℂ →+* ℂ) (N : ℕ) (x y : ℂ), IsModularRelated N x y → IsModularRelated N (σ x) (σ y))
    (hOneLe2 : PointMorphisms) : ModularRelationPreservesAlgebraic := by
  intro N x y hxy hx
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    exact absurd hxy (not_isModularRelated_zero _ _)
  have hfin := Rho.finite_modular_relation_fiber ModularUnlikelyIntersections.J.j_fiber_eq_orbit_holds ModularUnlikelyIntersections.J.modular_polynomial_exists_spec N hN x
  have hYAlgOverAdjoin : IsAlgebraic (IntermediateField.adjoin ℚ ({x} : Set ℂ)) y := by
    by_contra hTrdeg2
    have hinf : (Set.range (fun m : ℤ => y + (m : ℂ))).Infinite :=
      Set.infinite_range_of_injective (fun a b h => by simpa using h)
    apply hinf
    apply hfin.subset
    rintro _ ⟨m, rfl⟩
    obtain ⟨σ, hσ⟩ := hOneLe2 (IntermediateField.adjoin ℚ ({x} : Set ℂ)) y hTrdeg2 m
    have hSigmaFixX : σ x = x :=
      σ.commutes (⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩ :
        IntermediateField.adjoin ℚ ({x} : Set ℂ))
    have h2 : IsModularRelated N (σ x) (σ y) := hGaloisInvariant (σ : ℂ →+* ℂ) N x y hxy
    rw [hSigmaFixX, hσ] at h2
    exact h2
  have : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ ({x} : Set ℂ)) :=
    IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
  exact hYAlgOverAdjoin.restrictScalars ℚ

end

end ModularUnlikelyIntersections.C


namespace ModularUnlikelyIntersections.C

open Polynomial

noncomputable section

theorem bivariate_linear_decomposition : PolynomialBoundOfLogDescent := by
  intro k _ _ Φ
  classical
  let cs : Finset ℂ :=
    Φ.support.biUnion (fun i => (Φ.coeff i).support.image (fun l => (Φ.coeff i).coeff l))
  let W : Submodule k ℂ := Submodule.span k (cs : Set ℂ)
  have hmem : ∀ i l, (Φ.coeff i).coeff l ∈ W := by
    intro i l
    by_cases h : (Φ.coeff i).coeff l = 0
    · rw [h]
      exact W.zero_mem
    · apply Submodule.subset_span
      have hi : i ∈ Φ.support := by
        rw [mem_support_iff]
        intro h'
        apply h
        rw [h', coeff_zero]
      have hl : l ∈ (Φ.coeff i).support := mem_support_iff.2 h
      exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_image.2 ⟨l, hl, rfl⟩⟩)
  have hfd : FiniteDimensional k W := FiniteDimensional.span_finset k cs
  let basisW := Module.finBasis k W
  let f : ℕ → ℕ → Fin (Module.finrank k W) → k := fun i l j => basisW.repr ⟨_, hmem i l⟩ j
  have hCoordZeroOfCoeffZero : ∀ i l j, (Φ.coeff i).coeff l = 0 → f i l j = 0 := by
    intro i l j h
    have h0 : (⟨_, hmem i l⟩ : W) = 0 := Subtype.ext h
    simp only [f, h0, map_zero, Finsupp.zero_apply]
  let Ψ : Fin (Module.finrank k W) → Polynomial (Polynomial k) := fun j =>
    ∑ i ∈ Φ.support, monomial i (∑ l ∈ (Φ.coeff i).support, monomial l (f i l j))
  have hΨ : ∀ j i l, ((Ψ j).coeff i).coeff l = f i l j := by
    intro j i l
    have h1 : (Ψ j).coeff i = if i ∈ Φ.support then
        ∑ l ∈ (Φ.coeff i).support, monomial l (f i l j) else 0 := by
      simp only [Ψ, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
    rw [h1]
    split_ifs with hi
    · simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
      split_ifs with hl
      · rfl
      · exact (hCoordZeroOfCoeffZero i l j (notMem_support_iff.1 hl)).symm
    · rw [coeff_zero]
      refine (hCoordZeroOfCoeffZero i l j ?_).symm
      rw [notMem_support_iff.1 hi, coeff_zero]
  refine ⟨Module.finrank k W, fun j => (basisW j : ℂ), Ψ, ?_, ?_⟩
  · exact basisW.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · ext i l
    have key : (Φ.coeff i).coeff l = ∑ j, f i l j • (basisW j : ℂ) := by
      calc (Φ.coeff i).coeff l = ((⟨_, hmem i l⟩ : W) : ℂ) := rfl
        _ = ((∑ j, basisW.repr ⟨_, hmem i l⟩ j • basisW j : W) : ℂ) := by rw [basisW.sum_repr]
        _ = ∑ j, f i l j • (basisW j : ℂ) := by
          rw [Submodule.coe_sum]
          rfl
    rw [key]
    simp only [finsetSum_coeff, coeff_C_mul, mapBivariate, coe_mapRingHom, coeff_map, hΨ,
      Algebra.smul_def]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end

end ModularUnlikelyIntersections.C


namespace ModularUnlikelyIntersections.C

open Polynomial UpperHalfPlane

noncomputable section

namespace Rho

theorem continuous_evalEval2 (p : Polynomial (Polynomial ℂ)) :
    Continuous (fun z : ℂ × ℂ => evalEval z.1 z.2 p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [evalEval_add]
    exact hp.add hq
  | monomial n a =>
    have h : (fun z : ℂ × ℂ => evalEval z.1 z.2 (monomial n a)) = fun z => a.eval z.1 * z.2 ^ n := by
      funext z
      simp [evalEval, eval_monomial]
    rw [h]
    exact (a.continuous.comp continuous_fst).mul (continuous_snd.pow n)

theorem algebraic_dense_in_complex (z : ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ w : ℂ, w ∈ algebraicClosure ℚ ℂ ∧ dist w z < ε := by
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show z.re - ε / 2 < z.re + ε / 2 by linarith)
  obtain ⟨q, hLowerLtQ, hQLtUpper⟩ := exists_rat_btwn (show z.im - ε / 2 < z.im + ε / 2 by linarith)
  refine ⟨(p : ℂ) + (q : ℂ) * Complex.I, ?_, ?_⟩
  · have hI : Complex.I ∈ algebraicClosure ℚ ℂ := by
      refine mem_algebraicClosure_iff.2 ⟨X ^ 2 + C 1, (monic_X_pow_add_C 1 two_ne_zero).ne_zero, ?_⟩
      simp
    exact add_mem (SubfieldClass.ratCast_mem _ p) (mul_mem (SubfieldClass.ratCast_mem _ q) hI)
  · rw [dist_eq_norm]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    have h1 : |((p : ℂ) + (q : ℂ) * Complex.I - z).re| < ε / 2 := by
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ratCast_re,
        Complex.ratCast_im, Complex.I_re, Complex.I_im]
      rw [abs_lt]
      constructor <;> linarith
    have h2 : |((p : ℂ) + (q : ℂ) * Complex.I - z).im| < ε / 2 := by
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ratCast_re,
        Complex.ratCast_im, Complex.I_re, Complex.I_im]
      rw [abs_lt]
      constructor <;> linarith
    linarith

theorem is_open_upper_half_plane3 : IsOpen upperHalf := isOpen_lt continuous_const Complex.continuous_im

theorem convex_upper_half_plane : Convex ℝ upperHalf := by
  intro u hu v hVImPos a b ha hb hab
  show 0 < (a • u + b • v).im
  have hu' : 0 < u.im := hu
  have hv' : 0 < v.im := hVImPos
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  rcases ha.lt_or_eq with ha' | ha'
  · nlinarith
  · subst ha'
    have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hv'

theorem jFunction_isOpenMap : ∀ s ⊆ upperHalf, IsOpen s → IsOpen (jComplex '' s) := by
  have han : AnalyticOnNhd ℂ jComplex upperHalf := (ModularUnlikelyIntersections.J.complex_structure_of_siegel_point.1.1).analyticOnNhd is_open_upper_half_plane3
  rcases han.is_constant_or_isOpen convex_upper_half_plane.isPreconnected with ⟨w, hw⟩ | h
  · exfalso
    obtain ⟨τ, hτ⟩ := ModularUnlikelyIntersections.J.siegel_action_properties (w + 1)
    have := hw (τ : ℂ) τ.im_pos
    rw [jComplex_coe, hτ] at this
    simp at this
  · exact h

end Rho

theorem componentwise_relation_of_algebraic (hG : ModularRelationPreservesAlgebraic) : ComponentwiseRelationVanishing := by
  intro N hN Φ hΦ q b Ψ hb hPsiEq
  subst hPsiEq
  intro x y
  constructor
  · rintro ⟨τ, τ', hτ', rfl, rfl⟩ j
    let g : ℂ → ℂ := fun u => evalEval (jComplex u) (jComplex ((N : ℂ) * u)) (mapBivariate AlgNumbers (Ψ j))
    have hjc : ContinuousOn jComplex upperHalf := (ModularUnlikelyIntersections.J.complex_structure_of_siegel_point.1.1).continuousOn
    have hmul : Set.MapsTo (fun u : ℂ => (N : ℂ) * u) upperHalf upperHalf := by
      intro u hu
      show 0 < ((N : ℂ) * u).im
      have hu' : 0 < u.im := hu
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
      exact mul_pos hN' hu'
    have hcont : ContinuousOn g upperHalf :=
      (Rho.continuous_evalEval2 (mapBivariate AlgNumbers (Ψ j))).comp_continuousOn
        (hjc.prodMk (hjc.comp (continuousOn_const.mul continuousOn_id) hmul))
    have hGZeroOn : ∀ u ∈ upperHalf, g u = 0 := by
      by_contra hNonzero
      push Not at hNonzero
      obtain ⟨u0, hu0, hg0⟩ := hNonzero
      set s : Set ℂ := upperHalf ∩ g ⁻¹' {0}ᶜ with hsDef2
      have hs : IsOpen s := hcont.isOpen_inter_preimage Rho.is_open_upper_half_plane3 isOpen_compl_singleton
      have hopen := Rho.jFunction_isOpenMap s Set.inter_subset_left hs
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (jComplex u0) ⟨u0, ⟨hu0, hg0⟩, rfl⟩
      obtain ⟨w, hWMem, hWClose⟩ := Rho.algebraic_dense_in_complex (jComplex u0) ε hε
      obtain ⟨u1, ⟨hu1, hg1⟩, hw⟩ := hball hWClose
      have hUImPos : 0 < u1.im := hu1
      have hMulImPos : 0 < ((N : ℂ) * u1).im := hmul hu1
      have hrel : IsModularRelated N (jComplex u1) (jComplex ((N : ℂ) * u1)) := by
        refine ⟨UpperHalfPlane.mk u1 hUImPos, UpperHalfPlane.mk _ hMulImPos, ?_, ?_, ?_⟩
        · simp only
        · rw [← jComplex_coe, UpperHalfPlane.coe_mk]
        · rw [← jComplex_coe, UpperHalfPlane.coe_mk]
      have hx1 : jComplex u1 ∈ algebraicClosure ℚ ℂ := hw ▸ hWMem
      have hy1 : jComplex ((N : ℂ) * u1) ∈ algebraicClosure ℚ ℂ := modular_partner_algebraic hG N _ _ hrel hx1
      have hPolyRelation := (hΦ _ _).2 hrel
      have hCoeffRelation := (evalEval_linear_combination_eq_zero_iff AlgNumbers b Ψ hb ⟨_, hx1⟩ ⟨_, hy1⟩).1 hPolyRelation j
      apply hg1
      show evalEval (jComplex u1) (jComplex ((N : ℂ) * u1)) (mapBivariate AlgNumbers (Ψ j)) = 0
      have he := evalEval_mapBivariate_algebraMap AlgNumbers ⟨_, hx1⟩ ⟨_, hy1⟩ (Ψ j)
      rw [hCoeffRelation, map_zero] at he
      exact he
    have h0 := hGZeroOn (τ : ℂ) τ.im_pos
    have hScaledTauEq : jComplex ((N : ℂ) * (τ : ℂ)) = jScaled τ' := by rw [← hτ', jComplex_coe]
    show evalEval (jScaled τ) (jScaled τ') (mapBivariate AlgNumbers (Ψ j)) = 0
    rw [← hScaledTauEq, ← jComplex_coe]
    exact h0
  · intro h
    rw [← hΦ, evalEval_finsetSum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [evalEval_mul, h j, mul_zero]

theorem relation_defined_over_qbar_of_galois
    (hGaloisInvariant : ∀ (σ : ℂ →+* ℂ) (N : ℕ) (x y : ℂ), IsModularRelated N x y → IsModularRelated N (σ x) (σ y))
    (hOneLe2 : PointMorphisms) : FieldEmbeddingTransfer :=
  relation_defined_over_qbar ModularUnlikelyIntersections.J.modular_polynomial_exists_spec bivariate_linear_decomposition (componentwise_relation_of_algebraic (modular_relation_algebraic_of_galois hGaloisInvariant hOneLe2))

end

end ModularUnlikelyIntersections.C
