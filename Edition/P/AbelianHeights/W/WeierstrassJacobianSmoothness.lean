/- Reading edition
Shows that an ideal containing a unit-discriminant Weierstrass polynomial, a chart
coordinate equation, and its partial derivatives is the unit ideal, and proves smoothness
of affine Weierstrass charts.
-/

import P.AbelianHeights.G.GoodReductionAbelianVarietyStatements
import P.AdditionalResults.C.CotangentLiftingAndFormalSmoothness

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open MvPolynomial

namespace WeierstrassChartSmooth

theorem nonsingular_of_discr_ne_zero {F : Type*} [Field F] (W : WeierstrassCurve.Projective F)
    (hΔ : W.Δ ≠ 0) {P : Fin 3 → F} (hP : P ≠ 0) (h : W.Equation P) : W.Nonsingular P := by
  by_cases hz : P 2 = 0
  · have hx : P 0 = 0 := by
      have h' := (WeierstrassCurve.Projective.equation_iff P).mp h
      simp only [hz, mul_zero, add_zero, zero_pow (two_ne_zero), pow_two] at h'
      exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp (by linear_combination -h')
    have hy : P 1 ≠ 0 := fun hy ↦ hP (funext fun i ↦ by fin_cases i <;> simp [hx, hy, hz])
    rw [WeierstrassCurve.Projective.nonsingular_of_Z_eq_zero hz]
    refine ⟨h, Or.inr ?_⟩
    simpa [hx] using hy
  · rw [WeierstrassCurve.Projective.nonsingular_of_Z_ne_zero hz]
    exact (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
      ((WeierstrassCurve.Projective.equation_of_Z_ne_zero hz).mp h)

theorem jacobian_ideal_eq_top {O : Type*} [CommRing O] (W : WeierstrassCurve.Projective O)
    (hΔ : IsUnit W.Δ) (k : Fin 3) (J : Ideal (MvPolynomial (Fin 3) O)) (hF : W.polynomial ∈ J)
    (hk : X k - 1 ∈ J) (hj : ∀ j, j ≠ k → pderiv j W.polynomial ∈ J) : J = ⊤ := by
  by_contra hIndexJ
  obtain ⟨m, hm, hJLeM⟩ := Ideal.exists_le_maximal J hIndexJ
  letI := Ideal.Quotient.field m
  set g := Ideal.Quotient.mk m
  set π : O →+* MvPolynomial (Fin 3) O ⧸ m := g.comp C
  set y : Fin 3 → MvPolynomial (Fin 3) O ⧸ m := fun i ↦ g (X i)
  have hg : ∀ p : MvPolynomial (Fin 3) O, eval y (p.map π) = g p := by
    intro p
    rw [eval_map]
    induction p using MvPolynomial.induction_on with
    | C a => simp [π]
    | add p q hp hq => simp [eval₂_add, hp, hq]
    | mul_X p i hp => simp [eval₂_mul, hp, y]
  have h0 : ∀ p ∈ J, g p = 0 := fun p hp ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hJLeM hp)
  have hyk : y k = 1 := by
    have := h0 _ hk
    rwa [map_sub, map_one, sub_eq_zero] at this
  set W' := W.map π
  have hDiscNe : W'.Δ ≠ 0 := by
    have e : W'.Δ = π W.Δ := WeierstrassCurve.map_Δ _ _
    rw [e]
    exact (hΔ.map π).ne_zero
  have hE : eval y W'.polynomial = 0 := by
    rw [WeierstrassCurve.Projective.map_polynomial, hg]
    exact h0 _ hF
  have hj' : ∀ j, j ≠ k → eval y (pderiv j W'.polynomial) = 0 := fun j hjk ↦ by
    rw [WeierstrassCurve.Projective.map_polynomial, pderiv_map, hg]
    exact h0 _ (hj j hjk)
  have hPderivK : eval y (pderiv k W'.polynomial) = 0 := by
    have hrel := W'.polynomial_relation y
    have hsum : ∑ i, y i * eval y (pderiv i W'.polynomial) = 0 := by
      rw [Fin.sum_univ_three]
      exact (hrel.symm.trans (by rw [hE, mul_zero]) : _)
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by rw [hj' j hjk, mul_zero]) (by simp), hyk,
      one_mul] at hsum
    exact hsum
  have hPderivAll : ∀ j, eval y (pderiv j W'.polynomial) = 0 := fun j ↦ by
    by_cases hjk : j = k
    · exact hjk ▸ hPderivK
    · exact hj' j hjk
  have hy0 : y ≠ 0 := fun h ↦ by
    have := congrFun h k
    rw [hyk] at this
    exact one_ne_zero this
  have hns := nonsingular_of_discr_ne_zero W' hDiscNe hy0 hE
  unfold WeierstrassCurve.Projective.Nonsingular at hns
  rcases hns.2 with h | h | h
  · exact h (hPderivAll 0)
  · exact h (hPderivAll 1)
  · exact h (hPderivAll 2)

theorem pderiv_mem_jacobian_ideal {O : Type*} [CommRing O] (F : MvPolynomial (Fin 3) O)
    {j k : Fin 3} (hjk : j ≠ k) :
    pderiv j F ∈ CotangentLifting.cotangentLiftingIdeal O (Ideal.span {F, X k - 1}) := by
  set I : Ideal (MvPolynomial (Fin 3) O) := Ideal.span {F, X k - 1}
  have hFI : F ∈ I := Ideal.subset_span (by simp)
  have hXkSubMem : X k - 1 ∈ I := Ideal.subset_span (by simp)
  set u : I.Cotangent := I.toCotangent ⟨F, hFI⟩
  set v : I.Cotangent := I.toCotangent ⟨X k - 1, hXkSubMem⟩
  let δ : Derivation O (MvPolynomial (Fin 3) O) I.Cotangent :=
    (LinearMap.toSpanSingleton _ _ (u - pderiv k F • v)).compDer (pderiv j) +
      (LinearMap.toSpanSingleton _ _ (pderiv j F • v)).compDer (pderiv k)
  have hδ : ∀ p, δ p = pderiv j p • (u - pderiv k F • v) + pderiv k p • (pderiv j F • v) := by
    intro p
    simp [δ, Derivation.coe_comp, LinearMap.toSpanSingleton_apply]
  have hDeltaF : δ F = pderiv j F • u := by
    rw [hδ, smul_sub, smul_smul, smul_smul, mul_comm (pderiv k F)]
    abel
  have hDeltaX : δ (X k - 1) = pderiv j F • v := by
    rw [hδ]
    simp [pderiv_X, Pi.single_apply, hjk]
  refine ⟨δ, fun ⟨f, hf⟩ ↦ ?_⟩
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hf
  have e : I.toCotangent ⟨a * F + b * (X k - 1), hf⟩ = a • u + b • v := by
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg _ (Subtype.ext (by simp only [Submodule.coe_add, Submodule.coe_smul, smul_eq_mul]))
  change δ (a * F + b * (X k - 1)) = _
  rw [e, map_add, Derivation.leibniz, Derivation.leibniz, hDeltaF, hDeltaX,
    Ideal.Cotangent.smul_eq_zero_of_mem hFI, Ideal.Cotangent.smul_eq_zero_of_mem hXkSubMem]
  simp only [add_zero, smul_add, smul_smul, mul_comm a, mul_comm b]

end WeierstrassChartSmooth

open WeierstrassChartSmooth in
theorem weierstrass_chart_smooth : WeierstrassChartSmooth := by
  intro O B _ _ _ W k φ hΔ hφ hPhiProp
  let : Algebra (MvPolynomial (Fin 3) O) B := φ.toRingHom.toAlgebra
  have : IsScalarTower O (MvPolynomial (Fin 3) O) B :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (φ.commutes a).symm
  have hKerEq : RingHom.ker (algebraMap (MvPolynomial (Fin 3) O) B) =
      Ideal.span {W.polynomial, X k - 1} := hPhiProp
  have hfp : Algebra.FinitePresentation O B :=
    Algebra.FinitePresentation.of_surjective (f := φ) hφ (by
      change (RingHom.ker (algebraMap (MvPolynomial (Fin 3) O) B)).FG
      rw [hKerEq]
      exact Submodule.fg_span (Set.toFinite _))
  have h1 : (1 : MvPolynomial (Fin 3) O) ∈
      CotangentLifting.cotangentLiftingIdeal O (RingHom.ker (algebraMap (MvPolynomial (Fin 3) O) B)) := by
    rw [hKerEq, jacobian_ideal_eq_top W hΔ k _
      (CotangentLifting.le_cotangentLiftingIdeal (P := O) _ (Ideal.subset_span (by simp)))
      (CotangentLifting.le_cotangentLiftingIdeal (P := O) _ (Ideal.subset_span (by simp)))
      (fun j hj ↦ pderiv_mem_jacobian_ideal _ hj)]
    exact Submodule.mem_top
  exact ⟨CotangentLifting.formallySmooth_of_one_mem_lifting hφ h1, hfp⟩

end ArithmeticCore.AbelianHeights2.Dual
