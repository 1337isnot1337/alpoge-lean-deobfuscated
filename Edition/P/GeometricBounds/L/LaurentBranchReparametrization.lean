/- Reading edition
Normalizes one coordinate and constructs a Laurent series automorphism scaling leading
coefficients that identifies the algebras of two branches at the same nonsingular
projective point.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework
import P.GeometricBounds.L.LaurentDerivativeChainRule
import P.GeometricBounds.P.PlaneCoordinateSubalgebraInvariance
import P.GeometricBounds.P.PowerSeriesSubalgebraInLaurentSeries
import P.GeometricBounds.S.SingleCoordinateFormalImplicitFunction

noncomputable section

open MvPolynomial Matrix
open scoped LaurentSeries
open HahnSeries (single)


namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.BranchReparametrization
open Genus2 PowerSeriesSubalgebra

variable {R : Type} [CommRing R]

private lemma coeff_derivative7 (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = ((n + 1 : ℤ) : R) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
    Ring.choose_one_right, zsmul_eq_mul]

private lemma derivative_mem_powerSeries {f : R⸨X⸩} (hf : f ∈ powerSeriesSubalgebra R) :
    LaurentSeries.derivative R f ∈ powerSeriesSubalgebra R := by
  rw [mem_powerSeriesSubalgebra_iff] at hf ⊢
  intro n hn
  rw [coeff_derivative7]
  rcases lt_or_eq_of_le (show n + 1 ≤ 0 by omega) with h | h
  · rw [hf _ h, mul_zero]
  · rw [h, Int.cast_zero, zero_mul]

private lemma coeff_one_mul2 {a b : R⸨X⸩} (ha : a ∈ powerSeriesSubalgebra R) (hb : b ∈ powerSeriesSubalgebra R) :
    (a * b).coeff 1 = a.coeff 1 * b.coeff 0 + a.coeff 0 * b.coeff 1 := by
  have h := congrArg (fun f : R⸨X⸩ => f.coeff 0)
    (setup8.LaurentBranchProperties.LaurentDerivativeChainRule.derivative_mul4 a b)
  simp only [HahnSeries.coeff_add] at h
  rw [mul_coeff_zero_of_mem (derivative_mem_powerSeries ha) hb, mul_coeff_zero_of_mem ha (derivative_mem_powerSeries hb),
    coeff_derivative7, coeff_derivative7, coeff_derivative7] at h
  simpa using h

private lemma cross_apply_cyclic {A : Type} [CommRing A] (a b : Fin 3 → A) (l : Fin 3) :
    (a ⨯₃ b) l = a (l + 1) * b (l + 2) - a (l + 2) * b (l + 1) := by
  fin_cases l <;> simp [cross_apply]

private lemma aeval_mul_of_homogeneous6 {A : Type} [CommRing A] [Algebra R A] {σ : Type}
    {P : MvPolynomial σ R} {n : ℕ} (hP : P.IsHomogeneous n) (u : A) (v : σ → A) :
    aeval (fun j => u * v j) P = u ^ n * aeval v P := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hPd := hP (mem_support_iff.1 hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have : ∑ j ∈ d.support, d j = n := by
    rw [← hPd, Finsupp.weight_apply, Finsupp.sum]
    simp
  rw [this]
  ring

private lemma branch_first_coeff_identity {G : CoordDual R} {x : Fin 3 → R} {X : Fin 3 → R⸨X⸩} {ρ : R⸨X⸩}
    (h : IsLaurentParametrization2 G x X ρ) (l : Fin 3) :
    x (l + 1) * (X (l + 2)).coeff 1 - x (l + 2) * (X (l + 1)).coeff 1 =
      ρ.coeff 0 * aeval x (pderiv l G) := by
  have hX : ∀ j, X j ∈ powerSeriesSubalgebra R := fun j => mem_powerSeriesSubalgebra_iff.2 (h.2.1 j).2
  have hρ : ρ ∈ powerSeriesSubalgebra R := mem_powerSeriesSubalgebra_iff.2 h.2.2.1
  have h1 := congrArg (fun f : R⸨X⸩ => f.coeff 0) (congrFun h.2.2.2.2 l)
  simp only [cross_apply_cyclic, Pi.smul_apply, smul_eq_mul, evalGradient, HahnSeries.coeff_sub] at h1
  rw [mul_coeff_zero_of_mem (hX _) (derivative_mem_powerSeries (hX _)),
    mul_coeff_zero_of_mem (hX _) (derivative_mem_powerSeries (hX _)),
    mul_coeff_zero_of_mem hρ (aeval_mem_powerSeriesSubalgebra _ _ hX), aeval_coeff_zero_of_mem _ _ hX,
    coeff_derivative7, coeff_derivative7] at h1
  have hx : (fun j => (X j).coeff 0) = x := funext fun j => (h.2.1 j).1
  rw [hx, (h.2.1 _).1, (h.2.1 _).1] at h1
  rw [show aeval x (pderiv l G) = eval x (pderiv l G) from rfl]
  simpa using h1

private lemma exists_normalized_branch_with_tangent (hR : IsField R) {δ : ℕ} {G : CoordDual R} (hG : G.IsHomogeneous δ)
    {x : Fin 3 → R} {X : Fin 3 → R⸨X⸩} {ρ : R⸨X⸩} (h : IsLaurentParametrization2 G x X ρ) (i : Fin 3) (hi : x i ≠ 0) :
    ∃ Y : Fin 3 → R⸨X⸩, (∀ j, Y j ∈ powerSeriesSubalgebra R ∧ (Y j).coeff 0 = x j) ∧
      Y i = algebraMap R R⸨X⸩ (x i) ∧ aeval Y G = 0 ∧ regularSubalgebra3 Y = regularSubalgebra3 X ∧
      ∀ l, x (l + 1) * (Y (l + 2)).coeff 1 - x (l + 2) * (Y (l + 1)).coeff 1 =
        ρ.coeff 0 * aeval x (pderiv l G) := by
  let _ : Field R := hR.toField
  have hX : ∀ j, X j ∈ powerSeriesSubalgebra R := fun j => mem_powerSeriesSubalgebra_iff.2 (h.2.1 j).2
  obtain ⟨z, hz, hzSpec⟩ := exists_inv_mem_of_isUnit_coeff_zero (hX i)
    (by rw [(h.2.1 i).1]; exact isUnit_iff_ne_zero.2 hi)
  have hc : ∀ a : R, (algebraMap R R⸨X⸩ a).coeff 0 = a := fun a => by
    rw [algebraMap_eq_single_zero]; simp
  have hxz : x i * z.coeff 0 = 1 := by
    have := congrArg (fun f : R⸨X⸩ => f.coeff 0) hzSpec
    simp only [mul_coeff_zero_of_mem (hX i) hz, (h.2.1 i).1] at this
    simpa using this
  set u := algebraMap R R⸨X⸩ (x i) * z with huDef
  have hu : u ∈ powerSeriesSubalgebra R := Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hz
  have hu0 : u.coeff 0 = 1 := by
    rw [huDef, mul_coeff_zero_of_mem (Subalgebra.algebraMap_mem _ _) hz, hc, hxz]
  have huX : ∀ j, (u * X j).coeff 0 = (X j).coeff 0 := fun j => by
    rw [mul_coeff_zero_of_mem hu (hX j), hu0, one_mul]
  have hunit : IsUnit u := by
    refine IsUnit.of_mul_eq_one (X i * algebraMap R R⸨X⸩ (x i)⁻¹) ?_
    calc u * (X i * algebraMap R R⸨X⸩ (x i)⁻¹)
        = algebraMap R R⸨X⸩ (x i * (x i)⁻¹) * (X i * z) := by rw [huDef, map_mul]; ring
      _ = 1 := by rw [mul_inv_cancel₀ hi, map_one, hzSpec, one_mul]
  refine ⟨fun j => u * X j, fun j => ⟨Subalgebra.mul_mem _ hu (hX j), by rw [huX, (h.2.1 j).1]⟩,
    ?_, ?_, PlaneCoordinateAlgebra.subalgebra_unit_scale X u hunit huX, fun l => ?_⟩
  · simp only [huDef]
    rw [mul_assoc, mul_comm z, hzSpec, mul_one]
  · rw [aeval_mul_of_homogeneous6 hG, h.1, mul_zero]
  · simp only
    rw [coeff_one_mul2 hu (hX _), coeff_one_mul2 hu (hX _), hu0, (h.2.1 _).1, (h.2.1 _).1,
      ← branch_first_coeff_identity h l]
    ring

private lemma exists_auto_of_normalized_branches (cells : Genus2.LaurentFiltrations.CellDecomposition) {G : CoordDual R} {x : Fin 3 → R}
    {Y Y' : Fin 3 → R⸨X⸩} {i j k : Fin 3} (hl : ∀ l, l = i ∨ l = j ∨ l = k) (hjk : j ≠ k)
    (hik : i ≠ k) (hY : ∀ l, Y l ∈ powerSeriesSubalgebra R ∧ (Y l).coeff 0 = x l)
    (hY' : ∀ l, Y' l ∈ powerSeriesSubalgebra R ∧ (Y' l).coeff 0 = x l)
    (hYEq15 : Y i = algebraMap R R⸨X⸩ (x i)) (hYPrimeAux3 : Y' i = algebraMap R R⸨X⸩ (x i))
    (hY7 : aeval Y G = 0) (hYPropPrime : aeval Y' G = 0) (hj : IsUnit ((Y j).coeff 1))
    (hj' : IsUnit ((Y' j).coeff 1)) (hk : IsUnit (aeval x (pderiv k G))) :
    ∃ (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), IsLeadingScaledAuto μ Φ ∧ (fun l => Φ (Y l)) = Y' := by
  have hc : ∀ (a : R) (n : ℤ), (algebraMap R R⸨X⸩ a).coeff n = if n = 0 then a else 0 := by
    intro a n
    rw [algebraMap_eq_single_zero, HahnSeries.coeff_single]
    split_ifs <;> simp_all
  have param : ∀ Z : Fin 3 → R⸨X⸩, (∀ l, Z l ∈ powerSeriesSubalgebra R ∧ (Z l).coeff 0 = x l) →
      IsUnit ((Z j).coeff 1) → ∃ (μ : Rˣ) (Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), IsLeadingScaledAuto μ Ψ ∧
        Ψ (single 1 1) = Z j - algebraMap R R⸨X⸩ (x j) := by
    intro Z hDataZ hUnit
    obtain ⟨Ψ, ⟨hΨ, hPsi11⟩, -⟩ := cells.order_zero_constant_coeff.hBaseInput8 R hUnit.unit (Z j - algebraMap R R⸨X⸩ (x j))
      (by rw [HahnSeries.coeff_sub, hc]; simp) (fun n hn => by
        rw [HahnSeries.coeff_sub, hc]
        rcases lt_or_eq_of_le (show n ≤ 0 by omega) with h | rfl
        · rw [mem_powerSeriesSubalgebra_iff.1 (hDataZ j).1 n h]; simp [h.ne]
        · rw [(hDataZ j).2]; simp)
    exact ⟨_, Ψ, hΨ, hPsi11⟩
  obtain ⟨μ, Ψ, hΨ, hPsi11⟩ := param Y hY hj
  obtain ⟨μ', hMuSpec, hParamSpec, hParamSpec6⟩ := param Y' hY' hj'
  have hActionProps := cells.order_zero_constant_coeff.base2 R
  have hsymm := ((hActionProps.2 μ).2 Ψ hΨ).1
  have hΦ := ((hActionProps.2 μ⁻¹).2 Ψ.symm hsymm).2.1 μ' hMuSpec hParamSpec
  set Φ := Ψ.symm.trans hMuSpec with hPhiDef2
  have hPhiCommutes : ∀ a : R, Φ (algebraMap R R⸨X⸩ a) = algebraMap R R⸨X⸩ a := fun a => Φ.commutes a
  have hPhiY : Φ (Y j) = Y' j := by
    have e : Y j = (Y j - algebraMap R R⸨X⸩ (x j)) + algebraMap R R⸨X⸩ (x j) := by ring
    rw [e, map_add, hPhiCommutes, ← hPsi11, hPhiDef2, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, hParamSpec6]
    ring
  have hPhiYi : Φ (Y i) = Y' i := by rw [hYEq15, hPhiCommutes, hYPrimeAux3]
  have hPhiYSpec : ∀ l, Φ (Y l) ∈ powerSeriesSubalgebra R ∧ (Φ (Y l)).coeff 0 = x l := fun l => by
    have := hΦ 0 (Y l) (mem_powerSeriesSubalgebra_iff.1 (hY l).1)
    refine ⟨mem_powerSeriesSubalgebra_iff.2 this.1, ?_⟩
    rw [this.2, zpow_zero, Units.val_one, one_mul, (hY l).2]
  refine ⟨_, Φ, hΦ, FormalImplicitFunction.eq_of_aeval_zero_of_unit_pderiv_coeff G _ Y' k (fun l => (hPhiYSpec l).1)
    (fun l => (hY' l).1) (fun l hl' => ?_) (by rw [(hPhiYSpec k).2, (hY' k).2]) ?_ hYPropPrime ?_⟩
  · rcases hl l with rfl | rfl | rfl
    · exact hPhiYi
    · exact hPhiY
    · exact absurd rfl hl'
  · have := comp_aeval_apply (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) (f := Y) G
    rw [hY7, map_zero] at this
    exact this.symm
  · rw [aeval_coeff_zero_of_mem _ _ (fun l => (hPhiYSpec l).1)]
    have : (fun l => (Φ (Y l)).coeff 0) = x := funext fun l => (hPhiYSpec l).2
    rw [this]
    exact hk

private lemma fin_three_cyclic_add (i : Fin 3) :
    i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 := by
  fin_cases i <;> decide

private lemma fin_three_cyclic_exhaustive (i : Fin 3) :
    (∀ l, l = i ∨ l = i + 1 ∨ l = i + 2) ∧ i + 1 ≠ i + 2 ∧ i ≠ i + 2 ∧ i ≠ i + 1 := by
  fin_cases i <;> decide

theorem exists_auto_map_branch_algebra (cells : Genus2.LaurentFiltrations.CellDecomposition) (hR : IsField R) {δ : ℕ} {G : CoordDual R}
    (hG : G.IsHomogeneous δ) {x : Fin 3 → R} {X X' : Fin 3 → R⸨X⸩} {ρ ρ' : R⸨X⸩}
    (hX : IsLaurentParametrization2 G x X ρ) (hX' : IsLaurentParametrization2 G x X' ρ') (hx : x ≠ 0) (hg : evalGradient G x ≠ 0) :
    ∃ (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), IsLeadingScaledAuto μ Φ ∧
      (regularSubalgebra3 X).map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = regularSubalgebra3 X' := by
  let _ : Field R := hR.toField
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨Y, hY, hYEq15, hY7, hYProp, hYRel⟩ := exists_normalized_branch_with_tangent hR hG hX i hi
  obtain ⟨Y', hY', hYPrimeAux3, hYPropPrime, hYSpecPrime, hYPrimeRel⟩ := exists_normalized_branch_with_tangent hR hG hX' i hi
  obtain ⟨e1, e2, he1, he2⟩ := fin_three_cyclic_add i
  obtain ⟨hl, h12, hNeNext, hNePrev⟩ := fin_three_cyclic_exhaustive i
  suffices ∃ (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), IsLeadingScaledAuto μ Φ ∧ (fun l => Φ (Y l)) = Y' by
    obtain ⟨μ, Φ, hΦ, hPhiSpec12⟩ := this
    have hPhiCompat := PlaneCoordinateAlgebra.map_subalgebra_of_coeff_zero_eq Y Φ (fun l => by
      have := hΦ 0 (Y l) (mem_powerSeriesSubalgebra_iff.1 (hY l).1)
      rw [this.2, zpow_zero, Units.val_one, one_mul])
    refine ⟨μ, Φ, hΦ, ?_⟩
    rw [← hYProp, hPhiCompat, ← hYSpecPrime]
    exact congrArg regularSubalgebra3 hPhiSpec12
  have rel : ∀ (Z : Fin 3 → R⸨X⸩) (r : R), Z i = algebraMap R R⸨X⸩ (x i) →
      (∀ l, x (l + 1) * (Z (l + 2)).coeff 1 - x (l + 2) * (Z (l + 1)).coeff 1 =
        r * aeval x (pderiv l G)) →
      -(x i * (Z (i + 2)).coeff 1) = r * aeval x (pderiv (i + 1) G) ∧
        x i * (Z (i + 1)).coeff 1 = r * aeval x (pderiv (i + 2) G) ∧
        r * (x i * aeval x (pderiv i G) + x (i + 1) * aeval x (pderiv (i + 1) G) +
          x (i + 2) * aeval x (pderiv (i + 2) G)) = 0 := by
    intro Z r hDataZ hZc
    have hci : (Z i).coeff 1 = 0 := by rw [hDataZ, algebraMap_eq_single_zero]; simp
    have a := hZc (i + 1)
    have b := hZc (i + 2)
    have c := hZc i
    rw [e1, e2, hci] at a
    rw [he1, he2, hci] at b
    refine ⟨by linear_combination a, by linear_combination b, ?_⟩
    linear_combination (-x i) * c + (-x (i + 1)) * a + (-x (i + 2)) * b
  have hRhoCoeffZeroNe : ρ.coeff 0 ≠ 0 := hX.2.2.2.1.ne_zero
  have hRhoPrimeCoeffZeroNe : ρ'.coeff 0 ≠ 0 := hX'.2.2.2.1.ne_zero
  obtain ⟨a, b, d⟩ := rel Y _ hYEq15 hYRel
  obtain ⟨a', b', -⟩ := rel Y' _ hYPrimeAux3 hYPrimeRel
  have hFactorZero := (mul_eq_zero.1 d).resolve_left hRhoCoeffZeroNe
  by_cases h2 : aeval x (pderiv (i + 2) G) = 0
  · have h1 : aeval x (pderiv (i + 1) G) ≠ 0 := by
      intro h1
      apply hg
      have h0 : aeval x (pderiv i G) = 0 := by
        rw [h1, h2, mul_zero, mul_zero, add_zero, add_zero] at hFactorZero
        exact (mul_eq_zero.1 hFactorZero).resolve_left hi
      funext l
      rcases hl l with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
    refine exists_auto_of_normalized_branches cells (i := i) (j := i + 2) (k := i + 1)
      (fun l => by rcases hl l with h | h | h <;> simp [h]) h12.symm hNePrev hY hY' hYEq15 hYPrimeAux3 hY7 hYPropPrime
      (isUnit_iff_ne_zero.2 fun hc => ?_) (isUnit_iff_ne_zero.2 fun hc => ?_) (isUnit_iff_ne_zero.2 h1)
    · rw [hc, mul_zero, neg_zero] at a
      exact mul_ne_zero hRhoCoeffZeroNe h1 a.symm
    · rw [hc, mul_zero, neg_zero] at a'
      exact mul_ne_zero hRhoPrimeCoeffZeroNe h1 a'.symm
  · refine exists_auto_of_normalized_branches cells (i := i) (j := i + 1) (k := i + 2) hl h12 hNeNext hY hY' hYEq15 hYPrimeAux3
      hY7 hYPropPrime (isUnit_iff_ne_zero.2 fun hc => ?_) (isUnit_iff_ne_zero.2 fun hc => ?_)
      (isUnit_iff_ne_zero.2 h2)
    · rw [hc, mul_zero] at b
      exact mul_ne_zero hRhoCoeffZeroNe h2 b.symm
    · rw [hc, mul_zero] at b'
      exact mul_ne_zero hRhoPrimeCoeffZeroNe h2 b'.symm

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.BranchReparametrization
