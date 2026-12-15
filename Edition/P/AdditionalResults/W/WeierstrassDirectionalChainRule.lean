/- Reading edition
Derives the second derivative formula for ℘ and applies the polynomial chain rule to
identify iterated derivatives along lines avoiding the period lattices.
-/

import Mathlib
import P.AdditionalResults.C.CyclicIsogenyPeriodFramework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.HalfPeriodDirectionalEstimates

open Filter Topology

noncomputable section

theorem period_lattice_countable3 (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  have : Countable L.lattice := L.latticeEquivProd.toEquiv.injective.countable
  exact Set.countable_coe_iff.mp this

theorem lattice_compl_preconnected (L : PeriodPair) : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
  ((period_lattice_countable3 L).isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)).isConnected.isPreconnected

theorem has_deriv_at_weierstrass_p3 (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (PeriodPair.weierstrassP L) (PeriodPair.derivWeierstrassP L z) z := by
  have h := (L.differentiableOn_weierstrassP z hz).differentiableAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)
  simpa [PeriodPair.deriv_weierstrassP] using h.hasDerivAt

theorem has_deriv_at_deriv_weierstrass_p3 (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (PeriodPair.derivWeierstrassP L) (deriv (PeriodPair.derivWeierstrassP L) z) z :=
  ((L.differentiableOn_derivWeierstrassP z hz).differentiableAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt

theorem weierstrass_p_deriv_mul_residual_zero (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    PeriodPair.derivWeierstrassP L z * (deriv (PeriodPair.derivWeierstrassP L) z -
      (6 * PeriodPair.weierstrassP L z ^ 2 - L.g₂ / 2)) = 0 := by
  have hU : (L.lattice : Set ℂ)ᶜ ∈ 𝓝 z := L.isClosed_lattice.isOpen_compl.mem_nhds hz
  have h1 := (has_deriv_at_deriv_weierstrass_p3 L hz).pow 2
  have hp := has_deriv_at_weierstrass_p3 L hz
  have h2 := (((hp.pow 3).const_mul (4 : ℂ)).sub (hp.const_mul L.g₂)).sub_const L.g₃
  have heq : (fun w => PeriodPair.derivWeierstrassP L w ^ 2) =ᶠ[𝓝 z]
      (fun w => 4 * PeriodPair.weierstrassP L w ^ 3 - L.g₂ * PeriodPair.weierstrassP L w - L.g₃) := by
    filter_upwards [hU] with w hw
    exact L.derivWeierstrassP_sq w hw
  have := h1.unique (h2.congr_of_eventuallyEq heq)
  simp only [Nat.cast_ofNat] at this
  linear_combination (1 / 2 : ℂ) * this

theorem weierstrass_p_second_derivative (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    deriv (PeriodPair.derivWeierstrassP L) z = 6 * PeriodPair.weierstrassP L z ^ 2 - L.g₂ / 2 := by
  have hUo : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hDegreeLe : DifferentiableOn ℂ (deriv (PeriodPair.derivWeierstrassP L)) (L.lattice : Set ℂ)ᶜ :=
    fun w hw => ((L.analyticOnNhd_derivWeierstrassP w hw).deriv).differentiableAt.differentiableWithinAt
  have han : AnalyticOnNhd ℂ (fun w => deriv (PeriodPair.derivWeierstrassP L) w -
      (6 * PeriodPair.weierstrassP L w ^ 2 - L.g₂ / 2)) (L.lattice : Set ℂ)ᶜ := by
    refine DifferentiableOn.analyticOnNhd ?_ hUo
    exact hDegreeLe.sub (((L.differentiableOn_weierstrassP.pow 2).const_mul 6).sub_const _)
  by_contra hNonzero
  have hne' : deriv (PeriodPair.derivWeierstrassP L) z -
      (6 * PeriodPair.weierstrassP L z ^ 2 - L.g₂ / 2) ≠ 0 := sub_ne_zero.2 hNonzero
  have hRealization : PeriodPair.derivWeierstrassP L =ᶠ[𝓝 z] 0 := by
    filter_upwards [(han z hz).continuousAt.eventually_ne hne', hUo.mem_nhds hz] with w hw hUnitAt
    exact (mul_eq_zero.1 (weierstrass_p_deriv_mul_residual_zero L hUnitAt)).resolve_right hw
  have hZeroTerm := (L.analyticOnNhd_derivWeierstrassP).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (lattice_compl_preconnected L) hz hRealization
  have hc : ContinuousAt (fun w => w ^ 3 * L.derivWeierstrassPExcept 0 w) 0 :=
    (continuousAt_id.pow 3).mul (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
  have ht : Tendsto (fun w => w ^ 3 * L.derivWeierstrassPExcept 0 w) (𝓝[≠] 0) (𝓝 0) := by
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    simpa using this
  have hSq : Tendsto (fun w => w ^ 3 * L.derivWeierstrassPExcept 0 w) (𝓝[≠] 0) (𝓝 2) := by
    refine tendsto_const_nhds.congr' ?_
    have hmem : (↑L.lattice \ {(0 : ℂ)})ᶜ ∈ 𝓝[≠] (0 : ℂ) :=
      mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0)
    filter_upwards [hmem, self_mem_nhdsWithin] with w hw hw0
    have hwNeZero : w ≠ 0 := hw0
    have hFieldL : w ∉ L.lattice := by
      intro h; exact hw ⟨h, hwNeZero⟩
    have hd := L.derivWeierstrassPExcept_def (0 : L.lattice) w
    have hZero := hZeroTerm hFieldL
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero, sub_zero] at hd hZero
    rw [hd, hZero, zero_add]
    field_simp
  exact two_ne_zero (tendsto_nhds_unique hSq ht)

theorem has_deriv_at_mv_polynomial_eval {n : ℕ} (X : ℂ → Fin n → ℂ) (X' : Fin n → ℂ) (ζ : ℂ)
    (hX : ∀ j, HasDerivAt (fun w => X w j) (X' j) ζ) (P : MvPolynomial (Fin n) ℂ) :
    HasDerivAt (fun w => MvPolynomial.eval (X w) P)
      (∑ j, MvPolynomial.eval (X ζ) (MvPolynomial.pderiv j P) * X' j) ζ := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const ζ a
  | add p q hp hq =>
    simpa [map_add, Finset.sum_add_distrib, add_mul] using hp.fun_add hq
  | mul_X p j hp =>
    have h := hp.mul (hX j)
    have hs : ∑ i, MvPolynomial.eval (X ζ) (MvPolynomial.pderiv i (p * MvPolynomial.X j)) * X' i =
        (∑ i, MvPolynomial.eval (X ζ) (MvPolynomial.pderiv i p) * X' i) * X ζ j +
          MvPolynomial.eval (X ζ) p * X' j := by
      simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul,
        MvPolynomial.eval_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by ring
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [hb]
        · simp
    rw [hs]
    simpa [map_mul, MvPolynomial.eval_X] using hp.fun_mul (hX j)

section adjustedDegree

variable {l : ℂ} (Λ : CyclicIsogenyBounds.PeriodMethod.UnitSubobject l)

theorem eval_shifted_cubic_derivative (i : Fin 4) (x : ℂ) :
    Polynomial.eval x (Polynomial.derivative (Λ.toPoint2 i)) =
      3 * (x + CyclicIsogenyBounds.alpha_vanishes_on_grade_two l / 3) ^ 2 - (Λ.matrixBlock i).g₂ / 4 := by
  simp only [CyclicIsogenyBounds.PeriodMethod.UnitSubobject.toPoint2, CyclicIsogenyBounds.PeriodMethod.ad_cube_zero_real_cast, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_X,
    Polynomial.derivative_C]
  simp

theorem eval_aeval10 (x : Fin 8 → ℂ) (a : CyclicIsogenyBounds.PeriodMethod.ArithmeticCompatibleForms) (q : Polynomial ℂ) :
    MvPolynomial.eval x (Polynomial.aeval a q) = Polynomial.eval (MvPolynomial.eval x a) q := by
  have h := Polynomial.aeval_algHom_apply (MvPolynomial.aeval x : CyclicIsogenyBounds.PeriodMethod.ArithmeticCompatibleForms →ₐ[ℂ] ℂ) a q
  rw [← MvPolynomial.coe_aeval_eq_eval, ← Polynomial.coe_aeval_eq_eval]
  exact h.symm

theorem sum_derivations_apply (s : Finset (Fin 4)) (D : Fin 4 → Derivation ℂ CyclicIsogenyBounds.PeriodMethod.ArithmeticCompatibleForms CyclicIsogenyBounds.PeriodMethod.ArithmeticCompatibleForms)
    (P : CyclicIsogenyBounds.PeriodMethod.ArithmeticCompatibleForms) : (∑ i ∈ s, D i) P = ∑ i ∈ s, D i P := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem eval_directional_derivation (x : Fin 8 → ℂ) (v : Fin 4 → ℂ) (P : CyclicIsogenyBounds.PeriodMethod.ArithmeticCompatibleForms) :
    MvPolynomial.eval x (Λ.coordWeight v P) = ∑ i, v i * (2 * x (Fin.natAdd 4 i) *
        MvPolynomial.eval x (MvPolynomial.pderiv (Fin.castAdd 4 i) P) +
      Polynomial.eval (x (Fin.castAdd 4 i)) (Polynomial.derivative (Λ.toPoint2 i)) *
        MvPolynomial.eval x (MvPolynomial.pderiv (Fin.natAdd 4 i) P)) := by
  rw [CyclicIsogenyBounds.PeriodMethod.UnitSubobject.coordWeight, sum_derivations_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Derivation.smul_apply, CyclicIsogenyBounds.PeriodMethod.UnitSubobject.hWittSpec, Derivation.add_apply, smul_eq_mul]
  simp [MvPolynomial.smul_eval, eval_aeval10, CyclicIsogenyBounds.PeriodMethod.outsidePoint, CyclicIsogenyBounds.PeriodMethod.conicParam]
  ring

theorem has_deriv_at_uniformized_line_eval (z v : Fin 4 → ℂ) (ζ : ℂ) (h : ∀ i, z i + ζ * v i ∉ (Λ.matrixBlock i).lattice)
    (P : CyclicIsogenyBounds.PeriodMethod.ArithmeticCompatibleForms) :
    HasDerivAt (fun w => MvPolynomial.eval (Λ.energy fun i => z i + w * v i) P)
      (MvPolynomial.eval (Λ.energy fun i => z i + ζ * v i) (Λ.coordWeight v P)) ζ := by
  have hLin2 : ∀ i, HasDerivAt (fun w : ℂ => z i + w * v i) (v i) ζ := fun i => by
    simpa using ((hasDerivAt_id ζ).mul_const (v i)).const_add (z i)
  let X' : Fin 8 → ℂ := Fin.addCases (motive := fun _ => ℂ)
    (fun i => v i * PeriodPair.derivWeierstrassP (Λ.matrixBlock i) (z i + ζ * v i))
    (fun i => v i * (3 * PeriodPair.weierstrassP (Λ.matrixBlock i) (z i + ζ * v i) ^ 2 - (Λ.matrixBlock i).g₂ / 4))
  have hX : ∀ j, HasDerivAt (fun w => Λ.energy (fun i => z i + w * v i) j) (X' j) ζ := by
    intro j
    refine Fin.addCases (m := 4) (n := 4)
      (motive := fun j => HasDerivAt (fun w => Λ.energy (fun i => z i + w * v i) j) (X' j) ζ)
      (fun i => ?_) (fun i => ?_) j
    · simp only [CyclicIsogenyBounds.PeriodMethod.UnitSubobject.energy, Fin.addCases_left, CyclicIsogenyBounds.PeriodMethod.UnitSubobject.shiftedWeierstrassX3, X']
      have := ((has_deriv_at_weierstrass_p3 _ (h i)).comp ζ (hLin2 i)).sub_const (CyclicIsogenyBounds.alpha_vanishes_on_grade_two l / 3)
      simpa [Function.comp_def, mul_comm] using this
    · simp only [CyclicIsogenyBounds.PeriodMethod.UnitSubobject.energy, Fin.addCases_right, CyclicIsogenyBounds.PeriodMethod.UnitSubobject.weierstrassY3, X']
      have := ((has_deriv_at_deriv_weierstrass_p3 _ (h i)).comp ζ (hLin2 i)).div_const 2
      rw [weierstrass_p_second_derivative _ (h i)] at this
      exact this.congr_deriv (by ring)
  convert has_deriv_at_mv_polynomial_eval _ X' ζ hX P using 1
  have hs : ∀ g : Fin 8 → ℂ, ∑ j, g j =
      ∑ i : Fin 4, g (Fin.castAdd 4 i) + ∑ i : Fin 4, g (Fin.natAdd 4 i) :=
    fun g => by exact Fin.sum_univ_add (a := 4) (b := 4) g
  rw [eval_directional_derivation, hs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [CyclicIsogenyBounds.PeriodMethod.UnitSubobject.energy, Fin.addCases_left, Fin.addCases_right, X', CyclicIsogenyBounds.PeriodMethod.UnitSubobject.shiftedWeierstrassX3,
    CyclicIsogenyBounds.PeriodMethod.UnitSubobject.weierstrassY3, eval_shifted_cubic_derivative]
  ring

def diffOperatorEval (z v : Fin 4 → ℂ) : Set ℂ := {w | ∀ i, z i + w * v i ∉ (Λ.matrixBlock i).lattice}

theorem is_open_lattice_avoiding_parameters (z v : Fin 4 → ℂ) : IsOpen (diffOperatorEval Λ z v) := by
  have : diffOperatorEval Λ z v = ⋂ i, (fun w : ℂ => z i + w * v i) ⁻¹' ((Λ.matrixBlock i).lattice : Set ℂ)ᶜ := by
    ext w; simp [diffOperatorEval]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    ((Λ.matrixBlock i).isClosed_lattice.isOpen_compl).preimage (by fun_prop)

theorem iterate_deriv_eq_end_pow (z v : Fin 4 → ℂ) (P : CyclicIsogenyBounds.PeriodMethod.ArithmeticCompatibleForms) (k : ℕ) : ∀ ζ ∈ diffOperatorEval Λ z v,
    iteratedDeriv k (fun w => MvPolynomial.eval (Λ.energy fun i => z i + w * v i) P) ζ =
      MvPolynomial.eval (Λ.energy fun i => z i + ζ * v i) ((⇑(Λ.coordWeight v))^[k] P) := by
  induction k with
  | zero => intro ζ _; simp
  | succ k ih =>
    intro ζ hζ
    rw [iteratedDeriv_succ]
    have hRealization : iteratedDeriv k (fun w => MvPolynomial.eval (Λ.energy fun i => z i + w * v i) P)
        =ᶠ[𝓝 ζ] fun w => MvPolynomial.eval (Λ.energy fun i => z i + w * v i) ((⇑(Λ.coordWeight v))^[k] P) := by
      filter_upwards [(is_open_lattice_avoiding_parameters Λ z v).mem_nhds hζ] with w hw using ih w hw
    rw [hRealization.deriv_eq, (has_deriv_at_uniformized_line_eval Λ z v ζ hζ _).deriv, Function.iterate_succ_apply']

theorem differentiable_on_uniformized_line (z v : Fin 4 → ℂ) (P : CyclicIsogenyBounds.PeriodMethod.ArithmeticCompatibleForms) :
    DifferentiableOn ℂ (fun w => MvPolynomial.eval (Λ.energy fun i => z i + w * v i) P) (diffOperatorEval Λ z v) :=
  fun ζ hζ => (has_deriv_at_uniformized_line_eval Λ z v ζ hζ P).differentiableAt.differentiableWithinAt

end adjustedDegree

end

end CyclicIsogenyBounds.PeriodMethod.HalfPeriodDirectionalEstimates
