/- Reading edition
Proves linearity and smoothness of contraction operators, Wirtinger coefficient
identities, and ∂̄ formulas for chart representatives of sections annihilated by the
underlying operator.
-/

import P.Varieties.A.AnalyticOperatorModelAxiomBundle
set_option autoImplicit false

noncomputable section
open Filter Topology Metric Complex MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel

namespace ProjectiveVarieties2.OperatorModel.boundedForms
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : FormFiberModel n V)

theorem top_pairing_self_eq_one : G.q G.top G.top = 1 := G.top_pairing_self_eq_one
theorem reduce_congr_of_eventuallyEq2 {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.zerothOrderOp f y = G.zerothOrderOp f' y := by
  simp only [FormFiberModel.zerothOrderOp, antiholomorphicPartial, h.fderiv_eq]
theorem map_eq_of_antilinear_part_eq {X Y : E n →L[ℝ] E n} (h : complexLinearPart3 X = complexLinearPart3 Y) : G.endoAction X = G.endoAction Y := by
  simp only [FormFiberModel.endoAction, h]
theorem antilinear_part_sub (X Y : E n →L[ℝ] E n) : complexLinearPart3 (X - Y) = complexLinearPart3 X - complexLinearPart3 Y := by
  unfold complexLinearPart3
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, ← smul_sub]
  congr 1
  abel
theorem antilinearAction_sub (X Y : E n →L[ℝ] E n) : G.endoAction (X - Y) = G.endoAction X - G.endoAction Y := by
  simp only [FormFiberModel.endoAction, antilinear_part_sub, ContinuousLinearMap.comp_sub, map_sub, sub_mul, Finset.sum_sub_distrib]
theorem contDiffAt_clm_comp2 (A : V →L[ℂ] V) {F : E n → V} {y : E n} (h : ContDiffAt ℝ ∞ F y) : ContDiffAt ℝ ∞ (fun z => A (F z)) y :=
  (A.restrictScalars ℝ).contDiff.contDiffAt.comp y h
theorem contDiffAt_functional_comp (A : V →L[ℂ] ℂ) {F : E n → V} {y : E n} (h : ContDiffAt ℝ ∞ F y) : ContDiffAt ℝ ∞ (fun z => A (F z)) y :=
  (A.restrictScalars ℝ).contDiff.contDiffAt.comp y h
theorem contDiffAt_contraction_of_basis (isActiveSlot : ∀ w, G.conjLinearPart w = ∑ j, w j • G.a' j) {W : E n → E n} {F : E n → V} {y : E n} (hW : ContDiffAt ℝ ∞ W y)
    (hF : ContDiffAt ℝ ∞ F y) : ContDiffAt ℝ ∞ (fun z => G.conjLinearPart (W z) (F z)) y := by
  have : (fun z => G.conjLinearPart (W z) (F z)) = fun z => ∑ j, W z j • G.a' j (F z) := funext fun z => by
    rw [isActiveSlot]
    simp
  rw [this]
  exact ContDiffAt.sum fun j _ => (contDiffAt_pi.1 hW j).smul (contDiffAt_clm_comp2 _ hF)
theorem contraction_smul (isActiveSlot : ∀ w, G.conjLinearPart w = ∑ j, w j • G.a' j) (c : ℂ) (w : E n) : G.conjLinearPart (c • w) = c • G.conjLinearPart w := by
  rw [isActiveSlot, isActiveSlot, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_smul c (w j) _

def wirtingerBar (k : Fin n) : (E n →L[ℝ] ℂ) →ₗ[ℂ] ℂ where
  toFun D := (1 / 2 : ℂ) * (D (Pi.single k 1) + I * D (Pi.single k I))
  map_add' D D' := by
    change (1 / 2 : ℂ) * ((D _ + D' _) + I * (D _ + D' _)) = _
    ring
  map_smul' c D := by
    change (1 / 2 : ℂ) * (c * D _ + I * (c * D _)) = c * _
    ring
theorem dbar_partial_eq_wirtinger_of_hasFDerivAt {φ : E n → ℂ} {D : E n →L[ℝ] ℂ} {y : E n} (h : HasFDerivAt φ D y) (k : Fin n) : antiholomorphicPartial k φ y = wirtingerBar k D := by
  rw [← h.fderiv]
  rfl
theorem dbarCoeff_complexLinear_eq_zero (D : E n →L[ℂ] ℂ) (k : Fin n) : wirtingerBar k (D.restrictScalars ℝ) = 0 := by
  have : (Pi.single k I : E n) = I • (Pi.single k 1 : E n) := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
  change (1 / 2 : ℂ) * (D (Pi.single k 1) + I * D (Pi.single k I)) = 0
  rw [this, map_smul, smul_eq_mul]
  linear_combination (1 / 2 * D (Pi.single k 1)) * I_mul_I
theorem dbar_sub_sum_mul_holomorphic {φ : E n → ℂ} {θ u : E n → E n} {y : E n} (hφ : DifferentiableAt ℝ φ y) (hθ : DifferentiableAt ℝ θ y)
    (hu : DifferentiableAt ℂ u y) (k : Fin n) :
    antiholomorphicPartial k (fun z => φ z - ∑ j, θ z j * u z j) y = antiholomorphicPartial k φ y - ∑ j, u y j * antiholomorphicPartial k (fun z => θ z j) y := by
  have h1 := fun j => (differentiableAt_pi.1 hθ j).hasFDerivAt
  have h2 := fun j => (differentiableAt_pi.1 hu j).hasFDerivAt.restrictScalars ℝ
  have h3 := hφ.hasFDerivAt.sub (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => (h1 j).mul (h2 j))
  refine (dbar_partial_eq_wirtinger_of_hasFDerivAt h3 k).trans ?_
  rw [map_sub, map_sum, dbar_partial_eq_wirtinger_of_hasFDerivAt hφ.hasFDerivAt]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add, map_smul, map_smul, dbarCoeff_complexLinear_eq_zero, smul_zero, zero_add, dbar_partial_eq_wirtinger_of_hasFDerivAt (h1 j), smul_eq_mul]

variable [FiniteDimensional ℂ V]

theorem coeff_eq_of_b_sum_eq (H : ContractionIdentities) {u v : Fin n → ℂ} {c : ℂ} (hc : c ≠ 0)
    (e : ∑ k, u k • G.b k (c • G.top) = ∑ k, v k • G.b k (c • G.top)) (l : Fin n) : u l = v l := by
  obtain ⟨isActiveSlot, -, -, -, -, -, -, -, -, -, hWeight23, -, -⟩ := H n V G
  have hDualBasis : ∀ k, G.q G.top (G.b' l (G.b k G.top)) = if k = l then 1 else 0 := fun k => by
    have : G.b k (G.b' l G.top) + G.b' l (G.b k G.top) = ((1 / 2 : ℂ) * (starRingEnd ℂ ((Pi.single l 1 : E n) k) +
        I * starRingEnd ℂ (I * (Pi.single l 1 : E n) k))) • G.top :=
      congrArg (fun A : V →L[ℂ] V => A G.top) (isActiveSlot (conjForm (coordProj2 k)) (Pi.single l 1)).2.1
    rw [(hWeight23 l).2, map_zero, zero_add] at this
    rw [this, map_smul, top_pairing_self_eq_one, smul_eq_mul, mul_one, Pi.single_apply]
    split_ifs
    · rw [mul_one, map_one, conj_I]
      linear_combination (-1 / 2) * I_mul_I
    · simp
  have := congrArg (fun u => G.q G.top (G.b' l u)) e
  simp only [map_sum, map_smul, hDualBasis, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at this
  exact mul_right_cancel₀ hc this
theorem lefschetz_contraction_top (H : Sl2FormLaws) (g : SquareMatrix n) (w : E n) (c : ℂ) :
    I • G.L g (G.conjLinearPart w (c • G.top)) = ∑ k, (∑ j, w j * g j k) • G.b k (c • G.top) := by
  obtain ⟨-, -, -, -, -, -, -, hSmul4⟩ := H n V G
  rw [map_smul, map_smul, hSmul4, smul_smul, smul_smul, show I * c * -I = c by linear_combination (-c) * I_mul_I,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_comm]
theorem weight_projectors_fix_dbar_vectors (A1 : SpectralProjectorFacts) (H : ContractionIdentities) (H' : Sl2FormLaws) (u : Fin n → ℂ) (c : ℂ) :
    prob n 1 (G.N - G.h) (∑ k, u k • G.b k (c • G.top)) = ∑ k, u k • G.b k (c • G.top) ∧
      prob n 0 (G.N + G.h) (∑ k, u k • G.b k (c • G.top)) = ∑ k, u k • G.b k (c • G.top) := by
  obtain ⟨-, -, -, -, -, -, wt, -, -, -, hWeight23, -, -⟩ := H n V G
  obtain ⟨hGSpec, -, p0, hGProp, -⟩ := H' n V G
  have hBaseChangeFix : ∀ k, prob n 1 (G.N - G.h) (G.b k G.top) = G.b k G.top := fun k => by
    have hBkBound : IsAdEigenvector (G.N - G.h) (G.b k) (-2) := by
      have h1 := (wt k).2.1
      have h2 := (wt k).2.2.2.2.2.1
      unfold IsAdEigenvector at h1 h2 ⊢
      rw [sub_mul, mul_sub, show (-2 : ℂ) = -1 - 1 by norm_num, sub_smul, ← h1, ← h2]
      abel
    have e : prob n 1 (G.N - G.h) (G.b k G.top) = G.b k (prob n 0 (G.N - G.h) G.top) :=
      congrArg (fun A : V →L[ℂ] V => A G.top) ((((A1 _ n (G.N - G.h)).2.2.1 hGSpec).2.2.2.2.2.2.1 _ hBkBound).2.1 0)
    rw [e, (p0 _).2 fun j => (hWeight23 j).2]
  have hAOnBZero : ∀ j k, G.a j (G.b k G.top) = 0 := fun j k => by
    have : G.a j (G.b k G.top) + G.b k (G.a j G.top) = 0 :=
      congrArg (fun A : V →L[ℂ] V => A G.top) (G.wedge_anticomm (coordProj2 j) (conjForm (coordProj2 k)))
    rwa [(hWeight23 j).1, map_zero, add_zero] at this
  exact ⟨by simp only [map_sum, map_smul, hBaseChangeFix],
    (hGProp _).2 fun j => by simp only [map_sum, map_smul, hAOnBZero, smul_zero, Finset.sum_const_zero]⟩

variable {G} {Z : KahlerManifold n} (K : SectionHilbertModel G Z) (H : ExtendedLaws) {c : ComplexChart n Z.M} (hc : IsHolomorphicChart c) {y : E n} (hy : y ∈ c.target)
include H hc hy

theorem contDiffAt_rep2 (s : K.S) : ContDiffAt ℝ ∞ (G.rep (K.ι s) c) y :=
  (((H.D2 n V G Z).2.2.1 _ ((K.range _).1 ⟨s, rfl⟩)).2 c ((H.D1 n Z).1 c hc).1 y hy).1
theorem dbar_rep_eq_rep_of_operator (s : K.S) : G.zerothOrderOp (G.rep (K.ι s) c) y = G.rep (K.ι (K.P.halfDifferentialMinusCommutator s)) c y :=
  ((H.PointwiseActionOperators n V G Z K).2.2.2.2.2.2.2.2 c s hc y hy).1.symm
theorem rep_eq_chartOperator_apply {s s' : K.S} (a : Z.M → V →L[ℂ] V) (h : ∀ x, K.ι s' x = a x (K.ι s x)) :
    G.rep (K.ι s') c y = G.chartOperator a c y (G.rep (K.ι s) c y) := by
  rw [show K.ι s' = fun x => a x (K.ι s x) from funext h]
  exact (((H.auxInput10 n V G Z).2.1 c ((H.D1 n Z).1 c hc).1 y hy).1 a).2.1 _
theorem chartDensity_ne_zero {Ω : Z.M → ℂ} (h0 : ∀ x, Ω x ≠ 0) : chartDensity Ω c y ≠ 0 := by
  have d := ((H.D1 n Z).2.2.1 c ((H.D1 n Z).1 c hc).1 y hy).2.2
  rw [((H.hGNonneg8 n).1 _ (((H.D1 n Z).1 c hc).2 y hy).1).1] at d
  exact mul_ne_zero (fun z => by simp [z] at d) (h0 _)
theorem rep_top_eq_density_smul {Ω : Z.M → ℂ} {t : K.S} (hIotaEq : K.ι t = fun x => Ω x • G.top) : G.rep (K.ι t) c y = chartDensity Ω c y • G.top := by
  rw [hIotaEq]
  exact ((H.auxInput10 n V G Z).2.2.1 c hc y hy).2.2.2.2.2.2.2.2 Ω
theorem contDiffAt_coeff_of_proportional {Ω : Z.M → ℂ} {t : K.S} (hIotaEq : K.ι t = fun x => Ω x • G.top) (h0 : ∀ x, Ω x ≠ 0) (A : V →L[ℂ] V) (s : K.S)
    {u : E n → ℂ} (h : ∀ z ∈ c.target, A (G.rep (K.ι s) c z) = u z • G.rep (K.ι t) c z) : ContDiffAt ℝ ∞ u y := by
  have q : ∀ z ∈ c.target, G.q G.top (G.rep (K.ι t) c z) ≠ 0 := fun z hz => by
    rw [rep_top_eq_density_smul K H hc hz hIotaEq, map_smul, top_pairing_self_eq_one, smul_eq_mul, mul_one]
    exact chartDensity_ne_zero H hc hz h0
  refine ((contDiffAt_functional_comp (G.q G.top) (contDiffAt_clm_comp2 A (contDiffAt_rep2 K H hc hy s))).mul
    ((contDiffAt_functional_comp (G.q G.top) (contDiffAt_rep2 K H hc hy t)).inv (q y hy))).congr_of_eventuallyEq ?_
  filter_upwards [c.open_target.mem_nhds hy] with z hz
  change u z = G.q G.top (A (G.rep (K.ι s) c z)) * (G.q G.top (G.rep (K.ι t) c z))⁻¹
  rw [h z hz, map_smul, smul_eq_mul, mul_inv_cancel_right₀ (q z hz)]
theorem reduce_rep_eq_zero_of_frobenius_zero {t : K.S} (hFrobZero : K.P.halfDifferentialMinusCommutator t = 0) : G.zerothOrderOp (G.rep (K.ι t) c) y = 0 := by
  rw [dbar_rep_eq_rep_of_operator K H hc hy, hFrobZero, map_zero]
  exact map_zero (G.Γ _)
theorem dbar_contraction_of_closed {t : K.S} (hFrobZero : K.P.halfDifferentialMinusCommutator t = 0) {W : E n → E n} (hW : ContDiffAt ℝ ∞ W y) :
    G.zerothOrderOp (fun z => G.conjLinearPart (W z) (G.rep (K.ι t) c z)) y = G.endoAction (fderiv ℝ W y) (G.rep (K.ι t) c y) := by
  have := ((H.delBarIds n V G _ y (contDiffAt_rep2 K H hc hy t)).2.2.2.2.2.2.2.2.2.2.2 W hW).1
  rwa [reduce_rep_eq_zero_of_frobenius_zero K H hc hy hFrobZero, map_zero, add_zero] at this
theorem dbar_smul_of_closed {t : K.S} (hFrobZero : K.P.halfDifferentialMinusCommutator t = 0) {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) :
    G.zerothOrderOp (fun z => φ z • G.rep (K.ι t) c z) y = ∑ k, antiholomorphicPartial k φ y • G.b k (G.rep (K.ι t) c y) := by
  have := (H.delBarIds n V G _ y (contDiffAt_rep2 K H hc hy t)).2.2.2.2.2.2.2.2.2.2.1 φ hφ
  rwa [reduce_rep_eq_zero_of_frobenius_zero K H hc hy hFrobZero, smul_zero, zero_add] at this

end ProjectiveVarieties2.OperatorModel.boundedForms
