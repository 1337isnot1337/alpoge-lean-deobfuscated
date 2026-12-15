/- Reading edition
Studies the complex-linear part of real derivatives, proves it is linear in parameters for
families holomorphic in the parameter, and transports smoothness and positive Jacobian
conditions through homeomorphism-pulled charts.
-/

import P.Varieties.K.KahlerChartModelDefinitions

noncomputable section

open Filter Topology Complex Set
open scoped ContDiff

namespace ProjectiveVarieties2.OperatorModel.FamilyChartDeformation

variable {n : ℕ}

theorem evalSup_eq_I_smul (y : E n) : complexStructure3 n y = I • y := by first | rfl | simp [complexStructure3]

theorem complexPart_apply (X : E n →L[ℝ] E n) (y : E n) : complexLinearPart3 X y = (1 / 2 : ℝ) • (X y + I • X (I • y)) := by
  show (1 / 2 : ℝ) • (X y + complexStructure3 n (X (complexStructure3 n y))) = _
  rw [evalSup_eq_I_smul, evalSup_eq_I_smul]

theorem isComplexLinear_smul {P : E n →L[ℝ] E n} (h : isComplexLinear P) (a : ℂ) (y : E n) : P (a • y) = a • P y := by
  have e : ∀ z : E n, a • z = a.re • z + a.im • (I • z) := fun z => by
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
    linear_combination (-(z i)) * Complex.re_add_im a
  rw [e y, map_add, map_smul, map_smul, h, e (P y)]

theorem lowerPart_add_smul_apply (a : ℂ) (X Y : E n →L[ℝ] E n) (y : E n) : complexLinearPart3 (a • X + Y) y = a • complexLinearPart3 X y + complexLinearPart3 Y y := by
  rw [complexPart_apply, complexPart_apply, complexPart_apply]
  ext i
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
  ring

theorem lowerPart_conj_decomp {P Q M M₁ M₂ X₁ X₂ : E n →L[ℝ] E n} (hQ : isComplexLinear Q) (id : Q ∘L P = .id ℝ _) {a : ℂ}
    (h : complexLinearPart3 (a • X₁ + X₂) = complexLinearPart3 (P ∘L M ∘L Q)) (h₁ : complexLinearPart3 X₁ = complexLinearPart3 (P ∘L M₁ ∘L Q)) (h₂ : complexLinearPart3 X₂ = complexLinearPart3 (P ∘L M₂ ∘L Q)) :
    complexLinearPart3 M = a • complexLinearPart3 M₁ + complexLinearPart3 M₂ := by
  have i : ∀ y, Q (P y) = y := fun y => DFunLike.congr_fun id y
  have q : ∀ y, Q (I • y) = I • Q y := hQ
  have k : ∀ {X M : E n →L[ℝ] E n}, complexLinearPart3 X = complexLinearPart3 (P ∘L M ∘L Q) → ∀ y, complexLinearPart3 M y = Q (complexLinearPart3 X (P y)) := fun h y => by
    rw [h, complexPart_apply, complexPart_apply]
    simp only [ContinuousLinearMap.comp_apply, map_smul, map_add, q, i]
  ext1 y
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, k h, k h₁, k h₂, ← isComplexLinear_smul hQ, ← map_add, lowerPart_add_smul_apply]

theorem eq_of_comp_invertible {A X Y : E n →L[ℝ] E n} (hA : A.det ≠ 0) (h : X ∘L A = Y ∘L A) : X = Y := by
  ext1 y
  obtain ⟨z, rfl⟩ := (A.toContinuousLinearEquivOfDetNeZero hA).surjective y
  exact DFunLike.congr_fun h z

theorem inverse_function_local (e : OpenPartialHomeomorph (E n) (E n)) {f u : E n → E n} {U : Set (E n)} (hU : IsOpen U) (eq : EqOn e f U) (hf : ContDiffOn ℝ ∞ f U)
    (hd : ∀ y ∈ U, (fderiv ℝ f y).det ≠ 0) (hu : ContDiffOn ℝ ∞ u U) {y₀ : E n} (h0 : y₀ ∈ U) (hs : y₀ ∈ e.source) :
    ∀ᶠ y in 𝓝 (e y₀), e.symm y ∈ U ∧ f (e.symm y) = y ∧ ContDiffAt ℝ ∞ (u ∘ e.symm) y ∧
      ∀ X, X ∘L fderiv ℝ f (e.symm y) = fderiv ℝ u (e.symm y) → fderiv ℝ (u ∘ e.symm) y = X := by
  filter_upwards [e.open_target.mem_nhds (e.map_source hs), (e.tendsto_symm hs).eventually (hU.mem_nhds h0)] with y ht m
  have hMemNhds := hU.mem_nhds m
  have ev : e =ᶠ[𝓝 (e.symm y)] f := eventually_of_mem hMemNhds eq
  have cf := hf.contDiffAt hMemNhds
  have huContDiff := hu.contDiffAt hMemNhds
  obtain ⟨A, hA⟩ : ∃ A : E n ≃L[ℝ] E n, (A : E n →L[ℝ] E n) = fderiv ℝ f (e.symm y) :=
    ⟨_, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ (hd _ m)⟩
  have d : HasFDerivAt e (A : E n →L[ℝ] E n) (e.symm y) := by
    rw [hA]
    exact (cf.differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq ev
  refine ⟨m, (eq m).symm.trans (e.right_inv ht), huContDiff.comp y (e.contDiffAt_symm ht d (cf.congr_of_eventuallyEq ev)), fun X hX => ?_⟩
  rw [((huContDiff.differentiableAt (by simp)).hasFDerivAt.comp y (e.hasFDerivAt_symm ht d)).fderiv, ← hX, ← hA]
  ext1 z
  simp

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {D : Set (E n × B)} {φ : E n × B → E n}

theorem isOpen_slice (hD : IsOpen D) (t : B) : IsOpen {y | (y, t) ∈ D} := hD.preimage (Continuous.prodMk_left t)

theorem contDiffOn_slice (hSmooth24 : ContDiffOn ℝ ∞ φ D) (t : B) : ContDiffOn ℝ ∞ (fun y => φ (y, t)) {y | (y, t) ∈ D} :=
  hSmooth24.comp (contDiff_prodMk_left t).contDiffOn fun _ h => h

theorem contDiffOn_slice_fderiv (hD : IsOpen D) (hSmooth24 : ContDiffOn ℝ ∞ φ D) (t v : B) : ContDiffOn ℝ ∞ (fun y => fderiv ℝ φ (y, t) (0, v)) {y | (y, t) ∈ D} :=
  ((hSmooth24.fderiv_of_isOpen hD (m := ∞) (by simp)).comp (contDiff_prodMk_left t).contDiffOn fun _ h => h).clm_apply contDiffOn_const

theorem slice_fderiv_complexLinear (hD : IsOpen D) (hSmooth24 : ContDiffOn ℝ ∞ φ D) (ho : ∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2) {t : B} {y : E n} (hy : (y, t) ∈ D)
    (a : ℂ) (v w : B) : fderiv ℝ (fun y => fderiv ℝ φ (y, t) (0, a • v + w)) y =
      a • fderiv ℝ (fun y => fderiv ℝ φ (y, t) (0, v)) y + fderiv ℝ (fun y => fderiv ℝ φ (y, t) (0, w)) y := by
  have hMemNhds := (isOpen_slice hD t).mem_nhds hy
  have d := fun v => (((contDiffOn_slice_fderiv hD hSmooth24 t v).contDiffAt hMemNhds).differentiableAt (by simp)).hasFDerivAt
  refine ((((d v).const_smul a).add (d w)).congr_of_eventuallyEq (eventually_of_mem hMemNhds fun z hz => ?_)).fderiv
  have h1 := ((hSmooth24.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp t (hasFDerivAt_prodMk_right z t)
  have e := h1.unique ((ho _ hz).hasFDerivAt.restrictScalars ℝ)
  have k : ∀ v, fderiv ℝ φ (z, t) (0, v) = fderiv ℂ (fun s => φ (z, s)) t v := fun v => DFunLike.congr_fun e v
  show fderiv ℝ φ (z, t) (0, a • v + w) = a • fderiv ℝ φ (z, t) (0, v) + fderiv ℝ φ (z, t) (0, w)
  rw [k, k, k, map_add, map_smul]

theorem mem_pullbackChart_source_iff {Z₀ Z : KahlerManifold n} (Ψ : Z₀.M ≃ₜ Z.M) (c : ComplexChart n Z.M) (x : Z₀.M) : x ∈ (pullbackChart Ψ c).source ↔ Ψ x ∈ c.source := by
  simp [pullbackChart]

variable {O : Set B} {Z : B → KahlerManifold n} {Z₀ : KahlerManifold n} {Φ : ∀ t : O, Z₀.M ≃ₜ (Z t).M} {μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n}
  {𝓢 : Set (∀ t, (Z t).M → ℂ)} {c₀ : ComplexChart n Z₀.M} {c : ∀ t : O, ComplexChart n (Z t).M} (L : IsFamilyTrivialization O Z Z₀ Φ μ 𝓢 D c₀ c φ)
  (t : O) {x : Z₀.M} (hx : x ∈ c₀.source) (hD : (c₀ x, t.1) ∈ D)
include L hx hD

theorem mem_source_and_apply : Φ t x ∈ (c t).source ∧ c t (Φ t x) = φ (c₀ x, t) := by
  have := L.eq t _ hD
  rwa [c₀.left_inv hx] at this

theorem exists_canTransfer (v : B) : ∃ W, IsLocalRepresentative (μ t v) (c t) W (Φ t x) := by
  obtain ⟨p1, p2⟩ := mem_source_and_apply L t hx hD
  have h := inverse_function_local (c₀.symm.trans (pullbackChart (Φ t) (c t))) (isOpen_slice L.isOpen t.1) (fun y hy => (L.eq t y hy).2) (contDiffOn_slice L.smooth t.1)
    (fun y hy => (L.det _ hy).ne') (contDiffOn_slice_fderiv L.isOpen L.smooth t.1 v) hD (by
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨c₀.map_source hx, (mem_pullbackChart_source_iff _ _ _).2 (L.eq t _ hD).1⟩)
  rw [show (c₀.symm.trans (pullbackChart (Φ t) (c t))) (c₀ x) = c t (Φ t x) from (L.eq t _ hD).2.trans p2.symm] at h
  refine ⟨_, L.holomorphic t, p1, h.mono fun y hy => ⟨hy.2.2.1, ?_⟩⟩
  obtain ⟨X, x1, hXMem15⟩ := L.isVector_sum_elim t _ v hy.1
  rw [hy.2.2.2 X hXMem15, x1]
  exact congrArg (fun z => complexLinearPart3 (chartEndo (μ t v) (c t) z)) hy.2.1.symm

theorem lowerPart_linear (hQ : isComplexLinear (toP (c t) (c t (Φ t x)))) (id : toP (c t) (c t (Φ t x)) ∘L fromChartDeriv (c t) (c t (Φ t x)) = .id ℝ _) (a : ℂ) (v w : B) :
    complexLinearPart3 (μ t (a • v + w) (Φ t x)) = a • complexLinearPart3 (μ t v (Φ t x)) + complexLinearPart3 (μ t w (Φ t x)) := by
  obtain ⟨p1, p2⟩ := mem_source_and_apply L t hx hD
  choose X x1 hXMem15 using fun v => L.isVector_sum_elim t _ v hD
  have k : ∀ v, complexLinearPart3 (X v) = complexLinearPart3 (fromChartDeriv (c t) (c t (Φ t x)) ∘L μ t v (Φ t x) ∘L toP (c t) (c t (Φ t x))) := fun v => by
    rw [x1, ← p2, chartEndo, (c t).left_inv p1]
  have e : X (a • v + w) = a • X v + X w := eq_of_comp_invertible (L.det _ hD).ne' (by
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, hXMem15, hXMem15, hXMem15]
    exact slice_fderiv_complexLinear L.isOpen L.smooth L.holo hD a v w)
  exact lowerPart_conj_decomp hQ id (e ▸ k _) (k v) (k w)

theorem pulled_chart_compat {c' : ComplexChart n (Z t).M} (h1 : ContDiffAt ℝ ∞ (c' ∘ (c t).symm) (c t (Φ t x))) (h2 : 0 < (translateWitt (c t) c' (c t (Φ t x))).det) :
    ContDiffAt ℝ ∞ (pullbackChart (Φ t) c' ∘ c₀.symm) (c₀ x) ∧ 0 < (translateWitt c₀ (pullbackChart (Φ t) c') (c₀ x)).det := by
  rw [(mem_source_and_apply L t hx hD).2] at h1 h2
  have hMemNhds := (isOpen_slice L.isOpen t.1).mem_nhds hD
  have cf := (contDiffOn_slice L.smooth t.1).contDiffAt hMemNhds
  have ev : pullbackChart (Φ t) c' ∘ c₀.symm =ᶠ[𝓝 (c₀ x)] (c' ∘ (c t).symm) ∘ fun y => φ (y, t) := eventually_of_mem hMemNhds fun y hy => by
    show c' (Φ t (c₀.symm y)) = c' ((c t).symm (φ (y, t)))
    rw [← (L.eq t y hy).2, (c t).left_inv (L.eq t y hy).1]
  refine ⟨(ContDiffAt.comp (f := fun y => φ (y, t.1)) (c₀ x) h1 cf).congr_of_eventuallyEq ev, ?_⟩
  rw [translateWitt, ev.fderiv_eq, fderiv_comp (f := fun y => φ (y, t.1)) (c₀ x) (h1.differentiableAt (by simp)) (cf.differentiableAt (by simp))]
  exact (mul_pos h2 (L.det _ hD)).trans_eq (LinearMap.det_comp _ _).symm

end ProjectiveVarieties2.OperatorModel.FamilyChartDeformation
