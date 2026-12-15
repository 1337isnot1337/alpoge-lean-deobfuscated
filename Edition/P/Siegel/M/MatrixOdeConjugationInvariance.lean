/- Reading edition
Expands linear maps on matrices entrywise, then shows that solutions of C′ = ΩC with Ω in
a Lie subalgebra conjugate a fixed matrix b into b + V on a connected domain.
-/

import Mathlib
import P.Siegel.L.LieAlgebraBoundAssembly
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace Siegel2.AnalyticUniformization

section
variable {n : Type} [Fintype n] [DecidableEq n]

private lemma linearMap_apply_eq_sum_single (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (M : Matrix n n ℂ) (p q : n) : L M p q = ∑ i, ∑ j, M i j * L (single i j 1) p q := by
  conv_lhs => rw [matrix_eq_sum_single M]
  simp only [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : single i j (M i j) = M i j • single i j (1 : ℂ) := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [e, map_smul, Matrix.smul_apply, smul_eq_mul]

private lemma analyticAt_linearMap_apply_entry (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    {F : ℂ → Matrix n n ℂ} {t₀ : ℂ} (hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) t₀) (p q : n) :
    AnalyticAt ℂ (fun t => L (F t) p q) t₀ := by
  rw [show (fun t => L (F t) p q) = fun t => ∑ i, ∑ j, F t i j * L (single i j 1) p q from
    funext fun t => linearMap_apply_eq_sum_single L (F t) p q]
  exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    (hF i j).mul analyticAt_const

private lemma deriv_linearMap_apply_entry (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) {F : ℂ → Matrix n n ℂ}
    {t : ℂ} (hF : ∀ i j, DifferentiableAt ℂ (fun s => F s i j) t) (p q : n) :
    deriv (fun s => L (F s) p q) t = L (hNoPrimeFactor ℂ F t 1) p q := by
  rw [show (fun s => L (F s) p q) = fun s => ∑ i, ∑ j, F s i j * L (single i j 1) p q from
    funext fun s => linearMap_apply_eq_sum_single L (F s) p q,
    linearMap_apply_eq_sum_single L (hNoPrimeFactor ℂ F t 1) p q]
  have h : HasDerivAt (fun s => ∑ i, ∑ j, F s i j * L (single i j 1) p q)
      (∑ i, ∑ j, deriv (fun s => F s i j) t * L (single i j 1) p q) t :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (hF i j).hasDerivAt.mul_const _
  rw [h.deriv]
  rfl

private lemma conj_sub_mem_of_matrix_ode (hUnitNondegenerate : hNeg) (hNorm9 : MatrixInvDetDerivative) (hB0 : importedConstantZero)
    {𝔥 V : Submodule ℂ (Matrix n n ℂ)} {b : Matrix n n ℂ}
    (hV : ∀ a ∈ 𝔥, ∀ z ∈ V, a * z - z * a ∈ V) (hb : ∀ a ∈ 𝔥, a * b - b * a ∈ V)
    {C Ω : ℂ → Matrix n n ℂ} {T : Set ℂ} (hOpen14 : IsOpen T) (hPreconnected2 : IsPreconnected T)
    (h0 : (0 : ℂ) ∈ T) (hInitOne : C 0 = 1) (hC : matrixAnalyticOn ℂ C T) (hDetNe29 : ∀ t ∈ T, (C t).det ≠ 0)
    (hPos22 : ∀ t ∈ T, Ω t ∈ 𝔥) (hSumEntryAnalytic : ∀ i j, AnalyticAt ℂ (fun t => Ω t i j) 0)
    (hd : ∀ t ∈ T, hNoPrimeFactor ℂ C t 1 = Ω t * C t) :
    ∀ t ∈ T, C t * b * (C t)⁻¹ - b ∈ V := by
  obtain ⟨W, hW⟩ := V.exists_isCompl
  obtain ⟨π, hπ⟩ : ∃ π : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ, π = W.projection V hW.symm := ⟨_, rfl⟩
  have hProjZero : ∀ x, π x = 0 ↔ x ∈ V := fun x => by
    rw [hπ]; exact Submodule.projection_apply_eq_zero_iff _
  have hSubProjMem : ∀ x, x - π x ∈ V := fun x => by
    rw [hπ]; exact Submodule.sub_projection_mem _ x
  have hT1_2 := (hUnitNondegenerate ℂ ℂ T).1
  have hInvSmooth : matrixAnalyticOn ℂ (fun t => (C t)⁻¹) T := ((hUnitNondegenerate ℂ ℂ T).2.2 n C hC).2.2 hDetNe29
  have hbc : matrixAnalyticOn ℂ (fun _ : ℂ => b) T := fun _ _ _ _ => analyticAt_const
  have hMulSmooth : matrixAnalyticOn ℂ (fun t => C t * b) T := (hT1_2 n n n C (fun _ => b) hC hbc).1
  have hP : matrixAnalyticOn ℂ (fun t => C t * b * (C t)⁻¹) T :=
    (hT1_2 n n n (fun t => C t * b) (fun t => (C t)⁻¹) hMulSmooth hInvSmooth).1
  have hz : ∀ i j, AnalyticOnNhd ℂ (fun t => (C t * b * (C t)⁻¹ - b) i j) T :=
    fun i j => (hP i j).sub analyticOnNhd_const
  have hDeriv : ∀ t ∈ T, hNoPrimeFactor ℂ (fun s => C s * b * (C s)⁻¹ - b) t 1 =
      Ω t * (C t * b * (C t)⁻¹) - C t * b * (C t)⁻¹ * Ω t := by
    intro t ht
    have hSingleton : matrixAnalyticOn ℂ C {t} := fun i j => (hC i j).mono (Set.singleton_subset_iff.2 ht)
    have hinv := (hNorm9 ℂ ℂ n C t 1 hSingleton (hDetNe29 t ht)).1
    have hMulInv : C t * (C t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hDetNe29 t ht))
    have e1 : hNoPrimeFactor ℂ (fun s => C s * b * (C s)⁻¹ - b) t 1 = hNoPrimeFactor ℂ (fun s => C s * b * (C s)⁻¹) t 1 := by
      ext i j; simp [hNoPrimeFactor]
    have hconst : hNoPrimeFactor ℂ (fun _ : ℂ => b) t 1 = 0 := by ext i j; simp [hNoPrimeFactor]
    rw [e1, (hT1_2 n n n _ _ hMulSmooth hInvSmooth).2 t ht 1, (hT1_2 n n n C (fun _ => b) hC hbc).2 t ht 1,
      hconst, hinv, hd t ht]
    calc _ = Ω t * (C t * b * (C t)⁻¹) - C t * b * (C t)⁻¹ * Ω t * (C t * (C t)⁻¹) := by
          noncomm_ring
      _ = _ := by rw [hMulInv, mul_one]
  have hDerivEventually : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ k : n × n,
      deriv (fun s => π (C s * b * (C s)⁻¹ - b) k.1 k.2) t =
        ∑ l : n × n, π (Ω t * single l.1 l.2 1 - single l.1 l.2 1 * Ω t) k.1 k.2 *
          π (C t * b * (C t)⁻¹ - b) l.1 l.2 := by
    filter_upwards [hOpen14.mem_nhds h0] with t ht k
    rw [deriv_linearMap_apply_entry π (fun i j => (hz i j t ht).differentiableAt) k.1 k.2, hDeriv t ht]
    obtain ⟨Y, hY⟩ : ∃ Y, π (C t * b * (C t)⁻¹ - b) = Y := ⟨_, rfl⟩
    rw [hY]
    have hdiff : π (Ω t * (C t * b * (C t)⁻¹) - C t * b * (C t)⁻¹ * Ω t) =
        π (Ω t * Y - Y * Ω t) := by
      rw [← sub_eq_zero, ← map_sub, hProjZero]
      have e : Ω t * (C t * b * (C t)⁻¹) - C t * b * (C t)⁻¹ * Ω t - (Ω t * Y - Y * Ω t) =
          (Ω t * b - b * Ω t) + (Ω t * (C t * b * (C t)⁻¹ - b - Y) -
            (C t * b * (C t)⁻¹ - b - Y) * Ω t) := by
        noncomm_ring
      rw [e]
      exact V.add_mem (hb _ (hPos22 t ht)) (hV _ (hPos22 t ht) _ (hY ▸ hSubProjMem _))
    rw [hdiff]
    have hL := linearMap_apply_eq_sum_single
      (π ∘ₗ (LinearMap.mulLeft ℂ (Ω t) - LinearMap.mulRight ℂ (Ω t))) Y k.1 k.2
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at hL
    rw [hL, Fintype.sum_prod_type' (fun i j => π (Ω t * single i j 1 - single i j 1 * Ω t) k.1 k.2 * Y i j)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hCommEntryAnalytic : ∀ k l : n × n, AnalyticAt ℂ
      (fun t => π (Ω t * single l.1 l.2 1 - single l.1 l.2 1 * Ω t) k.1 k.2) 0 := by
    intro k l
    have h := analyticAt_linearMap_apply_entry
      (π ∘ₗ (LinearMap.mulRight ℂ (single l.1 l.2 (1 : ℂ)) - LinearMap.mulLeft ℂ (single l.1 l.2 1)))
      hSumEntryAnalytic k.1 k.2
    simpa only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply] using h
  have hZeroAt : (fun k : n × n => π (C 0 * b * (C 0)⁻¹ - b) k.1 k.2) = 0 := by
    funext k; simp [hInitOne]
  have hB0App := hB0 (n × n) (fun t k => π (C t * b * (C t)⁻¹ - b) k.1 k.2)
    (fun t k l => π (Ω t * single l.1 l.2 1 - single l.1 l.2 1 * Ω t) k.1 k.2) 0
    (fun k => analyticAt_linearMap_apply_entry π (fun i j => hz i j 0 h0) k.1 k.2) hCommEntryAnalytic hDerivEventually hZeroAt
  intro t ht
  rw [← hProjZero]
  ext p q
  have hk := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (f := fun s => π (C s * b * (C s)⁻¹ - b) p q)
    (fun s hs => analyticAt_linearMap_apply_entry π (fun i j => hz i j s hs) p q) hPreconnected2 h0
    (hB0App.mono fun s hs => congrFun hs (p, q)) ht
  exact hk

end

theorem conjugation_invariance_theorem : monodromyMembershipFromInputs := by
  intro hUnitNondegenerate hNorm9 hB0 hBaseAxiom d n _ _ _ _ c D 𝔥 hOpen hConvex hc hDetNe29 hom hw1 w hw
  obtain ⟨hW1, hwOneSpec, hc1⟩ := hw1
  refine ⟨hDetNe29 w hw, fun V b hV hb => ?_⟩
  show c w * b * (c w)⁻¹ - b ∈ V
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℂ → d → ℂ, ℓ = fun t => hW1 + t • (w - hW1) := ⟨_, rfl⟩
  have hLine : ∀ t i, ℓ t i = hW1 i + t * (w i - hW1 i) := fun t i => by simp [hℓ]
  have hLineAnalytic : ∀ t, AnalyticAt ℂ ℓ t := by
    intro t; rw [hℓ]; fun_prop
  have hCont : Continuous ℓ := by rw [hℓ]; fun_prop
  have hL0 : ℓ 0 = hW1 := by simp [hℓ]
  have hL1 : ℓ 1 = w := by simp [hℓ]
  have hDerivLine : ∀ t i, deriv (fun s => ℓ s i) t = w i - hW1 i := by
    intro t i
    have h := ((hasDerivAt_id t).mul_const (w i - hW1 i)).const_add (hW1 i)
    simp only [id, one_mul] at h
    rw [show (fun s => ℓ s i) = fun s => hW1 i + s * (w i - hW1 i) from funext fun s => hLine s i]
    exact h.deriv
  have hZeroMem : (0 : ℂ) ∈ ℓ ⁻¹' D := by rw [Set.mem_preimage, hL0]; exact hwOneSpec
  have hOneMem : (1 : ℂ) ∈ ℓ ⁻¹' D := by rw [Set.mem_preimage, hL1]; exact hw
  have hPreconnected2 : Convex ℝ (ℓ ⁻¹' D) := by
    intro x hx y hy a e ha he hae
    have hmem := hConvex hx hy ha he hae
    have hSumOne : (a : ℂ) + e = 1 := by exact_mod_cast hae
    show ℓ (a • x + e • y) ∈ D
    convert hmem using 1
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, hLine, Complex.real_smul]
    linear_combination (-(hW1 i)) * hSumOne
  have hC : matrixAnalyticOn ℂ (fun t => c (ℓ t)) (ℓ ⁻¹' D) := fun i j t ht => (hc i j (ℓ t) ht).comp (hLineAnalytic t)
  obtain ⟨chain3, -, hchain⟩ := hBaseAxiom d n c D hOpen hc hDetNe29
  have hPos22 : ∀ t ∈ ℓ ⁻¹' D, ∑ i, (w i - hW1 i) • logDeriv2 c i (ℓ t) ∈ 𝔥 := fun t ht =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hom _ ht i)
  have hSumEntryAnalytic : ∀ p q, AnalyticAt ℂ (fun t => (∑ i, (w i - hW1 i) • logDeriv2 c i (ℓ t)) p q) 0 := by
    intro p q
    rw [show (fun t => (∑ i, (w i - hW1 i) • logDeriv2 c i (ℓ t)) p q) =
        fun t => ∑ i, (w i - hW1 i) * logDeriv2 c i (ℓ t) p q from
      funext fun t => by simp [Matrix.sum_apply]]
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      analyticAt_const.mul ((chain3 i p q (ℓ 0) hZeroMem).comp (hLineAnalytic 0))
  have hd : ∀ t ∈ ℓ ⁻¹' D, hNoPrimeFactor ℂ (fun t => c (ℓ t)) t 1 =
      (∑ i, (w i - hW1 i) • logDeriv2 c i (ℓ t)) * c (ℓ t) := by
    intro t ht
    rw [hchain ℓ t (hLineAnalytic t) ht]
    simp only [hDerivLine]
  have key := conj_sub_mem_of_matrix_ode hUnitNondegenerate hNorm9 hB0 hV hb (hOpen.preimage hCont)
    hPreconnected2.isPreconnected hZeroMem (by rw [hL0]; exact hc1) hC (fun t ht => hDetNe29 _ ht) hPos22 hSumEntryAnalytic hd 1 hOneMem
  rwa [hL1] at key

end Siegel2.AnalyticUniformization
