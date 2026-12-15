/- Reading edition
Proves the Jacobian estimate from a standard filtration span and natural pairing
hypothesis, extracting a pairing map and nonnegativity of an auxiliary theta-sigma
quantity.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds
import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

theorem jacobian_estimate_holds2 : WronskianSetupImplication := by
  intro hC hP hK L Ω F _ _ _ _ _ _ t hb hg C r d₀ d a₀ a hS
  obtain ⟨-, θ, hθ, -, -, hThetaSpec⟩ := hP Ω F C.X
  have hlift : ∀ i, ExtendsDerivation (Matrix.vecCons d₀ d i) (Matrix.vecCons a₀ a i) := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hS.lift.1
    · simpa using hS.lift.2 i
  have hThetaEq : ∀ i (q : C.X.R 2 0), derivationResidueSum C.X (Matrix.vecCons a₀ a i) q = θ (Matrix.vecCons d₀ d i) q :=
    fun i q => hθ _ _ (hlift i) q
  have : FiniteDimensional Ω (C.X.R 2 0) := hC.finiteDim Ω F _
  have hDegEq : ((2 : ℤ) • C.X.K + 0 : Divisor2 Ω F).indexWeight = 4 * (genus2 Ω F : ℤ) - 4 := by
    rw [add_zero, Divisor2.degree_zsmul, hC.degreeAdd Ω F C.X]; ring
  have hdim : finrank Ω (C.X.R 2 0) = r + 1 := by
    have h1 := hC.weightData Ω F ((2 : ℤ) • C.X.K + 0) (by rw [hDegEq]; omega)
    rw [hDegEq] at h1
    have h2 := hS.card
    show finrank Ω (riemannRochSpace2 Ω ((2 : ℤ) • C.X.K + 0)) = r + 1
    omega
  let Φ : C.X.R 2 0 →ₗ[Ω] (Fin (r + 1) → Ω) := LinearMap.pi fun i => θ (Matrix.vecCons d₀ d i)
  have hinj : Function.Injective Φ := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun q hq => ?_)
    have h0 : ∀ i, derivationResidueSum C.X (Matrix.vecCons a₀ a i) q = 0 := fun i => by rw [hThetaEq]; exact congrFun hq i
    exact Subtype.ext (hS.inj q q.2 (by simpa using h0 0) fun i => by simpa using h0 i.succ)
  have hsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hdim, Module.finrank_fin_fun])).1 hinj
  have hN : ∀ (δ : Derivation ℤ Ω Ω) (α : Derivation ℤ F F), ExtendsDerivation δ α → (δ t = 0 ∨ δ t = 1) →
      (∀ c, ∃ c', δ (algebraMap L Ω c) = algebraMap L Ω c') → ∀ q ∈ C.X.R 2 0, (∀ γ, C.ρ γ q = q) →
      derivationResidueSum C.X α q ∈ C.N.1 := by
    intro δ α hl ht hL q hq hinv
    have hcomm := ((hK L Ω t hb C.N).2 δ ht hL).2
    rw [hθ δ α hl ⟨q, hq⟩]
    refine (hK L Ω t hb C.N).1 _ fun γ => ?_
    have := hThetaSpec (C.ρ γ) γ.toRingEquiv (C.hFixed66 γ) δ δ (fun c => hcomm γ c) ⟨q, hq⟩ ⟨q, hq⟩ (by
      show q = C.ρ γ q * C.X.D (C.ρ γ C.X.x) ^ 2
      rw [C.fix γ, C.X.hD, one_pow, mul_one, hinv γ])
    exact this.symm
  obtain ⟨preimage, hPreimage⟩ := hsurj fun _ => 1
  have hThetaOne : θ d₀ preimage = 1 := congrFun hPreimage 0
  obtain ⟨f, hf⟩ := LinearMap.exists_extend (θ d₀)
  refine ⟨fun q hq h => hS.inj q hq (h d₀ a₀ hS.lift.1) fun i => h (d i) (a i) (hS.lift.2 i),
    fun q hq hinv => ⟨hN d₀ a₀ hS.lift.1 (Or.inr hS.scaledDerivation.1) (fun c => ⟨0, by rw [hS.scaledDerivation.2 c, map_zero]⟩)
      q hq hinv, fun i => hN (d i) (a i) (hS.lift.2 i) (Or.inl (hS.derivSpec i).1) (hS.derivSpec i).2 q hq hinv⟩,
    ⟨f, fun q hq => ?_, ?_⟩, ?_, ?_⟩
  · have := LinearMap.congr_fun hf ⟨q, hq⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply] at this
    rw [this]; exact (hθ d₀ a₀ hS.lift.1 ⟨q, hq⟩).symm
  · rw [eq_top_iff]; intro y _
    refine ⟨y • (preimage : F), (C.X.R 2 0).smul_mem y preimage.2, ?_⟩
    have := LinearMap.congr_fun hf (y • preimage)
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply, Submodule.coe_smul] at this
    rw [this, map_smul, hThetaOne, smul_eq_mul, mul_one]
  · let B := Module.finBasisOfFinrankEq Ω (C.X.R 2 0) hdim
    refine ⟨fun j => (B j : F), ?_⟩
    rw [show (fun j => (B j : F)) = (C.X.R 2 0).subtype ∘ B from rfl, Set.range_comp, Submodule.span_image,
      B.span_eq, Submodule.map_top, Submodule.range_subtype]
  · intro e he
    have hmem : ∀ j, e j ∈ C.X.R 2 0 := fun j => he ▸ Submodule.subset_span ⟨j, rfl⟩
    have hli : LinearIndependent Ω e := by
      rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, he, hdim, Fintype.card_fin]
    refine ⟨hli, fun h0 => ?_, fun g => ?_⟩
    · unfold wronskianDet at h0
      obtain ⟨v, hVNeZero, hMulVecZero⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
      have hq : Φ (∑ j, v j • ⟨e j, hmem j⟩) = 0 := by
        funext i
        have := congrFun hMulVecZero i
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
        simp only [Φ, LinearMap.pi_apply, map_sum, map_smul, smul_eq_mul, Pi.zero_apply]
        rw [← this]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hThetaEq i ⟨e j, hmem j⟩, mul_comm]
      have hqZero := hinj (hq.trans (map_zero Φ).symm)
      apply hVNeZero
      have h3 : ∑ j, v j • e j = 0 := by
        have := congrArg Subtype.val hqZero
        simpa using this
      ext j
      exact Fintype.linearIndependent_iff.1 hli v h3 j
    · unfold wronskianDet
      have hm : (Matrix.of fun i j => derivationResidueSum C.X (Matrix.vecCons a₀ a i) (∑ k, g j k • e k)) =
          (Matrix.of fun i j => derivationResidueSum C.X (Matrix.vecCons a₀ a i) (e j)) * g.transpose := by
        ext i j
        have hs : ∑ k, g j k • e k ∈ C.X.R 2 0 :=
          Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hmem k)
        have hSumMk : (⟨∑ k, g j k • e k, hs⟩ : C.X.R 2 0) = ∑ k, g j k • ⟨e k, hmem k⟩ :=
          Subtype.ext (by simp)
        rw [Matrix.of_apply, show ∑ k, g j k • e k = ((⟨∑ k, g j k • e k, hs⟩ : C.X.R 2 0) : F) from rfl,
          hThetaEq i, hSumMk, map_sum, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, smul_eq_mul, Matrix.of_apply, hThetaEq i ⟨e k, hmem k⟩, Matrix.transpose_apply, mul_comm]
      rw [hm, Matrix.det_mul, Matrix.det_transpose, mul_comm]

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
