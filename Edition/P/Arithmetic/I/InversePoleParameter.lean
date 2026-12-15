/- Reading edition
Shows that if u agrees with p⁻¹ up to integral terms for a uniformizer p then u has
valuation −1, and uses this to construct a pole parameter from lifting data.
-/

import P.Arithmetic.F.FunctionFieldTraceProgramStatements

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open Module
open scoped Classical

namespace InversePoleParameter

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem valuation_eq_neg_one_of_near_inv (hM : OrderMul) (hA : upperTailAdd) (P : Place5 k F) {p u : F} (hp : P.order3 p = 1)
    (hp0 : p ≠ 0) (h : P.OrderAtLeast3 0 (u - p⁻¹)) : P.order3 u = -1 := by
  have hinv : P.order3 p⁻¹ = -1 := by rw [P.valuation_order_inv hM hp0, hp]
  have hpInv : p⁻¹ ≠ 0 := inv_ne_zero hp0
  have hu : u ≠ 0 := by
    rintro rfl
    rw [zero_sub] at h
    rcases h with h | h
    · exact hpInv (neg_eq_zero.mp h)
    · rw [P.order_neg10 hM, hinv] at h
      omega
  have h1 : P.OrderAtLeast3 (-1) u := by
    have := hA k F P (-1) _ _ (P.bounded_mono232 (by norm_num) h) (Or.inr hinv.ge : P.OrderAtLeast3 (-1) p⁻¹)
    rwa [sub_add_cancel] at this
  have h2 : ¬ P.OrderAtLeast3 0 u := by
    intro hu0
    have := P.bounded_sub8 hM hA hu0 h
    rw [sub_sub_cancel] at this
    rcases this with h | h
    · exact hpInv h
    · omega
  rcases h1 with h1 | h1
  · exact absurd h1 hu
  · have : ¬ 0 ≤ P.order3 u := fun h' => h2 (Or.inr h')
    omega

end InversePoleParameter

theorem pole_parameter_construction : KodairaSpencerAssembly := by
  intro hL hC hA hS hK hD hM Ω F _ _ _ _ X
  obtain ⟨lift, -, -, -⟩ := hA Ω F X
  obtain ⟨θ, hθ⟩ := hK Ω F X
  refine ⟨lift, θ, hθ, fun d => ?_, fun hV y => ?_, ?_⟩
  · obtain ⟨a, ha, -⟩ := (lift d 0).exists
    constructor
    · intro h0
      by_cases hP : Nonempty (Place5 Ω F)
      · obtain ⟨y⟩ := hP
        obtain ⟨a', ha', hy, hreg⟩ := hD Ω F X d a y 0 ha fun q hq => by
          rw [zero_mul]
          exact (hθ d a ha ⟨q, hq⟩).trans (by rw [h0]; rfl)
        refine ⟨a', ha', fun P => ?_⟩
        by_cases hPEq16 : P = y
        · subst hPEq16
          simpa using hy
        · exact hreg P hPEq16
      · exact ⟨a, ha, fun P => (hP ⟨P⟩).elim⟩
    · rintro ⟨a', ha', hreg⟩
      refine LinearMap.ext fun q => ?_
      rw [← hθ d a' ha' q, hS Ω F X d a' ∅ (fun P => P.uniformizer5) 0 ha' ⟨by simp, fun P _ => hreg P⟩ q q.2]
      simp
  · have hz := y.order_uniformizer hL.valNeZero
    obtain ⟨hEvalBound, hAevalSmul, -⟩ := hC Ω F X y y.uniformizer5 hz
    let φ : X.R 2 0 →ₗ[Ω] Ω :=
      { toFun := fun q => differentialCoeff X 2 y.uniformizer5 y 0 q
        map_add' := fun q q' => by
          simp only [differentialCoeff, Submodule.coe_add, add_div]
          exact hEvalBound 0 _ _
        map_smul' := fun c q => by
          simp only [differentialCoeff, Submodule.coe_smul, smul_div_assoc, RingHom.id_apply, smul_eq_mul]
          exact hAevalSmul 0 c _ }
    have : FiniteDimensional Ω (X.R 2 0) := hL.finiteDim Ω F _
    have hCoannihBot : (LinearMap.range θ).dualCoannihilator = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun v hv => Subtype.ext ?_
      rw [Submodule.mem_dualCoannihilator] at hv
      exact hV v.1 v.2 fun d a ha => (hθ d a ha v).trans (hv (θ d) ⟨d, rfl⟩)
    have htop : LinearMap.range θ = ⊤ := by
      have := Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range θ)
      rwa [hCoannihBot, Submodule.dualAnnihilator_bot, eq_comm] at this
    obtain ⟨d, hd⟩ : φ ∈ LinearMap.range θ := htop ▸ Submodule.mem_top
    obtain ⟨a, ha, -⟩ := (lift d 0).exists
    obtain ⟨a', ha', hy, hreg⟩ := hD Ω F X d a y 1 ha fun q hq => by
      rw [one_mul]
      exact (hθ d a ha ⟨q, hq⟩).trans (by rw [hd]; rfl)
    refine ⟨d, a', ha', InversePoleParameter.valuation_eq_neg_one_of_near_inv hL.existence3 hL.dualSpan y hz (y.uniformizer_ne_zero4 hL.valNeZero) ?_,
      hreg⟩
    simpa using hy
  · intro j σ hj d d' hd q q' hq'
    obtain ⟨a, ha, -⟩ := (lift d 0).exists
    obtain ⟨a', ha', haEq⟩ := hM Ω F X ⟨j, σ, hj⟩ d d' a hd ha
    rw [← hθ d' a' ha' q', ← hθ d a ha q, hq']
    exact haEq q.1 q.2 (hq' ▸ q'.2)

end ArithmeticCore.ValuedFunctionFields.Conjugation
