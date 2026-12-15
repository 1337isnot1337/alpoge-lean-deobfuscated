/- Reading edition
Shows that a pluricanonical section lies in the deeper order filtration at a point exactly
when its leading coefficient relative to a uniformizer vanishes, and derives the vanishing
order step.
-/

import P.Arithmetic.H.HeightInequalityFramework
import P.Arithmetic.R.ReductionMapsAndBranchLocalOrders

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Height

open Module Conjugation
open scoped NNReal Classical

namespace UniformizerFiltration

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F]

theorem order_bound_of_mem_vanishing_space (hI : memRRSpaceIff) (X : Frame Ω F) (x : Place5 Ω F) (n j : ℤ) {f : F}
    (hf : f ∈ X.R n (-Finsupp.single x j)) : x.OrderAtLeast3 (j - n * X.K x) f := by
  rw [Frame.R, hI Ω F] at hf
  have := hf x
  simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.single_eq_same] at this
  exact x.bounded_mono232 (by omega) this

theorem mem_R_succ_iff_leading_zero (hI : memRRSpaceIff) (hK : LaurentExpansionAxioms) (X : Frame Ω F) (x : Place5 Ω F)
    (hz : x.order3 x.uniformizer5 = 1) (n j : ℤ) (f : F) :
    f ∈ X.R n (-Finsupp.single x (j + 1)) ↔
      f ∈ X.R n (-Finsupp.single x j) ∧ differentialCoeff X n x.uniformizer5 x j f = 0 := by
  obtain ⟨-, -, -, -, hKSpec2, -, -, -, hKProp2, -⟩ := hK Ω F X x x.uniformizer5 hz
  have hx : ∀ m : ℤ, f ∈ X.R n (-Finsupp.single x m) ↔
      x.OrderAtLeast3 (m - n * X.K x) f ∧ ∀ P, P ≠ x → P.OrderAtLeast3 (-(n * X.K P)) f := by
    intro m
    rw [Frame.R, hI Ω F]
    constructor
    · intro h
      refine ⟨?_, fun P hP => ?_⟩
      · have := h x
        simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_eq_same] at this
        exact x.bounded_mono232 (by omega) this
      · have := h P
        simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_apply, Ne.symm hP, ↓reduceIte] at this
        exact P.bounded_mono232 (by omega) this
    · rintro ⟨h1, h2⟩ P
      by_cases hP : P = x
      · subst hP
        simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_eq_same]
        exact P.bounded_mono232 (by omega) h1
      · simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_apply, Ne.symm hP, ↓reduceIte]
        exact P.bounded_mono232 (by omega) (h2 P hP)
  rw [hx, hx, hKProp2, hKProp2, hKSpec2, hKSpec2]
  unfold differentialCoeff
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun l hl => h1 l (by omega), h2⟩, h1 j (by omega)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun l hl => ?_, h2⟩
    rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hl) with hl | rfl
    · exact h1 l hl
    · exact h3

end UniformizerFiltration

theorem vanishing_order_step_holds : JetStepHeightBoundStep := by
  intro hC hA hB hK hL L Ω F _ _ _ _ _ _ t ht hg C x h hh n hn j hJ
  obtain ⟨μ, hμ, hs, rfl⟩ := hh
  have hz : x.order3 x.uniformizer5 = 1 := x.order_uniformizer hC.valNeZero
  have hM := hA.mean L Ω t ht
  have hD := hA.degree L Ω t ht F F F
  obtain ⟨hKSpec, hKProp, -⟩ := hK Ω F C.X x x.uniformizer5 hz
  let l : F →ₗ[Ω] Ω :=
    { toFun := fun q => differentialCoeff C.X n x.uniformizer5 x j q
      map_add' := fun f g => by simp only [differentialCoeff, add_div]; exact hKSpec _ _ _
      map_smul' := fun c f => by simp only [differentialCoeff, smul_div_assoc, RingHom.id_apply]; exact hKProp _ _ _ }
  set W := C.X.R n (-Finsupp.single x (j : ℤ)) with hCast2
  have hWLe : W ≤ C.X.R n 0 := riemann_roch_space_mono hC.spaceMono (Finsupp.le_def.mpr fun P => by
    simp only [Finsupp.add_apply, Finsupp.neg_apply, add_zero,
      Finsupp.single_apply]
    split_ifs <;> omega)
  have hKerEq : W ⊓ LinearMap.ker l = C.X.R n (-Finsupp.single x ((j : ℤ) + 1)) := by
    ext f
    rw [UniformizerFiltration.mem_R_succ_iff_leading_zero hC.spaceMono hK C.X x hz]
    rfl
  have hWBounded : HasGaloisOrthonormalBasis (C.ν n) W := hD.sub _ _ _ (hB L Ω F t ht hg C n hn).1 hWLe
  have hex : ∃ v ∈ W, l v ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    apply hJ
    rw [← hKerEq]
    exact inf_eq_left.mpr fun v hWitness => hcon v hWitness
  have hμ0 : ∀ b, μ b ≠ 0 := fun b hb => by
    obtain ⟨s, -, -, h1⟩ := (hμ b).unit
    rw [hb] at h1
    simp at h1
  set m : ℤ := n + j with hm
  have hφ : ∀ b, μ b ^ m ≠ 0 := fun b => zpow_ne_zero _ (hμ0 b)
  have hStepsPow : IsAdmissiblePlaceFunction fun b => size2 (μ b ^ m) := by
    have := hM.map₂ (fun a _ => (m : ℝ) * a) _ _ (by simp) hs hs
    simpa [neg_log_zpow] using this
  have key := ((hL L Ω t ht F (C.ν n) W l (fun b => μ b ^ m) hWBounded hex hφ).2 hStepsPow).1
    fun b v hWitness => (hμ b).upper n (by omega) j v (hWLe hWitness) (UniformizerFiltration.order_bound_of_mem_vanishing_space hC.spaceMono C.X x n j hWitness)
  have hDegPow : (mean2 fun b => size2 (μ b ^ m)) = m * mean2 fun b => size2 (μ b) := by
    rw [← hM.linear2.smul (m : ℝ) _ hs]
    congr 1
    funext b
    simp [neg_log_zpow]
  rw [hKerEq, hDegPow] at key
  unfold vanishingSpaceDegree
  rw [hm] at key
  push_cast at key
  linarith

end ArithmeticCore.ValuedFunctionFields.Height
