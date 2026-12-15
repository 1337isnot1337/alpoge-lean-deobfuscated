/- Reading edition
Proves the depth exponent lower bound step by choosing split models for each scaled point
and combining scale chain, jet and power estimates.
-/

import P.Arithmetic.H.HeightInequalityFramework
import P.Arithmetic.R.ReductionMapsAndBranchLocalOrders

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Height

open Module Conjugation
open scoped NNReal Classical

theorem depth_exponent_lower_holds : LocalHeightsExistStep := by
  intro cl al scaleChain bu co jets hUniformizer hPowLeLam L Ω F _ _ _ _ _ _ t ht hg C x
  choose S M hM hB _ using scaleChain L Ω F t ht hg C
  set μ : NormalizedPlace L t → ℝ≥0 := fun b => localCotangentNorm (M b) C.X b.1 x
  have hJets : ∀ b : NormalizedPlace L t, ∀ n ≥ (1 : ℤ), ∀ j : ℕ, ∀ q ∈ C.X.R n 0, x.OrderAtLeast3 (j - n * C.X.K x) q →
      b.1 (differentialCoeff C.X n x.uniformizer5 x j q) * μ b ^ (n + j) ≤ gaussSupNorm C.X n b.1 q := fun b =>
    jets L Ω F t ht hg C.X b (S b) (M b) (hM b) x
  have hunit : ∀ b : NormalizedPlace L t, ∃ s ∈ C.X.R 3 0, gaussSupNorm C.X 3 b.1 s ≤ 1 ∧
      b.1 (differentialCoeff C.X 3 x.uniformizer5 x 0 s) * μ b ^ 3 = 1 := fun b =>
    hUniformizer L Ω F t ht hg C.X b (S b) (M b) (hM b) (hB b) x
  refine ⟨mean2 fun b => size2 (μ b), μ, fun b => ⟨hJets b, hunit b⟩, ?_, rfl⟩
  by_cases hNonzero : Nonempty (NormalizedPlace L t)
  swap
  · exact ⟨⟨⟨⊥, inferInstance⟩, fun b => (hNonzero ⟨b⟩).elim⟩,
      ⟨1, one_ne_zero, fun b => (hNonzero ⟨b⟩).elim⟩⟩
  obtain ⟨b₀⟩ := hNonzero
  have hJointOne : x.order3 x.uniformizer5 = 1 := x.order_uniformizer cl.valNeZero
  obtain ⟨hCoA, hCoB, -⟩ := co Ω F C.X x x.uniformizer5 hJointOne
  let l : F →ₗ[Ω] Ω :=
    { toFun := fun q => differentialCoeff C.X 3 x.uniformizer5 x 0 q
      map_add' := fun q q' => by simp only [differentialCoeff, add_div]; exact hCoA 0 _ _
      map_smul' := fun c q => by simp only [differentialCoeff, smul_div_assoc, RingHom.id_apply, smul_eq_mul]; exact hCoB 0 c _ }
  have hUnitCube : ∀ b : NormalizedPlace L t, ∀ s, b.1 (differentialCoeff C.X 3 x.uniformizer5 x 0 s) * μ b ^ 3 = 1 →
      differentialCoeff C.X 3 x.uniformizer5 x 0 s ≠ 0 ∧ μ b ^ 3 ≠ 0 := fun b s he =>
    ⟨fun h0 => by rw [h0, map_zero, zero_mul] at he; exact zero_ne_one he,
      fun h0 => by rw [h0, mul_zero] at he; exact zero_ne_one he⟩
  have hFiniteSteps : IsAdmissiblePlaceFunction fun b => size2 (μ b ^ 3) := by
    refine (hPowLeLam L Ω t ht F (C.ν 3) (C.X.R 3 0) l (fun b => μ b ^ 3) (bu L Ω F t ht hg C 3 (by norm_num)).1
      ?_ ?_).1 fun b => ⟨fun v hv => ?_, ?_⟩
    · obtain ⟨s, hs, -, he⟩ := hunit b₀
      exact ⟨s, hs, (hUnitCube b₀ s he).1⟩
    · intro b
      obtain ⟨s, -, -, he⟩ := hunit b
      exact (hUnitCube b s he).2
    · have hxCond : x.OrderAtLeast3 (((0 : ℕ) : ℤ) - 3 * C.X.K x) v := by
        have := (cl.spaceMono Ω F (3 • C.X.K + 0) v).1 hv x
        simpa using this
      have h := hJets b 3 (by norm_num) 0 v hv hxCond
      simp only [Nat.cast_zero, add_zero, zpow_ofNat] at h
      exact h
    · obtain ⟨s, hs, hn, he⟩ := hunit b
      refine ⟨s, hs, (hUnitCube b s he).1, ?_⟩
      show gaussSupNorm C.X 3 b.1 s ≤ b.1 (differentialCoeff C.X 3 x.uniformizer5 x 0 s) * μ b ^ 3
      rw [he]
      exact hn
  have h := (al.mean L Ω t ht).map₂ (fun u _ => u / 3) _ _ (zero_div 3) hFiniteSteps hFiniteSteps
  convert h using 2 with b
  rw [neg_log_pow]
  push_cast
  ring

end ArithmeticCore.ValuedFunctionFields.Height
