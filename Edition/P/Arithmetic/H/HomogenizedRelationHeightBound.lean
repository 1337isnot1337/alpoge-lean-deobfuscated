/- Reading edition
Combines several inputs with a homogenized monic relation and its total coefficient degree
to bound the height of a relation between two coordinates of a model.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical Pointwise

theorem homogenized_relation_height_bound : SpanPropagationStep := by
  intro hC basicFacts hCSpec hK hSBasic hStandard hSU hSumHeight k F _ _ _ _ X hg Q Δ hΔ a b a' b' i i' hb hHomogRel hFApplied hSp
  have hDisc3 : Q.Y.K Δ = 0 := ((hK k F X hg Q).2 Δ hΔ.1).1
  have hinj := (hSBasic k F X hg Q).1
  have hBoxDeriv : ∀ (n : ℤ) (i0 : ℕ) s, s ∈ box ⊤ (X.R n 0) → s ∈ jetFiltration X.D i0 →
      Q.ι s ∈ riemannRochSpace2 Q.Φ (n • Q.Y.K + -Finsupp.single Δ (i0 : ℤ)) := by
    intro n i0 s hs hsDeriv
    have h1 := (hC.spaceMono Q.Φ Q.G _ _).1 ((hSBasic k F X hg Q).2.1 n s hs)
    have h2 := ((hStandard k F X hg Q Δ hΔ i0).1 s).1 hsDeriv
    refine (hC.spaceMono Q.Φ Q.G _ _).2 fun P' => ?_
    by_cases hP : P' = Δ
    · rw [hP]
      simpa [hDisc3] using h2
    · have := h1 P'
      simpa [Finsupp.single_apply, Ne.symm hP] using this
  have hMulMem13 : ∀ (n n' : ℤ) (f f' : F), f ∈ X.R n 0 → f' ∈ X.R n' 0 → f * f' ∈ X.R (n' + n) 0 := by
    intro n n' f f' hf hf'
    have := ((basicFacts k F X).2 (n • X.K + 0)).2.1 (n' • X.K + 0) f hf f' hf'
    have e : n • X.K + 0 + (n' • X.K + 0) = (n' + n) • X.K + 0 := by rw [add_smul]; abel
    rw [e] at this
    exact this
  have hBoxMul : ∀ s t, s ∈ box (X.R a' 0) (X.R b' 0) → t ∈ box (X.R a 0) (X.R b 0) →
      s * t ∈ box (X.R (a + a') 0) (X.R (b + b') 0) := by
    intro s t hs ht
    refine box_induction_on (p := fun s => s * t ∈ box (X.R (a + a') 0) (X.R (b + b') 0))
      (fun u hu q hq => ?_) (fun s1 s2 h1 h2 => ?_) hs
    · exact tmul_mul_mem_box (fun f hf => hMulMem13 a' a u f hu hf) (fun f hf => hMulMem13 b' b q f hq hf) ht
    · rw [add_mul]
      exact Submodule.add_mem _ h1 h2
  have hLimitMul : ∀ s t, s ∈ jetTensorSpace X a' b' i' → t ∈ jetTensorSpace X a b i → s * t ∈ jetTensorSpace X (a + a') (b + b') (i + i') := by
    intro s t hs ht
    obtain ⟨hs1, hsFilt⟩ := Submodule.mem_inf.1 hs
    obtain ⟨hValSep, htSecond⟩ := Submodule.mem_inf.1 ht
    refine Submodule.mem_inf.2 ⟨hBoxMul s t hs1 hValSep, ((hStandard k F X hg Q Δ hΔ _).1 _).2 ?_⟩
    have := Δ.bounded_mul67 hC.existence3 (((hStandard k F X hg Q Δ hΔ i').1 s).1 hsFilt) (((hStandard k F X hg Q Δ hΔ i).1 t).1 htSecond)
    rw [map_mul, Nat.cast_add, add_comm]
    exact this
  set A : Divisor2 Q.Φ Q.G := b' • Q.Y.K + -Finsupp.single Δ (i' : ℤ) with hA
  set B : Divisor2 Q.Φ Q.G := b • Q.Y.K + -Finsupp.single Δ (i : ℤ) with hB
  set M : Submodule Q.Φ Q.G := Submodule.span Q.Φ (Q.ι '' jetTensorSpace X a' b' i') with hM
  have hMLe : M ≤ riemannRochSpace2 Q.Φ A := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hBoxDeriv b' i' s (box_mono le_top le_rfl (Submodule.mem_inf.1 hs).1) (Submodule.mem_inf.1 hs).2
  have hExists : ∀ P' : Place5 Q.Φ Q.G, ∃ s ∈ M, s ≠ 0 ∧ P'.order3 s + A P' = 0 := by
    intro P'
    obtain ⟨s, hs, hs0, he⟩ := hFApplied P'
    exact ⟨Q.ι s, Submodule.subset_span ⟨s, hs, rfl⟩, fun h => hs0 (hinj (by rw [h, map_zero])), he⟩
  have hIndexWeight : (B - A).indexWeight = (b - b') * (2 * genus2 k F - 2) - i + i' := by
    rw [hA, hB, degree_sub, degree_add3, degree_add3, degree_zsmul2, degree_zsmul2, degree_neg2, degree_neg2, degree_single7, degree_single7,
      hC.degreeAdd Q.Φ Q.G Q.Y, Q.genus_eq]
    ring
  have hApplied6 := hCSpec Q.Φ Q.G Q.Y A B M hMLe hExists (by rw [hIndexWeight, Q.genus_eq]; exact hHomogRel)
  have hSU2 := hSU k F X hg Q Δ hΔ a b i hb hSp
  have hAB : A + B = (b + b') • Q.Y.K + -Finsupp.single Δ ((i + i' : ℕ) : ℤ) := by
    rw [hA, hB, add_smul, Nat.cast_add, Finsupp.single_add]
    abel
  intro e he
  obtain ⟨he1, heSecond⟩ := Submodule.mem_inf.1 he
  apply hSumHeight k F X hg Q
  have h1 := hBoxDeriv (b + b') (i + i') e he1 heSecond
  rw [← hAB] at h1
  have h2 := (mul_le_mul' (le_refl M) hSU2) (hApplied6 h1)
  rw [hM, Submodule.span_mul_span] at h2
  refine Submodule.span_le.2 ?_ h2
  rintro _ ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨s * t, hLimitMul s t hs ht, map_mul _ _ _⟩

end ArithmeticCore.ValuedFunctionFields.riemannRoch
