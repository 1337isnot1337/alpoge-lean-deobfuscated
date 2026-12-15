/- Reading edition
Shows Galois-fixed elements are closed under scalars from F, products, differences and
finite sums. Places bounded by one give absolute values bounded by one, and these assemble
a fixed generator result.
-/

import P.SurfaceInequalities.F.FrameReductionStatements

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module ValuedFunctionFields NumberField Coordinates4 Polynomial Val
open scoped NNReal Classical

namespace fixed_generator_facts_holds

variable {F K : Type} [Field F] [Algebra F Qbar] [Field K] [Algebra Qbar K] {n : ℕ}
  (C : GaloisEquivariantPlaneModel F K n)

theorem action_smul2 (γ : Qbar ≃ₐ[F] Qbar) (a : Qbar) (φ : K) : C.ρ γ (a • φ) = γ a • C.ρ γ φ := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, C.hFixed66]

theorem fixed_smul_of_base_field {φ : K} (z : F) (h : C.IsDefinedOver F φ) : C.IsDefinedOver F (up z • φ) := by
  intro γ hγ
  rw [action_smul2, hγ, h γ hγ]

theorem fixed_mul {a b : K} (ha : C.IsDefinedOver F a) (hb : C.IsDefinedOver F b) : C.IsDefinedOver F (a * b) := by
  intro γ hγ
  rw [map_mul, ha γ hγ, hb γ hγ]

theorem fixed_sub {a b : K} (ha : C.IsDefinedOver F a) (hb : C.IsDefinedOver F b) : C.IsDefinedOver F (a - b) := by
  intro γ hγ
  rw [map_sub, ha γ hγ, hb γ hγ]

theorem fixed_finset_sum {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, C.IsDefinedOver F (f i)) :
    C.IsDefinedOver F (∑ i ∈ s, f i) := by
  intro γ hγ
  rw [map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi γ hγ

theorem abs_le_one_of_place_le_one [NumberField F] {v : AbsoluteValue Qbar ℝ} {l : FinitePlace F} (hWitness : IsCompatible6 v l)
    {a : F} (ha : l a ≤ 1) : v (up a) ≤ 1 := by
  obtain ⟨-, t, ht, hvt⟩ := hWitness
  rw [hvt]
  exact Real.rpow_le_one (by positivity) ha ht.le

end fixed_generator_facts_holds

theorem fixed_generator_facts_holds : ObstructionDescentReduction := by
  intro hP hR F K _ _ _ _ _ _ n C X g ν n₀ n₁ G q v l hx hWitness hG η hη
  obtain ⟨hD, -, hind⟩ := hR F K n C
  obtain ⟨⟨m, c, p, hp, rfl⟩, hEta⟩ := hη
  have hw : ∀ w ∈ auxiliaryWeights n₀ n₁, ∀ j, C.IsDefinedOver F (G w j) := hG
  have hpInputs : ∀ i, C.IsDefinedOver F (p i) := by
    intro i
    obtain ⟨i', hi'⟩ := (hp i).1
    rw [← hi']
    exact hw 2 (by simp [auxiliaryWeights]) i'
  have hGInputs : ∀ j, C.IsDefinedOver F (G (2 * n₀ + n₁ - 1) j) := hw _ (by simp [auxiliaryWeights])
  have h2 := hEta
  choose M d φ hφ hsum using h2
  have hPhiInputs : ∀ j k, C.IsDefinedOver F (φ j k) := by
    intro j k
    rcases (hφ j k).1 with ((⟨i, i', l', h⟩ | ⟨i, l', -, h⟩) | ⟨i, h⟩) <;>
      first | rw [h] | rw [← h]
    · have h0 := hw n₀ (by simp [auxiliaryWeights])
      have hD' : ∀ a, C.IsDefinedOver F a → C.IsDefinedOver F (X.D a) := fun a ha γ hγ => by
        rw [hD X hx γ a, ha γ hγ]
      exact fixed_generator_facts_holds.fixed_mul C (fixed_generator_facts_holds.fixed_sub C
        (fixed_generator_facts_holds.fixed_mul C (h0 i) (hD' _ (h0 i')))
        (fixed_generator_facts_holds.fixed_mul C (h0 i') (hD' _ (h0 i)))) (hw n₁ (by simp [auxiliaryWeights]) l')
    · exact fixed_generator_facts_holds.fixed_mul C (hw 2 (by simp [auxiliaryWeights]) i) (hGInputs l')
    · exact fixed_generator_facts_holds.fixed_smul_of_base_field C q (hw _ (by simp [auxiliaryWeights]) i)
  let x : (Fin m ⊕ Σ j : Fin (dim g (2 * n₀ + n₁ - 1)), Fin (M j)) → Qbar :=
    Sum.elim c fun idx => d idx.1 idx.2
  have hx1 : ∀ i, v (x i) ≤ 1 := by
    rintro (i | ⟨j, k⟩)
    · exact (hp i).2
    · exact (hφ j k).2
  obtain ⟨N, β, z, hβ, hzBound, hxs⟩ := hP.flat F v l hWitness _ x hx1
  have hUpLe : ∀ r i, v (up (z r i)) ≤ 1 := fun r i => fixed_generator_facts_holds.abs_le_one_of_place_le_one hWitness ((hzBound r).2 i)
  let η' : Fin N → K := fun r => ∑ i, up (z r (.inl i)) • p i
  let χ : Fin N → Fin (dim g (2 * n₀ + n₁ - 1)) → K := fun r j =>
    ∑ k, up (z r (.inr ⟨j, k⟩)) • φ j k
  have hEtaInputs : ∀ r, C.IsDefinedOver F (η' r) := fun r =>
    fixed_generator_facts_holds.fixed_finset_sum C _ _ fun i _ => fixed_generator_facts_holds.fixed_smul_of_base_field C _ (hpInputs i)
  have hChi7 : ∀ r j, C.IsDefinedOver F (χ r j) := fun r j =>
    fixed_generator_facts_holds.fixed_finset_sum C _ _ fun k _ => fixed_generator_facts_holds.fixed_smul_of_base_field C _ (hPhiInputs j k)
  have hSumEq : ∑ i, c i • p i = ∑ r, β r • η' r := by
    have hc : ∀ i, c i = ∑ r, β r * up (z r (.inl i)) := fun i => hxs (.inl i)
    simp only [η', Finset.smul_sum, smul_smul, hc, Finset.sum_smul]
    exact Finset.sum_comm
  have hSumMulG : ∀ j, (∑ i, c i • p i) * G (2 * n₀ + n₁ - 1) j = ∑ r, β r • χ r j := by
    intro j
    have hd : ∀ k, d j k = ∑ r, β r * up (z r (.inr ⟨j, k⟩)) := fun k => hxs (.inr ⟨j, k⟩)
    rw [hsum j]
    simp only [χ, Finset.smul_sum, smul_smul, hd, Finset.sum_smul]
    exact Finset.sum_comm
  have hEtaMul : ∀ j r, η' r * G (2 * n₀ + n₁ - 1) j = χ r j := by
    intro j
    have h0 : ∑ r, β r • (η' r * G (2 * n₀ + n₁ - 1) j - χ r j) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← hSumMulG j, hSumEq, Finset.sum_mul, smul_mul_assoc]
      exact sub_self _
    intro r
    exact sub_eq_zero.mp (hind N β _ hβ (fun r => fixed_generator_facts_holds.fixed_sub C
      (fixed_generator_facts_holds.fixed_mul C (hEtaInputs r) (hGInputs j)) (hChi7 r j)) h0 r)
  refine ⟨N, β, η', fun r => ⟨⟨⟨⟨m, _, p, fun i => ⟨(hp i).1, hUpLe r (.inl i)⟩, rfl⟩, fun j => ?_⟩,
    hEtaInputs r⟩, (hzBound r).1⟩, hSumEq⟩
  exact ⟨M j, _, φ j, fun k => ⟨(hφ j k).1, hUpLe r (.inr ⟨j, k⟩)⟩, hEtaMul j r⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
