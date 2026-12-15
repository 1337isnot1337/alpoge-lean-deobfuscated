/- Reading edition
Shows that a derivation killing constants and regular everywhere vanishes when the genus
is at least two. As a result, two base extensions of such a function field have the same
image.
-/

import P.Arithmetic.S.ScalarExtensionModuliFramework
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.curve2.BaseExtensionUniqueness

open ArithmeticCore.ValuedFunctionFields

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']

theorem regular_constant_derivation_eq_zero (hL : FunctionFieldInputs) [IsCurveFunctionField k' F'] (hg : 2 ≤ genus2 k' F')
    (b : Derivation ℤ F' F') (hb : ∀ c, b (algebraMap k' F' c) = 0)
    (hreg : ∀ P : Place5 k' F', P.OrderAtLeast3 0 (b P.uniformizer5)) : b = 0 := by
  obtain ⟨x, hx, -⟩ := (inferInstance : IsCurveFunctionField k' F').exists_transcendental5
  have hnc : ∀ c : k', x ≠ algebraMap k' F' c := by
    rintro c rfl
    exact hx (isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := hL.valMul2 k' F' x hnc
  let X : Frame k' F' := ⟨x, D, hD⟩
  let b' : Derivation k' F' F' :=
    { toFun := b
      map_add' := b.map_add
      map_smul' := fun c f => by
        show b (c • f) = c • b f
        rw [Algebra.smul_def, Algebra.smul_def, b.leibniz, hb, smul_zero, add_zero, smul_eq_mul]
      map_one_eq_zero' := b.map_one_eq_zero
      leibniz' := b.leibniz }
  have hmul : ∀ f, b f = b x * D f := by
    intro f
    have h := congrArg (fun e : Derivation k' F' F' => e f) (hL.valInv k' F' D b' x hD)
    simpa [b'] using h
  have hh : b x = 0 := by
    by_contra hNonzero
    have hmem : b x ∈ riemannRochSpace2 k' (-X.K) := by
      rw [hL.spaceMono k' F']
      intro P
      have hz := P.order_uniformizer hL.valNeZero
      obtain ⟨hDz, hK⟩ := X.canonical_order_eq_neg_order_deriv hL.valZero hL.valMul2 hL.valInv hL.valSub2 P hz
      have hProdNe : b x * D P.uniformizer5 ≠ 0 := mul_ne_zero hNonzero hDz
      have hr := hreg P
      rw [hmul] at hr
      have h0 := (P.upperTail_iff_of_ne_zero hProdNe).mp hr
      rw [hL.existence3 k' F' P _ _ hNonzero hDz] at h0
      refine Or.inr ?_
      simp only [Finsupp.coe_neg, Pi.neg_apply, neg_neg, hK]
      change 0 ≤ P.order3 (b x) + P.order3 (X.D P.uniformizer5) at h0
      omega
    have hNegDeg : (-X.K).indexWeight < 0 := by
      rw [Divisor2.degree_neg2, hL.degreeAdd k' F' X]
      omega
    rw [hL.weightGluing k' F' _ hNegDeg, Submodule.mem_bot] at hmem
    exact hNonzero hmem
  ext f
  rw [hmul, hh, zero_mul, Derivation.zero_apply]

theorem zero_extends_zero : ExtendsDerivation (0 : Derivation ℤ k k) (0 : Derivation ℤ F F) := by
  intro c
  simp

theorem map_mem_range_of_base_range_inclusion (hL : FunctionFieldInputs) (hE : ScalarExtensionPackage) [IsCurveFunctionField k F] [IsAlgClosed k']
    (i₁ i₂ : k →+* k') (j₁ j₂ : F →+* F') (h₁ : IsFunctionFieldBaseChange i₁ j₁) (h₂ : IsFunctionFieldBaseChange i₂ j₂)
    (hi : ∀ c, ∃ c₀, i₂ c = i₁ c₀) (hg : 2 ≤ genus2 k F) (f : F) : j₂ f ∈ Set.range j₁ := by
  obtain ⟨hA, -, hC, hD⟩ := hE
  obtain ⟨hAData, hgen, -, -, -, -, -, -⟩ := hA k F k' F' i₁ j₁ h₁
  have hAResult2 := (hA k F k' F' i₂ j₂ h₂).2.2.2.2.2.2.2
  have := hAData
  apply hD k F k' F' i₁ j₁ h₁
  intro d' a' ha' hKCond
  have hd₁ : ∀ c, d' (i₁ c) = 0 := by
    intro c
    have h := ha' (i₁ c)
    rw [← h₁.comm, hKCond] at h
    exact (map_eq_zero_iff (algebraMap k' F') (algebraMap k' F').injective).mp h.symm
  have hd₂ : ∀ c, d' (i₂ c) = i₂ ((0 : Derivation ℤ k k) c) := by
    intro c
    obtain ⟨c₀, hc⟩ := hi c
    rw [hc, hd₁, Derivation.zero_apply, map_zero]
  obtain ⟨a₂, ha₂, hk₂⟩ := hAResult2 0 0 d' zero_extends_zero hd₂
  have hZeroTail : ∀ P : Place5 k F, P.OrderAtLeast3 0 ((0 : Derivation ℤ F F) P.uniformizer5) := fun P => by
    rw [Derivation.zero_apply]
    exact Or.inl rfl
  have hCFirst := (hC k F k' F' i₁ j₁ h₁ 0 0 d' a' zero_extends_zero ha'
    (fun f => by rw [hKCond, Derivation.zero_apply, map_zero])).1.mp hZeroTail
  have hCSecond := (hC k F k' F' i₂ j₂ h₂ 0 0 d' a₂ zero_extends_zero ha₂ hk₂).1.mp hZeroTail
  have hb : ∀ c, (a' - a₂) (algebraMap k' F' c) = 0 := by
    intro c
    rw [Derivation.sub_apply, ha' c, ha₂ c, sub_self]
  have hreg : ∀ P : Place5 k' F', P.OrderAtLeast3 0 ((a' - a₂) P.uniformizer5) := fun P => by
    rw [Derivation.sub_apply]
    exact P.bounded_sub8 hL.existence3 hL.dualSpan (hCFirst P) (hCSecond P)
  have heq : a' = a₂ :=
    sub_eq_zero.mp (regular_constant_derivation_eq_zero hL (hgen ▸ hg) _ hb hreg)
  rw [heq, hk₂, Derivation.zero_apply, map_zero]

end ArithmeticCore.ValuedFunctionFields.curve2.BaseExtensionUniqueness

namespace ArithmeticCore.ValuedFunctionFields.curve2

open BaseExtensionUniqueness

theorem base_extension_range_unique : ConstantsRigidityStep := by
  intro hL _ hE k F k' F' _ _ _ _ _ _ _ _ i j hj hg σ j' hj'
  have h₁ : ∀ f, j' f ∈ Set.range j :=
    map_mem_range_of_base_range_inclusion hL hE i (i.comp σ.toRingHom) j j' hj hj' (fun c => ⟨σ c, rfl⟩) hg
  have h₂ : ∀ f, j f ∈ Set.range j' :=
    map_mem_range_of_base_range_inclusion hL hE (i.comp σ.toRingHom) i j' j hj' hj (fun c => ⟨σ.symm c, by simp⟩) hg
  have hrange : j'.range = j.range := by
    ext y
    simp only [RingHom.mem_range]
    constructor
    · rintro ⟨f, rfl⟩
      exact h₁ f
    · rintro ⟨f, rfl⟩
      exact h₂ f
  let e : F ≃+* j.range := RingEquiv.ofBijective j.rangeRestrict
    ⟨fun a b h => j.injective (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  let e' : F ≃+* j'.range := RingEquiv.ofBijective j'.rangeRestrict
    ⟨fun a b h => j'.injective (congrArg Subtype.val h), j'.rangeRestrict_surjective⟩
  let J : F ≃+* F := (e'.trans (RingEquiv.subringCongr hrange)).trans e.symm
  have key : ∀ f, j (J f) = j' f := by
    intro f
    have h := congrArg Subtype.val (e.apply_symm_apply (RingEquiv.subringCongr hrange (e' f)))
    exact h
  refine ⟨J, fun c => j.injective ?_⟩
  rw [key, hj'.comm, hj.comm]
  rfl

end ArithmeticCore.ValuedFunctionFields.curve2
