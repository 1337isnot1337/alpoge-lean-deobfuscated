/- Reading edition
Reduces the scaling weights statement to the system scaling properties, using spanning of
graded pieces by monomials and how scaling morphisms act on base-changed forms and chart
units.
-/

module
public import P.AbelianHeights.P.PatchMorphismAndScalingStatements

public section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open ArithmeticCore.VarietyChartAndMorphismExistence TensorProduct SlotRelation

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : ScaledDerivationSetup R K g}
  {B T : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]

private theorem graded_piece_le_span_list_multi_index2 {ι : Type} (y : ι → K) (m : ℕ) :
    gradedPiece B y m ≤ Submodule.span B (Set.range fun γ : Fin m → ι => indexedProduct y γ) := by
  induction m with
  | zero =>
    rw [gradedPiece, pow_zero, Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨Fin.elim0, by simp [indexedProduct]⟩
  | succ m ih =>
    rw [gradedPiece, pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨Fin.snoc β a, by simp [indexedProduct, Fin.prod_univ_castSucc]⟩

private theorem mem_span_monomial_products {ι : Type} (y : ι → K) (m : ℕ) (p : gradedPiece B y m) :
    p ∈ Submodule.span B (Set.range fun γ : Fin m → ι =>
      (⟨indexedProduct y γ, monomialProduct_mem_gradedPiece B y γ⟩ : gradedPiece B y m)) := by
  have key := graded_piece_le_span_list_multi_index2 y m p.2
  rw [show (Set.range fun γ : Fin m → ι => indexedProduct y γ) = (gradedPiece B y m).subtype ''
    Set.range fun γ : Fin m → ι => (⟨indexedProduct y γ, monomialProduct_mem_gradedPiece B y γ⟩ : gradedPiece B y m)
    by rw [← Set.range_comp]; rfl, ← Submodule.map_span] at key
  obtain ⟨q, hq, hqp⟩ := key
  rwa [← Subtype.ext hqp]

omit [Algebra R B] in
private theorem on_fun_smul {𝒟 : PatchDatum F B T} (φ : 𝒟.Morphism2 𝒟) (r : T)
    (z : T ⊗[B] ratioAlgebra B F.coord) : φ.onFun (r • z) = φ.onBase2 r • φ.onFun z := by
  rw [Algebra.smul_def, map_mul, φ.mapAlgebraMap, ← Algebra.smul_def]

omit [Algebra R B] in
private theorem on_fun_fixes_coordinate {𝒟 : PatchDatum F B T} {t : Tˣ} {φ : 𝒟.Morphism2 𝒟}
    (hφ : isScalingMorphism t φ) (a : F.Source2) :
    φ.onFun (chartUnit F B T a) = chartUnit F B T a := by
  have h := hφ.1 0 1 (coordRatioUnit B F.genericCoord_ne_zero F.origin a)
    (by simp [coordRatioUnit, map_div₀, F.scaleCoord])
  simpa [chartUnit, baseChangeRatioUnit] using h

private theorem scaling_morphism_baseChangeForm [IsScalarTower R B K] {𝒟 : PatchDatum F B T} {t : Tˣ}
    {φ : 𝒟.Morphism2 𝒟} (hφ : isScalingMorphism t φ)
    (hR : ∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r →
      φ.onBase2 (algebraMap B T (algebraMap R B r)) =
        (t : T) ^ d * algebraMap B T (algebraMap R B r))
    (π : PolynomialFrameModel F B) (l : F.CoordDual) (s : T ⊗[B] gradedPiece B F.coord (F.order + 2)) :
    ∃ s', φ.onFun (gradedToChartBase F B T _ s) = gradedToChartBase F B T _ s' ∧
      φ.onBase2 (baseChangeForm B T (π.form l) s) =
        (t : T) ^ F.orderBound4 * baseChangeForm B T (π.form l) s' := by
  induction s using TensorProduct.inductionOn with
  | add s₁ s₂ h₁ h₂ =>
    obtain ⟨s₁', e₁, f₁⟩ := h₁
    obtain ⟨s₂', e₂, f₂⟩ := h₂
    exact ⟨s₁' + s₂', by rw [map_add, map_add, e₁, e₂, map_add],
      by rw [map_add, map_add, f₁, f₂, map_add, mul_add]⟩
  | tmul r p =>
    refine Submodule.span_induction (p := fun p _ => ∀ r : T, ∃ s',
      φ.onFun (gradedToChartBase F B T _ (r ⊗ₜ p)) = gradedToChartBase F B T _ s' ∧
      φ.onBase2 (baseChangeForm B T (π.form l) (r ⊗ₜ p)) =
        (t : T) ^ F.orderBound4 * baseChangeForm B T (π.form l) s') ?_ ?_ ?_ ?_
      (mem_span_monomial_products F.coord _ p) r
    · rintro _ ⟨γ, rfl⟩ r
      refine ⟨φ.onBase2 r ⊗ₜ ⟨indexedProduct F.coord γ, monomialProduct_mem_gradedPiece B F.coord γ⟩, ?_,
        ?_⟩
      · have h := hφ.1 0 r (gradedPieceToTorus B F.coord F.origin _
          ⟨indexedProduct F.coord γ, monomialProduct_mem_gradedPiece B F.coord γ⟩)
          (by simp [gradedPieceToTorus, indexedProduct, map_div₀, map_prod, F.scaleCoord])
        simpa using h
      · simp only [baseChangeForm, LinearMap.comp_apply, LinearMap.baseChange_tmul,
          LinearEquiv.coe_coe, AlgebraTensorModule.rid_tmul, π.mapCompat3, Algebra.smul_def,
          map_mul, hR _ _ (F.formData l γ)]
        ring
    · intro r
      exact ⟨0, by simp⟩
    · intro p q _ _ hp hq r
      obtain ⟨p', e₁, f₁⟩ := hp r
      obtain ⟨q', e₂, f₂⟩ := hq r
      exact ⟨p' + q', by rw [tmul_add, map_add, map_add, e₁, e₂, map_add],
        by rw [tmul_add, map_add, map_add, f₁, f₂, map_add, mul_add]⟩
    · intro b p _ hp r
      rw [← smul_tmul]
      exact hp _

private theorem exists_preimage_of_mem_regular {π : PolynomialFrameModel F B} {𝒟 : PatchDatum F B T} (hs : π.IsNormalized 𝒟)
    (hg : isGoodPatch F B T) {z : T ⊗[B] ratioAlgebra B F.coord} (hz : z ∈ 𝒟.poleBoundedSubmodule2 (F.order + 2)) :
    ∃ s, gradedToChartBase F B T (F.order + 2) s = z := by
  refine LinearMap.mem_range.1 (((hg.2.2.2.2 _ (Nat.le_add_right _ 2)).2 z).1 fun c => ?_)
  have h := hz c
  rwa [hs.2.2.2.1, hs.2.2.2.2.1] at h

theorem scalingWeightsReduction_holds : scalingWeightsReduction := by
  intro hL R K _ _ _ g F B T _ _ _ _ _ _ π 𝒟 μ t φ hg hGPos hs hμ hR hφ
  obtain ⟨f, hf⟩ : ∃ f : ℤ, f = F.rank2 + (g - 1 : ℤ) * F.dimension3 := ⟨_, rfl⟩
  obtain ⟨bound, hBoundDef⟩ : ∃ bound : ℕ, bound = F.rank2 + g * F.dimension3 := ⟨_, rfl⟩
  refine ⟨⟨fun β => ?_, fun x ω => ?_⟩, ?_⟩
  · rw [hμ.1 β, one_smul, map_prod]
    exact Finset.prod_congr rfl fun i _ => on_fun_fixes_coordinate hφ (β i)
  · obtain ⟨E, j, l⟩ := x
    have hu : IsUnit (algebraMap B T (π.polynomial2.minor π.base)) := π.minorUnit.map _
    have hMinorMap : ∀ E', φ.onBase2 (algebraMap B T (π.polynomial2.minor E')) =
        ((t ^ (bound : ℤ) : Tˣ) : T) * algebraMap B T (π.polynomial2.minor E') := fun E' => by
      rw [π.minorEq, hR bound _ (hBoundDef ▸ (hL R K g F B π).1 E'), zpow_natCast,
        Units.val_pow_eq_pow_val]
    have hOmegaMap : ∀ i, φ.onFun ((ω : Fin g → T ⊗[B] ratioAlgebra B F.coord) i) =
        ((t ^ derivationWeight F i : Tˣ) : T) • (φ.push ω : Fin g → T ⊗[B] ratioAlgebra B F.coord) i := by
      intro i
      simp only [DifferentialReductionData.Morphism2.push, hφ.2, Matrix.diagonal_apply, ite_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, smul_smul, ← Units.val_mul, ← zpow_add,
        add_neg_cancel, zpow_zero, Units.val_one, one_smul]
    have hEntryMap : ∀ i, φ.onBase2 (algebraMap B T (π.weightedReplacementMinor E j i)) •
        φ.onFun ((ω : Fin g → T ⊗[B] ratioAlgebra B F.coord) i) = ((t ^ ((bound : ℤ) + f) : Tˣ) : T) •
          (algebraMap B T (π.weightedReplacementMinor E j i) • (φ.push ω : Fin g → T ⊗[B] ratioAlgebra B F.coord) i) := by
      intro i
      rw [hOmegaMap, smul_smul, smul_smul]
      congr 1
      simp only [PolynomialFrameModel.weightedReplacementMinor, PolynomialFrameModel.lossWeight, firstOrScalar, derivationWeight]
      split_ifs <;> simp only [map_mul, mul_one, hMinorMap]
      · rw [← hf, zpow_add, Units.val_mul]
        ring
      · rw [show (bound : ℤ) + f = bound + bound + -F.dimension3 by rw [hf, hBoundDef]; push_cast; ring,
          zpow_add, zpow_add, Units.val_mul, Units.val_mul]
        ring
    obtain ⟨s, hs₀⟩ := exists_preimage_of_mem_regular hs hGPos (Submodule.smul_mem _ (↑hu.unit⁻¹ : T)
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (algebraMap B T (π.weightedReplacementMinor E j i))
        (ω.2 i trivial)))
    have hMinorSmul2 : algebraMap B T (π.polynomial2.minor π.base) • gradedToChartBase F B T _ s =
        ∑ i, algebraMap B T (π.weightedReplacementMinor E j i) • (ω : Fin g → T ⊗[B] ratioAlgebra B F.coord) i := by
      rw [hs₀, smul_smul, IsUnit.mul_val_inv, one_smul]
    obtain ⟨s', hScaleSpec, hScaleEq⟩ := scaling_morphism_baseChangeForm hφ hR π l s
    have h₁ := congrArg φ.onFun hMinorSmul2
    rw [on_fun_smul, hScaleSpec, hMinorMap, map_sum] at h₁
    simp only [on_fun_smul, hEntryMap, ← Finset.smul_sum] at h₁
    have hMinorSmul : algebraMap B T (π.polynomial2.minor π.base) •
        gradedToChartBase F B T _ (((t ^ (-f) : Tˣ) : T) • s') =
          ∑ i, algebraMap B T (π.weightedReplacementMinor E j i) • (φ.push ω : Fin g → T ⊗[B] ratioAlgebra B F.coord) i := by
      calc _ = ((t ^ (-((bound : ℤ) + f)) : Tˣ) : T) • ((((t ^ (bound : ℤ) : Tˣ) : T) *
            algebraMap B T (π.polynomial2.minor π.base)) • gradedToChartBase F B T _ s') := by
            rw [map_smul, smul_smul, smul_smul, ← mul_assoc, ← Units.val_mul, ← zpow_add,
              show -((bound : ℤ) + f) + bound = -f by ring, mul_comm]
        _ = _ := by
            rw [h₁, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
              Units.val_one, one_smul]
    rw [hμ.2 E j l ω s hMinorSmul2, hμ.2 E j l (φ.push ω) _ hMinorSmul, hScaleEq, map_smul, smul_eq_mul,
      ← mul_assoc, ← Units.val_mul, ← zpow_add]
    congr 1
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, hf]
    congr 2
    ring
  · obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [hφ.2, Matrix.det_diagonal, Fin.prod_univ_succ]
    simp only [derivationWeight, Fin.val_zero, Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte,
      neg_neg, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add]
    congr 2
    push_cast
    ring

end ArithmeticCore.AbelianHeights2.LogChartPatching
