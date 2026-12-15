/- Reading edition
Shows a nonzero rational subspace avoids finitely many proper subspaces, and uses
height-two conditions on primes to find parity-compatible theta characteristics forming a
regular pair.
-/

module
public import P.AbelianHeights.W.WeightedThetaPresentationPolynomialsPart2
public import P.AbelianHeights.A.AssociatedPrimesRegularPairs
public import P.AbelianHeights.E.EvenThetaProductRadicalMembership

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

variable {g M : ℕ}

private theorem exists_vector_avoiding_subspaces2 {E : Type*} [AddCommGroup E] [Module ℚ E]
    (V : Submodule ℚ E) (F : Finset (Submodule ℚ E)) (hV : V ≠ ⊥) (hF : ∀ U ∈ F, ¬ V ≤ U) :
    ∃ c ∈ V, c ≠ 0 ∧ ∀ U ∈ F, c ∉ U := by
  classical
  let p : {U // U ∈ insert ⊥ F} → Submodule ℚ V := fun U => U.1.comap V.subtype
  have hp : ∀ U, p U ≠ ⊤ := by
    rintro ⟨U, hU⟩ h
    have hle : V ≤ U := Submodule.comap_subtype_eq_top.mp h
    rcases Finset.mem_insert.mp hU with rfl | hU
    · exact hV (le_bot_iff.mp hle)
    · exact hF U hU hle
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  refine ⟨x, x.2, fun h0 => hx ⟨⊥, Finset.mem_insert_self _ _⟩ ?_,
    fun U hU hxU => hx ⟨U, Finset.mem_insert_of_mem hU⟩ hxU⟩
  change (x : E) ∈ (⊥ : Submodule ℚ E)
  rw [h0]
  exact Submodule.zero_mem _

private theorem exists_parity_char_nonzero (hLevel27 : ThetaProductRadicalMembership g M) :
    ∃ σ₀ : ThetaCharacteristic g 2 → ThetaCharacteristic g M, IsParityLift σ₀ ∧ (selectedThetaProduct M σ₀).1 ≠ 0 := by
  obtain ⟨t, ht⟩ := siegel_coords_nonempty (g := g)
  obtain ⟨σ₀, hSigmaAdmissible2, hSigmaSpec⟩ := hLevel27.2 _ ht
  obtain ⟨x, hxMem, hx1⟩ := exists_siegelChart_point ht 1
  refine ⟨σ₀, hSigmaAdmissible2, fun h => hSigmaSpec ?_⟩
  have hEvalZero : ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.value2 x (selectedThetaProduct M σ₀).1 = 0 := by rw [h, map_zero]
  have hProdEq : (selectedThetaProduct M σ₀).1 = ∏ s, thetaGenerator M (σ₀ s) := by
    simp [selectedThetaProduct]
  rw [hProdEq, map_prod] at hEvalZero
  rw [← hEvalZero, selectedThetaConstantProduct, ← hxMem]
  refine Finset.prod_congr rfl fun s _ => ?_
  change _ = (thetaGenerator M (σ₀ s)).1 x
  rw [scaledThetaConstant_apply, hx1, one_mul]

theorem NormalThetaPresentation.exists_regular_pair_of_height_ge_two (hN2 : Growth4.RegularElementInSpan) (hLevel27 : ThetaProductRadicalMembership g M)
    (P : NormalThetaPresentation g M)
    (hQ : ∀ Q : Ideal P.ring, Q.IsPrime →
      (∀ σ, IsParityLift σ → ∀ x : P.ring,
        (x : FunctionField3 g) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (selectedThetaProduct M σ).1 → x ∈ Q) →
      2 ≤ Q.height) :
    ∃ (σ₀ : ThetaCharacteristic g 2 → ThetaCharacteristic g M) (n₂ : (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ),
      IsParityLift σ₀ ∧ (∀ σ, n₂ σ ≠ 0 → IsParityLift σ) ∧ (selectedThetaProduct M σ₀).1 ≠ 0 ∧
      thetaProductLinearCombination M n₂ ≠ 0 ∧ ∀ x₁ x₂ : P.ring,
        (x₁ : FunctionField3 g) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (selectedThetaProduct M σ₀).1 →
        (x₂ : FunctionField3 g) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (thetaProductLinearCombination M n₂) →
        IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂) := by
  classical
  have hmem : ∀ σ, algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (selectedThetaProduct M σ).1 ∈ P.ring := fun σ => by
    rw [← P.aeval_selectedThetaMonomial σ]
    exact P.aeval_mem_ring2 _
  have : IsNoetherianRing P.ring := isNoetherianRing_of_fg ⟨Finset.univ.image P.generator4, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rfl⟩
  have : IsIntegrallyClosed P.ring := P.normal
  let χ : {σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M // IsParityLift σ} → P.ring :=
    fun σ => ⟨_, hmem σ.1⟩
  obtain ⟨σ₀, hSigmaAdmissible2, h₀⟩ := exists_parity_char_nonzero (M := M) hLevel27
  have hSpanMem5 : ∀ i, χ i ∈ Submodule.span ℚ (Set.range χ) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hChiNe : χ ⟨σ₀, hSigmaAdmissible2⟩ ≠ 0 := by
    intro h
    apply h₀
    apply IsFractionRing.injective (SiegelChartAlgebra g) (FunctionField3 g)
    rw [map_zero]
    exact congrArg Subtype.val h
  have hprime : ∀ Q : Ideal P.ring, Q.IsPrime → Ideal.span (Set.range χ) ≤ Q → 2 ≤ Q.height := by
    intro Q hQp hle
    refine hQ Q hQp fun σ hσ x hx => ?_
    rw [show x = χ ⟨σ, hσ⟩ from Subtype.ext hx]
    exact hle (Ideal.subset_span ⟨_, rfl⟩)
  obtain ⟨F, hFMem, hreg, -⟩ := hN2 ℚ P.ring χ hprime (χ ⟨σ₀, hSigmaAdmissible2⟩) (hSpanMem5 _) hChiNe
  obtain ⟨x, hxV, hx0, hxF⟩ := exists_vector_avoiding_subspaces2 (Submodule.span ℚ (Set.range χ)) F
    (fun h => hChiNe ((Submodule.mem_bot ℚ).mp (h ▸ hSpanMem5 _))) hFMem
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hxV
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) Finset.univ q
  choose m hm using fun i => hb i (Finset.mem_univ i)
  have hCastNe : ((b : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.coe_ne_zero b)
  let n₂ : (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ := fun σ =>
    if h : IsParityLift σ then m ⟨σ, h⟩ else 0
  let c : P.ring := ((b : ℤ) : ℚ) • x
  have hSpanMem : c ∈ Submodule.span ℚ (Set.range χ) := Submodule.smul_mem _ _ hxV
  have hcF : ∀ U ∈ F, c ∉ U := fun U hU hc => hxF U hU ((U.smul_mem_iff hCastNe).mp hc)
  have hc0 : c ≠ 0 := smul_ne_zero hCastNe hx0
  have hmi : ∀ i, ((b : ℤ) : ℚ) * q i = (m i : ℚ) := fun i => by
    rw [← zsmul_eq_mul, ← hm i, eq_intCast]
  have e1 : (c : FunctionField3 g) = ∑ i, ((m i : ℤ) : FunctionField3 g) *
      algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (selectedThetaProduct M i.1).1 := by
    have hc : (c : FunctionField3 g) = P.ring.val (∑ i, ((b : ℤ) : ℚ) • q i • χ i) := by
      rw [← Finset.smul_sum, hq]
      rfl
    rw [hc, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_smul, hmi, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
    rfl
  have e2 : algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (thetaProductLinearCombination M n₂) = ∑ i, ((m i : ℤ) : FunctionField3 g) *
      algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (selectedThetaProduct M i.1).1 := by
    rw [thetaProductLinearCombination, map_sum, ← Fintype.sum_subtype_add_sum_subtype IsParityLift]
    have hz : ∀ i : {σ // ¬ IsParityLift σ},
        algebraMap (SiegelChartAlgebra g) (FunctionField3 g) ((n₂ i.1 : SiegelChartAlgebra g) * (selectedThetaProduct M i.1).1) = 0 :=
      fun i => by rw [show n₂ i.1 = 0 from dite_eq_right_iff.mpr fun h => absurd h i.2, Int.cast_zero, zero_mul, map_zero]
    rw [Finset.sum_eq_zero fun i _ => hz i, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show n₂ i.1 = m i from dite_eq_left_of_eq_true (eq_true i.2), map_mul, map_intCast]
  have hAlgebraMapEq : (c : FunctionField3 g) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (thetaProductLinearCombination M n₂) := e1.trans e2.symm
  refine ⟨σ₀, n₂, hSigmaAdmissible2, fun σ hσ => ?_, h₀, fun h => hc0 ?_, fun x₁ x₂ h₁ h₂ => ?_⟩
  · by_contra hp
    exact hσ (by simp [n₂, hp])
  · apply Subtype.ext
    rw [hAlgebraMapEq, h, map_zero]
    rfl
  · have e₁ : x₁ = χ ⟨σ₀, hSigmaAdmissible2⟩ := Subtype.ext h₁
    have e₂ : x₂ = c := Subtype.ext (h₂.trans hAlgebraMapEq.symm)
    subst e₁ e₂
    rw [← Ideal.Quotient.algebraMap_eq]
    exact (isSMulRegular_algebraMap_iff _).mpr (hreg c hSpanMem hcF)

end ArithmeticCore.AbelianHeights2
