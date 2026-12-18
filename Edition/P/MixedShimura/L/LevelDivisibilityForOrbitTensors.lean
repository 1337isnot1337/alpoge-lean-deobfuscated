/- Reading edition
Studies integral tensor representatives of symplectic elements, proving congruence and
divisibility transfers, finiteness levels for bounded orbit quotients, and combining
levels across finite families.
-/

import P.MixedShimura.P.ProductActionsOnSiegelPairs
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.G
open Matrix Complex Siegel2 Filter Topology
open Siegel2.AnalyticUniformization (repMatrix conjAction3)
open Siegel2.uniformHeightOrSubspace (Control placeDividesInt StructuralData adjointKron adTensor toReal2 realSpan3 DomainSizeBound conjHom modularAction IsSpanQuotient IsShortProduct)
open Siegel2.uniformHeightOrSubspace.G hiding modular_uniform_below_budget exists_conj_invariant_lie_torsionMatrixCompatibility
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {G : ℕ}
theorem exists_int_matrix_eq_nonzero_smul (A : MatrixFamily G ℚ) : ∃ (d : ℚ) (B : MatrixFamily G ℤ), d ≠ 0 ∧ intToRat B = d • A := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : SymplecticIndex G × SymplecticIndex G => A p.1 p.2
  choose z hz using hb
  refine ⟨(b : ℤ), of fun i j => z (i, j), Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero b), ?_⟩
  ext i j
  simpa [intToRat] using hz (i, j)
theorem trace_intCast3 (A : MatrixFamily G ℤ) : (intToRat A).trace = (A.trace : ℤ) := by simp [intToRat, trace]
theorem int_cast_sub (A B : MatrixFamily G ℤ) : intToRat (A - B) = intToRat A - intToRat B := by ext; simp [intToRat]
theorem exists_functional_divisibility_of_not_mem (exists_singleton_norm_lower_bound : hCoordBounds) {𝔥 hPrime7 : Lie G} {z : TensorMatrix G ℤ} {A : MatrixFamily G ℚ} (hA : A ∈ 𝔥)
    (h : map_mem2 (z.map (Int.cast : ℤ → ℚ)) A ∉ hPrime7) : ∃ φ : TensorMatrix G ℤ →+ ℤ, φ z ≠ 0 ∧ ∀ (L : ℕ) y,
      (∀ A, intToRat A ∈ 𝔥 → ∃ B, intToRat B ∈ hPrime7 ∧ CongruentMod L (map_mem2 y A) B) → (L : ℤ) ∣ φ y := by
  obtain ⟨T, hT⟩ := ((exists_singleton_norm_lower_bound G).1 hPrime7.toSubmodule).2
  have h' := _root_.mt (hT _).2 h
  push Not at h'
  obtain ⟨C, c1, c2⟩ := h'
  obtain ⟨d, A', d0, e⟩ := exists_int_matrix_eq_nonzero_smul A
  obtain ⟨d', C', d1, e'⟩ := exists_int_matrix_eq_nonzero_smul C
  refine ⟨AddMonoidHom.mk' (fun y => (C' * map_mem2 y A').trace) fun _ _ => by rw [add_left3, mul_add, trace_add],
    fun k => c2 ?_, fun L y k => ?_⟩
  · have k2 : map_mem2 (z.map (Int.cast : ℤ → ℚ)) (d • A) = d • map_mem2 (z.map (Int.cast : ℤ → ℚ)) A :=
      congrArg uniformHeightOrSubspace.G.modular_uniform_below_budget (Matrix.mulVec_smul _ d (flattenMatrix A))
    have := trace_intCast3 (C' * map_mem2 z A')
    rw [show (C' * map_mem2 z A').trace = 0 from k, uniformHeightOrSubspace.G.rat_matrix_mul, e',
      show intToRat (map_mem2 z A') = map_mem2 (z.map (Int.cast : ℤ → ℚ)) (intToRat A') from mapCompat (Int.castRingHom ℚ) z A', e, k2] at this
    simpa [d0, d1] using this
  · obtain ⟨B, b1, b2⟩ := k A' (e ▸ 𝔥.smul_mem d hA)
    have := trace_intCast3 (C' * B)
    rw [uniformHeightOrSubspace.G.rat_matrix_mul, e', smul_mul_assoc, trace_smul, (hT _).1 b1 C c1, smul_zero] at this
    have z0 : (C' * B).trace = 0 := by exact_mod_cast this.symm
    change _ ∣ (C' * map_mem2 y A').trace
    rw [← sub_zero (trace _), ← z0, ← trace_sub, ← mul_sub]
    exact Finset.dvd_sum fun i _ => dvdEntries_mul_left C' b2 i i
theorem conj_relation_of_maps_finrank_eq {u : SubFamily G} {𝔥 hPrime7 : Lie G} (h : ∀ A ∈ 𝔥, conjAction3 ℚ u A ∈ hPrime7) (e : Module.finrank ℚ 𝔥 = Module.finrank ℚ hPrime7) :
    Siegel2.HasBoundedDuplicationModel (intToRat u.1) 𝔥 hPrime7 := by
  let f : MatrixFamily G ℚ →ₗ[ℚ] MatrixFamily G ℚ := ⟨⟨conjAction3 ℚ u, conj_add3 u⟩, conj_smul3 u⟩
  have hf : Function.Injective f := Function.LeftInverse.injective (conjAct_inv_conjAct u)
  have : 𝔥.toSubmodule.map f = hPrime7.toSubmodule := Submodule.eq_of_le_of_finrank_eq
    (by rintro _ ⟨A, hA, rfl⟩; exact h A hA) ((Submodule.equivMapOfInjective f hf _).finrank_eq.symm.trans e)
  refine conjugates_of_mem_iff fun A => ⟨h A, fun k => ?_⟩
  obtain ⟨B, hB, k⟩ : f A ∈ 𝔥.toSubmodule.map f := this ▸ k
  exact hf k ▸ hB
theorem dividesEntries_map {l : ℕ} {x : MatrixFamily G ℤ} (h : placeDividesInt l x) : placeDividesInt l (adTensor x) := fun p q =>
  ((h p.1 q.1).mul_right _).sub ((h q.2 p.2).mul_left _)
theorem dividesEntries_tensor_sub_of_near {l : ℕ} {γ δ : SubFamily G} (h : CongruentMod l γ.1 δ.1) : placeDividesInt l (adjointKron γ - adjointKron δ) := fun p q => by
  have k : placeDividesInt l ((γ⁻¹).1 - (δ⁻¹).1) := by
    convert entrywiseDvd_neg (dvdEntries_mul_right (dvdEntries_mul_left (γ⁻¹).1 h) (δ⁻¹).1) using 1
    linear_combination (norm := noncomm_ring) coe_inv_mul_coe2 γ * (δ⁻¹).1 - (γ⁻¹).1 * coe_mul_coe_inv2 δ
  convert ((h p.1 q.1).mul_right ((γ⁻¹).1 q.2 p.2)).add ((k q.2 p.2).mul_left (δ.1 p.1 q.1)) using 1
  simp only [adjointKron, Matrix.sub_apply, kroneckerMap_apply, transpose_apply]
  ring
theorem matrix_bound_inv {B : ℝ} {γ : SubFamily G} (h : Control B γ.1) : Control B (γ⁻¹).1 := by
  have : repMatrix ℝ γ⁻¹ = -(J (Fin G) ℝ * (repMatrix ℝ γ)ᵀ * J (Fin G) ℝ) := by
    linear_combination (norm := noncomm_ring) J_squared (Fin G) ℝ * repMatrix ℝ γ⁻¹ + J (Fin G) ℝ * cast_transpose_mul_J_mul (R := ℝ) γ * repMatrix ℝ γ⁻¹
      - J (Fin G) ℝ * (repMatrix ℝ γ)ᵀ * J (Fin G) ℝ * castMatrix_mul_inv (R := ℝ) γ
  exact entryBound_intCast_iff.1 (show Control B (repMatrix ℝ γ⁻¹) from this ▸ isLinearApproach_neg (entryBound_mul_J (entryBound_J_mul (entryBound_transpose (entryBound_intCast_iff.2 h)))))
theorem conjugate_congruent_one_mod_four {γ : SubFamily G} (α : SubFamily G) (h : CongruentMod 4 γ.1 1) : CongruentMod 4 (α * γ * α⁻¹).1 1 := by
  have := dvdEntries_mul_right (dvdEntries_mul_left α.1 h) (α⁻¹).1
  rwa [mul_sub, sub_mul, mul_one, coe_mul_coe_inv2] at this
def FewOptimal2 {Γ : Type} [Group Γ] (K c levelPowerOperator : ℕ) (y : Γ → TensorMatrix G ℤ) : Prop := ∀ l : ℕ, l.Prime → ¬ l ∣ levelPowerOperator →
  ∀ φ : TensorMatrix G ℤ →+ ℤ, (∃ γ, φ (y γ) ≠ 0) → ∃ j : ℕ, IsSpanQuotient K c fun γ => ∃ γ', ∃ s : ℤ, placeDividesInt l (y γ - s • y γ') ∧
    (l : ℤ) ^ (j + 1) ∣ φ (y γ')
theorem exists_bounded_tensor_orbit_level (height_bound_of_growth_and_placement : uniformHeightOrSubspace.SpanCongruenceBound) (gp : ModPrimeOrbitDivisibilityStatement) (G : ℕ) : ∃ c : ℕ, ∀ (Γ : Type) [Group Γ] (σ σ' : Γ →* SubFamily G) (α α' : SubFamily G) (A : Set Γ)
    (y : TensorMatrix G ℤ) (K : ℕ) (B : ℝ), Submonoid.closure A = ⊤ → (∀ γ, CongruentMod 4 (σ γ).1 1) → (∀ γ, CongruentMod 4 (σ' γ).1 1) → 2 ≤ B →
    Control B (adjointKron α * y * adjointKron α'⁻¹) → uniformHeightOrSubspace.TaggedSlotIndex (conjHom α σ) A B → uniformHeightOrSubspace.TaggedSlotIndex (conjHom α' σ') A B → ∃ levelPowerOperator : ℕ, 0 < levelPowerOperator ∧
      (levelPowerOperator : ℝ) ≤ B ^ (K + 2) ^ c ∧ FewOptimal2 K c levelPowerOperator fun γ => adjointKron (σ γ) * y * adjointKron (σ' γ)⁻¹ := by
  obtain ⟨c₃, height_bound_of_growth_and_placement⟩ := height_bound_of_growth_and_placement G
  obtain ⟨c₄, gp⟩ := gp ((SymplecticIndex G × SymplecticIndex G) × (SymplecticIndex G × SymplecticIndex G))
  refine ⟨c₃ + 1 + c₄, fun Γ _ σ σ' α α' A y K B gen f f' hB hy s s' => ?_⟩
  obtain ⟨b, -⟩ := height_bound_of_growth_and_placement Γ _ _ A _ _ hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  let e : TensorMatrix G ℤ →+ ((SymplecticIndex G × SymplecticIndex G) × (SymplecticIndex G × SymplecticIndex G) → ℤ) := AddMonoidHom.mk' (fun y q => y q.1 q.2) fun _ _ => rfl
  let e' : ((SymplecticIndex G × SymplecticIndex G) × (SymplecticIndex G × SymplecticIndex G) → ℤ) →+ TensorMatrix G ℤ :=
    AddMonoidHom.mk' (fun y => of fun a b => y (a, b)) fun _ _ => rfl
  have z : ∀ γ, adjointKron (conjHom α σ γ) * (adjointKron α * y * adjointKron α'⁻¹) * adjointKron (conjHom α' σ' γ)⁻¹ =
      adjointKron α * (adjointKron (σ γ) * y * adjointKron (σ' γ)⁻¹) * adjointKron α'⁻¹ := fun γ => by
    rw [conjHom_apply, conjHom_apply, _root_.conj_inv, kroneckerConj_mul, kroneckerConj_mul, kroneckerConj_mul, kroneckerConj_mul]
    linear_combination (norm := noncomm_ring) adjointKron α * adjointKron (σ γ) * kroneckerConj_inv_mul α * y * adjointKron α'⁻¹ * adjointKron α' * adjointKron (σ' γ)⁻¹ * adjointKron α'⁻¹
      + adjointKron α * adjointKron (σ γ) * y * kroneckerConj_inv_mul α' * adjointKron (σ' γ)⁻¹ * adjointKron α'⁻¹
  obtain ⟨levelPowerOperator, n1, neg_one_zpow_mul_self3, level7⟩ := gp Γ (fun γ => e (adjointKron (conjHom α σ γ) * (adjointKron α * y * adjointKron α'⁻¹) * adjointKron (conjHom α' σ' γ)⁻¹)) A K
    (B ^ (c₃ + 1)) gen (fun γ => by
      obtain ⟨M, h⟩ := twistMap2 (conjHom α σ) (conjHom α' σ') (fun γ => conjugate_congruent_one_mod_four α (f γ)) (fun γ => conjugate_congruent_one_mod_four α' (f' γ))
        (adjointKron α * y * adjointKron α'⁻¹) γ
      exact ⟨e.comp (M.comp e'), fun δ => congrArg e (h δ)⟩) (hB.trans (scale_le_level_bound hB _)) fun k γ hw i =>
      ((b k γ hw).1 i.1 i.2).trans (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  have hCancelLeftRight : ∀ x, adjointKron α⁻¹ * (adjointKron α * x * adjointKron α'⁻¹) * adjointKron α' = x := fun x => by
    linear_combination (norm := noncomm_ring) kroneckerConj_inv_mul α * x * adjointKron α'⁻¹ * adjointKron α' + x * kroneckerConj_inv_mul α'
  refine ⟨levelPowerOperator, n1, neg_one_zpow_mul_self3.trans ?_, fun l hl hd φ ⟨γ, h⟩ => ?_⟩
  · rw [← pow_mul, pow_add (K + 2)]
    exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le)
  · simp only [z] at level7
    have := level7 l hl hd (φ.comp (((AddMonoidHom.mulRight (adjointKron α')).comp (AddMonoidHom.mulLeft (adjointKron α⁻¹))).comp e'))
    obtain ⟨j, k⟩ := this.resolve_left fun k => h ((congrArg φ (hCancelLeftRight _)).symm.trans (k γ))
    refine ⟨j, has_small_quotient_mono (fun γ ⟨γ', s, k1_2, k2⟩ => ⟨γ', s, fun i => ?_, k2.trans (congrArg φ (hCancelLeftRight _)).symm.dvd⟩) (by omega) k⟩
    have := dvdEntries_mul_right (dvdEntries_mul_left (adjointKron α) k1_2) (adjointKron α'⁻¹) i.1 i.2
    rwa [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc] at this
theorem combine_levels_of_finite_family {Γ : Type} [Group Γ] {n K c : ℕ} {W : ℝ} (hW : 1 ≤ W) (P : Fin n → Prop) (y : Fin n → Γ → TensorMatrix G ℤ)
    (h : ∀ i, P i → ∃ levelPowerOperator : ℕ, 0 < levelPowerOperator ∧ (levelPowerOperator : ℝ) ≤ W ∧ FewOptimal2 K c levelPowerOperator (y i)) : ∃ levelPowerOperator : ℕ, 0 < levelPowerOperator ∧ (levelPowerOperator : ℝ) ≤ W ^ n ∧
      ∀ (H : ℕ → TensorMatrix G ℤ → Prop), (∀ i, P i → ∃ φ : TensorMatrix G ℤ →+ ℤ, (∃ γ, φ (y i γ) ≠ 0) ∧ ∀ L z, H L z → (L : ℤ) ∣ φ z) →
        ∀ l : ℕ, l.Prime → ¬ l ∣ levelPowerOperator → ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ i, P i →
          IsSpanQuotient K c fun γ => ∃ γ', ∃ s : ℤ, placeDividesInt l (y i γ - s • y i γ') ∧ H (l ^ n₀) (y i γ') := by
  have h' : ∀ i, ∃ levelPowerOperator : ℕ, 0 < levelPowerOperator ∧ (levelPowerOperator : ℝ) ≤ W ∧ (P i → FewOptimal2 K c levelPowerOperator (y i)) := fun i => by
    by_cases k : P i
    · exact (h i k).imp fun _ a => ⟨a.1, a.2.1, fun _ => a.2.2⟩
    · exact ⟨1, one_pos, by simpa using hW, fun a => (k a).elim⟩
  choose levelPowerOperator a b d using h'
  refine ⟨∏ i, levelPowerOperator i, Finset.prod_pos fun i _ => a i, ?_, fun H k l hl hd => ?_⟩
  · rw [Nat.cast_prod]
    calc _ ≤ ∏ _i : Fin n, W := by gcongr with i; exact b i
      _ = _ := by simp
  · choose! φ k1_2 k2 using k
    choose! j hj using fun i p => d i p l hl (fun x => hd (x.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))) _ (k1_2 i p)
    refine ⟨Finset.univ.sup j + 1, by omega, fun i p => has_small_quotient_mono (fun γ ⟨γ', s, x, z⟩ => ⟨γ', s, x, ?_⟩) le_rfl (hj i p)⟩
    have := k2 i p _ _ z
    rw [Nat.cast_pow] at this
    exact (pow_dvd_pow _ (Nat.succ_le_succ (Finset.le_sup (Finset.mem_univ i)))).trans this
end
theorem ResidueVector {E : ℝ} (h : 2 ≤ E) : E * E ≤ E ^ 3 ∧ 2 * (E + 1) ≤ E ^ 3 := by
  have h1 : 2 * E ≤ E * E := by nlinarith
  have h2 : 2 * (E * E) ≤ E ^ 3 := by nlinarith
  exact ⟨by linarith, by linarith⟩
theorem fixesLow_of_mem_closure {M : ℕ} {γ : SubFamily (g + r)} (h : γ ∈ degree_closure_realization g r M) : FixesLowVectors γ := by
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx.1
  | one => exact fixes_low_vectors_one
  | mul x y _ _ a b => exact fixes_low_vectors_mul a b
  | inv x _ a => exact fixes_low_inv a

theorem statement_of_frame (F : Frame2) (exists_singleton_norm_lower_bound : hCoordBounds) : CountingCurveAssembly := fun _ height_bound_of_growth_and_placement _ _ gp e1 e2 htPos2 g r M c₀ d _ => by
  obtain ⟨c₁, htPos2⟩ := htPos2 g r c₀ d
  obtain ⟨c₂, exists_bounded_tensor_orbit_level⟩ := exists_bounded_tensor_orbit_level height_bound_of_growth_and_placement gp (g + r)
  obtain ⟨c₃, e2⟩ := e2 g r
  obtain ⟨c₄, pb⟩ := exists_pow_bound_const_mul 3 (c₁ + c₂ + 1)
  refine ⟨c₁ + c₂ + (c₁ + 2) * c₃ + c₄, fun X hX => ?_⟩
  obtain ⟨B, e1⟩ := e1 g r M (2 ^ X ^ c₁)
  refine ⟨B, fun e _ h S Γ ρ hd hRhoCond => ?_⟩
  obtain ⟨s, y, n, β, hBetaCond, T, π, A, α, hAlphaCond, D, gen, b1, b2, a, ha, s1, s2, ad⟩ := htPos2 X e h S Γ ρ hX hd hRhoCond
  refine ⟨s, y, n, β, hBetaCond, T, hAlphaCond, fun K κ t => ?_⟩
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hE : (2 : ℝ) ≤ 2 ^ X ^ c₁ := le_self_pow₀ (by norm_num) (by positivity)
  have hTwoPowLeCube : (2 : ℝ) ^ X ^ c₁ ≤ (2 ^ X ^ c₁) ^ 3 := scale_le_level_bound hE 2
  have hRhoBound : ∀ j γ, CongruentMod 4 (ρ j γ).1 1 := fun j γ p q => by
    have := (hRhoCond.grp γ).2.1 (chartData4 j p) (chartData4 j q)
    rw [(hRhoCond.grp γ).1, ← productEmbedding_one] at this
    change _ ∣ (block3 j j (pairedConstruction fun j => (ρ j γ).1) - block3 j j (pairedConstruction fun _ => 1) : MatrixFamily (g + r) ℤ) p q at this
    rwa [block_diag, block_diag, if_pos rfl, if_pos rfl] at this
  have sh : ∀ j, uniformHeightOrSubspace.TaggedSlotIndex (conjHom (α j) (ρ j)) A ((2 ^ X ^ c₁) ^ 3) := fun j γ k =>
    ⟨bound_mono8 ((b1 j).2 γ (.inl k)).1 hTwoPowLeCube, bound_mono8 (matrix_bound_inv ((b1 j).2 γ (.inl k)).1) hTwoPowLeCube⟩
  have hW : (1 : ℝ) ≤ ((2 ^ X ^ c₁) ^ 3) ^ (K + 2) ^ c₂ := one_le_pow₀ (by linarith)
  have hIteratedPowLeExp : ((((2 : ℝ) ^ X ^ c₁) ^ 3) ^ (K + 2) ^ c₂) ^ n ≤ Real.exp ((X + K) ^ (c₁ + c₂ + (c₁ + 2) * c₃ + c₄)) := by
    have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have := hAlphaCond.card
    simp only [← pow_mul]
    refine (pow_le_pow_left₀ (by norm_num) (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) _).trans ?_
    rw [← Real.exp_nat_mul, mul_one]
    refine Real.exp_le_exp.2 (le_trans ?_ ((pb _ (by linarith)).trans
      (pow_le_pow_right₀ (by linarith) (Nat.le_add_left c₄ _))))
    push_cast
    calc _ ≤ ((X : ℝ) + K) ^ c₁ * 3 * (X + K) ^ c₂ * (X + K) := by
          have h1 : (X : ℝ) ≤ X + K := by linarith
          have h2 : (K : ℝ) + 2 ≤ X + K := by linarith
          have h3 : (n : ℝ) ≤ X + K := by linarith
          gcongr
      _ = _ := by ring
  have hα := fun j => (b1 j).1
  rcases t with t | t
  · obtain ⟨levelPowerOperator, n1, neg_one_zpow_mul_self3, level7⟩ := combine_levels_of_finite_family hW (fun i => hBound6 ρ (fun u => (β i u).1) (κ i) (T i) (.inl t : CaseIndex g r M)) _
      fun i ⟨st, b, l1, routing_lower_bound⟩ => exists_bounded_tensor_orbit_level Γ (ρ true) (ρ false) (α true) (α false) A (adjointKron (κ i)) K _ gen (hRhoBound _) (hRhoBound _)
        (hE.trans hTwoPowLeCube) (by
          have := b2 i _ b (fixesLow_of_mem_closure st.1) l1 routing_lower_bound
          rw [← kroneckerConj_mul, ← kroneckerConj_mul]
          exact bound_mono8 (entryBound_kronecker this (entryBound_transpose (matrix_bound_inv this))) (ResidueVector hE).1) (sh _) (sh _)
    refine ⟨levelPowerOperator, n1, neg_one_zpow_mul_self3.trans hIteratedPowLeExp, fun p hp 𝔲 u rk => or_iff_not_imp_left.2 fun no l hl hd => ?_⟩
    refine (level7 (fun L z => ∀ A, intToRat A ∈ beta2 𝔲 (principalSymmetricBlock false p.2.1) → ∃ B, intToRat B ∈ beta2 𝔲 (principalSymmetricBlock true p.2.1) ∧ CongruentMod L (map_mem2 z A) B)
      (fun i ⟨st, b, l1, routing_lower_bound⟩ => ?_) l hl hd).imp fun n₀ k => ⟨k.1, fun i monoElt => has_small_quotient_mono
        (fun γ ⟨γ', ⟨s, _, s1, s2⟩, hh⟩ => ⟨γ', 1, ?_, fun A hA => (hh A hA).imp fun B k => ⟨k.1, ?_⟩⟩) (by omega) (k.2 i monoElt)⟩
    · by_contra ne
      have hBetaRelation : ∀ γ, Siegel2.HasBoundedDuplicationModel (intToRat (ρ true γ * κ i * (ρ false γ)⁻¹).1) (beta2 𝔲 (principalSymmetricBlock false p.2.1)) (beta2 𝔲 (principalSymmetricBlock true p.2.1)) :=
        fun γ => conj_relation_of_maps_finrank_eq (fun A hA => by_contra fun k => ne ((exists_functional_divisibility_of_not_mem exists_singleton_norm_lower_bound hA (by rwa [act_kroneckerConj_eq_conjAct])).imp fun φ k =>
          ⟨⟨γ, by rw [← kroneckerConj_mul, ← kroneckerConj_mul]; exact k.1⟩, k.2⟩)) rk
      obtain ⟨π', D'⟩ := F.exists_conjugated_action_data D hα
      obtain ⟨δ, d1, -, -, hDeltaCond⟩ := F.exists_paired_action hα
      have hκ := fixesLow_of_mem_closure st.1
      have m := D.mem _ ⟨p, hp, rfl⟩
      have c := F.conj_normalizer_hull (𝔲 := ⊥) (F.product_mem_and_graph_eq (D.mem a ha)).1 d1
      rw [hDeltaCond a (D.mem a ha)] at c
      have cl : (fun j => cond j (act2 (κ i).1 b) b) ∈ closure (paired_common_condition_proof S) :=
        mem_closure_of_tendsto (f := fun x : ℝ => fun j => principalSymmetricBlock j (β i (x * I)).1) (b := atTop)
          (tendsto_pi_nhds.2 (by rintro (_ | _); exacts [l1.2, routing_lower_bound.2]))
          ((eventually_gt_atTop 0).mono fun x hx => ⟨_, (hAlphaCond.monoElt i).2 _ (by simpa [AnalyticUniformization.upperHalf] using hx), rfl⟩)
      have := e1 Γ _ π' _ 𝔲 (act2 (α false).1 b) (α true * κ i * (α false)⁻¹) (X ^ c₁) t D' u
        (fixes_low_vectors_mul (fixes_low_vectors_mul (hα _) hκ) (fixes_low_inv (hα _))) (by exact_mod_cast b2 i _ b hκ l1 routing_lower_bound) (F.action_mem_and_complexStructure l1.1 (hα _)).1
        (by
          convert F.action_mem_closure_image hα D.mem (by rintro (_ | _); exacts [l1.1, routing_lower_bound.1]) cl using 1
          funext j; cases j
          · rfl
          · change act2 _ (act2 _ _) = act2 _ (act2 _ _)
            rw [← F.action_mul12 l1.1 (fixes_low_vectors_mul (fixes_low_vectors_mul (hα _) hκ) (fixes_low_inv (hα _))) (hα _), inv_mul_cancel_right,
              F.action_mul12 l1.1 (hα _) hκ]) _ ⟨a, ha, rfl⟩ ((F.translateWitt d1 c).1 _ s1) s2
        (by rintro _ ⟨P, hP, rfl⟩; exact (congrArg (MixedShimura2.IsAdmissibleExtension _) (hDeltaCond P (D.mem P hP))).mp (((F.translateWitt d1 c).2 _).2 (ad P hP))) _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        (fun γ => by
          refine conjugates_of_eq (conjugates_mul (conjugates_mul (F.conj_normalizer_hull (m true) (hα true)) (hBetaRelation γ)) (conjugates_inv (F.conj_normalizer_hull (m false) (hα false)))) ?_
          simp only [conjHom_apply]; group) α hα
        (by rw [show (α true)⁻¹ * (α true * κ i * (α false)⁻¹) * α false = κ i by group]; exact st.1)
      simp only [modularAction, F.action_inv_cancel (m _) (hα _)] at this
      obtain ⟨⟨𝔮, N, hqPos4, hSpec42⟩, theta_structure_properties⟩ := this
      exact no ⟨⟨𝔮, N, hqPos4.trans (by rw [Nat.cast_pow]; exact pow_le_pow_right₀ (by linarith) (by omega)), hSpec42⟩, theta_structure_properties⟩
    · rw [s1 rfl, one_smul] at s2
      simp only [one_smul, ← kroneckerConj_mul]
      exact dividesEntries_tensor_sub_of_near s2
    · have := dvdEntries_mul_right k.2 ((ρ true γ' * κ i * (ρ false γ')⁻¹)⁻¹).1
      simp only [transformedAction] at this
      rw [sub_mul, mul_assoc B, coe_mul_coe_inv2, mul_one] at this
      simp only [← kroneckerConj_mul, act_kroneckerConj_int]
      exact this
  · obtain ⟨levelPowerOperator, n1, neg_one_zpow_mul_self3, level7⟩ := combine_levels_of_finite_family hW (fun i => hBound6 ρ (fun u => (β i u).1) (κ i) (T i) (.inr t : CaseIndex g r M)) _
      fun i _ => exists_bounded_tensor_orbit_level Γ (ρ true) (ρ true) (α true) (α true) A (adTensor ((ρ true (T i)).1 - 1)) K _ gen (hRhoBound _) (hRhoBound _)
        (hE.trans hTwoPowLeCube) (by
          rw [kroneckerConj_conj_adMatrix, mul_sub, sub_mul, mul_one, coe_mul_coe_inv2]
          exact bound_mono8 (adMatrix_entryBound_two_mul (isLinearApproach_sub ((b1 true).2 _ (.inr ⟨i, rfl⟩)).1 isLinearApproach_one)) (ResidueVector hE).2) (sh _) (sh _)
    refine ⟨levelPowerOperator, n1, neg_one_zpow_mul_self3.trans hIteratedPowLeExp, fun p hp 𝔲 u rk => or_iff_not_imp_left.2 fun no l hl hd => ?_⟩
    simp only [adjoint_conj_commOp_eq_conj_element] at level7
    refine (level7 (fun L z => ∀ A, intToRat A ∈ beta2 (symmetricSpan r) (principalSymmetricBlock true p.2.1) → ∃ B, intToRat B ∈ beta2 (symmetricSpan r) (principalSymmetricBlock true p.2.1) ∧
      CongruentMod L (map_mem2 z A) B) (fun i monoElt => ?_) l hl hd).imp fun n₀ k => ⟨k.1, fun i monoElt => has_small_quotient_mono
        (fun γ ⟨γ', ⟨s, _, _, s2⟩, hh⟩ => ⟨γ', s, ?_, fun A hA => (hh A hA).imp fun B k => ⟨k.1, ?_⟩⟩) (by omega) (k.2 i monoElt)⟩
    · by_contra ne
      obtain ⟨γ, N, hqPos4, hSpec42, theta_structure_properties⟩ := e2 Γ ρ π _ (T i) _ D (hAlphaCond.wittVariables i true).1 (hAlphaCond.wittVariables i true).2 monoElt a ha s1 ad _ ⟨p, hp, rfl⟩
        fun γ => mem_normalizer_iff3.2 fun A hA => by_contra fun k => ne ((exists_functional_divisibility_of_not_mem exists_singleton_norm_lower_bound (z := adTensor ((ρ true (γ * T i * γ⁻¹)).1 - 1)) hA (by
          rwa [show Matrix.map _ (Int.cast : ℤ → ℚ) = _ from adMatrix_map_ringHom (Int.castRingHom ℚ) _, apply_adTensor])).imp
            fun φ k => ⟨⟨γ, k.1⟩, k.2⟩)
      refine no ⟨γ, N, hqPos4, hSpec42.trans (le_trans ?_ (pow_le_pow_right₀ (by linarith)
        (show (c₁ + 2) * c₃ ≤ _ by omega))), theta_structure_properties⟩
      have h5 : (1 : ℝ) ≤ X ^ c₁ := one_le_pow₀ (by linarith)
      have hFourLeXSq : (4 : ℝ) ≤ X ^ 2 := by nlinarith
      rw [pow_mul, pow_add, Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
    · rw [← adMatrix_smul, ← adMatrix_sub]; exact dividesEntries_map s2
    · rw [apply_adTensor]; exact k.2

end MixedShimura2.Special2.G
