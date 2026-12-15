/- Reading edition
Shows under the stated local hypotheses that a positive power of the inertia orbit
product’s absolute value comes from the base field, with exponent bounded by the extension
degree.
-/

module

public import P.Consequences.G.GaloisLiftsFromResidueAutomorphisms
public import P.Consequences.I.InertiaFixedAbsoluteValueDescent

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Module Polynomial

variable {F : Type} [Field F]

private theorem isInertiaFixing.map_le_one2 {K : IntermediateField F (AlgebraicClosure F)}
    {v : AbsoluteValue (AlgebraicClosure F) ℝ} (hWitness : IsNonarchimedean v)
    {σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F} (hσ : isInertiaFixing K v σ)
    {x : AlgebraicClosure F} (hx : v x ≤ 1) : v (σ x) ≤ 1 := by
  have h : σ x = (σ x - x) + x := by ring
  rw [h]
  exact (hWitness _ _).trans (max_le (hσ.2 x hx).le hx)

private theorem isInertiaFixing.mul {K : IntermediateField F (AlgebraicClosure F)}
    {v : AbsoluteValue (AlgebraicClosure F) ℝ} (hWitness : IsNonarchimedean v)
    {σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F} (hσ : isInertiaFixing K v σ)
    (hτ : isInertiaFixing K v τ) : isInertiaFixing K v (σ * τ) := by
  refine ⟨K.fixingSubgroup.mul_mem hσ.1 hτ.1, fun x hx => ?_⟩
  have h : (σ * τ) x - x = (σ (τ x) - τ x) + (τ x - x) := by
    rw [AlgEquiv.mul_apply]; ring
  rw [h]
  exact lt_of_le_of_lt (hWitness _ _) (max_lt (hσ.2 _ (hτ.map_le_one2 hWitness hx)) (hτ.2 x hx))

private theorem inertia_orbit_finite (K : IntermediateField F (AlgebraicClosure F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ) (x : AlgebraicClosure F) :
    {y | ∃ σ, isInertiaFixing K v σ ∧ σ x = y}.Finite := by
  refine ((minpoly F x).rootSet (AlgebraicClosure F)).toFinite.subset ?_
  rintro _ ⟨σ, -, rfl⟩
  rw [mem_rootSet]
  refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x), ?_⟩
  rw [aeval_algHom_apply, minpoly.aeval, map_zero]

private theorem inertia_orbit_prod_fixed {K : IntermediateField F (AlgebraicClosure F)}
    {v : AbsoluteValue (AlgebraicClosure F) ℝ} (hWitness : IsNonarchimedean v)
    (x : AlgebraicClosure F) (s : Finset (AlgebraicClosure F))
    (hs : ∀ y, y ∈ s ↔ ∃ σ, isInertiaFixing K v σ ∧ σ x = y)
    {σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F} (hσ : isInertiaFixing K v σ) :
    σ (∏ y ∈ s, y) = ∏ y ∈ s, y := by
  classical
  have hsub : s.image σ ⊆ s := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨τ, hτ, rfl⟩ := (hs y).1 hy
    exact (hs _).2 ⟨σ * τ, hσ.mul hWitness hτ, rfl⟩
  have himage : s.image σ = s :=
    Finset.eq_of_subset_of_card_le hsub (Finset.card_image_of_injective s σ.injective).ge
  rw [map_prod]
  conv_rhs => rw [← himage]
  rw [Finset.prod_image fun a _ b _ h => σ.injective h]

private theorem exists_orbit_prod_pow_abs_eq [NumberField F]
    (K : IntermediateField F (AlgebraicClosure F)) (w : HeightOneSpectrum (𝓞 F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (hK : FiniteDimensional F K)
    (hWitness : IsDecompositionData w v D) (x : AlgebraicClosure F) :
    ∃ (s : Finset (AlgebraicClosure F)) (c : F) (e : ℕ),
      (∀ y, y ∈ s ↔ ∃ σ, isInertiaFixing K v σ ∧ σ x = y) ∧ 1 ≤ e ∧ e ≤ finrank F K ∧
        v (∏ y ∈ s, y) ^ e = v (algebraMap F _ c) := by
  classical
  have hna : IsNonarchimedean v := hWitness.1
  set s := (inertia_orbit_finite K v x).toFinset with hsDef2
  have hs : ∀ y, y ∈ s ↔ ∃ σ, isInertiaFixing K v σ ∧ σ x = y := fun y => by
    rw [hsDef2, Set.Finite.mem_toFinset]; rfl
  set M : IntermediateField F (AlgebraicClosure F) := K ⊔ IntermediateField.adjoin F {x}
  have hIntegral : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional F (IntermediateField.adjoin F {x}) :=
    IntermediateField.adjoin.finiteDimensional hIntegral
  have : FiniteDimensional F M := IntermediateField.finiteDimensional_sup _ _
  set N : IntermediateField F (AlgebraicClosure F) :=
    IntermediateField.normalClosure F M (AlgebraicClosure F)
  have hNAux13 : FiniteDimensional F N := normalClosure.is_finiteDimensional F M _
  have hNNormal : Normal F N := normalClosure.normal F M _
  have hMN : M ≤ N := IntermediateField.le_normalClosure M
  have hKN : K ≤ N := le_sup_left.trans hMN
  have hxFamily : x ∈ N := hMN (le_sup_right (a := K) (IntermediateField.mem_adjoin_simple_self F x))
  have hStable5 : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ z ∈ N, σ z ∈ N := by
    intro σ z hz
    exact (IntermediateField.normal_iff_forall_map_le.1 hNNormal (σ : _ →ₐ[F] _))
      ((IntermediateField.mem_map N).2 ⟨z, hz, rfl⟩)
  have hClosed3 : (∏ y ∈ s, y) ∈ N := by
    refine N.prod_mem fun y hy => ?_
    obtain ⟨σ, -, rfl⟩ := (hs y).1 hy
    exact hStable5 σ x hxFamily
  obtain ⟨k, hkBound2, hk⟩ :=
      exists_base_abs_of_inertia_fixed K N w v D hNAux13 hNNormal hKN hWitness _ hClosed3 fun τ hAlgIndep8 hτ => by
    obtain ⟨σ, hσ, hστ⟩ := exists_extension_agreeing_on_normal K N w v D hNNormal hKN hWitness τ hAlgIndep8 hτ
    rw [← hστ _ hClosed3]
    exact inertia_orbit_prod_fixed hna x s hs hσ
  obtain ⟨s', c, hs', hc⟩ := hWitness.2.2.2.2 k
  have hcAux3 : ∀ y ∈ s', v y = v k := fun y hy => by
    obtain ⟨σ, hσ, rfl⟩ := (hs' y).1 hy
    exact hWitness.2.2.2.1 σ hσ k
  have hProdBound : v (∏ y ∈ s', y) = v k ^ s'.card := by
    rw [map_prod, Finset.prod_congr rfl hcAux3, Finset.prod_const]
  have hkMem7 : k ∈ s' := (hs' k).2 ⟨1, hWitness.2.1, rfl⟩
  have hroots : s' ⊆ ((minpoly F k).aroots (AlgebraicClosure F)).toFinset := by
    intro y hy
    obtain ⟨σ, -, rfl⟩ := (hs' y).1 hy
    rw [Multiset.mem_toFinset, mem_aroots]
    refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral k), ?_⟩
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  have hcard : s'.card ≤ finrank F K := by
    calc s'.card ≤ ((minpoly F k).aroots (AlgebraicClosure F)).toFinset.card :=
          Finset.card_le_card hroots
      _ ≤ Multiset.card ((minpoly F k).aroots (AlgebraicClosure F)) := Multiset.toFinset_card_le _
      _ ≤ ((minpoly F k).map (algebraMap F (AlgebraicClosure F))).natDegree := card_roots' _
      _ = (minpoly F k).natDegree := natDegree_map _
      _ = (minpoly F (⟨k, hkBound2⟩ : K)).natDegree := by rw [IntermediateField.minpoly_eq]
      _ ≤ finrank F K := minpoly.natDegree_le _
  refine ⟨s, c, s'.card, hs, Finset.card_pos.2 ⟨k, hkMem7⟩, hcard, ?_⟩
  rw [hk, ← hProdBound, hc]

theorem inertia_orbit_product_descent : InertiaOrbitNormValuation := by
  intro F _ _ K w v D hK hWitness x
  exact exists_orbit_prod_pow_abs_eq K w v D hK hWitness x

end ArithmeticResults
