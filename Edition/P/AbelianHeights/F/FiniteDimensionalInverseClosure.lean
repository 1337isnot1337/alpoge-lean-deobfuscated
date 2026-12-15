/- Reading edition
Shows a finite-dimensional subspace closed under multiplication and containing one is
closed under inverses, then combines fixed-point and height hypotheses to prove the field
descent statement.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Dual.FieldDescentFromHeights

open Module

theorem inv_mem_of_finite_dim_mul_closed {K Φ : Type} [Field K] [Field Φ] [Algebra K Φ] (V : Submodule K Φ)
    [FiniteDimensional K V] (hmul : ∀ z w, z ∈ V → w ∈ V → z * w ∈ V) (h1 : (1 : Φ) ∈ V) {z : Φ} (hz : z ∈ V) :
    z⁻¹ ∈ V := by
  by_cases h0 : z = 0
  · rw [h0, inv_zero]
    exact V.zero_mem
  let m : V →ₗ[K] V := (LinearMap.mulLeft K z).restrict fun w hw => hmul z w hz hw
  have hinj : Function.Injective m := by
    intro u v huv
    have h := congrArg Subtype.val huv
    simp only [m, LinearMap.restrict_apply, LinearMap.mulLeft_apply] at h
    exact Subtype.ext (mul_left_cancel₀ h0 h)
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective.1 hinj) ⟨1, h1⟩
  have hw' : z * w = 1 := congrArg Subtype.val hw
  rw [inv_eq_of_mul_eq_one_right hw']
  exact w.2

end ArithmeticCore.AbelianHeights2.Dual.FieldDescentFromHeights

namespace ArithmeticCore.AbelianHeights2.Dual

open Module FieldDescentFromHeights

public theorem field_descent_holds : towerGaloisStep := by
  intro hfix hmaps E H _ _ _ _ Θ Φ _ _ i₁ i₂ G G' y hGG hy
  classical
  obtain ⟨hFixLeft, hFixRight⟩ := hfix E H Θ
  have hZeroId : ∀ x, Θ.t 0 x = x := fun x => (Θ.t 0).injective (by rw [← Θ.t_add2, add_zero])
  obtain ⟨K₁, hK₁⟩ := hFixLeft G
  obtain ⟨K₂, hK₂⟩ := hFixLeft G'
  have hFixedTransfer : ∀ (K : IntermediateField AlgebraicNumbers3 E) (S : AddSubgroup H), Θ.isFixedFieldOf S K.val →
      ∀ x, x ∈ K ↔ ∀ a ∈ S, Θ.t a x = x := by
    intro K S hK x
    rw [← hK x]
    exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨k, rfl⟩; exact k.2⟩
  have hFixedTransfer2 : ∀ (K : IntermediateField AlgebraicNumbers3 E) (S : AddSubgroup H), Θ.isFixedFieldOf S K.val →
      FiniteDimensional K E ∧ finrank K E = Nat.card S := by
    intro K S hK
    have hbot : Θ.isFixedFieldOf ⊥ (AlgHom.id AlgebraicNumbers3 E) := by
      intro x
      simp only [AlgHom.coe_id, Set.range_id, Set.mem_univ, true_iff]
      intro a ha
      rw [AddSubgroup.mem_bot.1 ha]
      exact hZeroId x
    obtain ⟨h1, h2, -⟩ := hFixRight K E ⊥ S (AlgHom.id AlgebraicNumbers3 E) K.val bot_le hbot hK fun x => rfl
    exact ⟨h1, by rw [h2, AddSubgroup.relIndex_bot_left]⟩
  obtain ⟨polyOne, hn₁⟩ := hFixedTransfer2 K₁ G hK₁
  obtain ⟨polyTwo, hn₂⟩ := hFixedTransfer2 K₂ G' hK₂
  set Φ' := IntermediateField.adjoin AlgebraicNumbers3
    (i₁ '' {x | ∀ a ∈ G, Θ.t a x = x} ∪ i₂ '' {x | ∀ b ∈ G', Θ.t b x = x}) with hPhiAux
  have hi₁ : ∀ k : K₁, i₁ k ∈ Φ' := fun k =>
    IntermediateField.subset_adjoin _ _ (Or.inl ⟨k, (hFixedTransfer K₁ G hK₁ k).1 k.2, rfl⟩)
  have hi₂ : ∀ k : K₂, i₂ k ∈ Φ' := fun k =>
    IntermediateField.subset_adjoin _ _ (Or.inr ⟨k, (hFixedTransfer K₂ G' hK₂ k).1 k.2, rfl⟩)
  let b₁ := Module.finBasis K₁ E
  let b₂ := Module.finBasis K₂ E
  let gen : Fin (finrank K₁ E) × Fin (finrank K₂ E) → Φ := fun p => i₁ (b₁ p.1) * i₂ (b₂ p.2)
  set V : Submodule Φ' Φ := Submodule.span Φ' (Set.range gen) with hV
  have hProductMem : ∀ x x' : E, i₁ x * i₂ x' ∈ V := by
    intro x x'
    rw [← b₁.sum_repr x, ← b₂.sum_repr x', map_sum, map_sum, Finset.sum_mul_sum]
    refine Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun l _ => ?_
    have hc : i₁ ((b₁.repr x k : K₁) : E) * i₂ ((b₂.repr x' l : K₂) : E) ∈ Φ' := mul_mem (hi₁ _) (hi₂ _)
    have he : i₁ (b₁.repr x k • b₁ k) * i₂ (b₂.repr x' l • b₂ l) = (⟨_, hc⟩ : Φ') • gen (k, l) := by
      simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, map_mul, gen]
      ring
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k, l), rfl⟩)
  have hOneMem : (1 : Φ) ∈ V := by simpa using hProductMem 1 1
  have hMulMem3 : ∀ z w, z ∈ V → w ∈ V → z * w ∈ V := by
    intro z w hz hw
    have hle : V * V ≤ V := by
      rw [hV, Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, rfl⟩
      have h : gen p * gen q = i₁ (b₁ p.1 * b₁ q.1) * i₂ (b₂ p.2 * b₂ q.2) := by
        simp only [gen, map_mul]
        ring
      show gen p * gen q ∈ _
      rw [h]
      exact hProductMem _ _
    exact hle (Submodule.mul_mem_mul hz hw)
  haveI : FiniteDimensional Φ' V := FiniteDimensional.span_of_finite Φ' (Set.finite_range gen)
  let W : Subfield Φ :=
    { carrier := V
      mul_mem' := fun hz hw => hMulMem3 _ _ hz hw
      one_mem' := hOneMem
      add_mem' := fun hz hw => V.add_mem hz hw
      zero_mem' := V.zero_mem
      neg_mem' := fun hz => V.neg_mem hz
      inv_mem' := fun z hz => inv_mem_of_finite_dim_mul_closed V hMulMem3 hOneMem hz }
  have hAllMem : ∀ z : Φ, z ∈ V := by
    intro z
    obtain ⟨-, -, hTop⟩ := hGG
    have hz : z ∈ (⊤ : Subfield Φ) := Subfield.mem_top z
    rw [← hTop] at hz
    refine (Subfield.closure_le (t := W)).2 ?_ hz
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · show _ ∈ V
      simpa using hProductMem 1 x
    · show _ ∈ V
      simpa using hProductMem x 1
  have htop : V = ⊤ := eq_top_iff.2 fun z _ => hAllMem z
  haveI : FiniteDimensional Φ' Φ := Module.Finite.equiv (LinearEquiv.ofTop V htop)
  have hFinrankLeCard : finrank Φ' Φ ≤ Nat.card G * Nat.card G' := by
    rw [← (LinearEquiv.ofTop V htop).finrank_eq]
    calc finrank Φ' V ≤ Fintype.card (Fin (finrank K₁ E) × Fin (finrank K₂ E)) := finrank_range_le_card gen
      _ = Nat.card G * Nat.card G' := by simp [hn₁, hn₂]
  choose τ hτ using fun p : G × G' => hmaps E E Φ i₁ i₂ hGG (Θ.t p.1) (Θ.t p.2)
  have huniq : ∀ p (σ : Φ ≃ₐ[AlgebraicNumbers3] Φ), (∀ x, σ (i₁ x) = i₁ (Θ.t p.1 x)) → (∀ x, σ (i₂ x) = i₂ (Θ.t p.2 x)) →
      σ = τ p := fun p σ h1 h2 => (hτ p).2 σ ⟨h1, h2⟩
  let φ : Multiplicative (G × G') →* (Φ ≃ₐ[AlgebraicNumbers3] Φ) :=
    { toFun := fun p => τ p.toAdd
      map_one' := (huniq _ 1 (fun x => by simp [hZeroId]) fun x => by simp [hZeroId]).symm
      map_mul' := fun p q => (huniq _ _ (fun x => by simp [Θ.t_add2, (hτ _).1.1])
        fun x => by simp [Θ.t_add2, (hτ _).1.2]).symm }
  have hActInj : ∀ c d : H, (∀ x, Θ.t c x = Θ.t d x) → c = d := by
    intro c d h
    have h0 : c - d = 0 := Θ.faithful _ fun x => (Θ.t d).injective (by rw [← Θ.t_add2, add_sub_cancel]; exact h x)
    exact sub_eq_zero.1 h0
  have hinj : Function.Injective φ := by
    intro p q hpq
    have hpq' : τ p.toAdd = τ q.toAdd := hpq
    have h1 : ∀ x, i₁ (Θ.t (p.toAdd.1 : H) x) = i₁ (Θ.t (q.toAdd.1 : H) x) := fun x => by
      rw [← (hτ _).1.1, ← (hτ _).1.1, hpq']
    have h2 : ∀ x, i₂ (Θ.t (p.toAdd.2 : H) x) = i₂ (Θ.t (q.toAdd.2 : H) x) := fun x => by
      rw [← (hτ _).1.2, ← (hτ _).1.2, hpq']
    exact Multiplicative.toAdd.injective (Prod.ext (Subtype.ext (hActInj _ _ fun x => (i₁ : E →+* Φ).injective (h1 x)))
      (Subtype.ext (hActInj _ _ fun x => (i₂ : E →+* Φ).injective (h2 x))))
  let Γ := φ.range
  haveI : Finite Γ := Finite.of_surjective (fun p => (⟨φ p, p, rfl⟩ : Γ)) (by rintro ⟨_, p, rfl⟩; exact ⟨p, rfl⟩)
  haveI : Fintype Γ := Fintype.ofFinite Γ
  have hCardGamma : Fintype.card Γ = Nat.card G * Nat.card G' := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv]
    exact Nat.card_prod _ _
  have hFinrank : finrank (IntermediateField.fixedField Γ) Φ = Fintype.card Γ := FixedPoints.finrank_eq_card Γ Φ
  have hle : Φ' ≤ IntermediateField.fixedField Γ := by
    rw [hPhiAux, IntermediateField.adjoin_le_iff]
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · have hx' : ∀ a ∈ G, Θ.t a x = x := hx
      rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
      rintro _ ⟨p, rfl⟩
      rw [show φ p = τ p.toAdd from rfl, (hτ _).1.1, hx' _ (p.toAdd.1).2]
    · have hx' : ∀ b ∈ G', Θ.t b x = x := hx
      rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
      rintro _ ⟨p, rfl⟩
      rw [show φ p = τ p.toAdd from rfl, (hτ _).1.2, hx' _ (p.toAdd.2).2]
  have hyFixed : y ∈ IntermediateField.fixedField Γ := by
    rw [IntermediateField.mem_fixedField_iff]
    rintro _ ⟨p, rfl⟩
    exact hy (τ p.toAdd) _ (p.toAdd.1).2 _ (p.toAdd.2).2 (hτ _).1.1 (hτ _).1.2
  have heq : Φ' = IntermediateField.fixedField Γ :=
    IntermediateField.eq_of_le_of_finrank_le' hle (by rw [hFinrank, hCardGamma]; exact hFinrankLeCard)
  rw [heq]
  exact hyFixed

end ArithmeticCore.AbelianHeights2.Dual
