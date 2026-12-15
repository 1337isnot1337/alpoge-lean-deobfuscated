/- Reading edition
Lifts residues to integer vectors, shows additivity of scaled periods and of the Galois
label symmetry, and combines analytic, genericity and Galois facts to prove theta
structures carry the required law.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements
public import P.AbelianHeights.G.GenericPointsForThetaValues

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open Filter

namespace ThetaStructureHasLaw

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}

theorem exists_int_lift2 (hM : 0 < M) (a : LevelSquaredLabel g M) :
    ∃ n : Fin g ⊕ Fin g → ℤ, (fun j => (n j : ZMod (M ^ 2))) = a := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero _ hM.ne'⟩
  exact ⟨fun j => (a j).val, funext fun j => by simp⟩

theorem periodMap_div_add (n n' : Fin g ⊕ Fin g → ℤ) :
    remaining_condition τ (fun j => ((n + n') j : ℚ) / M) =
      remaining_condition τ (fun j => (n j : ℚ) / M) + remaining_condition τ (fun j => (n' j : ℚ) / M) := by
  rw [remaining_condition, remaining_condition, remaining_condition, ← Matrix.mulVec_add]
  congr 1
  ext j
  simp [add_div]

variable [Algebra AlgebraicNumbers3 ℂ]

theorem has_label_symmetry_add (h : ThetaLabelFunctoriality) (hM : 0 < M) (he : Even M) (hτ : IsAlgebraicPeriod τ) {σ : ℂ ≃ₐ[AlgebraicNumbers3] ℂ}
    {z w z' w' : Fin g → ℂ} (a : HasLabelSymmetry τ M σ z w) (b : HasLabelSymmetry τ M σ z' w') :
    HasLabelSymmetry τ M σ (z + z') (w + w') := by
  obtain ⟨T, hT⟩ : ∃ T : (Fin 2 → Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ), ∀ y, T y = y 0 + y 1 :=
    ⟨{ toFun := fun y => y 0 + y 1
       map_add' := fun y y' => by simp only [Pi.add_apply]; abel
       map_smul' := fun c y => by simp [smul_add] }, fun _ => rfl⟩
  have key := h g M hM τ he hτ g M τ (Fin 2) T hM he hτ (fun y hy => by
    obtain ⟨n, hn⟩ := hy 0
    obtain ⟨n', hn'⟩ := hy 1
    refine ⟨n + n', ?_⟩
    rw [hT, hn, hn', remaining_condition, remaining_condition, remaining_condition, ← Matrix.mulVec_add]
    congr 1
    ext j
    simp [mul_add]) σ ![z, z'] ![w, w'] (Fin.forall_fin_two.2 ⟨a, b⟩)
  rwa [hT, hT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_one] at key

def restrict2 {E : Type} [Field E] [Algebra AlgebraicNumbers3 E] (f : E →ₐ[AlgebraicNumbers3] ℂ) (Φ : IntermediateField AlgebraicNumbers3 ℂ)
    (hf : ∀ y, f y ∈ Φ) : E →ₐ[AlgebraicNumbers3] Φ where
  toFun y := ⟨f y, hf y⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' a b := Subtype.ext (map_mul f a b)
  map_zero' := Subtype.ext (map_zero f)
  map_add' a b := Subtype.ext (map_add f a b)
  commutes' c := Subtype.ext (f.commutes c)

end ThetaStructureHasLaw

open ThetaStructureHasLaw in
theorem theta_structure_has_law_proof : thetaFieldStep := by
  intro hG _ hL hN hV _ g M hM τ he hτ E _ _ x hx Θ hΘ
  obtain ⟨_, gen⟩ := hN g M hM τ he hτ E x hx
  have V := hV g M hM τ he hτ E x hx
  have hs : Tendsto (fun z : Fin 2 → Fin g → ℂ => fun _ : Unit => z 0 + z 1) (residual _) (residual _) := by
    refine tendsto_residual_of_isOpenMap
      (continuous_pi fun _ => (continuous_apply 0).add (continuous_apply 1))
      (IsOpenMap.of_sections fun z => ⟨fun w => ![z 0, w () - z 0], ?_, ?_, fun w => ?_⟩)
    · refine Continuous.continuousAt (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_const
      · exact (continuous_apply ()).sub continuous_const
    · funext i
      fin_cases i <;> simp
    · funext u
      cases u
      simp
  obtain ⟨z, ⟨ev, hEvSpec, hind⟩, embeddings, hEmbeddingSpec2, -⟩ :=
    (dense_of_mem_residual ((gen (Fin 2)).and (hs.eventually (gen Unit)))).nonempty
  replace hEmbeddingSpec2 : IsScaledThetaEvaluation τ x (z 0 + z 1) (embeddings ()) := hEmbeddingSpec2 ()
  set S : Set ℂ := Set.range (ev 0 ∘ x) ∪ Set.range (ev 1 ∘ x)
  set Φ : IntermediateField AlgebraicNumbers3 ℂ := IntermediateField.adjoin AlgebraicNumbers3 S
  have hmem : ∀ j y, ev j y ∈ Φ := by
    intro j y
    have hy : y ∈ IntermediateField.adjoin AlgebraicNumbers3 (Set.range x) := hx.1 ▸ IntermediateField.mem_top
    have h1 := (IntermediateField.mem_map (IntermediateField.adjoin AlgebraicNumbers3 (Set.range x)) (f := ev j)).2 ⟨y, hy, rfl⟩
    rw [IntermediateField.adjoin_map] at h1
    refine IntermediateField.adjoin.mono _ _ _ ?_ h1
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    fin_cases j
    · exact Or.inl ⟨c, rfl⟩
    · exact Or.inr ⟨c, rfl⟩
  have hTop : IntermediateField.adjoin AlgebraicNumbers3 (((↑) : Φ → ℂ) ⁻¹' S) = ⊤ := by
    apply IntermediateField.lift_injective Φ
    have hImagePreimage : ((↑) : Φ → ℂ) '' (((↑) : Φ → ℂ) ⁻¹' S) = S := by
      ext c
      constructor
      · rintro ⟨φ, hφ, rfl⟩
        exact hφ
      · intro hc
        exact ⟨⟨c, IntermediateField.subset_adjoin _ _ hc⟩, hc, rfl⟩
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, hImagePreimage]
  haveI : Countable Φ := by
    have hfin : (((↑) : Φ → ℂ) ⁻¹' S).Finite :=
      Set.Finite.preimage Subtype.val_injective.injOn ((Set.finite_range _).union (Set.finite_range _))
    haveI := hfin.to_subtype
    exact ForGenericSequence.countable_of_adjoin (fun s : (((↑) : Φ → ℂ) ⁻¹' S) => (s : Φ))
      (by rw [Subtype.range_coe]; exact hTop)
  have hμ : ∀ y, embeddings () y ∈ Φ := by
    intro y
    obtain ⟨φ, hφ⟩ := (hG Φ Φ.val).1 (embeddings () y) fun σ hSigma => by
      have fix : ∀ j : Fin 2, HasLabelSymmetry τ M σ (z j) (z j) := fun j => ((V _ _ (hEvSpec j)).2.1 σ _).2 (by
        convert hEvSpec j using 1
        ext y'
        exact hSigma ⟨_, hmem j y'⟩)
      exact ((V _ _ hEmbeddingSpec2).2.2.2 _).1 ⟨y, rfl⟩ σ (has_label_symmetry_add hL hM he hτ (fix 0) (fix 1))
    rw [← hφ]
    exact φ.2
  obtain ⟨i, hi⟩ : ∃ i : Fin 2 → E →ₐ[AlgebraicNumbers3] Φ, ∀ j y, (i j y : ℂ) = ev j y :=
    ⟨fun j => restrict2 (ev j) Φ (hmem j), fun _ _ => rfl⟩
  obtain ⟨μ, hMuEq⟩ : ∃ μ : E →ₐ[AlgebraicNumbers3] Φ, ∀ y, (μ y : ℂ) = embeddings () y := ⟨restrict2 _ Φ hμ, fun _ => rfl⟩
  refine ⟨Φ, inferInstance, inferInstance, i 0, i 1, μ, ?_⟩
  unfold ThetaGroup.IsLaw2 isCompositumPair IsCompositum2
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [AlgHom.comp_algebraMap, AlgHom.comp_algebraMap]
  · intro n y hy
    have hA : (algebraMap AlgebraicNumbers3 E).toAlgebra = ‹Algebra AlgebraicNumbers3 E› := Algebra.algebra_ext _ _ fun _ => rfl
    rw [hA] at hy
    have hI := hind 0 n y hy
    letI : Algebra E Φ := (↑(i 1) : E →+* Φ).toAlgebra
    rw [Fintype.linearIndependent_iff] at hI ⊢
    intro c hc k
    have hA1 : ∀ k, ev 1 (c k) ∈
        IntermediateField.adjoin AlgebraicNumbers3 (⋃ (j' : Fin 2) (_ : j' ≠ 0), Set.range (ev j')) := fun k =>
      IntermediateField.subset_adjoin _ _ (Set.mem_iUnion₂.2 ⟨1, by decide, c k, rfl⟩)
    have hc' : ∑ k, i 1 (c k) * i 0 (y k) = 0 := hc
    have hcCoe := congrArg (fun φ : Φ => (φ : ℂ)) hc'
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, hi, IntermediateField.coe_zero] at hcCoe
    have h0 := hI (fun k => ⟨ev 1 (c k), hA1 k⟩) hcCoe k
    have h1 : ev 1 (c k) = ev 1 0 := by
      rw [map_zero]
      exact congrArg Subtype.val h0
    exact (ev 1).injective h1
  · rw [eq_top_iff]
    intro φ _
    have hφ : φ ∈ (IntermediateField.adjoin AlgebraicNumbers3 (((↑) : Φ → ℂ) ⁻¹' S)).toSubfield := by
      rw [hTop]
      trivial
    rw [IntermediateField.adjoin_toSubfield] at hφ
    refine Subfield.closure_mono ?_ hφ
    rintro w (⟨c, rfl⟩ | hw)
    · exact Or.inr ⟨algebraMap AlgebraicNumbers3 E c, (i 0).commutes c⟩
    · rcases hw with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact Or.inr ⟨x c, Subtype.ext ((hi 0 _).trans hc)⟩
      · exact Or.inl ⟨x c, Subtype.ext ((hi 1 _).trans hc)⟩
  · intro σ' a b h₁ h₂ y
    obtain ⟨σ, hσ⟩ := (hG Φ Φ.val).2 (Φ.val.comp σ'.toAlgHom)
    have hσ' : ∀ φ : Φ, σ (φ : ℂ) = (σ' φ : ℂ) := fun φ => hσ φ
    obtain ⟨na, rfl⟩ := exists_int_lift2 hM a
    obtain ⟨nb, rfl⟩ := exists_int_lift2 hM b
    have mv : ∀ (j : Fin 2) (n : Fin g ⊕ Fin g → ℤ),
        (∀ y, σ' (i j y) = i j (Θ.t (fun k => (n k : ZMod (M ^ 2))) y)) →
          HasLabelSymmetry τ M σ (z j) (z j + remaining_condition τ fun k => n k / M) := by
      intro j n hj
      refine ((V _ _ (hEvSpec j)).2.1 σ _).2 ?_
      convert hΘ.value n (z j) (ev j) (hEvSpec j) using 1
      ext y'
      simp only [AlgHom.comp_apply, AlgEquiv.coe_algHom]
      rw [← hi, hσ', hj, hi]
    have hm := has_label_symmetry_add hL hM he hτ (mv 0 na h₁) (mv 1 nb h₂)
    have hValue := ((V _ _ hEmbeddingSpec2).2.1 σ _).1 hm
    have hv' := hΘ.value (na + nb) _ _ hEmbeddingSpec2
    rw [periodMap_div_add, show z 0 + z 1 + (remaining_condition τ (fun j => (na j : ℚ) / M) + remaining_condition τ (fun j => (nb j : ℚ) / M)) =
      z 0 + remaining_condition τ (fun j => (na j : ℚ) / M) + (z 1 + remaining_condition τ (fun j => (nb j : ℚ) / M)) by abel] at hv'
    have heq := (V _ _ hv').1 _ hValue
    have hab : ((fun j => (na j : ZMod (M ^ 2))) + fun j => (nb j : ZMod (M ^ 2))) =
        fun j => ((na + nb) j : ZMod (M ^ 2)) := by
      funext j
      simp
    apply Subtype.ext
    rw [← hσ', hMuEq, hMuEq, hab]
    exact congrArg (fun f : E →ₐ[AlgebraicNumbers3] ℂ => f y) heq

end ArithmeticCore.AbelianHeights2.Dual
