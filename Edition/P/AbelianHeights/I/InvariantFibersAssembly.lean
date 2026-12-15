/- Reading edition
Combines derivation facts and a graded span containment to deduce the invariant fibers
statement for regular forms on abelian varieties.
-/

module
public import P.AbelianHeights.R.RegularModelEmbeddingTransfer
public import P.AbelianHeights.A.AlgebraicIndependenceBaseChange
public import P.AbelianHeights.G.GenericPointPairAddition
public import P.AbelianHeights.D.DerivationValueProductSplitting

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
open ArithmeticCore.AbelianHeights2.Neron2 ArithmeticCore.AbelianHeights2.Dual ArithmeticCore.AbelianHeights2.Semistable2 GenericPairing

public theorem invariant_fibers_holds : CountingPrerequisites → DerivationExtension2 → PlaceResidueProperties → EmbeddingExtension → ExistsRegularSpecialization := by
  intro k hKSpec hV hX K _ A m hm hg
  obtain ⟨F, _, _, ψ, hψ, hcov, hreg, hsum⟩ := exists_regular_specialization k K A m hm hg
  have hbase : ∀ {Ω Ω' : Type} [Field Ω] [Algebra AlgebraicNumbers3 Ω] [Field Ω'] [Algebra AlgebraicNumbers3 Ω'] (l : Ω →ₐ[AlgebraicNumbers3] Ω'),
      (l : Ω →+* Ω').comp ((algebraMap AlgebraicNumbers3 Ω).comp (algebraMap K AlgebraicNumbers3)) =
        (algebraMap AlgebraicNumbers3 Ω').comp (algebraMap K AlgebraicNumbers3) := fun l => by
    rw [← RingHom.comp_assoc, l.comp_algebraMap]
  refine ⟨F, _, _, ψ, hψ, hcov, fun {_} => ⟨fun P χ hP => ?_, fun P R χ χ' B hP hR hB hind => ?_⟩⟩
  · obtain ⟨b, hb, hbv⟩ := hX K A.functionField2 F (algebraMap K AlgebraicNumbers3) ψ hψ χ
      ((k.model_metric_properties K ℂ A (base_proof K)).2.1 P χ hP).1
    obtain ⟨-, ι, P₁, h₁, h₂⟩ := hsum
    have e : A.pointsMap2 (b : F →+* ℂ) (hbase b) P₁ = P := by
      have := ((k.model_metric_properties K F A _).2.2.2 ℂ _ _ (hbase b)).2 _ _ h₁
      rw [hb] at this
      exact ((k.model_metric_properties K ℂ A (base_proof K)).1 χ ((k.model_metric_properties K ℂ A (base_proof K)).2.1 P χ hP).1).unique this hP
    have := ((k.model_metric_properties K F A _).2.2.2 ℂ _ _ (hbase b)).2 _ _ h₂
    rw [map_neg, e] at this
    exact ⟨_, this, fun y => hbv _⟩
  have hχ := ((k.model_metric_properties K ℂ A (base_proof K)).2.1 P χ hP).1
  have hχ' := ((k.model_metric_properties K ℂ A (base_proof K)).2.1 R χ' hR).1
  obtain ⟨b, hb, hbv⟩ := hX K A.functionField2 F (algebraMap K AlgebraicNumbers3) ψ hψ χ hχ
  obtain ⟨b', hb', hBSpec⟩ := hX K A.functionField2 F (algebraMap K AlgebraicNumbers3) ψ hψ χ' hχ'
  have hdis : isLinearlyDisjoint b b' := by
    refine eq_of_agree_on_basis k.linear_independent_of_base_change hreg.1 b b' ?_
    have := algebraicIndependent_of_range_le (b' : F →+* ℂ) B
      (fun e => IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨y, rfl⟩; exact hB y) (hBSpec e)) hind
    rw [← hb] at this
    exact this
  obtain ⟨Φ, _, _, i₁, i₂, μ, P₀, Q₀, hPQSpec, h₁, h₂, h₃, hMuSpec⟩ := pair2 k hψ hreg hsum
  obtain ⟨l, hl₁, hl₂⟩ := ((k.exists_universal_field_compositum F F).2 ℂ b b').2.2 Φ i₁ i₂ hPQSpec hdis
  have htop := (((k.exists_universal_field_compositum F F).2 Φ i₁ i₂).2.1.1 hPQSpec).2
  have c₁ : (l : Φ →+* ℂ).comp ((i₁ : F →+* Φ).comp ψ) = χ := by
    rw [← hb]; ext y; exact congrArg (fun f : F →ₐ[AlgebraicNumbers3] ℂ => f (ψ y)) hl₁
  have c₂ : (l : Φ →+* ℂ).comp ((i₂ : F →+* Φ).comp ψ) = χ' := by
    rw [← hb']; ext y; exact congrArg (fun f : F →ₐ[AlgebraicNumbers3] ℂ => f (ψ y)) hl₂
  have push := ((k.model_metric_properties K Φ A _).2.2.2 ℂ (l : Φ →+* ℂ) _ (hbase l)).2
  have e₁ : A.pointsMap2 (l : Φ →+* ℂ) (hbase l) P₀ = P := by
    have := push _ _ h₁
    rw [c₁] at this
    exact ((k.model_metric_properties K ℂ A (base_proof K)).1 χ hχ).unique this hP
  have e₂ : A.pointsMap2 (l : Φ →+* ℂ) (hbase l) Q₀ = R := by
    have := push _ _ h₂
    rw [c₂] at this
    exact ((k.model_metric_properties K ℂ A (base_proof K)).1 χ' hχ').unique this hR
  have hPush := push _ _ h₃
  rw [map_add, e₁, e₂] at hPush
  have hsub : IntermediateField.adjoin AlgebraicNumbers3 (Set.range (l.comp i₁) ∪ Set.range (l.comp i₂)) ≤
      IntermediateField.adjoin AlgebraicNumbers3 (Set.range χ ∪ Set.range χ') := by
    rw [hl₁, hl₂, IntermediateField.adjoin_le_iff]
    rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
    · exact IntermediateField.adjoin_le_iff.2 (Set.subset_union_left.trans (IntermediateField.subset_adjoin _ _)) (hbv z)
    · exact IntermediateField.adjoin_le_iff.2 (Set.subset_union_right.trans (IntermediateField.subset_adjoin _ _)) (hBSpec z)
  refine ⟨_, hPush, fun y => hsub (map_mem_adjoin_range i₁ i₂ l htop _), fun D hD => ?_⟩
  have hIndep : AlgebraicIndependent AlgebraicNumbers3 (χ' ∘ fun j => (m.coord j : A.functionField2)) := by
    rw [← hb']
    exact hreg.1.1.map' (f := b') b'.toRingHom.injective
  choose E _ hE using fun i : Fin A.dim => (hKSpec (Fin A.dim) _).1 ⊥ (fun j => if i = j then 1 else 0)
    (algebraicIndependent_bot_of_base hIndep)
  have hz : ∀ i j, D i ((l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ (m.coord j)))) = 0 := fun i j => by
    rw [show (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ (m.coord j))) = χ' (m.coord j) from RingHom.congr_fun c₂ _]
    exact hD i _
  have hz' : ∀ i j, E i ((l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ (m.coord j)))) = if i = j then 1 else 0 := fun i j => by
    rw [show (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ (m.coord j))) = χ' (m.coord j) from RingHom.congr_fun c₂ _]
    exact hE i j
  have hAppendZero : ∀ i c, Fin.append D E i ((l : Φ →+* ℂ) (algebraMap AlgebraicNumbers3 Φ c)) = 0 := fun i c => by
    rw [show (l : Φ →+* ℂ) (algebraMap AlgebraicNumbers3 Φ c) = algebraMap AlgebraicNumbers3 ℂ c from l.commutes c]
    exact Derivation.map_algebraMap _ _
  have hInjEval : ∀ (φ₁ φ' : Φ) (x₁ x' : Fin (A.dim + A.dim) → Φ), tripleForm AlgebraicNumbers3 φ₁ x₁ = tripleForm AlgebraicNumbers3 φ' x' →
      value2 φ₁ x₁ (l : Φ →+* ℂ) (Fin.append D E) = value2 φ' x' (l : Φ →+* ℂ) (Fin.append D E) :=
    fun φ₁ φ' x₁ x' => ((hV AlgebraicNumbers3 Φ (A.dim + A.dim) φ₁ x₁ (l : Φ →+* ℂ) (Fin.append D E) 1 0).1 hAppendZero).1 φ' x'
  have hCoeffNe : (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ m.coeff)) ≠ 0 := (map_ne_zero _).2 ((map_ne_zero _).2 hreg.2.1)
  have e₁ : value2 (μ (ψ m.coeff) * i₂ (ψ m.coeff))
      (Fin.append (μ ∘ fun j => ψ (m.coord j)) (i₂ ∘ fun j => ψ (m.coord j))) (l : Φ →+* ℂ) (Fin.append D E) =
      (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ m.coeff)) *
        value2 (m.coeff : A.functionField2) (fun j => m.coord j) ((l : Φ →+* ℂ).comp ((μ : F →+* Φ).comp ψ)) D :=
    value_mul_append_dual _ _ _ _ _ _ _ hz hz'
  have e₂ : ∀ f : Φ, value2 (f * i₂ (ψ m.coeff))
      (Fin.append (i₁ ∘ fun j => ψ (m.coord j)) (i₂ ∘ fun j => ψ (m.coord j))) (l : Φ →+* ℂ) (Fin.append D E) =
      (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ m.coeff)) * value2 f (i₁ ∘ fun j => ψ (m.coord j)) (l : Φ →+* ℂ) D :=
    fun f => value_mul_append_dual _ _ _ _ _ _ _ hz hz'
  have v₁ : value2 (i₁ (ψ m.coeff)) (i₁ ∘ fun j => ψ (m.coord j)) (l : Φ →+* ℂ) D =
      value2 (m.coeff : A.functionField2) (fun j => m.coord j) χ D := by
    rw [← c₁]; rfl
  rcases hMuSpec with h | h
  · left
    have := e₁.symm.trans ((hInjEval _ _ _ _ h).trans (e₂ _))
    rw [v₁] at this
    exact mul_left_cancel₀ hCoeffNe this
  · right
    have h' : productTripleForm μ i₂ (ψ m.coeff) (fun j => ψ (m.coord j)) = tripleForm AlgebraicNumbers3
        (-i₁ (ψ m.coeff) * i₂ (ψ m.coeff))
        (Fin.append (i₁ ∘ fun j => ψ (m.coord j)) (i₂ ∘ fun j => ψ (m.coord j))) := by
      rw [h]; simp only [productTripleForm, tripleForm, neg_mul, neg_smul]
    have := e₁.symm.trans ((hInjEval _ _ _ _ h').trans (e₂ _))
    have v₂ : value2 (-i₁ (ψ m.coeff)) (i₁ ∘ fun j => ψ (m.coord j)) (l : Φ →+* ℂ) D =
        -value2 (m.coeff : A.functionField2) (fun j => m.coord j) χ D := by
      rw [← v₁]; simp only [value2, map_neg, neg_mul]
    rw [v₂] at this
    exact mul_left_cancel₀ hCoeffNe this

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
