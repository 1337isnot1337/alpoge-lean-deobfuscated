/- Reading edition
Proves that nonvanishing of the form conductor and its logarithmic height bound are
preserved when the model data is transported along a compositum base change.
-/

module
public import P.AbelianHeights.C.CompositumTransitivity
public import P.AbelianHeights.E.EmbeddingAveragesInTowers

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2
open NumberField Module

public theorem formHeight_baseChange_invariant : formHeightBaseChangeInvariant := by
  intro g K L E E' _ _ _ _ _ _ _ _ _ ψ m m' hC hx hf hs
  classical
  haveI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have hTower : ∀ (L'' E'' : Type) [Field L''] [Field E''] [Algebra L'' E''] [Algebra E E'']
      [Algebra E' E''], (algebraMap E' E'').comp ψ = algebraMap E E'' →
        m'.formIn2 L'' E'' = m.formIn2 L'' E'' := by
    intro L'' E'' _ _ _ _ _ h
    have h' : ∀ e, algebraMap E' E'' (ψ e) = algebraMap E E'' e := fun e => congrArg (· e) h
    simp only [ImportedTopFormModel.formIn2, hf, hx, h']
  have hdesc : ∀ (L₁ : Type) [Field L₁] [NumberField L₁] (a' : L →+* L₁) (L'' E'' : Type) [Field L'']
      [NumberField L''] [Field E''] [Algebra L'' E''] [Algebra E E''] (b : L₁ →+* L''),
      IsCompositum2 (b.comp (a'.comp (algebraMap K L))) (algebraMap K E) (algebraMap L'' E'')
        (algebraMap E E'') → ∃ f : E' →+* E'', f.comp ψ = algebraMap E E'' ∧
          IsCompositum2 (b.comp a') (algebraMap L E') (algebraMap L'' E'') f := by
    intro L₁ _ _ a' L'' E'' _ _ _ _ _ b hc
    have hj : letI := (b.comp a').toAlgebra; FiniteDimensional L L'' := by
      letI := (b.comp a').toAlgebra
      haveI : IsScalarTower ℚ L L'' := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
      exact Module.Finite.of_restrictScalars_finite ℚ L L''
    exact formHeightBaseChangeInvariant.compositum_of_tower (b.comp a') (algebraMap L'' E'') (algebraMap E E'') hC hc hj
  have hDescAnd : ∀ (P Q : ∀ (L'' : Type) [Field L''] [NumberField L''], Set L'' → Prop),
      (∀ (L'' : Type) [Field L''] [NumberField L''] (s : Set L''), P L'' s → Q L'' s) →
      Eventually2 L E' (fun L'' E'' _ _ _ _ _ =>
        P L'' (smoothMultipliers2 L'' (𝓞 L'') (m'.formIn2 L'' E''))) →
      Eventually2 K E (fun L'' E'' _ _ _ _ _ =>
        Q L'' (smoothMultipliers2 L'' (𝓞 L'') (m.formIn2 L'' E''))) := by
    rintro P Q hPQ ⟨L₁, _, _, a', h⟩
    refine ⟨L₁, inferInstance, inferInstance, a'.comp (algebraMap K L), ?_⟩
    intro L'' E'' _ _ _ _ _ b hc
    obtain ⟨f, hfComp, hf'⟩ := hdesc L₁ a' L'' E'' b hc
    letI : Algebra E' E'' := f.toAlgebra
    have := h L'' E'' b hf'
    beta_reduce at this
    rw [hTower L'' E'' hfComp] at this
    exact hPQ _ _ this
  have hDescend : ∀ (P : ∀ (L'' : Type) [Field L''] [NumberField L''], Set L'' → Prop),
      Eventually2 K E (fun L'' E'' _ _ _ _ _ =>
        P L'' (smoothMultipliers2 L'' (𝓞 L'') (m.formIn2 L'' E''))) →
      Eventually2 L E' (fun L'' E'' _ _ _ _ _ =>
        P L'' (smoothMultipliers2 L'' (𝓞 L'') (m'.formIn2 L'' E''))) := by
    rintro P ⟨L₁, _, _, a, h⟩
    obtain ⟨L₂, _, _, i, i₁, hi⟩ := formHeightBaseChangeInvariant.exists_common_support (K := K) (L := L) a
    refine ⟨L₂, inferInstance, inferInstance, i, ?_⟩
    intro L'' E'' _ _ _ _ _ b hc
    letI : Algebra E E'' := ((algebraMap E' E'').comp ψ).toAlgebra
    have hc' : IsCompositum2 ((b.comp i₁).comp a) (algebraMap K E) (algebraMap L'' E'')
        (algebraMap E E'') := by
      have := formHeightBaseChangeInvariant.isCompositum_trans hC hc
      rw [RingHom.comp_assoc, hi, ← RingHom.comp_assoc] at this
      exact this
    have := h L'' E'' (b.comp i₁) hc'
    beta_reduce at this ⊢
    rw [← hTower L'' E'' rfl] at this
    exact this
  have hHeightFinite : ∀ (L'' : Type) [Field L''] [NumberField L''] (s : Set L'') (H : ℝ),
      DegreeBelow2 m' s H ↔ DegreeBelow2 m s H := by
    intro L'' _ _ s H
    have hAvgEq : (∑ t : L →+* ℂ, Real.log (m'.archSqNorm2 t).toReal / 2) / finrank ℚ L =
        (∑ t : K →+* ℂ, Real.log (m.archSqNorm2 t).toReal / 2) / finrank ℚ K := by
      simp only [hs]
      exact formHeightBaseChangeInvariant.avg_sum_embeddings_comp_eq fun t => Real.log (m.archSqNorm2 t).toReal / 2
    unfold DegreeBelow2
    rw [hAvgEq]
  exact ⟨⟨fun h => hDescAnd (fun _ _ _ s => ∃ c ∈ s, c ≠ 0) (fun _ _ _ s => ∃ c ∈ s, c ≠ 0)
      (fun _ _ _ _ h => h) h, fun h => hDescend (fun _ _ _ s => ∃ c ∈ s, c ≠ 0) h⟩,
    fun H h => hDescAnd (fun _ _ _ s => DegreeBelow2 m' s H) (fun _ _ _ s => DegreeBelow2 m s H)
      (fun L'' _ _ s h => (hHeightFinite L'' s H).1 h) h⟩

end ArithmeticCore.AbelianHeights2.Neron2
