/- Reading edition
Shows that a point evaluation sends a transcendence basis of a function field to an
algebraically independent family, and uses this to prove that a certain determinant
changes at most by sign.
-/

module
public import P.AbelianHeights.C.CountingPrerequisiteStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
open _root_.ArithmeticCore.AbelianHeights2.Dual _root_.ArithmeticCore.AbelianHeights2.Semistable2 IntermediateField

namespace PointTranscendence

theorem isAlgebraic_mono2 [Algebra AlgebraicNumbers3 ℂ] {X Y : Set ℂ} (h : X ⊆ Y) {y : ℂ}
    (hy : IsAlgebraic (adjoin AlgebraicNumbers3 X) y) : IsAlgebraic (adjoin AlgebraicNumbers3 Y) y := by
  have hle : adjoin AlgebraicNumbers3 X ≤ adjoin AlgebraicNumbers3 Y := adjoin.mono _ _ _ h
  let : Algebra (adjoin AlgebraicNumbers3 X) (adjoin AlgebraicNumbers3 Y) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (adjoin AlgebraicNumbers3 X) (adjoin AlgebraicNumbers3 Y) ℂ := .of_algebraMap_eq fun _ => rfl
  exact hy.extendScalars (IntermediateField.inclusion hle).injective

theorem isAlgebraic_of_mem_adjoin3 [Algebra AlgebraicNumbers3 ℂ] {X S : Set ℂ} (h : ∀ s ∈ S, IsAlgebraic (adjoin AlgebraicNumbers3 X) s)
    {y : ℂ} (hy : y ∈ adjoin AlgebraicNumbers3 S) : IsAlgebraic (adjoin AlgebraicNumbers3 X) y := by
  have hle : adjoin AlgebraicNumbers3 S ≤ (algebraicClosure (adjoin AlgebraicNumbers3 X) ℂ).restrictScalars AlgebraicNumbers3 :=
    adjoin_le_iff.2 fun s hs => (mem_restrictScalars _).2 (mem_algebraicClosure_iff.2 (h s hs))
  exact mem_algebraicClosure_iff.1 ((mem_restrictScalars _).1 (hle hy))

theorem algIndependent_comp_point_eval [Algebra AlgebraicNumbers3 ℂ] (k : CountingPrerequisites) {K : Ground2} {A : AbelianVariety2 K} {g : ℕ}
    {x : Fin g → A.functionField2} (hx : IsFiniteTranscendenceBasis2 K x) {P : A.points2 (base_proof K)} {χ : A.functionField2 →+* ℂ}
    (hP : RepresentsGenericPoint P χ) : AlgebraicIndependent AlgebraicNumbers3 (χ ∘ x) := by
  have hc : χ.comp (algebraMap K A.functionField2) = base_proof K := ((k.model_metric_properties K ℂ A (base_proof K)).2.1 P χ hP).1
  let χ' : A.functionField2 →ₐ[K] ℂ := { χ with commutes' := fun c => RingHom.congr_fun hc c }
  have h1 : AlgebraicIndependent K (χ' ∘ x) := hx.1.map' χ'.toRingHom.injective
  exact h1.extendScalars AlgebraicNumbers3

end PointTranscendence

public theorem determinant_eq_or_neg : CountingPrerequisites → DerivationExtension2 → ExchangeData → SumPointCompatibility := by
  intro k hk hex _ K _ A g φ x R I _ _ t P χ hx hxSpec hind hP
  classical
  have key : ∀ s : Finset R, ∃ ζ : A.functionField2 →+* ℂ, RepresentsGenericPoint (P none + ∑ r ∈ s, P (some r)) ζ ∧
      (∀ y, IsAlgebraicOver (fun p : {p : Option R × I // p.1 = none ∨ ∃ r ∈ s, p.1 = some r} => t p.1.1 p.1.2)
        (ζ y)) ∧ ∀ D : Fin g → Derivation AlgebraicNumbers3 ℂ ℂ, (∀ k, ∀ r ∈ s, ∀ i, D k (t (some r) i) = 0) →
          value2 φ x ζ D = value2 φ x (χ none) D ∨ value2 φ x ζ D = -value2 φ x (χ none) D := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨χ none, by simpa using (hP none).1, fun y => ?_, fun D _ => Or.inl rfl⟩
      refine PointTranscendence.isAlgebraic_mono2 ?_ ((hP none).2 y)
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨(none, i), Or.inl rfl⟩, rfl⟩
    | insert r₀ s hr₀ ih =>
      obtain ⟨ζ, hRatioEq2, hCoord6, hKey12⟩ := ih
      have hB : ∀ y ∈ adjoin AlgebraicNumbers3 (Set.range (χ (some r₀))), IsAlgebraicOver (t (some r₀)) y := fun y hy =>
        PointTranscendence.isAlgebraic_of_mem_adjoin3 (by rintro _ ⟨z, rfl⟩; exact (hP (some r₀)).2 z) hy
      have hinj : Function.Injective (Sum.elim (fun i : I => (some r₀, i))
          (fun p : {p : Option R × I // p.1 = none ∨ ∃ r ∈ s, p.1 = some r} => p.1)) := by
        have hout : ∀ i : I, ¬((some r₀, i).1 = none ∨ ∃ r ∈ s, (some r₀, i).1 = some r) := by
          rintro i (hq | ⟨r, hr, hq⟩)
          · simp at hq
          · simp only [Option.some.injEq] at hq
            subst hq
            exact hr₀ hr
        rintro (i | ⟨p, hp⟩) (j | ⟨q, hq⟩) h
        · simp only [Sum.elim_inl, Prod.mk.injEq, true_and] at h
          rw [h]
        · simp only [Sum.elim_inl, Sum.elim_inr] at h
          subst h
          exact absurd hq (hout i)
        · simp only [Sum.elim_inl, Sum.elim_inr] at h
          subst h
          exact absurd hp (hout j)
        · simp only [Sum.elim_inr] at h
          subst h
          rfl
      have hsum : AlgebraicIndependent AlgebraicNumbers3 (Sum.elim (t (some r₀))
          (fun p : {p : Option R × I // p.1 = none ∨ ∃ r ∈ s, p.1 = some r} => t p.1.1 p.1.2)) := by
        convert hind.comp _ hinj using 1
        funext z
        cases z <;> rfl
      have hAlgIndep : AlgebraicIndependent (adjoin AlgebraicNumbers3 (Set.range (χ (some r₀)))) (ζ ∘ x) :=
        (hex I _ (t (some r₀)) _ _ hsum).1 hB (Fin g) (ζ ∘ x)
          (PointTranscendence.algIndependent_comp_point_eval k hx hRatioEq2) fun j => hCoord6 (x j)
      obtain ⟨ζ', hZetaMem6, hZetaAdj, hZetaEq4⟩ := hxSpec.2 _ _ ζ (χ (some r₀)) (adjoin AlgebraicNumbers3 (Set.range (χ (some r₀)))) hRatioEq2 (hP (some r₀)).1
        (fun y => subset_adjoin _ _ ⟨y, rfl⟩) hAlgIndep
      refine ⟨ζ', ?_, fun y => ?_, fun D hD => ?_⟩
      · rw [Finset.sum_insert hr₀]
        convert hZetaMem6 using 1
        abel
      · refine PointTranscendence.isAlgebraic_of_mem_adjoin3 ?_ (hZetaAdj y)
        rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
        · refine PointTranscendence.isAlgebraic_mono2 ?_ (hCoord6 z)
          rintro _ ⟨⟨p, hp⟩, rfl⟩
          exact ⟨⟨p, hp.imp id fun ⟨r, hr, h⟩ => ⟨r, Finset.mem_insert_of_mem hr, h⟩⟩, rfl⟩
        · refine PointTranscendence.isAlgebraic_mono2 ?_ ((hP (some r₀)).2 z)
          rintro _ ⟨i, rfl⟩
          exact ⟨⟨(some r₀, i), Or.inr ⟨r₀, Finset.mem_insert_self _ _, rfl⟩⟩, rfl⟩
      · have h1 : ∀ k y, D k (χ (some r₀) y) = 0 := fun k y =>
          ((hk I (t (some r₀))).2 (D k) _ ((hP (some r₀)).2 y)).1 (hD k r₀ (Finset.mem_insert_self _ _))
        rcases hZetaEq4 D h1 with h | h <;>
          rcases hKey12 D (fun k r hr i => hD k r (Finset.mem_insert_of_mem hr) i) with h' | h' <;>
          simp [h, h']
  obtain ⟨ζ, hRatioEq2, -, hKey12⟩ := key Finset.univ
  exact ⟨ζ, by rwa [Fintype.sum_option], fun D hD => hKey12 D fun k r _ i => hD k r i⟩

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
