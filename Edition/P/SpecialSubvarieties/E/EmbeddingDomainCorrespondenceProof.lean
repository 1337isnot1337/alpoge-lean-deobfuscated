/- Reading edition
Proves a correspondence between Lie subalgebras and their associated period domains under
a rational conjugation, given a positivity input, by comparing spans of rational matrices.
-/

import P.SpecialSubvarieties.T.ThetaReductionSubstatements

set_option autoImplicit false
noncomputable section
namespace Siegel4.embeddingDomainCorrespondence
open Matrix Siegel2
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem hermitianDomain2 (l1 : coefficientNorm2) : Siegel4.embeddingDomainCorrespondence := by
  intro g 𝔥 G _ a j w D γ 𝔨 le
  obtain ⟨φ, ψ, h1, h2⟩ := D.rat γ
  have mp : ∀ U V : Set (MatrixFamily g ℚ), U ⊆ 𝔥 → (∀ B, B ∈ V ↔ ∃ A : 𝔥, A.1 ∈ U ∧ (φ A).1 = B) →
      (realSpan2 U).map ψ = realSpan2 V := fun U V s h => by
    rw [realSpan2, realSpan2, Submodule.map_span]; congr 1; ext Y
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      exact ⟨_, (h _).2 ⟨⟨A, s hA⟩, hA, rfl⟩, (h1 ⟨A, s hA⟩).symm⟩
    · rintro ⟨B, hB, rfl⟩
      obtain ⟨A, hA, rfl⟩ := (h B).1 hB
      exact ⟨_, ⟨A, hA, rfl⟩, h1 A⟩
  have mono : ∀ 𝔩 : Lie g, 𝔩 ≤ 𝔥 → realSpan2 (𝔩 : Set (MatrixFamily g ℚ)) ≤ realSpan2 𝔥 := fun 𝔩 h =>
    Submodule.span_mono (Set.image_mono h)
  let mappedLie : Lie g := ((𝔨.comap 𝔥.incl).map φ.toLieHom).map 𝔥.incl
  have le' : mappedLie ≤ 𝔥 := by rintro _ ⟨A, -, rfl⟩; exact A.2
  have m1 := mp 𝔨 mappedLie le fun B => ⟨by rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩; exact ⟨A, hA, rfl⟩,
    by rintro ⟨A, hA, rfl⟩; exact ⟨_, ⟨A, hA, rfl⟩, rfl⟩⟩
  have hEquivTransfer := mp 𝔥 𝔥 subset_rfl fun B => ⟨fun h => ⟨φ.symm ⟨B, h⟩, (φ.symm ⟨B, h⟩).2, by simp⟩,
    by rintro ⟨A, -, rfl⟩; exact (φ A).2⟩
  have inj : Function.Injective (ψ.restrict (p := realSpan2 𝔥) (q := realSpan2 𝔥) fun Y h => hEquivTransfer.le ⟨Y, h, rfl⟩) :=
    LinearMap.injective_iff_surjective.2 fun Y => by
      obtain ⟨Z, hDataZ, e⟩ := hEquivTransfer.ge Y.2
      exact ⟨⟨Z, hDataZ⟩, Subtype.ext e⟩
  refine ⟨mappedLie, le', Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨τ, ⟨hτ, Y, hY, c⟩, rfl⟩
    have m : τ ∈ domain2 𝔥 := ⟨hτ, Y, mono _ le hY, c⟩
    exact ⟨((D.mul τ m).2 γ).1.1, ψ Y, m1.le ⟨Y, hY, rfl⟩, h2 τ m Y c⟩
  · rintro τ ⟨hτ, Y, hY, c⟩
    obtain ⟨e1, e2⟩ := D.mul τ ⟨hτ, Y, mono _ le' hY, c⟩
    obtain ⟨m, hActionMulInv⟩ := e2 γ⁻¹
    have e : a γ (a γ⁻¹ τ) = τ := by rw [← (hActionMulInv γ).1, mul_inv_cancel, e1]
    obtain ⟨Z, hDataZ, rfl⟩ := m1.ge hY
    obtain ⟨Z', hZ', c'⟩ := m.2
    have c2 := h2 _ m Z' c'
    rw [e] at c2
    have u := ((l1 g).1 τ hτ).2.2.2.2
    have : (⟨Z', hZ'⟩ : realSpan2 (𝔥 : Set (MatrixFamily g ℚ))) = ⟨Z, mono _ le hDataZ⟩ :=
      inj (Subtype.ext (((u _).1 c2).trans ((u _).1 c).symm))
    obtain rfl : Z' = Z := congrArg Subtype.val this
    exact ⟨_, ⟨m.1, Z', hDataZ, c'⟩, e⟩

end Siegel4.embeddingDomainCorrespondence
