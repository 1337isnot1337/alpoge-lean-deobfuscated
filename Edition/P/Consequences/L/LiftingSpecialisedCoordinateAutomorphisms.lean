/- Reading edition
Uses bounded polynomial relations to lift an automorphism matching two specialised
coordinate families to an automorphism matching the original families in an algebraically
closed field.
-/

module
public import P.Consequences.B.BoundedSpecializationAndFrameMonotonicity
public import P.Consequences.A.AutomorphismsFromPolynomialRelations

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.FramePeriodReduction
open MvPolynomial ArithmeticCore.V.Vojta

private theorem specialises_of_mapped_specialisation {G : ℕ → ℕ} (hG : Good G) (hSpecialisation2 : BoundedRelationsGiveSpecialisation G) {E Ω₁ ι κ : Type} [Field E]
    [Field Ω₁] [CharZero Ω₁] [Algebra E Ω₁] [Fintype κ] (W : ι → Ω₁) (T' : Finset ι)
    (hind : AlgebraicIndependent ℚ fun t : T' => W t) (m : ℕ) (hsize : ∀ i, AlgOfSize2 m (fun t : T' => W t) (W i))
    (hcard : Fintype.card T' ≤ m) (hκ : Fintype.card κ ≤ m) (basePoint42 : ι → E) (hspec : SpecializesPolynomialRelations E W basePoint42)
    (hrel : ∀ h : MvPolynomial ι ℤ, Bounded2 (G^[50] m) h → aeval basePoint42 h = 0 → aeval W h = 0)
    (σ : E →+* E) (a b : κ → ι) (hab : ∀ j, basePoint42 (b j) = σ (basePoint42 (a j))) : Specialises2 (W ∘ a) (W ∘ b) := by
  let B : IndependentParameterField := { K := Ω₁, τ := T', y := fun t => W t, indep := hind }
  refine hSpecialisation2 B m κ (W ∘ a) ⟨hcard, hκ, fun j => hsize (a j)⟩ Ω₁ (W ∘ b) fun h hb h0 => ?_
  have h1 : aeval (basePoint42 ∘ a) h = 0 := by
    have e1 : aeval W (MvPolynomial.map (algebraMap ℤ E) (rename a h)) = aeval (W ∘ a) h := by
      rw [aeval_map_algebraMap, aeval_rename]
    have e2 : aeval basePoint42 (MvPolynomial.map (algebraMap ℤ E) (rename a h)) = aeval (basePoint42 ∘ a) h := by
      rw [aeval_map_algebraMap, aeval_rename]
    rw [← e2]
    exact hspec _ (by rw [e1, h0])
  have h2 : aeval (basePoint42 ∘ b) h = 0 := by
    have e : (basePoint42 ∘ b) = fun j => σ.toIntAlgHom ((basePoint42 ∘ a) j) := funext fun j => hab j
    rw [e, ← MvPolynomial.comp_aeval_apply]
    simp [h1]
  have h3 := hrel (rename b h) ((hb.mono (hG.iterate_growth_le_tower (by norm_num : 1 ≤ 50) le_rfl)).rename b)
    (by rw [aeval_rename]; exact h2)
  rwa [aeval_rename] at h3

theorem exists_shift_weighted_dist_le {G : ℕ → ℕ} (hG : Good G) (hSpecialisation2 : BoundedRelationsGiveSpecialisation G) {E Ω₁ ι κ : Type} [Field E]
    [Field Ω₁] [IsAlgClosed Ω₁] [CharZero Ω₁] [Algebra E Ω₁] [Fintype κ] (W : ι → Ω₁) (T' : Finset ι)
    (hind : AlgebraicIndependent ℚ fun t : T' => W t) (m : ℕ) (hsize : ∀ i, AlgOfSize2 m (fun t : T' => W t) (W i))
    (hcard : Fintype.card T' ≤ m) (hκ : Fintype.card κ ≤ m) (basePoint42 : ι → E) (hspec : SpecializesPolynomialRelations E W basePoint42)
    (hrel : ∀ h : MvPolynomial ι ℤ, Bounded2 (G^[50] m) h → aeval basePoint42 h = 0 → aeval W h = 0)
    (σ : E ≃+* E) (a b : κ → ι) (hab : ∀ j, basePoint42 (b j) = σ (basePoint42 (a j))) :
    ∃ s : Ω₁ ≃+* Ω₁, ∀ j, s (W (a j)) = W (b j) :=
  exists_aut_of_mutual_specialisation (W ∘ a) (W ∘ b)
    (specialises_of_mapped_specialisation hG hSpecialisation2 W T' hind m hsize hcard hκ basePoint42 hspec hrel σ a b hab)
    (specialises_of_mapped_specialisation hG hSpecialisation2 W T' hind m hsize hcard hκ basePoint42 hspec hrel σ.symm.toRingHom b a fun j => by
      rw [hab j]; simp)

end ArithmeticResults.LogCotangent2.FramePeriodReduction
