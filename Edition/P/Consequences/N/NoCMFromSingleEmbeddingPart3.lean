/- Reading edition
Assuming every nonsingular curve has a compatible period pair and the fibre description of
℘, absence of complex multiplication at one complex embedding implies it at all
embeddings.
-/

module
public import P.Consequences.C.ConjugationOfPeriodLatticeInvariantsPart3
public import P.Consequences.C.ComplexEmbeddingsAreConjugatePart3
public import P.Consequences.P.PeriodLatticeUniquenessFromInvariantsPart3

@[expose] public section

namespace ArithmeticResults

theorem no_cm_of_no_cm_at_embedding (hU : CompatiblePeriodPairExists) (hF : WeierstrassPFiberDescription) {F : Type} [Field F]
    [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ)
    (h : HasOnlyIntegerLatticeEndomorphisms W σ) : NoComplexMultiplication W := by
  intro σ' L hL α hα
  obtain ⟨τ, hτ⟩ := complex_embeddings_conjugate σ' σ
  have hcomp : (τ : ℂ →+* ℂ).comp σ' = σ := RingHom.ext hτ
  have hm := conjugate_period_relation_of_fibers hU hF F W W σ' α τ hΔ hΔ ⟨L, L, hL, hL, hα⟩
  rw [hcomp] at hm
  obtain ⟨L₁, L₂, h₁, h₂, hmul⟩ := hm
  have hLatticeEq : L₂.lattice = L₁.lattice :=
    lattice_eq_of_invariants_eq (h₂.1.trans h₁.1.symm) (h₂.2.trans h₁.2.symm)
  obtain ⟨n, hn⟩ := h L₁ h₁ (τ α) fun ω hω => hLatticeEq ▸ hmul ω hω
  refine ⟨n, ?_⟩
  have := congrArg τ.symm hn
  simpa using this

end ArithmeticResults
