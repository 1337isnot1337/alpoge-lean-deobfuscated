/- Reading edition
Shows how reweighting preserves an action bound and defines coordinate translations
together with forward and reverse carries for scaled boxes.
-/

module

public import P.Zeta.B.BalancedProjectionsAndPrimeTests
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.A.ActionComparisonCalculus

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

section Gen
variable {w : ZeroEstimates.Setup2} {Γ Δ Θ targetType : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] [Fintype targetType]

theorem le_reweight_right {act : Γ → Δ → Γ} {ξ : StructuralData w Γ} {y : StructuralData w Δ} {δ : ℝ} (h : Le act ξ y δ) (ρ : ℝ≥0)
    (φ : Δ → Θ) : Le act ξ (reweight ρ φ y) δ := by
  have h1 := le_add_right2 h (reweight ρ φ (topPath : StructuralData w Δ))
  have hn : ControlledApprox (add y (reweight ρ φ (topPath : StructuralData w Δ))) (reweight ρ φ y) 0 := by
    intro X _
    simp [add, reweight, topPath, StructuralData.addFamily, zero_box]
  simpa using le_of_close_right h1 hn

theorem le_reweight_of_equivariant {act : Γ → Δ → Γ} {ξ : StructuralData w Γ} {y : StructuralData w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hact : ∀ d, Function.Bijective fun a => act a d) (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Δ → targetType)
    (b : targetType → Θ → Θ) (hb : ∀ e, Function.Injective (b e)) (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) :
    Le act (reweight ρ φ ξ) (reweight ρ ψ y) δ := by
  have h1 := add_le_two_pow h (le_reweight_zero (w := w) hact ρ φ ψ b hb hφ)
  have hn : ControlledApprox (add ξ (reweight ρ φ (topPath : StructuralData w Γ))) (reweight ρ φ ξ) 0 := by
    intro X _
    simp [add, reweight, topPath, StructuralData.addFamily, zero_box]
  have hn' : ControlledApprox (add y (reweight ρ ψ (topPath : StructuralData w Δ))) (reweight ρ ψ y) 0 := by
    intro X _
    simp [add, reweight, topPath, StructuralData.addFamily, zero_box]
  simpa using le_of_close_right (le_of_close_left h1 hn) hn'

end Gen

section RestSplitting
variable {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : PairDecomposition Pl Rest σ)

def translateSlot {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) (b : Box Q') : Box Q' := fun α =>
  match e.symm α with
  | Sum.inl (π, j) => if j = i then b α + ((c π : ℤ) : ZMod (Q' α)) else b α
  | Sum.inr _ => b α

def forwardCarry {Q' q' : σ → ℕ} (a : ℕ) (b : Box Q') (d : Box q') (π : Pl) : ℤ :=
  (((b (e.up π)).val % a + (d (e.up π)).val % a) / a : ℕ)

def reverseCarry {Q' q' : σ → ℕ} (a : ℕ) (b : Box Q') (d : Box q') (π : Pl) : ℤ :=
  ((((b (e.up π)).val : ℤ) - ((d (e.up π)).val : ℤ)) % (a : ℤ) + (((d (e.up π)).val % a : ℕ) : ℤ)) / (a : ℤ)

end RestSplitting

end ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer
