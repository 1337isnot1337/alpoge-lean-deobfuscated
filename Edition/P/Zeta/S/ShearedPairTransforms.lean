/- Reading edition
Defines the shear transform of residue pairs by integer tables and its base-point map. It
proves additivity, bijectivity and invariance, then shows the shear relates a family
pullback exactly to itself.
-/

module

public import P.Zeta.P.PushedGradedFamilyConstruction
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.C.ChainedFilterApproximation
public import P.Zeta.A.ActionShiftDistanceBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag.ShearedPairTransforms

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate ZetaTheory.GradedFlag ZetaTheory.BlockIndex3.ChainApproximation

variable {w : ZeroEstimates.Setup2}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

omit [Fintype Φ] [DecidableEq Φ] in
theorem frame_add (v : IntegralProjectivePoint) (x y : Φ × Fin (r + 1) → ℤ) :
    transformRows v (x + y) = transformRows v x + transformRows v y := by
  funext p
  cases v with
  | none => rfl
  | some s =>
    change (pascalShiftMatrix r s).mulVec ((fun l => x (p.1, l)) + fun l => y (p.1, l)) p.2 = _
    rw [Matrix.mulVec_add]
    rfl

def shearPair (v : IntegralProjectivePoint) (T : Γ → Φ × Fin (r + 1) → ℤ) (p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)))
    (γ : Γ) : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) :=
  (addLift p.1 (T γ), addLift p.2 (transformRows v (lift p.1) - transformRows v (lift (addLift p.1 (T γ)))))

omit [DecidableEq Φ] [Fintype Γ] in
theorem shearPair_bijective (v : IntegralProjectivePoint) (T : Γ → Φ × Fin (r + 1) → ℤ) (γ : Γ) :
    Function.Bijective fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => shearPair v T p γ := by
  rw [← Finite.injective_iff_bijective]
  rintro ⟨Z₁, A₁⟩ ⟨Z₂, A₂⟩ h
  simp only [shearPair, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hZOneEqZTwo : Z₁ = Z₂ := by
    funext α
    have := congrFun h1 α
    simpa [addLift] using this
  subst hZOneEqZTwo
  refine Prod.ext rfl ?_
  funext α
  have := congrFun h2 α
  simpa [addLift] using this

def base_proof (v : IntegralProjectivePoint) (p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) : ∀ α, ZMod (q α) :=
  addLift p.2 (transformRows v (lift p.1))

omit [Fintype Φ] [DecidableEq Φ] [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [Fintype Γ] in
theorem basePoint_shearPair_eq (v : IntegralProjectivePoint) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (γ : Γ) : base_proof v (shearPair v T p γ) = base_proof v p := by
  funext α
  simp only [base_proof, shearPair, addLift, Pi.sub_apply]
  push_cast
  ring

def baseShearEquiv (v : IntegralProjectivePoint) :
    ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) ≃ ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) where
  toFun p := (p.1, addLift p.2 (transformRows v (lift p.1)))
  invFun p := (p.1, addLift p.2 (-transformRows v (lift p.1)))
  left_inv p := by
    refine Prod.ext rfl ?_
    funext α
    simp [addLift]
  right_inv p := by
    refine Prod.ext rfl ?_
    funext α
    simp [addLift]

theorem uniform_basePoint (v : IntegralProjectivePoint) (X : SampleDomain → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hX : Uniform2 X) :
    Uniform2 fun o => base_proof v (X o) :=
  nondegenerate_comp_balanced TransferCertificate.snd_isBalanced _ (nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv (baseShearEquiv v)) X hX)

def basePullback2 (v : IntegralProjectivePoint) (Y : StructuralData w (∀ α, ZMod (q α))) : StructuralData w ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) :=
  Y.comap2 (base_proof v) (uniform_basePoint v)

theorem shearPair_le_basePullback (v : IntegralProjectivePoint) (T : Γ → Φ × Fin (r + 1) → ℤ) (Y : StructuralData w (∀ α, ZMod (q α))) :
    Le (shearPair v T) (basePullback2 (q' := q') v Y) (topPath : StructuralData w Γ) 0 := by
  refine ⟨shearPair_bijective v T, fun A X _ => ?_⟩
  have e : (fun o => base_proof v (shearPair v T (A o) (X o))) = fun o => base_proof v (A o) :=
    funext fun o => basePoint_shearPair_eq v T (A o) (X o)
  change dist (Y.Y (fun o => base_proof v (A o)) ⊞₂ _) (Y.Y (fun o => base_proof v (shearPair v T (A o) (X o))) ⊞₂ _) ≤ 0
  rw [e, dist_self]

def transformedCarry (v : IntegralProjectivePoint) (T : Γ → Φ × Fin (r + 1) → ℤ) (p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (γ : Γ) :
    Φ × Fin (r + 1) → ℤ :=
  transformRows v (lift p.1) - transformRows v (lift (addLift p.1 (T γ))) + transformRows v (T γ)

end ZetaTheory.GradedFlag.ShearedPairTransforms
