/- Reading edition
Defines a shear equivalence on paired coordinate functions and shows box sums of cone
elements or layers absorb a dominated shift when the larger profile pointwise exceeds the
smaller one.
-/

module
public import P.Zeta.W.WeightTableLayerDefinitions
public import P.Zeta.T.TriangularChangeOfDigitCoordinates
public import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.LayerDecomposition.MonomialConstruction2

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.GridApproximation ZetaTheory.LayerDecomposition

section Equivs

variable {R : Type*} [AddCommGroup R] {σ : Type*} [DecidableEq σ]

def shearSumEquiv (s : Finset σ) : (σ → R) × (σ → R) ≃ (σ ⊕ σ → R) where
  toFun q := Sum.elim (fun α => q.1 α + if α ∈ s then q.2 α else 0) q.2
  invFun f := (fun α => f (Sum.inl α) - if α ∈ s then f (Sum.inr α) else 0, fun α => f (Sum.inr α))
  left_inv q := by
    ext α <;> simp
  right_inv f := by
    ext (α | α) <;> simp

end Equivs

def binomialMatrixEquiv {R : Type*} [CommRing R] (r : ℕ) (s : R) : (Fin (r + 1) → R) ≃ (Fin (r + 1) → R) where
  toFun x := binomialMatrix s x
  invFun x := binomialMatrix (-s) x
  left_inv x := by
    simp only [binomialMatrix, Matrix.mulVec_mulVec, pascalShiftMatrix_mul, neg_add_cancel, pascalShiftMatrix_zero, Matrix.one_mulVec]
  right_inv x := by
    simp only [binomialMatrix, Matrix.mulVec_mulVec, pascalShiftMatrix_mul, add_neg_cancel, pascalShiftMatrix_zero, Matrix.one_mulVec]

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ}
  {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}

section Auxiliary36

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem cone_box_shift_absorb {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, ZeroEstimates.IsDecreasingProfile n (A α))
    (hB : ∀ α, ZeroEstimates.IsDecreasingProfile n (B α)) (hle : ∀ α j, ∀ μ ∈ admissibleWindow p, A α j μ ≤ B α j μ)
    {X Y : SampleDomain → σ → ZMod (p ^ n)} (hXY : Uniform2 fun ω => (X ω, Y ω)) :
    ZeroEstimates.Cone.coneSum2 S n A X ⊞₂ ZeroEstimates.Cone.coneSum2 S n B Y =
      ZeroEstimates.Cone.coneSum2 S n A (fun ω => X ω + Y ω) ⊞₂ ZeroEstimates.Cone.coneSum2 S n B Y := by
  have hC : ∀ α, ZeroEstimates.IsDecreasingProfile n (Sum.elim A B α) := fun α => by
    cases α with
    | inl α => exact hA α
    | inr α => exact hB α
  have hU : ∀ s : Finset σ, Uniform2 fun ω => shearSumEquiv s (X ω, Y ω) := fun s =>
    hXY.comp (uniform_fibers_equiv (shearSumEquiv s))
  have key : ∀ s : Finset σ,
      ZeroEstimates.Cone.coneSum2 S n (Sum.elim A B) (fun ω => shearSumEquiv s (X ω, Y ω)) =
        ZeroEstimates.Cone.coneSum2 S n (Sum.elim A B) (fun ω => shearSumEquiv ∅ (X ω, Y ω)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s has_transfer ih =>
      rw [← ih]
      have hConeApply := ZeroEstimates.Cone.cone_update_eq S hC (α := Sum.inl a) (γ := Sum.inr a) Sum.inl_ne_inr 0
        (fun j μ hμ => by simpa using hle a j μ hμ) 1 1 (hU s)
      rw [← hConeApply]
      congr 1
      funext ω
      ext (b | b)
      · by_cases hb : b = a
        · subst hb
          simp [shearSumEquiv, has_transfer]
        · simp [shearSumEquiv, Function.update_apply, hb]
      · simp [shearSumEquiv, Function.update_apply]
  have e0 := ZeroEstimates.Cone.cone_sum_sum_type_split S hC (hU ∅)
  have e1 := ZeroEstimates.Cone.cone_sum_sum_type_split S hC (hU Finset.univ)
  have hLeftEq : (fun ω α => shearSumEquiv (∅ : Finset σ) (X ω, Y ω) (Sum.inl α)) = X := by
    funext ω α
    simp [shearSumEquiv]
  have f1 : (fun ω α => shearSumEquiv (Finset.univ : Finset σ) (X ω, Y ω) (Sum.inl α)) =
      fun ω => X ω + Y ω := by
    funext ω α
    simp [shearSumEquiv]
  rw [hLeftEq] at e0
  rw [f1] at e1
  rw [key] at e1
  exact e0.symm.trans e1

end Auxiliary36

theorem layer_box_shift_absorb {t m : ProfileFamily r} (ht : IsDecreasingTable n t) (hm : IsDecreasingTable n m)
    (hle : ∀ i j, ∀ μ ∈ admissibleWindow p, t i j μ ≤ m i j μ) {Z₁ : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}
    (hZAux5 : Uniform2 fun ω => (Z ω, Z₁ ω)) (u : IntegralProjectivePoint) :
    nodeShellPoint S n t Z u ⊞₂ nodeShellPoint S n m Z₁ u = nodeShellPoint S n t (fun ω => Z ω + Z₁ ω) u ⊞₂ nodeShellPoint S n m Z₁ u := by
  cases u with
  | none =>
    simp only [nodeShellPoint, infinityShellPoint]
    exact cone_box_shift_absorb S (A := t ∘ Fin.rev) (B := m ∘ Fin.rev) (fun i => ht (Fin.rev i))
      (fun i => hm (Fin.rev i)) (fun i j μ hμ => hle (Fin.rev i) j μ hμ) hZAux5
  | some v =>
    have hT : Uniform2 fun ω => (binomialMatrix (v : ZMod (p ^ n)) (Z ω), binomialMatrix (v : ZMod (p ^ n)) (Z₁ ω)) :=
      hZAux5.comp (uniform_fibers_equiv ((binomialMatrixEquiv r (v : ZMod (p ^ n))).prodCongr (binomialMatrixEquiv r (v : ZMod (p ^ n)))))
    have hShiftEq : (fun ω => binomialMatrix (v : ZMod (p ^ n)) (Z ω + Z₁ ω)) =
        fun ω => binomialMatrix (v : ZMod (p ^ n)) (Z ω) + binomialMatrix (v : ZMod (p ^ n)) (Z₁ ω) :=
      funext fun ω => Matrix.mulVec_add _ _ _
    simp only [nodeShellPoint, finiteShellPoint]
    rw [hShiftEq]
    exact cone_box_shift_absorb S ht hm hle hT

end ZetaTheory.LayerDecomposition.MonomialConstruction2
