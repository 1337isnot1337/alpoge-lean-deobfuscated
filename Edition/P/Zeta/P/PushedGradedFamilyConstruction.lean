/- Reading edition
Defines shifted additions, prefix restrictions and the pushed, table-based and scaled
partition graded families, verifying equivariance, zero mean and fixedness for each
construction.
-/

module

public import P.Zeta.N.NodeFilterFamilies
public import P.Zeta.A.ActionCloseness
import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.Auxiliary.J.JointMeasureTranslationAndIndicators
import P.ZeroEstimates.C.CenteredFiltrationsAndAdjustedCostBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

variable {w : ZeroEstimates.Setup2}

section EncodesPermutation

variable {σ : Type}

def lift {q : σ → ℕ} (Z : ∀ α, ZMod (q α)) : σ → ℤ := fun α => ((Z α).val : ℤ)

def addLift {q : σ → ℕ} (A : ∀ α, ZMod (q α)) (x : σ → ℤ) : ∀ α, ZMod (q α) :=
  fun α => A α + ((x α : ℤ) : ZMod (q α))

variable {Φ : Type} {r : ℕ}

def transformRows (v : IntegralProjectivePoint) (x : Φ × Fin (r + 1) → ℤ) : Φ × Fin (r + 1) → ℤ :=
  fun p => rowTransform v (fun l => x (p.1, l)) p.2

def prefixRestrict {q : Φ × Fin (r + 1) → ℕ} (i : ℕ) (A : ∀ α, ZMod (q α)) :
    ∀ p : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i}, ZMod (q (p.1, p.2.1)) :=
  fun p => A (p.1, p.2.1)

def prefixRestrictInt (i : ℕ) (x : Φ × Fin (r + 1) → ℤ) : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} → ℤ :=
  fun p => x (p.1, p.2.1)

end EncodesPermutation

section Entry

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

def pushedEval (v : IntegralProjectivePoint) (ρ₀ : ℝ≥0) (Y : StructuralData w (∀ α, ZMod (q α)))
    (X : SampleDomain → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) : w.A.M.F :=
  Y.Y (fun o => addLift (X o).2 (transformRows v (lift (X o).1))) ⊞₂
    (coneSum (Finset.range r) (fun i => partitionValue w.A.toEquivariantModel fun o => prefixRestrict i (X o).2) ⊞₂
      ρ₀ • partitionValue w.A.toEquivariantModel fun o => (X o).2)

theorem isBalanced_addTransform (v : IntegralProjectivePoint) :
    isBalancedMap fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => addLift a.2 (transformRows v (lift a.1)) := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // addLift a.2 (transformRows v (lift a.1)) = c} ≃
      (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((transformRows v (lift d) α : ℤ) : ZMod (q α))), by
        funext α; simp only [addLift]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [addLift] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem pushedEval_eqv (v : IntegralProjectivePoint) (ρ₀ : ℝ≥0) (Y : StructuralData w (∀ α, ZMod (q α))) :
    Eqv (pushedEval (q' := q') v ρ₀ Y) := by
  intro g X hX
  have hu : Uniform2 fun o => addLift (X o).2 (transformRows v (lift (X o).1)) := hX.comp (isBalanced_addTransform v)
  have hL : ∀ i, Loc fun o => prefixRestrict i (X o).2 := fun i => hX.1.comp fun x => prefixRestrict i x.2
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  have hB : g • coneSum (Finset.range r) (fun i => partitionValue w.A.toEquivariantModel fun o => prefixRestrict i (X o).2) =
      coneSum (Finset.range r) (fun i => partitionValue w.A.toEquivariantModel fun o => prefixRestrict i (rename2 g X o).2) := by
    rw [smul_finset_box_sum]
    exact finsetBoxSum_congr fun i _ => smul_partitionElement g (hL i)
  simp only [pushedEval]
  rw [smul_box2, smul_box2, hB, smul_comm, smul_partitionElement g hL2, Y.eqv g _ hu]
  rfl

theorem pushedEval_mean_zero (v : IntegralProjectivePoint) (ρ₀ : ℝ≥0) (Y : StructuralData w (∀ α, ZMod (q α)))
    (X : SampleDomain → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hX : Uniform2 X) :
    (pushedEval v ρ₀ Y X).mean2 = 0 := by
  have hu : Uniform2 fun o => addLift (X o).2 (transformRows v (lift (X o).1)) := hX.comp (isBalanced_addTransform v)
  have hL : ∀ i, Loc fun o => prefixRestrict i (X o).2 := fun i => hX.1.comp fun x => prefixRestrict i x.2
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  simp only [pushedEval]
  rw [Filtration2.degree_box, Filtration2.degree_box, Filtration2.degree_smul, Y.mean _ hu, ZeroEstimates.firstMoment_finsetBoxSum, (polar_partitionElement hL2).mean2,
    Finset.sum_eq_zero fun i _ => (polar_partitionElement (hL i)).mean2]
  simp

theorem pushedEval_fixed (v : IntegralProjectivePoint) (ρ₀ : ℝ≥0) (Y : StructuralData w (∀ α, ZMod (q α)))
    (X : SampleDomain → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hX : Uniform2 X) :
    Invariant2 X (pushedEval v ρ₀ Y X) := by
  have hu : Uniform2 fun o => addLift (X o).2 (transformRows v (lift (X o).1)) := hX.comp (isBalanced_addTransform v)
  have hL : ∀ i, Loc fun o => prefixRestrict i (X o).2 := fun i => hX.1.comp fun x => prefixRestrict i x.2
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  have h₁ : Invariant2 X (Y.Y fun o => addLift (X o).2 (transformRows v (lift (X o).1))) :=
    (Y.fix _ hu).mono fun ω ω' h => by simp only [h]
  have h₂ : Invariant2 X (coneSum (Finset.range r) fun i => partitionValue w.A.toEquivariantModel fun o => prefixRestrict i (X o).2) := by
    intro g hg
    rw [smul_finset_box_sum]
    exact finsetBoxSum_congr fun i _ => ((partitionElement_fixedByStabilizer (hL i)).mono fun ω ω' h => by simp only [h]) g hg
  have h₃ : Invariant2 X (partitionValue w.A.toEquivariantModel fun o => (X o).2) :=
    (partitionElement_fixedByStabilizer hL2).mono fun ω ω' h => congrArg Prod.snd h
  intro g hg
  simp only [pushedEval]
  rw [smul_box2, smul_box2, smul_comm, h₁ g hg, h₂ g hg, h₃ g hg]

def pairedFamily (v : IntegralProjectivePoint) (ρ₀ : ℝ≥0) (Y : StructuralData w (∀ α, ZMod (q α))) :
    StructuralData w ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) where
  Y := pushedEval v ρ₀ Y
  eqv := pushedEval_eqv v ρ₀ Y
  mean := pushedEval_mean_zero v ρ₀ Y
  fix := pushedEval_fixed v ρ₀ Y

variable (q') in
def pushNodeFamily (v : IntegralProjectivePoint) (ρ₀ : ℝ≥0) (Y : StructuralData w (∀ α, ZMod (q α))) : StructuralData w (∀ α, ZMod (q' α)) :=
  TransferCertificate.push (pairedFamily v ρ₀ Y)

end Entry

section Bounds4

variable {Γ Φ : Type} [Fintype Γ] {m : ℕ}

def tableEval (v : IntegralProjectivePoint) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : SampleDomain → Γ) : w.A.M.F :=
  (filterFamily (w := w) m v T).Y X ⊞₂ ρ₀ • partitionValue w.A.toEquivariantModel fun o => T (X o)

theorem tableEval_eqv (v : IntegralProjectivePoint) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) :
    Eqv (tableEval (w := w) v ρ₀ T) := by
  intro g X hX
  have hL : Loc fun o => T (X o) := hX.1.comp T
  simp only [tableEval]
  rw [smul_box2, smul_comm, smul_partitionElement g hL, (filterFamily (w := w) m v T).eqv g X hX]
  rfl

theorem tableEval_mean_zero (v : IntegralProjectivePoint) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : SampleDomain → Γ) (hX : Uniform2 X) :
    (tableEval (w := w) v ρ₀ T X).mean2 = 0 := by
  have hL : Loc fun o => T (X o) := hX.1.comp T
  simp only [tableEval]
  rw [Filtration2.degree_box, Filtration2.degree_smul, (filterFamily (w := w) m v T).mean X hX, (polar_partitionElement hL).mean2, mul_zero, add_zero]

theorem tableEval_fixed (v : IntegralProjectivePoint) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : SampleDomain → Γ) (hX : Uniform2 X) :
    Invariant2 X (tableEval (w := w) v ρ₀ T X) := by
  have hL : Loc fun o => T (X o) := hX.1.comp T
  have h₁ := (filterFamily (w := w) m v T).fix X hX
  have h₂ : Invariant2 X (partitionValue w.A.toEquivariantModel fun o => T (X o)) := (partitionElement_fixedByStabilizer hL).mono fun ω ω' h => congrArg T h
  intro g hg
  simp only [tableEval]
  rw [smul_box2, smul_comm, h₁ g hg, h₂ g hg]

variable (m) in
def tableFamily (v : IntegralProjectivePoint) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) : StructuralData w Γ where
  Y := tableEval v ρ₀ T
  eqv := tableEval_eqv v ρ₀ T
  mean := tableEval_mean_zero v ρ₀ T
  fix := tableEval_fixed v ρ₀ T

def truncateTable {r : ℕ} (hm : m ≤ r) (T : Γ → Φ × Fin (r + 1) → ℤ) : Γ → Φ × Fin (m + 1) → ℤ :=
  fun γ p => T γ (p.1, Fin.castLE (Nat.succ_le_succ hm) p.2)

end Bounds4

section Auxiliary2

variable {Γ Θ : Type} [Fintype Γ]

theorem scaledPartition_eqv (c : ℝ≥0) (T : Γ → Θ) : Eqv fun X : SampleDomain → Γ => c • partitionValue w.A.toEquivariantModel fun o => T (X o) := by
  intro g X hX
  have hL : Loc fun o => T (X o) := hX.1.comp T
  rw [smul_comm, smul_partitionElement g hL]
  rfl

theorem scaledPartition_mean_zero2 (c : ℝ≥0) (T : Γ → Θ) (X : SampleDomain → Γ) (hX : Uniform2 X) :
    (c • partitionValue w.A.toEquivariantModel fun o => T (X o)).mean2 = 0 := by
  have hL : Loc fun o => T (X o) := hX.1.comp T
  rw [Filtration2.degree_smul, (polar_partitionElement hL).mean2, mul_zero]

theorem scaledPartition_fixed2 (c : ℝ≥0) (T : Γ → Θ) (X : SampleDomain → Γ) (hX : Uniform2 X) :
    Invariant2 X (c • partitionValue w.A.toEquivariantModel fun o => T (X o)) := by
  have hL : Loc fun o => T (X o) := hX.1.comp T
  have h : Invariant2 X (partitionValue w.A.toEquivariantModel fun o => T (X o)) := (partitionElement_fixedByStabilizer hL).mono fun ω ω' h => congrArg T h
  intro g hg
  rw [smul_comm, h g hg]

def scaledPartitionFamily2 (c : ℝ≥0) (T : Γ → Θ) : StructuralData w Γ where
  Y X := c • partitionValue w.A.toEquivariantModel fun o => T (X o)
  eqv := scaledPartition_eqv c T
  mean := scaledPartition_mean_zero2 c T
  fix := scaledPartition_fixed2 c T

end Auxiliary2

end ZetaTheory.GradedFlag
