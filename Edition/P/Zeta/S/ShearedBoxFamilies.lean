/- Reading edition
Proves the shift and add map on boxes is balanced. Defines the sheared family, its
graded component over a second box, one scale gap predicate, self energy and weight
sums, an interlacing profile condition, and the lower index, sheared upper coordinates,
and lower restriction of box variables.
-/

module
public import P.Zeta.P.PairedResidueBoxShears
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.G.GradedFamilyProjection
public import P.Zeta.P.ProfileFramesAndLiftedInputs
public import P.ZeroEstimates.W.WeightPairingNormEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility

variable {w : ZeroEstimates.Setup2} {Pl Rest σ : Type} [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)

theorem shiftAdd_isBalanced {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] :
    isBalancedMap fun V : Box Q × Box N => liftAdd V.1 V.2 := by
  intro c
  let f : {V : Box Q × Box N // liftAdd V.1 V.2 = c} ≃ Box N :=
    { toFun := fun V => V.1.2
      invFun := fun d => ⟨(fun α => c α - ((d α).val : ZMod (Q α)), d), by
        funext α; simp [liftAdd]⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, h⟩
        subst h
        apply Subtype.ext
        refine Prod.ext ?_ rfl
        funext α
        simp [liftAdd]
      right_inv := fun d => rfl }
  rw [Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

def shearedFamily {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, StructuralData w (ZMod (Q α))) (u : ℤ) : StructuralData w (Box Q) :=
  TransferCertificate.comap2 (e.shearMatrix u) (e.shear_matrix_balanced u) (StructuralData.stack J)

def gradedComponent {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, StructuralData w (ZMod (Q α))) (u : ℤ) (N : σ → ℕ)
    [∀ α, NeZero (N α)] : StructuralData w (Box N) :=
  StructuralData.proj (TransferCertificate.reweight 1 Prod.fst (TransferCertificate.comap2 (fun V : Box Q × Box N => liftAdd V.1 V.2) shiftAdd_isBalanced
    (shearedFamily e J u)))

def scaleGap (N : σ → ℕ) (H J : ℝ) : Prop := ∀ π, H * J * N (e.lo π) ≤ N (e.up π)

def totalSelfEnergy (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ α, crossEnergy n (st α) (st α)

def levelMassDrop [Fintype Pl] (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ π, (totalProfileMass n (st (e.up π)) - totalProfileMass n (st (e.lo π)))

def upperTotalWeight [Fintype Pl] (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ π, totalWeight5 n (st (e.up π))

def lowerTotalWeight [Fintype Pl] [Fintype Rest] (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ π, totalWeight5 n (st (e.lo π)) + ∑ i, totalWeight5 n (st (e (Sum.inr i)))

def isInterlacedProfile (st : σ → ℕ → ℝ → ℝ≥0) : Prop :=
  ∀ π m μ, st (e.lo π) m μ ≤ st (e.up π) m μ ∧ st (e.up π) (m + 1) μ ≤ st (e.lo π) m μ ∧
    st (e.up π) m μ ≤ 1 ∧ (st (e.up π) m μ = st (e.lo π) m μ ∨ 1 / 2 ≤ (st (e.up π) m μ : ℝ) - st (e.lo π) m μ)

def lowerIndex : Pl ⊕ Rest → σ := Sum.elim e.lo fun i => e (Sum.inr i)

def shearedUpper {N : σ → ℕ} (v : ℤ) (Z : SampleDomain → Box N) : SampleDomain → ∀ π, ZMod (N (e.up π)) :=
  fun o π => e.shearMatrix v (Z o) (e.up π)

def restrictLower {N : σ → ℕ} (Z : SampleDomain → Box N) : SampleDomain → ∀ x, ZMod (N (lowerIndex e x)) := fun o x => Z o (lowerIndex e x)

end ZetaTheory.IsAdmissibleZeta
