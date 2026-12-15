/- Reading edition
Splits indexed residue coordinates into chosen and unchosen channels, builds an
equivalence with triple products, and recovers mutually nondegenerate component variables
matching a lifted combination.
-/

module
public import P.Zeta.P.ProfileFramesAndLiftedInputs
public import P.Zeta.G.GradedFamilyConstructions
import P.ZeroEstimates.I.IndependentBoxSumIdentities
import P.ZeroEstimates.B.BalancedMapsAndIndependence
import P.Zeta.C.CRTSplittingAndIndependence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ResidueAssembly

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' degreeVec : σ → ℕ)

abbrev SelectedCoordinatePairs : Type := ∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q k.1.1) × ZMod (degreeVec k.1.1)

abbrev IsFiberStable : Type :=
  (∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q' k.1.1)) × (∀ k : {k : σ × Fin N // k.1 ∉ ch}, ZMod (q k.1.1))

def assembleCoordinates (p : SelectedCoordinatePairs N ch q degreeVec × IsFiberStable N ch q q') : ∀ k : σ × Fin N, ZMod (q k.1) := fun k =>
  if h : k.1 ∈ ch then
    (p.1 ⟨k, h⟩).1 + (((p.1 ⟨k, h⟩).2.val : ℕ) : ZMod (q k.1)) + ((degreeVec k.1 * (p.2.1 ⟨k, h⟩).val : ℕ) : ZMod (q k.1))
  else p.2.2 ⟨k, h⟩

variable [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (degreeVec α)]

abbrev HasEntropyCost : Type := ∀ k : {k : σ × Fin N // k.1 ∉ ch}, ZMod (degreeVec k.1.1) × ZMod (q' k.1.1)

def assembleChannelTriple (x : (SelectedCoordinatePairs N ch q degreeVec × IsFiberStable N ch q q') × HasEntropyCost N ch q' degreeVec) :
    ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (degreeVec k.1) × ZMod (q' k.1) := fun k =>
  if h : k.1 ∈ ch then ((x.1.1 ⟨k, h⟩).1, (x.1.1 ⟨k, h⟩).2, x.1.2.1 ⟨k, h⟩)
  else (x.1.2.2 ⟨k, h⟩, (x.2 ⟨k, h⟩).1, (x.2 ⟨k, h⟩).2)

def coordinateTripleEquiv : (SelectedCoordinatePairs N ch q degreeVec × IsFiberStable N ch q q') × HasEntropyCost N ch q' degreeVec ≃
    ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (degreeVec k.1) × ZMod (q' k.1) where
  toFun := assembleChannelTriple N ch q q' degreeVec
  invFun v := ((fun k => ((v k.1).1, (v k.1).2.1), (fun k => (v k.1).2.2, fun k => (v k.1).1)),
    fun k => ((v k.1).2.1, (v k.1).2.2))
  left_inv x := by
    obtain ⟨⟨c, z₁, z₂⟩, f⟩ := x
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_ <;> funext k <;> simp [assembleChannelTriple, k.2]
  right_inv v := by
    funext k
    by_cases h : k.1 ∈ ch <;> simp [assembleChannelTriple, h]

def pre {w : Setup2} (y : StructuralData w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) (C : SampleDomain → SelectedCoordinatePairs N ch q degreeVec)
    (Z : SampleDomain → IsFiberStable N ch q q') : w.A.M.F :=
  y.Y (fun o => assembleCoordinates N ch q q' degreeVec (C o, Z o)) ⊞₂ ρ • partitionValue w.A.toEquivariantModel C

theorem exists_coordinate_extension (w : Setup2) (C : SampleDomain → SelectedCoordinatePairs N ch q degreeVec) (Z : SampleDomain → IsFiberStable N ch q q') (h : Uniform2 (pair2 C Z)) :
    ∃ (X₁ : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1)) (E : ∀ k : σ × Fin N, SampleDomain → ZMod (degreeVec k.1))
      (X' : ∀ k : σ × Fin N, SampleDomain → ZMod (q' k.1)),
      Uniform2 (fun ω k => (X₁ k ω, E k ω, X' k ω)) ∧
      (∀ k ω, assembleCoordinates N ch q q' degreeVec (C ω, Z ω) k = liftedInputs ch X₁ E X' k ω) ∧
      partitionValue w.A.toEquivariantModel C = w.errorOutput ch X₁ E ∧
      (∀ k (hk : k.1 ∈ ch) ω, X₁ k ω = (C ω ⟨k, hk⟩).1 ∧ E k ω = (C ω ⟨k, hk⟩).2 ∧ X' k ω = (Z ω).1 ⟨k, hk⟩) ∧
      ∀ k (hk : k.1 ∉ ch) ω, X₁ k ω = (Z ω).2 ⟨k, hk⟩ := by
  haveI : Nonempty (HasEntropyCost N ch q' degreeVec) := ⟨fun _ => (0, 0)⟩
  obtain ⟨F, hF, hind⟩ := AuxiliaryTheory.PrimeCoordinates.exists_nondegenerate_indep (HasEntropyCost N ch q' degreeVec) h.1
  have hT : Uniform2 fun ω => assembleChannelTriple N ch q q' degreeVec ((C ω, Z ω), F ω) :=
    Locality.nondegenerate_comp_equiv (nondegenerate_pair_iff.2 ⟨h, hF, hind.symm⟩) (coordinateTripleEquiv N ch q q' degreeVec)
  set T : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1) × ZMod (degreeVec k.1) × ZMod (q' k.1) :=
    fun k ω => assembleChannelTriple N ch q q' degreeVec ((C ω, Z ω), F ω) k with hTEq4
  have hTIndep : mutuallyIndep T := (nondegenerate_family_iff.1 hT).2
  let g : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (degreeVec k.1) × ZMod (q' k.1) → ZMod (q k.1) × ZMod (degreeVec k.1) :=
    fun k x => if k.1 ∈ ch then (x.1, x.2.1) else (0, 0)
  have hV : mutuallyIndep fun k => g k ∘ T k := ZeroEstimates.mutuallyIndep_comp hTIndep g
  have hL : ∀ k, Loc (g k ∘ T k) := hV.1
  refine ⟨fun k ω => (T k ω).1, fun k ω => (T k ω).2.1, fun k ω => (T k ω).2.2, hT, ?_, ?_, ?_, ?_⟩
  · intro k ω
    by_cases hk : k.1 ∈ ch <;> simp [assembleCoordinates, liftedInputs, T, assembleChannelTriple, hk]
  · obtain ⟨𝒦, hFlat, hmem, -⟩ := exists_flatSubcone_of_indep (W := w.A.toEquivariantModel) hV
      (x := fun k => partitionValue w.A.toEquivariantModel (g k ∘ T k)) fun k => ⟨polar_partitionElement (hL k), partitionElement_fixedByStabilizer (hL k)⟩
    have hPairEqComp : ∀ k, k.1 ∈ ch → pair2 (fun ω => (T k ω).1) (fun ω => (T k ω).2.1) = g k ∘ T k :=
      fun k hk => funext fun ω => by simp [g, hk]
    have hPartPairFnEq : (fun k : σ × Fin N =>
        if k.1 ∈ ch then partitionValue w.A.toEquivariantModel (pair2 (fun ω => (T k ω).1) (fun ω => (T k ω).2.1)) else 0) =
        fun k => partitionValue w.A.toEquivariantModel (g k ∘ T k) := by
      funext k
      by_cases hk : k.1 ∈ ch
      · rw [if_pos hk, hPairEqComp k hk]
      · rw [if_neg hk]
        have hc : g k ∘ T k = fun _ => ((0 : ZMod (q k.1)), (0 : ZMod (degreeVec k.1))) :=
          funext fun ω => by simp [g, hk]
        rw [hc, partitionElement_const]
    unfold Setup2.errorOutput
    rw [IndependentCoordinates.finsetBoxSum_filter_eq_ite hFlat (fun k : σ × Fin N => k.1 ∈ ch) fun k hk => by rw [hPairEqComp k hk]; exact hmem k,
      hPartPairFnEq, ZeroEstimates.finset_box_sum_partition_eq_joint w.A hV hL]
    refine AuxiliaryTheory.PrimeCoordinates.partitionElement_eq_of_refines ?_ ?_
    · intro ω ω' e
      funext k
      have hk := congrFun e k.1
      simpa [g, T, assembleChannelTriple, k.2] using hk
    · intro ω ω' e
      funext k
      by_cases hk : k.1 ∈ ch
      · simp [g, T, assembleChannelTriple, hk, e]
      · simp [g, hk]
  · intro k hk ω
    simp [T, assembleChannelTriple, hk]
  · intro k hk ω
    simp [T, assembleChannelTriple, hk]

end ZetaTheory.ResidueAssembly
