/- Reading edition
Builds a bijection between residues modulo mixed moduli and split coordinate tuples, uses
it to lift graded families to the mixed modulus, and assembles an entropy bound after
changing moduli.
-/

module
public import P.Zeta.R.ResidueAssemblyAndModulusReduction
import P.PrimeCoordinates.G.GeneralPositionDigitPartitions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

section Box

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' degreeVec : σ → ℕ)

def chosenModulus (k : σ × Fin N) : ℕ := if k.1 ∈ ch then q' k.1 else q k.1

variable [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (degreeVec α)]

instance neZeroMixedModulus (k : σ × Fin N) : NeZero (chosenModulus N ch q q' k) :=
  ⟨by unfold chosenModulus; split_ifs <;> exact NeZero.ne _⟩

def splitResidues (b : ∀ k : σ × Fin N, ZMod (chosenModulus N ch q q' k)) : SplitCoords N ch q q' :=
  (fun k => ((b k.1).val : ZMod (q' k.1.1)), fun k => ((b k.1).val : ZMod (q k.1.1)))

omit [∀ α, NeZero (degreeVec α)] in
theorem splitResidues_injective : Function.Injective (splitResidues N ch q q') := by
  intro b b' hBBPrime
  funext k
  apply ZMod.val_injective
  by_cases h : k.1 ∈ ch
  · have h1 := congrArg (fun x : SplitCoords N ch q q' => (x.1 ⟨k, h⟩).val) hBBPrime
    simp only [splitResidues, ZMod.val_natCast] at h1
    have hq : chosenModulus N ch q q' k = q' k.1 := by simp [chosenModulus, h]
    rwa [Nat.mod_eq_of_lt ((ZMod.val_lt (b k)).trans_eq hq),
      Nat.mod_eq_of_lt ((ZMod.val_lt (b' k)).trans_eq hq)] at h1
  · have h1 := congrArg (fun x : SplitCoords N ch q q' => (x.2 ⟨k, h⟩).val) hBBPrime
    simp only [splitResidues, ZMod.val_natCast] at h1
    have hq : chosenModulus N ch q q' k = q k.1 := by simp [chosenModulus, h]
    rwa [Nat.mod_eq_of_lt ((ZMod.val_lt (b k)).trans_eq hq),
      Nat.mod_eq_of_lt ((ZMod.val_lt (b' k)).trans_eq hq)] at h1

theorem card_mixed_eq_card_split :
    Fintype.card (∀ k : σ × Fin N, ZMod (chosenModulus N ch q q' k)) = Fintype.card (SplitCoords N ch q q') := by
  simp only [Fintype.card_pi, Fintype.card_prod, ZMod.card]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun k : σ × Fin N => k.1 ∈ ch)]
  congr 1
  · exact Finset.prod_congr rfl fun k _ => by simp [chosenModulus, k.2]
  · exact Finset.prod_congr rfl fun k _ => by simp [chosenModulus, k.2]

theorem splitResidues_bijective : Function.Bijective (splitResidues N ch q q') :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨splitResidues_injective N ch q q', card_mixed_eq_card_split N ch q q'⟩

theorem nondegenerate_splitResidues (Z : SampleDomain → ∀ k : σ × Fin N, ZMod (chosenModulus N ch q q' k)) (hDataZ : Uniform2 Z) :
    Uniform2 fun o => splitResidues N ch q q' (Z o) :=
  DigitPartitions.nondegenerate_comp_bijective hDataZ (splitResidues_bijective N ch q q')

def mixedLift {w : Setup2} (y : StructuralData w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) :
    StructuralData w (∀ k : σ × Fin N, ZMod (chosenModulus N ch q q' k)) :=
  (projectedGradedFamily N ch q q' degreeVec y ρ).comap2 (splitResidues N ch q q') (nondegenerate_splitResidues N ch q q')

theorem mixedLift_apply {w : Setup2} (y : StructuralData w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0)
    (C : SampleDomain → ChosenDigits N ch q degreeVec) (Z : SampleDomain → ∀ k : σ × Fin N, ZMod (chosenModulus N ch q q' k)) (h : Uniform2 (pair2 C Z)) :
    (mixedLift N ch q q' degreeVec y ρ).Y Z =
      stabilizerProj Z (y.Y (fun o => assembleResidues N ch q q' degreeVec (C o, splitResidues N ch q q' (Z o))) ⊞₂ ρ • partitionValue w.A.toEquivariantModel C) := by
  have hK : Uniform2 (pair2 C fun o => splitResidues N ch q q' (Z o)) :=
    DigitPartitions.nondegenerate_comp_bijective h (Function.bijective_id.prodMap (splitResidues_bijective N ch q q'))
  show (projectedGradedFamily N ch q q' degreeVec y ρ).Y (fun o => splitResidues N ch q q' (Z o)) = _
  rw [projectedGradedFamily, StructuralData.proj_Y_eq _ C _ hK,
    stabilizer_proj_eq_of_mutual_dep (Z := fun o => splitResidues N ch q q' (Z o)) (Z' := Z) (fun ω ω' e => by simp only [e])
      (fun ω ω' e => splitResidues_injective N ch q q' e)]
  rfl

end Box

theorem exists_modulus_change_entropy_bound (hH : BandApproximantExists) : ∃ c : ℕ, ∀ (w : Setup2), AdaptedPathDistanceIdentity w.A →
    ∀ (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (S z : ℝ), TowerSandwichBounds c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.VanishingWeights sc (q α) (a α)) (M : σ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.VanishingWeights sc Q (a α))) →
    ∀ (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
      (∀ α ∈ ch, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' α) → (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (ζ' : ∀ α, α ∈ ch → CellStableFamily w sc (q' α) (a α)),
      (∀ α (h : α ∈ ch) (X : SampleDomain → ZMod (q' α)), Uniform2 X →
        |norm2 ((ζ' α h).Y X) ^ 2 - crossEnergy sc.n (a α) (a α)| ≤ 1 / sc.T) →
    ∀ (y : StructuralData w (∀ k : σ × Fin N, ZMod (q k.1))) (R D o ε : ℝ),
      (∀ X : SampleDomain → ∀ k : σ × Fin N, ZMod (q k.1), Uniform2 X → w.PathApproximation (y.Y X) R D o ∧
        dist (y.Y X) (w.stackedOutput N J fun k ω => X ω k) ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) →
      1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ → 0 ≤ ε → ε ≤ 1 →
    ∃ (degreeVec : σ → ℕ) (_ : ∀ α, NeZero (degreeVec α)),
      (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (degreeVec α) P) ∧
      (∀ α ∈ ch, (degreeVec α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) ∧
      (∀ α ∈ ch, Real.log (q α) - Real.log (q' α) - (2 * c + 1) * Real.log (g.β * sc.T) ≤ Real.log (degreeVec α)) ∧
      ∀ Z : SampleDomain → (∀ k : σ × Fin N, ZMod (chosenModulus N ch q q' k)), Uniform2 Z →
        dist ((mixedLift N ch q q' degreeVec y (S ^ 10).toNNReal).Y Z)
            (((StructuralData.box (StructuralData.stack fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toStructuralData)
              (StructuralData.stack fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toStructuralData)).comap2
              (splitResidues N ch q q') (nondegenerate_splitResidues N ch q q')).Y Z) ≤
          (ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) ∧
        w.PathApproximation ((mixedLift N ch q q' degreeVec y (S ^ 10).toNNReal).Y Z)
          (2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T)
          (D - N * ∑ α ∈ ch, totalProfileMass sc.n (a α) *
              (Real.log (q α) - Real.log (q' α) - (2 * c + 1) * Real.log (g.β * sc.T)) +
            ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z))
          (o + 2 / sc.T) := by
  obtain ⟨c, hc⟩ := exists_modulus_reduction_bound hH
  refine ⟨c, fun w hw sc g S z hM σ _ _ N a q Ω _ hF J M hM₁ hM₂ auxParam ch q' _ hq₁ hq₂ ζ' hζ y R D o ε hy
    hR₁ hR₂ hDOneNonneg2 hNondeg3 ho₁ ho₂ hε₁ hε₂ => ?_⟩
  obtain ⟨degreeVec, secondWitness, h₁, h₂, h₃, h₄⟩ := hc w hw sc g S z hM σ N a q Ω hF J M hM₁ hM₂ auxParam ch q' hq₁ hq₂ ζ' hζ y R D
    o ε hy hR₁ hR₂ hDOneNonneg2 hNondeg3 ho₁ ho₂ hε₁ hε₂
  exact ⟨degreeVec, secondWitness, h₁, h₂, h₃, fun Z hDataZ => h₄ _ (nondegenerate_splitResidues N ch q q' Z hDataZ)⟩

end ZetaTheory
