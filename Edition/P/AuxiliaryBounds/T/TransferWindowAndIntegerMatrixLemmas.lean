/- Reading edition
Collects auxiliary transfer facts. A probability bound is subadditive under implication
into a disjunction, and the house of an integer equals its absolute value. Integer shear
matrices give expansion data, fibre interpolation norms are preserved under embedding, and
transfer window membership is characterised.
-/

module
public import P.AuxiliaryBounds.Q.QuantitativeTransferHypotheses
public import P.AuxiliaryBounds.F.FieldReductionNormSandwich
public import P.AuxiliaryBounds.T.TransferCostForExcludedIndex
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.AuxiliaryBounds.F.FibreInterpolationEnergyIncrement
import P.AuxiliaryBounds.M.ModularSamplingProbabilities
import P.AuxiliaryBounds.C.ConeShiftAndReductionErrors

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2.InfinityChartExtension
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace TransferWindowLemmas

theorem prob_le_add_of_imp_or3 {A B C : SampleDomain → Prop} {a c : ℝ} (h : ∀ o, A o → B o ∨ C o) (hB : prob B ≤ a)
    (hC : prob C ≤ c) : prob A ≤ a + c :=
  (ZeroEstimates.probability_mono h).trans ((ZeroEstimates.ModularSampling.prob_or_le_add2 B C).trans (add_le_add hB hC))

theorem exists_int_entry_nat_abs_le3 (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, upperShear2 ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [upperShear2], by omega⟩
  · exact ⟨-c, by simp [upperShear2], by simp⟩
  · exact ⟨0, by simp [upperShear2], by omega⟩
  · exact ⟨1, by simp [upperShear2], by omega⟩

theorem house_intCast_eq_natAbs2 (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

def expansionDataOfIntCoeffs (w : Setup2 L) {k : ℕ} (cN : Fin k → ℤ) (D : LocalModels.Data2 w.W.M k)
    (hg : ∀ v, D.g v = toF (upperShear2 ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.isFiniteBasic (D.z v)) (hk : 1 ≤ k) :
    w.ExpansionData k where
  toData2 := D
  mappedLift v := upperShear2 ((cN v : ℤ) : 𝓞 L)
  cast := hg
  one v := by simp [upperShear2, Matrix.det_fin_two]
  fin := hfin
  H := ∑ v, ((cN v).natAbs + 1)
  one_le := le_trans (by omega) (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
  bound v i l := by
    obtain ⟨x, hx, hxc⟩ := exists_int_entry_nat_abs_le3 (L := L) (cN v) i l
    rw [hx, house_intCast_eq_natAbs2]
    have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
      (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    exact_mod_cast h1

theorem norm_fibreInterp_eq_mapped (w : Setup2 L) (P : Nat.Primes) [Fact (P : ℕ).Prime] (C : Finset (OnePoint (ZMod P)))
    (Z : OnePoint (ZMod P) → (w.core P).W'.M.F) (r : OnePoint (ZMod P)) :
    norm2 (fibreInterp (P : ℕ) C Z r) = norm2 (supportFiberLimit (P : ℕ) (C.map (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)))
      (fun s => (w.core P).shiftIncrement (Z (Function.invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)) s))) (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ) r)) := by
  rw [← ((w.core P).pushforward_gram_and_norm_from_zero (fibreInterp (P : ℕ) C Z r) 0).2]
  unfold fibreInterp Core.shiftIncrement
  rw [supportFiberLimit_map]

open Classical in
theorem mem_transferWindowSet_cases {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] {A₀ : Finset (σ₀ ⊕ σ₁)} {j : σ₁} {component2 : L ≃ₐ[ℚ] L}
    {α : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)} (h : α ∈ transferWindowSet A₀ j component2) :
    (∃ γ ∈ A₀, α.1 = some γ) ∨ (α.1 = some (.inr j) ∧ α.2 ≠ component2) := by
  unfold transferWindowSet at h
  rcases Finset.mem_union.1 h with h | h
  · obtain ⟨γ, hγ, he⟩ := Finset.mem_image.1 (Finset.mem_product.1 h).1
    exact Or.inl ⟨γ, hγ, he.symm⟩
  · obtain ⟨τ₂, hτ₂, rfl⟩ := Finset.mem_image.1 h
    exact Or.inr ⟨rfl, (Finset.mem_filter.1 hτ₂).2⟩

theorem none_not_mem_transferWindowSet {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] (A₀ : Finset (σ₀ ⊕ σ₁)) (j : σ₁)
    (component2 : L ≃ₐ[ℚ] L) : ((none : Option (σ₀ ⊕ σ₁)), component2) ∉ transferWindowSet A₀ j component2 := fun h => by
  rcases mem_transferWindowSet_cases h with ⟨γ, -, he⟩ | ⟨he, -⟩ <;> simp at he

theorem inr_self_not_mem_transferWindowSet {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] {A₀ : Finset (σ₀ ⊕ σ₁)} {j : σ₁}
    (hjNotMem3 : .inr j ∉ A₀) (component2 : L ≃ₐ[ℚ] L) :
    ((some (.inr j) : Option (σ₀ ⊕ σ₁)), component2) ∉ transferWindowSet A₀ j component2 := fun h => by
  rcases mem_transferWindowSet_cases h with ⟨γ, hγ, he⟩ | ⟨-, hl⟩
  · exact hjNotMem3 (Option.some_injective _ he ▸ hγ)
  · exact hl rfl

end TransferWindowLemmas

end ZeroEstimates.Field.Quantitative2.InfinityChartExtension
