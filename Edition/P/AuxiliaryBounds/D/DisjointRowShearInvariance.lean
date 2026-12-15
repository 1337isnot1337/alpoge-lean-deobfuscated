/- Reading edition
Proves commutation of compatible row shears and preservation of nondegeneracy, layered
cone sums, and designated sheared elements under disjoint equal-profile shears.
-/

module
public import P.AuxiliaryBounds.S.ShearedFieldElementsAndErrorBound
public import P.AuxiliaryBounds.C.ConeSumGramAndDistanceBounds
public import P.AuxiliaryBounds.S.ShearPerturbationEntropyBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : AuxiliaryTheory.CoordinateModels.Scheme2 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ] (b : σ → ℕ → ℝ → ℝ≥0)

theorem row_shear_comm {m : ℕ} (E : σ → SampleDomain → ZMod m) {i j i' j' : σ} (hi'i : i' ≠ i) (hiPrimeNeJ : i' ≠ j)
    (hjPrimeNeI : j' ≠ i) (s χ : ZMod m) :
    rowShear2 (rowShear2 E i' j' χ) i j s = rowShear2 (rowShear2 E i j s) i' j' χ := by
  funext α ω
  by_cases hα : α = i
  · subst hα
    simp [rowShear2, Function.update_of_ne hi'i.symm, Function.update_of_ne hiPrimeNeJ.symm, Function.update_of_ne hi'i]
  · by_cases hα' : α = i'
    · subst hα'
      simp [rowShear2, Function.update_of_ne hi'i, Function.update_of_ne hjPrimeNeI]
    · simp [rowShear2, Function.update_of_ne hα, Function.update_of_ne hα']

theorem cone_sum_row_shear_eq_of_profile_eq (hb : ∀ α, IsDecreasingProfile n (b α)) {i' j' : σ} (hi'j' : i' ≠ j') (hImageEq9 : b i' = b j')
    (χ : ZMod (p ^ n)) (E : σ → SampleDomain → ZMod (p ^ n)) (hE : Uniform2 fun ω α => E α ω) :
    Cone.coneSum2 S n b (fun ω α => rowShear2 E i' j' χ α ω) = Cone.coneSum2 S n b (fun ω α => E α ω) := by
  have key := Cone.cone_update_eq2 S hb hi'j' 0 (fun m μ _ => by simp [hImageEq9]) 1 χ hE
  convert key using 2
  funext ω α
  by_cases hα : α = i'
  · subst hα; simp [rowShear2]
  · simp [rowShear2, Function.update_of_ne hα]

theorem disjoint_row_shear_preserves_data (hb : ∀ α, IsDecreasingProfile n (b α)) {i j i' j' : σ} (hij : i ≠ j) (hi'i : i' ≠ i) (hiPrimeNeJ : i' ≠ j) (hjPrimeNeI : j' ≠ i)
    (hjPrimeNeJ : j' ≠ j) (hi'j' : i' ≠ j') (hImageEq9 : b i' = b j') (χ : ZMod (p ^ n)) (E : σ → SampleDomain → ZMod (p ^ n))
    (hE : Uniform2 fun ω α => E α ω) :
    (Uniform2 fun ω α => rowShear2 E i' j' χ α ω) ∧
      Cone.coneSum2 S n b (fun ω α => rowShear2 E i' j' χ α ω) = Cone.coneSum2 S n b (fun ω α => E α ω) ∧
      ∀ s : ℤ, shearedFieldElement S n b (rowShear2 E i' j' χ) i j s = shearedFieldElement S n b E i j s := by
  refine ⟨nondegenerate_shear5 hi'j' hE χ, cone_sum_row_shear_eq_of_profile_eq S b hb hi'j' hImageEq9 χ E hE, fun s => ?_⟩
  unfold shearedFieldElement
  rw [row_shear_comm E hi'i hiPrimeNeJ hjPrimeNeI]
  exact cone_sum_row_shear_eq_of_profile_eq S b hb hi'j' hImageEq9 χ _ (nondegenerate_shear5 hij hE _)

theorem disjoint_row_shears_preserve_data (hb : ∀ α, IsDecreasingProfile n (b α)) {i j : σ} (hij : i ≠ j) (qs : List (σ × σ × ZMod (p ^ n)))
    (hoff : ∀ q ∈ qs, q.1 ≠ i ∧ q.1 ≠ j ∧ q.2.1 ≠ i ∧ q.2.1 ≠ j) (hImageEq9 : ∀ q ∈ qs, b q.1 = b q.2.1)
    (hdisj : (qs.flatMap fun q => [q.1, q.2.1]).Nodup) (E : σ → SampleDomain → ZMod (p ^ n))
    (hE : Uniform2 fun ω α => E α ω) :
    let E' := qs.foldr (fun q F => rowShear2 F q.1 q.2.1 q.2.2) E
    (Uniform2 fun ω α => E' α ω) ∧ Cone.coneSum2 S n b (fun ω α => E' α ω) = Cone.coneSum2 S n b (fun ω α => E α ω) ∧
      ∀ s : ℤ, shearedFieldElement S n b E' i j s = shearedFieldElement S n b E i j s := by
  dsimp only
  induction qs with
  | nil => exact ⟨hE, rfl, fun _ => rfl⟩
  | cons q qs ih =>
    rw [List.flatMap_cons] at hdisj
    have hq : q.1 ≠ q.2.1 := by
      have h1 := (List.nodup_append.1 hdisj).1
      simpa using h1
    obtain ⟨hU, hM, hL⟩ := ih (fun r hr => hoff r (List.mem_cons_of_mem q hr))
      (fun r hr => hImageEq9 r (List.mem_cons_of_mem q hr)) (List.nodup_append.1 hdisj).2.1
    obtain ⟨h1, h2, h3, h4⟩ := hoff q (List.mem_cons_self ..)
    obtain ⟨hU', hM', hL'⟩ := disjoint_row_shear_preserves_data S b hb hij h1 h2 h3 h4 hq (hImageEq9 q (List.mem_cons_self ..)) q.2.2 _ hU
    simp only [List.foldr_cons]
    exact ⟨hU', hM'.trans hM, fun s => (hL' s).trans (hL s)⟩

end ZeroEstimates.Field
