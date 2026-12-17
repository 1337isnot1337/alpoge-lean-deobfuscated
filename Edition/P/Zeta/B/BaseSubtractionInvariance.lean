/- Reading edition
Subtracting the base coordinate `X ω (k, α.2)` from the other coordinates preserves
uniformity (`Uniform2`) and the cone sum `coneSum2`, provided each profile `A α` is a
decreasing profile and is dominated by the base profile `A (k, τ)` on the admissible
window. The proof updates one coordinate at a time; each update is bijective.
Warning: `eventual_base_mem` states no eventuality and no membership. It subtracts the
base coordinate at every index whose first component differs from `k`.
-/

module

public import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
public import P.ZeroEstimates.M.MixedRadixArithmeticHelpers

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace ZetaTheory.RealizationSystem.BaseSubtractionInvariance
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZeroEstimates

def eventual_base_mem {κ T : Type} [DecidableEq κ] {m : ℕ} (k : κ) (X : SampleDomain → κ × T → ZMod m) : SampleDomain → κ × T → ZMod m :=
  fun ω α => if α.1 = k then X ω α else X ω α - X ω (k, α.2)

def subtractOnSet {κ T : Type} [DecidableEq κ] [DecidableEq T] {m : ℕ} (k : κ) (s : Finset (κ × T))
    (X : SampleDomain → κ × T → ZMod m) : SampleDomain → κ × T → ZMod m :=
  fun ω α => if α ∈ s then X ω α - X ω (k, α.2) else X ω α

theorem update_sub_bijective {σ : Type} [DecidableEq σ] {m : ℕ} {α γ : σ} (h : γ ≠ α) :
    Function.Bijective fun v : σ → ZMod m => Function.update v α (v α - v γ) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun v => Function.update v α (v α + v γ), fun v => ?_, fun v => ?_⟩
  · funext β
    by_cases hβ : β = α
    · subst hβ
      simp [Function.update_of_ne h]
    · simp [Function.update_of_ne hβ]
  · funext β
    by_cases hβ : β = α
    · subst hβ
      simp [Function.update_of_ne h]
    · simp [Function.update_of_ne hβ]

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n : ℕ}

theorem subtractOnSet_preserves_cone [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (k : κ) {X : SampleDomain → κ × T → ZMod (p ^ n)} (hX : Uniform2 X) {A : κ × T → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, IsDecreasingProfile n (A α)) (hle : ∀ i τ m, ∀ μ ∈ admissibleWindow p, A (i, τ) m μ ≤ A (k, τ) m μ)
    (s : Finset (κ × T)) (hs : ∀ α ∈ s, α.1 ≠ k) :
    Uniform2 (subtractOnSet k s X) ∧ ZeroEstimates.Cone.coneSum2 S n A (subtractOnSet k s X) = ZeroEstimates.Cone.coneSum2 S n A X := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : subtractOnSet k (∅ : Finset (κ × T)) X = X := by
      funext ω α
      simp [subtractOnSet]
    rw [h0]
    exact ⟨hX, rfl⟩
  | insert α s hAlphaSome ih =>
    have hFstNeK : α.1 ≠ k := hs α (Finset.mem_insert_self α s)
    obtain ⟨hU, hM⟩ := ih fun β hβ => hs β (Finset.mem_insert_of_mem hβ)
    have hPairNeAlpha : ((k, α.2) : κ × T) ≠ α := fun h => hFstNeK (by rw [← h])
    have hγs : ((k, α.2) : κ × T) ∉ s := fun h => hs _ (Finset.mem_insert_of_mem h) rfl
    have hInsertUpdate : subtractOnSet k (insert α s) X = fun ω => Function.update (subtractOnSet k s X ω) α
        ((((1 : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))) * subtractOnSet k s X ω α +
          (p : ZMod (p ^ n)) ^ (((0 : Fin 2) : ℕ)) * (-1) * subtractOnSet k s X ω (k, α.2)) := by
      funext ω β
      by_cases hβ : β = α
      · subst hβ
        simp [subtractOnSet, hAlphaSome, hγs, sub_eq_add_neg]
      · rw [Function.update_of_ne hβ]
        simp [subtractOnSet, Finset.mem_insert, hβ]
    have hcomp : subtractOnSet k (insert α s) X =
        (fun v : κ × T → ZMod (p ^ n) => Function.update v α (v α - v (k, α.2))) ∘ subtractOnSet k s X := by
      rw [hInsertUpdate]
      funext ω β
      simp [sub_eq_add_neg]
    refine ⟨?_, ?_⟩
    · rw [hcomp]
      exact ZeroEstimates.Field.MixedRadixSplit.nondegenerate_comp_bijective2 hU (update_sub_bijective hPairNeAlpha)
    · rw [hInsertUpdate, ZeroEstimates.Cone.cone_update_eq S hA hPairNeAlpha.symm 0 (fun m μ hμ => by simpa using hle α.1 α.2 m μ hμ) 1 (-1) hU]
      exact hM

theorem subtractBase_preserves_cone [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (k : κ) {X : SampleDomain → κ × T → ZMod (p ^ n)} (hX : Uniform2 X) {A : κ × T → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, IsDecreasingProfile n (A α)) (hle : ∀ i τ m, ∀ μ ∈ admissibleWindow p, A (i, τ) m μ ≤ A (k, τ) m μ) :
    Uniform2 (eventual_base_mem k X) ∧ ZeroEstimates.Cone.coneSum2 S n A (eventual_base_mem k X) = ZeroEstimates.Cone.coneSum2 S n A X := by
  have h : eventual_base_mem k X = subtractOnSet k (Finset.univ.filter fun α : κ × T => α.1 ≠ k) X := by
    funext ω α
    by_cases hα : α.1 = k <;> simp [eventual_base_mem, subtractOnSet, hα]
  rw [h]
  exact subtractOnSet_preserves_cone S k hX hA hle _ fun α hα => (Finset.mem_filter.1 hα).2

end ZetaTheory.RealizationSystem.BaseSubtractionInvariance
