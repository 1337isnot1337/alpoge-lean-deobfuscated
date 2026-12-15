/- Reading edition
Reindexes two distinguished coordinates and bounds the distance between shear
interpolation at infinity and the scaled layered digit sum with those coordinates swapped.
-/

module
public import P.AuxiliaryBounds.S.ShearEstimatesWithWindowedGaps
import P.AuxiliaryBounds.N.NodeValueInfinityDistance
import P.AuxiliaryBounds.L.LayeredDigitSumReindexing

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : AuxiliaryTheory.CoordinateModels.Scheme2 D)
  {n : ℕ} {T scale12 : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

namespace ShearReindexing

def optionComplementPairEquiv {I : Type} [DecidableEq I] {i j : I} (hij : i ≠ j) :
    Option ({x : I // x ≠ i ∧ x ≠ j} ⊕ Unit) ≃ I where
  toFun
    | none => i
    | some (.inl x) => x.1
    | some (.inr _) => j
  invFun x := if h : x = i then none else if h' : x = j then some (.inr ()) else some (.inl ⟨x, h, h'⟩)
  left_inv := by
    rintro (_ | (⟨x, hx1, hx2⟩ | ⟨⟩))
    · simp
    · simp [hx1, hx2]
    · simp [Ne.symm hij]
  right_inv := by
    intro x
    by_cases h : x = i
    · subst h; simp
    · by_cases h' : x = j
      · subst h'; simp [h]
      · simp [h, h']

theorem nondegenerate_reindex {κ I Γ : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] [Fintype Γ] (f : κ ≃ I) {E : I → SampleDomain → Γ}
    (hE : Uniform2 fun ω α => E α ω) : Uniform2 fun ω α => E (f α) ω := by
  let g : (I → Γ) ≃ (κ → Γ) :=
    { toFun := fun h α => h (f α)
      invFun := fun h k => h (f.symm k)
      left_inv := fun h => by funext k; simp
      right_inv := fun h => by funext α; simp }
  exact Locality.nondegenerate_comp_equiv hE g

theorem row_shear_apply_eq_update {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → SampleDomain → ZMod m) (i j : σ) (c : ZMod m)
    (k : σ) (ω : SampleDomain) :
    rowShear2 E i j c k ω = Function.update (fun α => E α ω) i (E i ω + c * E j ω) k := by
  by_cases h : k = i
  · subst h; simp [rowShear2]
  · simp [rowShear2, Function.update_of_ne h]

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : AuxiliaryTheory.CoordinateModels.Scheme2 D)
  {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) {i j : I}

theorem sheared_field_element_reindex (hij : i ≠ j) (hb : ∀ α, IsDecreasingProfile n (b α)) (E : I → SampleDomain → ZMod (p ^ n))
    (hE : Uniform2 fun ω α => E α ω) :
    shearedFieldElement S n (fun α => b (optionComplementPairEquiv hij α)) (fun α => E (optionComplementPairEquiv hij α)) none (some (.inr ())) =
      shearedFieldElement S n b E i j := by
  funext s
  unfold shearedFieldElement
  have hU : Uniform2 fun ω k => rowShear2 E i j (s : ZMod (p ^ n)) k ω := by
    have h := AuxiliaryTheory.PrimeCoordinates.ExpansionData2.nondegenerate_update_of_injective hE hij 1 (s : ZMod (p ^ n))
    convert h using 2 with ω
    funext α
    rw [row_shear_apply_eq_update]
    by_cases h' : α = i
    · subst h'; simp
    · simp [Function.update_of_ne h']
  rw [← Cone.layered_digit_sum_family_reindex S (optionComplementPairEquiv hij) hb hU]
  congr 1
  funext ω α
  rw [row_shear_apply_eq_update, row_shear_apply_eq_update]
  rcases α with _ | (⟨x, hx1, hx2⟩ | ⟨⟩)
  · simp [optionComplementPairEquiv]
  · simp [optionComplementPairEquiv, hx1]
  · simp [optionComplementPairEquiv, Ne.symm hij]

theorem reindex_swap_eq_swap_reindex (hij : i ≠ j) (α : Option ({x : I // x ≠ i ∧ x ≠ j} ⊕ Unit)) :
    optionComplementPairEquiv hij (Equiv.swap none (some (.inr ())) α) = Equiv.swap i j (optionComplementPairEquiv hij α) := by
  rcases α with _ | (⟨x, hx1, hx2⟩ | ⟨⟩)
  · simp [optionComplementPairEquiv]
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    exact (Equiv.swap_apply_of_ne_of_ne hx1 hx2).symm
  · simp [optionComplementPairEquiv]

theorem gap_bounds_with_lower_endpoint {scale12 : ℝ} {k : ℕ} (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hEval13 : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ scale12 ∧ 2 * μ / k ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ) :
    ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      (min 1 scale12 ≤ μ ∧ μ ≤ scale12) ∧ 2 * μ / k ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ := by
  intro m μ h
  obtain ⟨h1, h2, h3⟩ := hEval13 m μ h
  refine ⟨⟨?_, h1⟩, h2, h3⟩
  by_cases hProdNonneg25 : b i m μ = 0
  · have hj0 : b j m μ ≠ 0 := by
      intro hj0
      apply h
      simp [hProdNonneg25, hj0]
    exact (min_le_left _ _).trans (hsupp j m μ hj0).1.le
  · exact (min_le_left _ _).trans (hsupp i m μ hProdNonneg25).1.le

end ShearReindexing

theorem shear_interpolation_estimate_reindex (hW : StandardWindowConventions) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, IsDecreasingProfile n (b α)) (hLowerBound17 : ∀ α m μ, (b α m μ : ℝ) ≤ scale12)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (hInftyNotMem : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (hEval13 : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ scale12 ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    (hScaleNonneg11 : 0 < scale12) (E : I → SampleDomain → ZMod (p ^ n)) (hE : Uniform2 fun ω α => E α ω) :
    let x := shearedFieldElement S n b E i j
    (∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') ∧ (∀ s : ℤ, norm2 (x s) ^ 2 = sumConeSelfPairings p n b) ∧
    (∀ r, (N.card : ℝ) ^ 2 * sumConeSelfPairings p n b - 2 * N.card * windowedProfileGap p n (b i) (b j) ≤
      norm2 (fibreInterp p N (extendByZeroAtInfinity2 x) r) ^ 2) ∧
    ∀ s : ℤ, dist (fibreInterp p N (extendByZeroAtInfinity2 x) ((s : ZMod p) : OnePoint (ZMod p))) ((N.card : ℝ≥0) • x s) ≤
      2 * scale12 * T := by
  have hCardLe54 : (Fintype.card (Option ({x : I // x ≠ i ∧ x ≠ j} ⊕ Unit)) : ℝ) ≤ T := by
    rw [Fintype.card_congr (ShearReindexing.optionComplementPairEquiv hij)]; exact hcard
  have h := shear_estimate_of_windowed_gap S (σ₀ := {x : I // x ≠ i ∧ x ≠ j}) (σ₁ := Unit) (lo := min 1 scale12) (hi := scale12) ()
    (fun α => b (ShearReindexing.optionComplementPairEquiv hij α)) N hW hT hn hCardLe54 (fun α => hb _) (fun α => hLowerBound17 _) (fun α => hsupp _)
    hint hInftyNotMem hk (ShearReindexing.gap_bounds_with_lower_endpoint b hsupp hEval13) (lt_min one_pos hScaleNonneg11) (min_le_right _ _) le_rfl
    (fun α => E (ShearReindexing.optionComplementPairEquiv hij α)) (ShearReindexing.nondegenerate_reindex _ hE)
  have hnorm : sumConeSelfPairings p n (fun α => b (ShearReindexing.optionComplementPairEquiv hij α)) = sumConeSelfPairings p n b := by
    unfold sumConeSelfPairings
    exact Fintype.sum_equiv (ShearReindexing.optionComplementPairEquiv hij) _ _ fun _ => rfl
  dsimp only at h ⊢
  rw [ShearReindexing.sheared_field_element_reindex S b hij hb E hE, hnorm] at h
  exact h

theorem dist_interp_infty_swap_le (hW : StandardWindowConventions) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, IsDecreasingProfile n (b α)) (hLowerBound17 : ∀ α m μ, (b α m μ : ℝ) ≤ scale12)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (hInftyNotMem : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (hEval13 : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ scale12 ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    (hScaleNonneg11 : 0 < scale12) (E : I → SampleDomain → ZMod (p ^ n)) (hE : Uniform2 fun ω α => E α ω) :
    dist (fibreInterp p N (extendByZeroAtInfinity2 (shearedFieldElement S n b E i j)) OnePoint.infty)
      ((N.card : ℝ≥0) • Cone.coneSum2 S n b fun ω α => E (Equiv.swap i j α) ω) ≤ 2 * scale12 * T := by
  have hCardLe54 : (Fintype.card (Option ({x : I // x ≠ i ∧ x ≠ j} ⊕ Unit)) : ℝ) ≤ T := by
    rw [Fintype.card_congr (ShearReindexing.optionComplementPairEquiv hij)]; exact hcard
  have h := dist_nodeValues_infty_le S (σ₀ := {x : I // x ≠ i ∧ x ≠ j}) (σ₁ := Unit) (lo := min 1 scale12) (hi := scale12) ()
    (fun α => b (ShearReindexing.optionComplementPairEquiv hij α)) N hW hT hn hCardLe54 (fun α => hb _) (fun α => hLowerBound17 _) (fun α => hsupp _)
    hint hInftyNotMem hk (ShearReindexing.gap_bounds_with_lower_endpoint b hsupp hEval13) (lt_min one_pos hScaleNonneg11) (min_le_right _ _) le_rfl
    (fun α => E (ShearReindexing.optionComplementPairEquiv hij α)) (ShearReindexing.nondegenerate_reindex _ hE)
  have hConeAux : (Cone.coneSum2 S n (fun α => b (ShearReindexing.optionComplementPairEquiv hij α)) fun ω α =>
      E (ShearReindexing.optionComplementPairEquiv hij (Equiv.swap none (some (.inr ())) α)) ω) =
      Cone.coneSum2 S n b fun ω α => E (Equiv.swap i j α) ω := by
    rw [← Cone.layered_digit_sum_family_reindex S (ShearReindexing.optionComplementPairEquiv hij) hb
      (ShearReindexing.nondegenerate_reindex (Equiv.swap i j) hE)]
    congr 1
    funext ω α
    rw [ShearReindexing.reindex_swap_eq_swap_reindex]
  rw [ShearReindexing.sheared_field_element_reindex S b hij hb E hE, hConeAux] at h
  exact h

end ZeroEstimates.Field
