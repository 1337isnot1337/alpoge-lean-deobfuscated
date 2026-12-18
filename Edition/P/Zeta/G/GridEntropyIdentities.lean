/- Reading edition
For `Uniform2 X`, the entropy of `fun o => f (X o)` equals `AuxiliaryTheory.FiniteEntropy.H f`. The
equivalence `gridProductEquiv` identifies `E × (Fin κ → Fin (m + 1) → ZMod N)` with `weightedSimplex
(uncurryFinset E) N`, and `H X` equals the finite entropy of the identity on that product. The
entropy of the transformed prefix rows is also identified with finite entropy of `transformVec`
rows. Warning: `weightedSimplex` states no simplex condition here.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.F.FilterKernelAndPlaceTransforms

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.GridEntropyIdentities

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

private theorem entropy_comp_eq {Γ β : Type} [Fintype Γ] {X : SampleDomain → Γ} (hX : Uniform2 X) (f : Γ → β) :
    H (fun o => f (X o)) = AuxiliaryTheory.FiniteEntropy.H f := by
  classical
  unfold AuxiliaryTheory.PrimeCoordinates.H AuxiliaryTheory.FiniteEntropy.H
  have hp : ∀ c, (AuxiliaryTheory.PrimeCoordinates.prob fun o => f (X o) = c) = AuxiliaryTheory.FiniteEntropy.prob fun g => f g = c :=
    fun c => Locality.prob_uniform_pred hX (fun g => f g = c)
  simp_rw [hp]
  apply finsum_eq_sum_of_support_subset
  intro c hc
  rw [Function.mem_support] at hc
  rw [Finset.mem_coe, Finset.mem_image]
  by_contra h
  apply hc
  have h0 : AuxiliaryTheory.FiniteEntropy.prob (fun g : Γ => f g = c) = 0 := by
    unfold AuxiliaryTheory.FiniteEntropy.prob
    rw [Finset.filter_false_of_mem]
    · simp
    · intro g _ hg
      exact h ⟨g, Finset.mem_univ g, hg⟩
  rw [h0, Real.negMulLog_zero]

private def gridProductEquiv {κ m N : ℕ} (E : Finset (Fin κ → Fin (m + 1) → ℤ)) :
    E × (Fin κ → Fin (m + 1) → ZMod N) ≃ weightedSimplex (uncurryFinset E) N :=
  Equiv.prodCongr
    ((Equiv.curry (Fin κ) (Fin (m + 1)) ℤ).symm.subtypeEquiv (fun a => by simp [uncurryFinset]))
    (Equiv.curry (Fin κ) (Fin (m + 1)) (ZMod N)).symm

private theorem rowTransform_eq_placeTransform {m : ℕ} (v : Fin 3) (Z : Fin (m + 1) → ℤ) : rowTransform (nodeOfIndex2 v) Z = transformVec v Z := by
  fin_cases v
  · rfl
  · rfl
  · funext j
    simp [rowTransform, transformVec, placeTransformMatrix, nodeOfIndex2, Matrix.mulVec, dotProduct]

theorem entropy_grid_eq {κ m N : ℕ} [NeZero N] (E : Finset (Fin κ → Fin (m + 1) → ℤ))
    (X : SampleDomain → weightedSimplex (uncurryFinset E) N) (hX : Uniform2 X) :
    H X = AuxiliaryTheory.FiniteEntropy.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) => ω) := by
  rw [show H X = H (fun o => id (X o)) from rfl, entropy_comp_eq hX,
    ← AuxiliaryTheory.FiniteEntropy.entropy_comp_equiv (gridProductEquiv (N := N) E) id]
  exact AuxiliaryTheory.FiniteEntropy.entropy_eq_of_same_fibers (fun ω ω' => by simp)

theorem entropy_prefixRows_eq {κ m N : ℕ} [NeZero N] (E : Finset (Fin κ → Fin (m + 1) → ℤ))
    (X : SampleDomain → weightedSimplex (uncurryFinset E) N) (hX : Uniform2 X) (v : Fin 3) (i : Fin m) :
    H (fun o => prefixRows (nodeOfIndex2 v) (i : ℕ) (gridLiftInt (uncurryFinset E) N (X o))) =
      AuxiliaryTheory.FiniteEntropy.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
        fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
          transformVec v (liftResidueArray (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) := by
  have key : ∀ (ω : E × (Fin κ → Fin (m + 1) → ZMod N)) (p : Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ (i : ℕ)}),
      prefixRows (nodeOfIndex2 v) (i : ℕ) (gridLiftInt (uncurryFinset E) N (gridProductEquiv E ω)) p = transformVec v (liftResidueArray (N := N) ω.1.1 ω.2 p.1) p.2.1 := by
    intro ω p
    simp only [prefixRows, ← rowTransform_eq_placeTransform]
    rfl
  rw [entropy_comp_eq hX (fun g => prefixRows (nodeOfIndex2 v) (i : ℕ) (gridLiftInt (uncurryFinset E) N g)),
    ← AuxiliaryTheory.FiniteEntropy.entropy_comp_equiv (gridProductEquiv (N := N) E)]
  apply AuxiliaryTheory.FiniteEntropy.entropy_eq_of_same_fibers
  intro ω ω'
  constructor
  · intro h
    funext p
    simp only [Function.comp_apply, key]
    have hp : (p.2.1 : ℕ) < (i : ℕ) + 1 := Nat.lt_succ_of_le p.2.2
    have := congrFun (congrFun h p.1) ⟨p.2.1, hp⟩
    simpa using this
  · intro h
    funext k l
    have hl : ((Fin.castLE (Nat.succ_le_succ i.2.le) l : Fin (m + 1)) : ℕ) ≤ (i : ℕ) := by
      simp only [Fin.val_castLE]
      exact Nat.lt_succ_iff.mp l.2
    have := congrFun h (k, ⟨Fin.castLE (Nat.succ_le_succ i.2.le) l, hl⟩)
    simp only [Function.comp_apply, key] at this
    exact this

end ZetaTheory.Filter.GridEntropyIdentities
