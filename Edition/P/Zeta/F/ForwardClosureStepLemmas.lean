/- Reading edition
Shows iterated forward closures compose additively in the step count and describes
two-step closure members explicitly. It also bounds the change of a pairing between two
points by the norm times their distance.
-/

module

public import P.Zeta.B.BusemannSystemStructure

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv.BusemannSystem.ForwardClosureLemmas

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates

variable {𝔏 : Type*} [CompleteValuedLattice 𝔏] {X : Type*} [MetricSpace X]


variable (S : BusemannSystem 𝔏 X)

theorem reachable_within_mono (IsAdmissibleExtension : Set (Filtration2 𝔏)) (n : X) {k k' : ℕ} (h : k ≤ k') :
    S.reachableWithin IsAdmissibleExtension n k ⊆ S.reachableWithin IsAdmissibleExtension n k' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans fun m hm => Or.inl hm

theorem forwardClosure_trans (IsAdmissibleExtension : Set (Filtration2 𝔏)) {n m : X} {j : ℕ} (hm : m ∈ S.reachableWithin IsAdmissibleExtension n j) (i : ℕ) :
    S.reachableWithin IsAdmissibleExtension m i ⊆ S.reachableWithin IsAdmissibleExtension n (j + i) := by
  induction i with
  | zero =>
    intro μ hμ
    have h : μ = m := hμ
    subst h
    exact hm
  | succ i ih =>
    rintro μ (hμ | ⟨n', hn', z, hz, rfl⟩)
    · exact Or.inl (ih hμ)
    · exact Or.inr ⟨n', ih hn', z, hz, rfl⟩

theorem mem_forwardClosure_two {IsAdmissibleExtension : Set (Filtration2 𝔏)} {Λ μ : X} (hμ : μ ∈ S.reachableWithin IsAdmissibleExtension Λ 2) :
    μ = Λ ∨ (∃ z ∈ IsAdmissibleExtension, μ = S.R Λ z) ∨ ∃ z ∈ IsAdmissibleExtension, ∃ w ∈ IsAdmissibleExtension, μ = S.R (S.R Λ z) w := by
  rcases hμ with (hμ | ⟨n', hn', z, hz, rfl⟩) | ⟨n', hn', w, hw, rfl⟩
  · exact Or.inl hμ
  · have h : n' = Λ := hn'
    subst h
    exact Or.inr (Or.inl ⟨z, hz, rfl⟩)
  · rcases hn' with hn' | ⟨n'', hn'', z, hz, rfl⟩
    · have h : n' = Λ := hn'
      subst h
      exact Or.inr (Or.inl ⟨w, hw, rfl⟩)
    · have h : n'' = Λ := hn''
      subst h
      exact Or.inr (Or.inr ⟨z, hz, w, hw, rfl⟩)

theorem abs_sub_b_le_norm_mul_dist2 {m m' : X} (hm : m ∈ S.Z) (hm' : m' ∈ S.Z) {y : Filtration2 𝔏} (hy : HasZeroFirstMoment y) :
    |S.b y m - S.b y m'| ≤ norm2 y * dist m m' := by
  have h0 : HasZeroFirstMoment (0 : Filtration2 𝔏) := Filtration2.first_moment_eq_zero2
  have h := S.mixed_difference_bound m hm m' hm' y 0 hy h0
  rw [S.b_zero m hm, S.b_zero m' hm', sub_zero, sub_zero] at h
  exact h

end ZetaTheory.ScalarExtensionEquiv.BusemannSystem.ForwardClosureLemmas
