/- Reading edition
Establishes that the renaming-group action commutes with prefix lift sums and that
isometries fixing zero preserve the norm from zero, and it bounds the distance between
prefix sums whose inputs depend on disjoint index sets.
-/

module

public import P.Zeta.S.StackedFamilyDefinitions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag.PushedEvalPathApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate ZetaTheory.GradedFlag ZetaTheory.GradedFlag.StackedFamilyDefinitions

variable {w : ZeroEstimates.Setup2}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem smul_prefix_lift_sum_eq (g : RenamingGroup) (P : Nat.Primes) (ρ₀ : ℝ≥0) (A : SampleDomain → ∀ α, ZMod (Q α)) (hA : Loc A) :
    g • prefixLiftSum (w := w) P ρ₀ A = prefixLiftSum (w := w) P ρ₀ (rename2 g A) := by
  unfold prefixLiftSum
  rw [smul_box2, smul_finset_box_sum, smul_comm, smul_partitionElement g hA]
  congr 2
  funext i
  rw [smul_partitionElement g (Z := fun o => prefixRestrict i (A o)) (hA.comp (prefixRestrict i))]
  rfl

theorem normFromZero_smul_eq2 {X : Type} [MetricSpace X] [MetricCone X] [MulAction RenamingGroup X] [IsIsometricSMul RenamingGroup X] (g : RenamingGroup)
    (x : X) (h0 : g • (0 : X) = 0) : norm2 (g • x) = norm2 x := by
  have h := dist_smul g x 0
  rw [h0] at h
  simpa [norm2] using h

theorem prefix_sum_dist_of_disjoint_support (P : Nat.Primes) (ρ₀ : ℝ≥0) (X : SampleDomain → ∀ α, ZMod (Q' α)) (A₁ A₂ : SampleDomain → ∀ α, ZMod (Q α))
    (h₁ : Uniform2 (pair2 X A₁)) (h₂ : Uniform2 (pair2 X A₂)) {I I₁ : Finset CoordSlot} (hd : Disjoint I I₁)
    (hI : DependsOn (pair2 X A₁) (I : Set CoordSlot)) (hI₁ : DependsOn A₂ (I₁ : Set CoordSlot)) :
    dist (prefixLiftSum (w := w) P ρ₀ A₁) (prefixLiftSum (w := w) P ρ₀ A₂) ≤
      Real.sqrt 2 * norm2 (prefixLiftSum (w := w) P ρ₀ A₁) := by
  have hA₁ : Uniform2 A₁ := Uniform2.snd h₁
  have hA₂ : Uniform2 A₂ := Uniform2.snd h₂
  have hL₁ : Loc A₁ := hA₁.1
  obtain ⟨g, hg⟩ := Uniform2.conj hA₁ hA₂
  set y₁ := prefixLiftSum (w := w) P ρ₀ A₁ with hy₁
  set y₂ := prefixLiftSum (w := w) P ρ₀ A₂ with hy₂
  have hgy : g • y₁ = y₂ := by rw [hy₁, smul_prefix_lift_sum_eq g P ρ₀ A₁ hL₁, hg]
  have hn : norm2 y₂ = norm2 y₁ := by rw [← hgy]; exact normFromZero_smul_eq2 g y₁ (action_zero g)
  have hfix : Invariant2 A₁ y₁ := fun g' hg' => by rw [hy₁, smul_prefix_lift_sum_eq g' P ρ₀ A₁ hL₁, hg']
  have hind : Indep (pair2 X A₁) A₂ := indep_of_disjoint_supports hI hI₁ hd
  have hsnd : determinedBy A₁ (pair2 X A₁) := fun _ _ h => congrArg Prod.snd h
  have hEachGramZero : ∀ i, pairing2 y₁ (partitionValue (w.core P).W' fun o => prefixRestrict i (A₂ o)) = 0 := fun i =>
    (gram_pair_of_indep_fixed (hind.mono hsnd (fun _ _ h => congrArg (prefixRestrict i) h)) hfix).2
  have hlast : pairing2 y₁ (partitionValue (w.core P).W' A₂) = 0 := (gram_pair_of_indep_fixed (hind.mono hsnd (fun _ _ h => h)) hfix).2
  have hip : 0 ≤ pairing2 y₁ y₂ := by
    have e1 := inner_box_left_of_compatible y₁ (coneSum (Finset.range r) fun i => partitionValue (w.core P).W' fun o => prefixRestrict i (A₂ o))
      (ρ₀ • partitionValue (w.core P).W' A₂)
    have e2 := AuxiliaryTheory.PrimeCoordinates.sum_inner_le_inner_finset_box_sum y₁ (Finset.range r) fun i => partitionValue (w.core P).W' fun o => prefixRestrict i (A₂ o)
    have hScaledGramZero : pairing2 y₁ (ρ₀ • partitionValue (w.core P).W' A₂) = 0 := by
      have := inner_smul_smul 1 ρ₀ y₁ (partitionValue (w.core P).W' A₂)
      rw [one_smul, hlast] at this
      simpa using this
    have hSumGramZero : ∑ i ∈ Finset.range r, pairing2 y₁ (partitionValue (w.core P).W' fun o => prefixRestrict i (A₂ o)) = 0 :=
      Finset.sum_eq_zero fun i _ => hEachGramZero i
    have hYTwoDecomp : y₂ = (coneSum (Finset.range r) fun i => partitionValue (w.core P).W' fun o => prefixRestrict i (A₂ o)) ⊞₂
      ρ₀ • partitionValue (w.core P).W' A₂ := rfl
    rw [hYTwoDecomp]
    linarith
  have hDistFormula := dist_sq_eq_norm_sq_sub_inner y₁ y₂
  have hsq : dist y₁ y₂ ^ 2 ≤ (Real.sqrt 2 * norm2 y₁) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), hDistFormula, hn]
    linarith
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) (normOf_nonneg _))).2

end ZetaTheory.GradedFlag.PushedEvalPathApproximation
