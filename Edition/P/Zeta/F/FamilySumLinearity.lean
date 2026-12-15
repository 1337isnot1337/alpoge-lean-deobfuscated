/- Reading edition
Shows box sums commute for independent components, family sums respect decompositions of
transfer families into scaled pieces, and squared distances between family sums split
coordinatewise.
-/

module

public import P.Zeta.P.ProfileFramesAndLiftedInputs
public import P.ZeroEstimates.I.IndependentBoxSumIdentities
public import P.ZeroEstimates.S.SupportedDegreeZeroSplitting

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.FamilySumApprox

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable (w : Setup2) {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

private theorem finset_box_sum_foldr_box_comm2 (A : ArithmeticModel) {κ : Type} [Fintype κ] {Γ : κ → Type} {inputFamily : ∀ k, SampleDomain → Γ k}
    (hX : mutuallyIndep inputFamily) {ι : Type} (u : ι → κ → A.M.F) (hu : ∀ l k, u l k ∈ stabilizerSlice A (inputFamily k)) (t : List ι) :
    coneSum Finset.univ (fun k => ((t.map fun l => u l k).foldr (· ⊞₂ ·) 0)) =
      (t.map fun l => coneSum Finset.univ (u l)).foldr (· ⊞₂ ·) 0 := by
  induction t with
  | nil => simpa using finsetBoxSum_zero (s := (Finset.univ : Finset κ)) (u := fun _ => (0 : A.M.F)) (fun _ _ => rfl)
  | cons a t ih =>
    have hmem : ∀ k, (t.map fun l => u l k).foldr (· ⊞₂ ·) 0 ∈ stabilizerSlice A (inputFamily k) := by
      intro k
      clear ih
      induction t with
      | nil => exact (tangent_realization_stabilizer_slice A (inputFamily k)).zero
      | cons b t ih' => exact (tangent_realization_stabilizer_slice A (inputFamily k)).box _ (hu b k) _ ih'
    simp only [List.map_cons, List.foldr_cons]
    rw [← ih, ← (dist_sq_and_box_sum_of_mutually_indep A hX (fun k => hu a k) hmem).2]

private theorem finsetBoxSum_comm_of_indep (A : ArithmeticModel) {κ : Type} [Fintype κ] {Γ : κ → Type} {inputFamily : ∀ k, SampleDomain → Γ k}
    (hX : mutuallyIndep inputFamily) {ι : Type} [Fintype ι] (u : ι → κ → A.M.F) (hu : ∀ l k, u l k ∈ stabilizerSlice A (inputFamily k)) :
    coneSum Finset.univ (fun k => coneSum Finset.univ fun l => u l k) =
      coneSum Finset.univ fun l => coneSum Finset.univ (u l) := by
  exact finset_box_sum_foldr_box_comm2 A hX u hu _

theorem familySum_eq_box_of_decomp {sc sc' : InfiniteDepthScaling} (N L : ℕ) {a : σ → ℕ → ℝ → ℝ≥0} {b : σ → Fin L → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.VanishingWeights sc (q α) (a α)) (hPointwise11 : ∀ α l, w.VanishingWeights sc' (q α) (b α l)) (c : ℝ≥0)
    (hIndexJ : ∀ α (V : SampleDomain → ZMod (q α)), (J α).Y V = coneSum Finset.univ fun l => c • (hPointwise11 α l).Y V)
    (X : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1)) (hX : Uniform2 (fun ω k => X k ω)) :
    w.stackedOutput N J X = coneSum Finset.univ fun l => c • w.stackedOutput N (fun α => hPointwise11 α l) X := by
  obtain ⟨hU, hI⟩ := nondegenerate_family_iff.1 hX
  have hmem : ∀ (l : Fin L) (k : σ × Fin N), c • (hPointwise11 k.1 l).Y (X k) ∈ stabilizerSlice w.A (X k) := fun l k =>
    (tangent_realization_stabilizer_slice w.A (X k)).smul c _ ⟨(hPointwise11 k.1 l).fix _ (hU k), (hPointwise11 k.1 l).mean _ (hU k)⟩
  have e1 : w.stackedOutput N J X = coneSum Finset.univ fun k : σ × Fin N => coneSum Finset.univ fun l => c • (hPointwise11 k.1 l).Y (X k) :=
    finsetBoxSum_congr fun k _ => hIndexJ k.1 (X k)
  rw [e1, finsetBoxSum_comm_of_indep w.A hI (fun l k => c • (hPointwise11 k.1 l).Y (X k)) hmem]
  refine finsetBoxSum_congr fun l _ => ?_
  unfold ZeroEstimates.Setup2.stackedOutput ZeroEstimates.Setup2.combinedApproximant
  rw [AuxiliaryTheory.PrimeCoordinates.smul_box_sum]

theorem dist_familySum_sq_eq_sum {sc sc' : InfiniteDepthScaling} (N : ℕ) {a a' : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc (q α) (a α))
    (J' : ∀ α, w.VanishingWeights sc' (q α) (a' α)) (X : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1))
    (hX : Uniform2 (fun ω k => X k ω)) :
    dist (w.stackedOutput N J X) (w.stackedOutput N J' X) ^ 2 = ∑ k : σ × Fin N, dist ((J k.1).Y (X k)) ((J' k.1).Y (X k)) ^ 2 := by
  obtain ⟨hU, hI⟩ := nondegenerate_family_iff.1 hX
  exact dist_finset_box_sum_sq_eq_sum_of_indep w.A hI _ _ (fun k => ⟨(J k.1).fix _ (hU k), (J k.1).mean _ (hU k)⟩)
    (fun k => ⟨(J' k.1).fix _ (hU k), (J' k.1).mean _ (hU k)⟩)

end ZetaTheory.FamilySumApprox

end
