/- Reading edition
Shows box folds preserve stabiliser-fixedness and that for disjointly supported layer
families two box sums combine into one box sum of pairwise boxes.
-/

module
public import P.Zeta.W.WeightTableLayerDefinitions
public import P.Zeta.B.BoxClosureFixedPolarFacts
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.LayerDecomposition.MonomialConstruction2

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.GridApproximation ZetaTheory.LayerDecomposition
open ZeroEstimates ZeroEstimates.Cone AuxiliaryTheory.PrimeCoordinates.Locality CompleteCATZeroSpace ZetaTheory.LayerDecomposition.BoxClosurePolarity

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ}
  {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}

theorem foldr_map_box_fixed {κ : Type} {Γ : Type} {V : SampleDomain → Γ} (x : κ → W.M.F) (hx : ∀ k, Invariant2 V (x k))
    (l : List κ) : Invariant2 V ((l.map x).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact (stabilizer_fixed_closed_subcone V).1.zero
  | cons k l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact fixedByStabilizer_add (hx k) ih

theorem boxSum_box_boxSum_eq (hW : ZeroEstimates.StandardWindowConventions) (hn : 1 ≤ n) {Z₁ : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}
    (hZAux5 : Uniform2 fun ω => (Z ω, Z₁ ω)) {κ : Type} (s : Finset κ) (I : κ → Set ℝ)
    (hI : ∀ k, MeasurableSet (I k)) (hdis : Set.PairwiseDisjoint (s : Set κ) I) (t m : κ → ProfileFamily r)
    (ht : ∀ k, IsDecreasingTable n (t k)) (hm : ∀ k, IsDecreasingTable n (m k)) (hIndexed : ∀ k, supportedIn (I k) (t k))
    (hFactorNeZero6 : ∀ k, supportedIn (I k) (m k)) (u : κ → IntegralProjectivePoint) :
    coneSum s (fun k => nodeShellPoint S n (t k) Z (u k)) ⊞₂ coneSum s (fun k => nodeShellPoint S n (m k) Z₁ (u k)) =
      coneSum s fun k => nodeShellPoint S n (t k) Z (u k) ⊞₂ nodeShellPoint S n (m k) Z₁ (u k) := by
  classical
  obtain ⟨hFirst, hSecond, hind⟩ := nondegenerate_pair_iff.1 hZAux5
  have hoff : ∀ (l : List κ) (k : κ), k ∉ l → k ∈ s → (∀ j ∈ l, j ∈ s) → ∀ j ∈ l, supportedIn (I k)ᶜ (t j) := by
    intro l k hkNotMem hkMem hs j hj i a μ hμ
    have hjk : j ≠ k := fun h => hkNotMem (h ▸ hj)
    have hd : Disjoint (I j) (I k) := hdis (Finset.mem_coe.2 (hs j hj)) (Finset.mem_coe.2 hkMem) hjk
    exact hIndexed j i a μ fun hMem => Set.disjoint_left.1 hd hMem (by simpa using hμ)
  have hN : ∀ l : List κ, l.Nodup → (∀ k ∈ l, k ∈ s) →
      InFixedPolar ((l.map fun k => nodeShellPoint S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _ _ q _; simp
    | cons k l ih =>
      intro hnd hs
      have hNodup := List.nodup_cons.1 hnd
      have hs' : ∀ j ∈ l, j ∈ s := fun j hj => hs j (by simp [hj])
      simp only [List.map_cons, List.foldr_cons]
      exact inFixedPolar_box_of_split_support S hW hFirst (hI k) ⟨t k, u k, ht k, hIndexed k, rfl⟩
        (foldr_box_zero_or_boxClosure S t ht u (I k)ᶜ l (hoff l k hNodup.1 (hs k (by simp)) hs')) (ih hNodup.2 hs')
  have hNodupSum : ∀ l : List κ, l.Nodup → (∀ k ∈ l, k ∈ s) →
      (l.map fun k => nodeShellPoint S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0 ⊞₂
          (l.map fun k => nodeShellPoint S n (m k) Z₁ (u k)).foldr (· ⊞₂ ·) 0 =
        (l.map fun k => nodeShellPoint S n (t k) Z (u k) ⊞₂ nodeShellPoint S n (m k) Z₁ (u k)).foldr (· ⊞₂ ·) 0 := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons k l ih =>
      intro hnd hs
      have hNodup := List.nodup_cons.1 hnd
      have hs' : ∀ j ∈ l, j ∈ s := fun j hj => hs j (by simp [hj])
      have hFoldInPolar : InFixedPolar (((k :: l).map fun k => nodeShellPoint S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) := hN _ hnd hs
      simp only [List.map_cons, List.foldr_cons] at hFoldInPolar ⊢
      rw [← ih hNodup.2 hs']
      exact (indep_product_formulas hind (nodeShellPoint_inFixedPolar S (ht k) hFirst (u k)) (hN l hNodup.2 hs') hFoldInPolar (nodeShellPoint_fixedByStabilizer S (ht k) hFirst (u k))
        (foldr_map_box_fixed _ (fun j => nodeShellPoint_fixedByStabilizer S (ht j) hFirst (u j)) l) (nodeShellPoint_fixedByStabilizer S (hm k) hSecond (u k))
        (foldr_map_box_fixed _ (fun j => nodeShellPoint_fixedByStabilizer S (hm j) hSecond (u j)) l)).2.2.symm
  simp only [coneSum]
  exact hNodupSum s.toList (Finset.nodup_toList s) fun k hk => Finset.mem_toList.1 hk

end ZetaTheory.LayerDecomposition.MonomialConstruction2
