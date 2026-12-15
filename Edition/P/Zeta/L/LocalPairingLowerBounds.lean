/- Reading edition
Bounds sums of Gram pairings of shell filtrations over disjoint windows by the local
pairing at a finite node or at infinity, under gap and dominance hypotheses.
-/

module
public import P.Zeta.L.ListSumsOfRestrictedTables
public import P.Zeta.P.PositivityOfLocalGram
public import P.Zeta.L.LocalPairingDifferenceBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.RenamingEquivariance
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone AuxiliaryTheory.LocalModels ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n r : ℕ}
  {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}

theorem sum_gram_le_localPairing_some (hW : ZeroEstimates.StandardWindowConventions) (hDataZ : Uniform2 Z) {ι : Type} (l : List ι) (hl : l.Nodup) {U : ι → Set ℝ}
    (hU : ∀ k ∈ l, IsOpen (U k)) (hUI : ∀ k ∈ l, U k ⊆ admissibleWindow p)
    (hPairwiseDisjoint3 : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k'))
    {d : ι → Fin (r + 1) → ℕ → ℝ≥0} (hd : ∀ k ∈ l, IsTruncatedAntitone n (d k))
    (hgd : ∀ k ∈ l, isGapBounded p (indicatorWeight (U k)) (windowProfileFamily2 (d k) (U k))) {v : ℤ} {τ : ι → FrobeniusProjectiveFiltration p W.M}
    (hτ : ∀ k ∈ l, IsShellFiltration S n (U k) Z v (d k) (τ k)) {w : FrobeniusProjectiveFiltration p W.M} (hw : w.HasFiniteDegree2) :
    (l.map fun k => pairing2 (τ k) w).sum ≤ ProjectiveFiltration.localPairing (IntegralProjectivePoint.point2 p (some v)) (nodeShellPoint S n (listTableSum l d U) Z (some v)) w := by
  induction l with
  | nil =>
    have h0 : IsDecreasingTable n (listTableSum ([] : List ι) d U) := isDecreasingTable_listTableSum (p := p) [] (by simp) (by simp) (by simp)
    have hz : nodeShellPoint S n (listTableSum ([] : List ι) d U) Z (some v) = 0 := by
      have h := windowTerm_smul S h0 0 hDataZ (some v)
      have e : (0 : ℝ≥0) • listTableSum ([] : List ι) d U = listTableSum ([] : List ι) d U := by simp [listTableSum]
      rw [e] at h
      simpa using h
    rw [hz, ProjectiveFiltration.local_pairing_zero_left]
    simp
  | cons a l ih =>
    have hANotMem : a ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    have hAMem8 : a ∈ a :: l := List.mem_cons_self ..
    have hsub : ∀ k ∈ l, k ∈ a :: l := fun k hk => List.mem_cons_of_mem a hk
    have hPairAdmissible : IsDecreasingTable n (windowProfileFamily2 (d a) (U a)) := isDecreasingTable_restrict (hd a hAMem8) (hU a hAMem8).measurableSet (hUI a hAMem8)
    have hListAdmissible : IsDecreasingTable n (listTableSum l d U) := isDecreasingTable_listTableSum l (fun k hk => hd k (hsub k hk))
      (fun k hk => (hU k (hsub k hk)).measurableSet) (fun k hk => hUI k (hsub k hk))
    have hsum : listTableSum (a :: l) d U = windowProfileFamily2 (d a) (U a) + listTableSum l d U := by simp [listTableSum]
    have hMeasurable2 : nodeShellPoint S n (listTableSum (a :: l) d U) Z (some v) =
        nodeShellPoint S n (listTableSum l d U) Z (some v) ⊞₂ finiteShellPoint S n (windowProfileFamily2 (d a) (U a)) Z v := by
      rw [hsum, nodeShellPoint_add S hPairAdmissible hListAdmissible hDataZ, box_comm]
      rfl
    have hGramZero10 : pairing2 (nodeShellPoint S n (listTableSum l d U) Z (some v)) (finiteShellPoint S n (windowProfileFamily2 (d a) (U a)) Z v) = 0 := by
      have h1 := gram_nodeShellPoint_same S hListAdmissible hPairAdmissible hDataZ (some v)
      rw [show finiteShellPoint S n (windowProfileFamily2 (d a) (U a)) Z v = nodeShellPoint S n (windowProfileFamily2 (d a) (U a)) Z (some v) from rfl, h1,
        tableGram_listTableSum_left l (fun k hk => hd k (hsub k hk)) (fun k hk => (hU k (hsub k hk)).measurableSet)
          (fun k hk => hUI k (hsub k hk)) hPairAdmissible]
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      exact tableGram_disjoint_eq_zero (hPairwiseDisjoint3 k (hsub k hk) a hAMem8 fun h => hANotMem (h ▸ hk)) _ _
    have hpos : 0 ≤ pairing2 (ProjectiveFiltration.constantLift _ (nodeShellPoint S n (listTableSum l d U) Z (some v))) (τ a) :=
      (hτ a hAMem8).pos _ ((nodeShellPoint_fixedByStabilizer S hListAdmissible hDataZ (some v)).fixed_by_finite_coord_stabilizer hDataZ.1)
    have hHeadEstimate := local_pairing_difference_lower_bound S hW (hU a hAMem8) (hUI a hAMem8) hDataZ (hd a hAMem8) (hgd a hAMem8) (hτ a hAMem8) hw
      (z₀ := nodeShellPoint S n (listTableSum l d U) Z (some v)) (by rw [hGramZero10]; exact hpos)
    have ih' := ih hl' (fun k hk => hU k (hsub k hk)) (fun k hk => hUI k (hsub k hk))
      (fun k hk k' hk' => hPairwiseDisjoint3 k (hsub k hk) k' (hsub k' hk')) (fun k hk => hd k (hsub k hk))
      (fun k hk => hgd k (hsub k hk)) (fun k hk => hτ k (hsub k hk))
    rw [List.map_cons, List.sum_cons, hMeasurable2]
    linarith

theorem sum_gram_le_localPairing_none (hW : ZeroEstimates.StandardWindowConventions) (hDataZ : Uniform2 Z) {ι : Type} (l : List ι) (hl : l.Nodup) {U : ι → Set ℝ}
    (hU : ∀ k ∈ l, IsOpen (U k)) (hUI : ∀ k ∈ l, U k ⊆ admissibleWindow p)
    (hPairwiseDisjoint3 : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k'))
    {d : ι → Fin (r + 1) → ℕ → ℝ≥0} (hd : ∀ k ∈ l, IsTruncatedAntitone n (d k)) (hfd : ∀ k ∈ l, isModuliDominated p (windowProfileFamily2 (d k) (U k)))
    (hgd : ∀ k ∈ l, isGapBounded p (indicatorWeight (U k)) (windowProfileFamily2 (d k) (U k))) {v : ℤ} {τ : ι → FrobeniusProjectiveFiltration p W.M}
    (hτ : ∀ k ∈ l, IsShellFiltration S n (U k) Z v (d k) (τ k)) {w : FrobeniusProjectiveFiltration p W.M} (hw : w.HasFiniteDegree2) :
    (l.map fun k => pairing2 (τ k) w).sum ≤ ProjectiveFiltration.localPairing (IntegralProjectivePoint.point2 p none) (nodeShellPoint S n (listTableSum l d U) Z none) w := by
  induction l with
  | nil =>
    have h0 : IsDecreasingTable n (listTableSum ([] : List ι) d U) := isDecreasingTable_listTableSum (p := p) [] (by simp) (by simp) (by simp)
    have hz : nodeShellPoint S n (listTableSum ([] : List ι) d U) Z none = 0 := by
      have h := windowTerm_smul S h0 0 hDataZ none
      have e : (0 : ℝ≥0) • listTableSum ([] : List ι) d U = listTableSum ([] : List ι) d U := by simp [listTableSum]
      rw [e] at h
      simpa using h
    rw [hz, ProjectiveFiltration.local_pairing_zero_left]
    simp
  | cons a l ih =>
    have hANotMem : a ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    have hAMem8 : a ∈ a :: l := List.mem_cons_self ..
    have hsub : ∀ k ∈ l, k ∈ a :: l := fun k hk => List.mem_cons_of_mem a hk
    have hPairAdmissible : IsDecreasingTable n (windowProfileFamily2 (d a) (U a)) := isDecreasingTable_restrict (hd a hAMem8) (hU a hAMem8).measurableSet (hUI a hAMem8)
    have hListAdmissible : IsDecreasingTable n (listTableSum l d U) := isDecreasingTable_listTableSum l (fun k hk => hd k (hsub k hk))
      (fun k hk => (hU k (hsub k hk)).measurableSet) (fun k hk => hUI k (hsub k hk))
    have hsum : listTableSum (a :: l) d U = windowProfileFamily2 (d a) (U a) + listTableSum l d U := by simp [listTableSum]
    have hMeasurable2 : nodeShellPoint S n (listTableSum (a :: l) d U) Z none =
        nodeShellPoint S n (listTableSum l d U) Z none ⊞₂ infinityShellPoint S n (windowProfileFamily2 (d a) (U a)) Z := by
      rw [hsum, nodeShellPoint_add S hPairAdmissible hListAdmissible hDataZ, box_comm]
      rfl
    have hGramZero10 : pairing2 (nodeShellPoint S n (listTableSum l d U) Z none) (infinityShellPoint S n (windowProfileFamily2 (d a) (U a)) Z) = 0 := by
      have h1 := gram_nodeShellPoint_same S hListAdmissible hPairAdmissible hDataZ none
      rw [show infinityShellPoint S n (windowProfileFamily2 (d a) (U a)) Z = nodeShellPoint S n (windowProfileFamily2 (d a) (U a)) Z none from rfl, h1,
        tableGram_listTableSum_left l (fun k hk => hd k (hsub k hk)) (fun k hk => (hU k (hsub k hk)).measurableSet)
          (fun k hk => hUI k (hsub k hk)) hPairAdmissible]
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      exact tableGram_disjoint_eq_zero (hPairwiseDisjoint3 k (hsub k hk) a hAMem8 fun h => hANotMem (h ▸ hk)) _ _
    have hpos : 0 ≤ pairing2 (ProjectiveFiltration.constantLift _ (nodeShellPoint S n (listTableSum l d U) Z none)) (τ a) :=
      (hτ a hAMem8).pos _ ((nodeShellPoint_fixedByStabilizer S hListAdmissible hDataZ none).fixed_by_finite_coord_stabilizer hDataZ.1)
    have hHeadEstimate := local_pairing_diff_lower_bound_infty S hW (hU a hAMem8) (hUI a hAMem8) hDataZ (hd a hAMem8) (hfd a hAMem8) (hgd a hAMem8) (hτ a hAMem8) hw
      (z₀ := nodeShellPoint S n (listTableSum l d U) Z none) (by rw [hGramZero10]; exact hpos)
    have ih' := ih hl' (fun k hk => hU k (hsub k hk)) (fun k hk => hUI k (hsub k hk))
      (fun k hk k' hk' => hPairwiseDisjoint3 k (hsub k hk) k' (hsub k' hk')) (fun k hk => hd k (hsub k hk))
      (fun k hk => hfd k (hsub k hk)) (fun k hk => hgd k (hsub k hk)) (fun k hk => hτ k (hsub k hk))
    rw [List.map_cons, List.sum_cons, hMeasurable2]
    have hNoneEqInfty : IntegralProjectivePoint.point2 p none = OnePoint.infty := rfl
    rw [hNoneEqInfty] at ih'
    rw [hNoneEqInfty]
    linarith

end ZetaTheory.ProjectiveLineShells.RenamingEquivariance
