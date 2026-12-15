/- Reading edition
Shows that box sums of shell filtrations over disjoint open windows have finite degree,
subadditive degree, fixed fibres, the expected generic fibres, and superadditive Gram
pairings.
-/

module
public import P.Zeta.L.ListSumsOfRestrictedTables
public import P.Zeta.P.PositivityOfLocalGram
public import P.Zeta.S.ShellFiltrationExistence
public import P.ZeroEstimates.P.ProfileSuperpositionAndGramFormulas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.RenamingEquivariance
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone AuxiliaryTheory.LocalModels ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n r : ℕ}
  {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}

def listBoxSum {α : Type} (l : List α) (u : α → FrobeniusProjectiveFiltration p W.M) : FrobeniusProjectiveFiltration p W.M := (l.map u).foldr (· ⊞₂ ·) 0

private theorem listBoxSum_cons {α : Type} (a : α) (l : List α) (u : α → FrobeniusProjectiveFiltration p W.M) :
    listBoxSum (a :: l) u = u a ⊞₂ listBoxSum l u := rfl

private theorem zero_genericFiber (s : OnePoint (PrimeFieldClosure p)) : (0 : FrobeniusProjectiveFiltration p W.M).eval2 s = 0 := by
  simpa using ProjectiveFiltration.eval_smul_of_ne_zero (0 : FrobeniusProjectiveFiltration p W.M) s 0

private theorem zero_finiteDegree_degree : (0 : FrobeniusProjectiveFiltration p W.M).HasFiniteDegree2 ∧ (0 : FrobeniusProjectiveFiltration p W.M).degree4 = 0 := by
  have h := ProjectiveFiltration.extended_degree_smul (ξ := (0 : FrobeniusProjectiveFiltration p W.M)) (a := 0)
  simp only [MetricCone.zero_smul2, ENNReal.coe_zero, zero_mul] at h
  exact ⟨by simp [ProjectiveFiltration.HasFiniteDegree2, h], by simp [ProjectiveFiltration.degree4, h]⟩

private theorem listBoxSum_shell_properties_aux (hDataZ : Uniform2 Z) {ι : Type} {U : ι → Set ℝ} {c : ι → Fin (r + 1) → ℕ → ℝ≥0}
    {T : ι → FrobeniusProjectiveFiltration p W.M} (l : List ι) (hl : l.Nodup) (hU : ∀ k ∈ l, IsOpen (U k))
    (hUI : ∀ k ∈ l, U k ⊆ admissibleWindow p) (hPairwiseDisjoint2 : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k'))
    (hc : ∀ k ∈ l, IsTruncatedAntitone n (c k)) (hFibreProp : ∀ k ∈ l, isInterlaced p (windowProfileFamily2 (c k) (U k)))
    (hT : ∀ k ∈ l, IsShellFiltration S n (U k) Z 0 (c k) (T k)) :
    (listBoxSum l T).HasFiniteDegree2 ∧ (listBoxSum l T).degree4 ≤ (l.map fun k => (T k).degree4).sum ∧
      (∀ g : RenamingGroup, rename2 g Z = Z → ProjectiveFiltration.hom (W.act.hom g) (W.hActDim g Unit) (listBoxSum l T) = listBoxSum l T) ∧
      (∀ v : IntegralProjectivePoint, (listBoxSum l T).eval2 (IntegralProjectivePoint.point2 p v) = nodeShellPoint S n (listTableSum l c U) Z v) ∧
      ∀ ξ : FrobeniusProjectiveFiltration p W.M, (l.map fun k => pairing2 ξ (T k)).sum ≤ pairing2 ξ (listBoxSum l T) := by
  induction l with
  | nil =>
    obtain ⟨zeroBox, h0d⟩ := zero_finiteDegree_degree (p := p) (W := W)
    refine ⟨zeroBox, by simp [listBoxSum, h0d], fun g _ => Filtration2.map_zero3 _ _ _, fun v => ?_, fun ξ => ?_⟩
    · simp only [shellPoint_listTableSum S hDataZ [] (by simp) (by simp) (by simp) v, List.map_nil, List.foldr_nil]
      exact zero_genericFiber _
    · simp [listBoxSum]
  | cons a l ih =>
    have ha : a ∈ a :: l := List.mem_cons_self ..
    have hsub : ∀ k ∈ l, k ∈ a :: l := fun k hk => List.mem_cons_of_mem a hk
    have hna : a ∉ l := (List.nodup_cons.1 hl).1
    have hUMeasurable : ∀ k ∈ a :: l, MeasurableSet (U k) := fun k hk => (hU k hk).measurableSet
    obtain ⟨tailBox, hTailBoxEq, hTailBoxAux, ihn, ihp⟩ := ih (List.nodup_cons.1 hl).2
      (fun k hk => hU k (hsub k hk)) (fun k hk => hUI k (hsub k hk))
      (fun k hk k' hk' => hPairwiseDisjoint2 k (hsub k hk) k' (hsub k' hk')) (fun k hk => hc k (hsub k hk))
      (fun k hk => hFibreProp k (hsub k hk)) (fun k hk => hT k (hsub k hk))
    have hTa := hT a ha
    rw [listBoxSum_cons]
    refine ⟨hTa.hasFiniteDegree.box tailBox, ?_, ?_, ?_, ?_⟩
    · have hb : (T a ⊞₂ listBoxSum l T).extendedDegree ≤ (T a).extendedDegree + (listBoxSum l T).extendedDegree := ProjectiveFiltration.extendedDegree_box_le _ _
      have h1 : (T a ⊞₂ listBoxSum l T).degree4 ≤ (T a).degree4 + (listBoxSum l T).degree4 := by
        unfold ProjectiveFiltration.degree4
        rw [← ENNReal.toReal_add hTa.hasFiniteDegree tailBox]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hTa.hasFiniteDegree, tailBox⟩) hb
      simp only [List.map_cons, List.sum_cons]
      linarith
    · intro g hg
      have hActEqSmul : ∀ y : W.M.F, FiniteRankModel.mapFiltration (W.act.hom g) (W.hActDim g Unit) y = g • y := fun y => rfl
      rw [ZeroEstimates.Independence5.map_join, hTailBoxAux g hg]
      congr 1
      exact ProjectiveFiltration.ext_genericFiber _ _ fun t => by rw [ProjectiveFiltration.generic_fiber_hom, hActEqSmul]; exact hTa.fix t g hg
    · intro v
      have hHeadTailZero : tableGram p n (windowProfileFamily2 (c a) (U a)) (listTableSum l c U) = 0 := by
        rw [tableGram_listTableSum_right l (fun k hk => hc k (hsub k hk)) (fun k hk => hUMeasurable k (hsub k hk))
          (fun k hk => hUI k (hsub k hk)) (isDecreasingTable_restrict (hc a ha) (hUMeasurable a ha) (hUI a ha))]
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
        exact tableGram_disjoint_eq_zero (hPairwiseDisjoint2 a ha k (hsub k hk) fun e => hna (by subst e; exact hk)) _ _
      have hHeadTailGramNonneg : 0 ≤ pairing2 (T a) (listBoxSum l T) := by
        refine le_trans ?_ (ihp (T a))
        refine List.sum_nonneg fun x hx => ?_
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
        exact gram_nonneg_of_fixed_positive hDataZ.1 hTa.fix (hT k (hsub k hk)).pos
      have hFiberAtV := hTa.hFiberEq (hFibreProp a ha) v
      have hFiberGramLeGram : pairing2 ((T a).eval2 (IntegralProjectivePoint.point2 p v)) ((listBoxSum l T).eval2 (IntegralProjectivePoint.point2 p v)) ≤ pairing2 (T a) (listBoxSum l T) := by
        rw [hFiberAtV, ihn v, gram_nodeShellPoint_same S (isDecreasingTable_restrict (hc a ha) (hUMeasurable a ha) (hUI a ha))
          (isDecreasingTable_listTableSum l (fun k hk => hc k (hsub k hk)) (fun k hk => hUMeasurable k (hsub k hk))
            (fun k hk => hUI k (hsub k hk))) hDataZ v, hHeadTailZero]
        exact hHeadTailGramNonneg
      have hR : nodeShellPoint S n (listTableSum (a :: l) c U) Z v =
          nodeShellPoint S n (windowProfileFamily2 (c a) (U a)) Z v ⊞₂ nodeShellPoint S n (listTableSum l c U) Z v := by
        simp only [shellPoint_listTableSum S hDataZ (a :: l) hc hUMeasurable hUI v,
          shellPoint_listTableSum S hDataZ l (fun k hk => hc k (hsub k hk)) (fun k hk => hUMeasurable k (hsub k hk))
            (fun k hk => hUI k (hsub k hk)) v, List.map_cons, List.foldr_cons]
      rw [ProjectiveFiltration.genericFiber_box_of_gram_le _ _ _ hFiberGramLeGram, hFiberAtV, ihn v, hR]
    · intro ξ
      simp only [List.map_cons, List.sum_cons]
      have h1 := ihp ξ
      have h2 := MetricCone.inner_box_left_of_compatible ξ (T a) (listBoxSum l T)
      linarith

theorem listBoxSum_shell_properties (hDataZ : Uniform2 Z) {ι : Type} (l : List ι) (hl : l.Nodup) {U : ι → Set ℝ}
    (hU : ∀ k ∈ l, IsOpen (U k)) (hUI : ∀ k ∈ l, U k ⊆ admissibleWindow p)
    (hPairwiseDisjoint2 : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k'))
    {c : ι → Fin (r + 1) → ℕ → ℝ≥0} (hc : ∀ k ∈ l, IsTruncatedAntitone n (c k))
    (hFibreProp : ∀ k ∈ l, isInterlaced p (windowProfileFamily2 (c k) (U k))) {T : ι → FrobeniusProjectiveFiltration p W.M}
    (hT : ∀ k ∈ l, IsShellFiltration S n (U k) Z 0 (c k) (T k)) :
    (listBoxSum l T).HasFiniteDegree2 ∧ (listBoxSum l T).degree4 ≤ (l.map fun k => (T k).degree4).sum ∧
      (∀ s, Invariant2 Z ((listBoxSum l T).eval2 s)) ∧
      (∀ v : IntegralProjectivePoint, (listBoxSum l T).eval2 (IntegralProjectivePoint.point2 p v) = nodeShellPoint S n (listTableSum l c U) Z v) ∧
      ∀ ξ : FrobeniusProjectiveFiltration p W.M, (l.map fun k => pairing2 ξ (T k)).sum ≤ pairing2 ξ (listBoxSum l T) := by
  obtain ⟨hf, hd, hh, hn, hp⟩ := listBoxSum_shell_properties_aux S hDataZ l hl hU hUI hPairwiseDisjoint2 hc hFibreProp hT
  refine ⟨hf, hd, fun s g hg => ?_, hn, hp⟩
  calc g • (listBoxSum l T).eval2 s = FiniteRankModel.mapFiltration (W.act.hom g) (W.hActDim g Unit) ((listBoxSum l T).eval2 s) := rfl
    _ = (ProjectiveFiltration.hom (W.act.hom g) (W.hActDim g Unit) (listBoxSum l T)).eval2 s := (ProjectiveFiltration.generic_fiber_hom _ _ _ _).symm
    _ = (listBoxSum l T).eval2 s := by rw [hh g hg]

end ZetaTheory.ProjectiveLineShells.RenamingEquivariance
