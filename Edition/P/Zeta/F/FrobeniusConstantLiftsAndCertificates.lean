/- Reading edition
Shows constant lifts along iterated Frobenius respect box sums, distances and zero, bounds
Gram differences by distances, and proves approximate shell certificates exist for
interlaced decreasing tables.
-/

module
public import P.Zeta.A.ApproximateShellCertificate
public import P.Zeta.B.BoxSumsOfShellFiltrations
public import P.Zeta.L.LocalPairingLowerBounds
public import P.Zeta.S.ShellPointLipschitzEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.RenamingEquivariance
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone AuxiliaryTheory.LocalModels ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n r : ℕ}
  {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}

theorem constantLift_box (x y : W.M.F) :
    ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) (x ⊞₂ y) = ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) x ⊞₂ ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) y := by
  refine ProjectiveFiltration.ext_genericFiber _ _ fun s => ?_
  rw [ProjectiveFiltration.genericFiber_constantLift, ProjectiveFiltration.genericFiber_box_of_gram_le]
  · rw [ProjectiveFiltration.genericFiber_constantLift, ProjectiveFiltration.genericFiber_constantLift]
  · rw [ProjectiveFiltration.genericFiber_constantLift, ProjectiveFiltration.genericFiber_constantLift, ProjectiveFiltration.gram_constantLift]

theorem dist_constantLift (x y : W.M.F) :
    dist (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) x) (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) y) = dist x y := by
  have hn : ∀ z : W.M.F, norm2 (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) z) = norm2 z := fun z => by
    rw [← ProjectiveFiltration.normFromZero_genericFiber (ξ := ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) z) (s := OnePoint.infty), ProjectiveFiltration.genericFiber_constantLift]
  have h := dist_sq_eq_norm_sq_sub_inner (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) x) (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) y)
  rw [hn, hn, ProjectiveFiltration.gram_constantLift, ← dist_sq_eq_norm_sq_sub_inner x y] at h
  calc dist (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) x) (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) y)
      = √(dist (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) x) (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) y) ^ 2) :=
        (Real.sqrt_sq dist_nonneg).symm
    _ = √(dist x y ^ 2) := by rw [h]
    _ = dist x y := Real.sqrt_sq dist_nonneg

theorem constantLift_zero : ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) (0 : W.M.F) = 0 := by
  have h := ProjectiveFiltration.constantLift_smul (Λ := FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) (z := (0 : W.M.F)) 0
  simpa using h

theorem gram_sub_le_dist (X X' Y Y' : W.M.F) :
    pairing2 X Y - pairing2 X' Y' ≤ dist X X' * norm2 Y + norm2 X' * dist Y Y' := by
  have h1 := abs_inner_sub_le_norm_mul_dist Y X X'
  have h2 := abs_inner_sub_le_norm_mul_dist X' Y Y'
  rw [inner_comm Y X, inner_comm Y X'] at h1
  have h3 := (abs_le.1 h1).2
  have h4 := (abs_le.1 h2).2
  linarith

theorem sum_gram_constantLift_le {α : Type} (m : List α) (x : α → W.M.F) (ξ : FrobeniusProjectiveFiltration p W.M) :
    (m.map fun k => pairing2 (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) (x k)) ξ).sum ≤
      pairing2 (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) ((m.map x).foldr (· ⊞₂ ·) 0)) ξ := by
  induction m with
  | nil => simp [constantLift_zero]
  | cons a m ih =>
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    rw [constantLift_box]
    have h := inner_box_left_of_compatible ξ (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) (x a))
      (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) ((m.map x).foldr (· ⊞₂ ·) 0))
    rw [inner_comm ξ, inner_comm ξ, inner_comm ξ] at h
    linarith

theorem nonempty_approxShellCertificate (hW : ZeroEstimates.StandardWindowConventions) (hn : 1 ≤ n) (hDataZ : Uniform2 Z) {σ : ProfileFamily r}
    (hσ : IsDecreasingTable n σ) (hScaledAdmissible : isInterlaced p σ) {J : Type} [Fintype J] (y : J → ProfileFamily r) (hy : ∀ j, IsDecreasingTable n (y j))
    {δ : ℝ} (hδ : 0 < δ) : Nonempty (ApproxShellCertificate S n σ Z y δ) := by
  classical
  have hloc : Loc Z := hDataZ.1
  have hNormConst : ∀ {b : ProfileFamily r}, IsDecreasingTable n b → ∀ v w : IntegralProjectivePoint, norm2 (nodeShellPoint S n b Z v) = norm2 (nodeShellPoint S n b Z w) := by
    intro b hb v w
    have h1 := gram_nodeShellPoint_same S hb hb hDataZ v
    have h2 := gram_nodeShellPoint_same S hb hb hDataZ w
    rw [inner_self] at h1 h2
    have h3 := h1.trans h2.symm
    calc norm2 (nodeShellPoint S n b Z v) = √(norm2 (nodeShellPoint S n b Z v) ^ 2) := (Real.sqrt_sq (normOf_nonneg _)).symm
      _ = √(norm2 (nodeShellPoint S n b Z w) ^ 2) := by rw [h3]
      _ = norm2 (nodeShellPoint S n b Z w) := Real.sqrt_sq (normOf_nonneg _)
  have hSigmaRev : IsDecreasingTable n (σ ∘ Fin.rev) := fun i => hσ (Fin.rev i)
  set forwardNorm : ℝ := norm2 (nodeShellPoint S n σ Z none) with hAEval
  set reverseNorm : ℝ := norm2 (nodeShellPoint S n (σ ∘ Fin.rev) Z none) with hARhoLeSq
  set chart_base_eq_zero : ℝ := ∑ j, norm2 (nodeShellPoint S n (y j) Z none) with hySpec2
  have hForwardNormNonneg : 0 ≤ forwardNorm := normOf_nonneg _
  have hReverseNormNonneg : 0 ≤ reverseNorm := normOf_nonneg _
  have hSumNonneg : 0 ≤ chart_base_eq_zero := Finset.sum_nonneg fun j _ => normOf_nonneg _
  have hny : ∀ j (v : IntegralProjectivePoint), norm2 (nodeShellPoint S n (y j) Z v) ≤ chart_base_eq_zero := fun j v => by
    rw [hNormConst (hy j) v none]
    exact Finset.single_le_sum (f := fun j => norm2 (nodeShellPoint S n (y j) Z none)) (fun j _ => normOf_nonneg _)
      (Finset.mem_univ j)
  obtain ⟨firstBound, hKSpec4, hBoundSpec⟩ := exists_cellDim_lipschitz p n r
  obtain ⟨squareCoords, hSquareCoordsSpec, hPairwise⟩ := exists_rhoEnergy_lipschitz p n r
  set M : ℝ := firstBound + squareCoords + 2 * forwardNorm + reverseNorm + 2 * chart_base_eq_zero + 4 with hM
  have hMPos : 0 < M := by rw [hM]; linarith
  set δ₀ : ℝ := min 1 ((δ / M) ^ 2) with hδ₀
  have hDeltaZeroPos : 0 < δ₀ := lt_min one_pos (pow_pos (div_pos hδ hMPos) 2)
  set ε : ℝ := √δ₀ with hε
  have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
  have hEpsLeOne : ε ≤ 1 := by
    rw [hε, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt (min_le_left _ _)
  have hEpsMulLe : ε * M ≤ δ := by
    have h : ε ≤ δ / M := by
      rw [hε]
      calc √δ₀ ≤ √((δ / M) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
        _ = δ / M := Real.sqrt_sq (div_pos hδ hMPos).le
    calc ε * M ≤ δ / M * M := mul_le_mul_of_nonneg_right h hMPos.le
      _ = δ := div_mul_cancel₀ _ hMPos.ne'
  have hEpsMulLeOf : ∀ x, x ≤ M → ε * x ≤ δ := fun x hx => (mul_le_mul_of_nonneg_left hx hε0).trans hEpsMulLe
  have hEpsSqLe : ε * ε ≤ ε := mul_le_of_le_one_right hε0 hEpsLeOne
  let a : Option J → ProfileFamily r := fun o => o.elim σ y
  have ha : ∀ o, IsDecreasingTable n (a o) := by
    rintro (_ | j)
    · exact hσ
    · exact hy j
  obtain ⟨ι, hι, U, μ, hUp, hUSpec, -, hμU, happ⟩ := exists_eventually_reindex_sequence (p := p) hW a ha hDeltaZeroPos
  have hUMeas : ∀ k, MeasurableSet (U k) := fun k => (hUp k).1.measurableSet
  have hUI : ∀ k, U k ⊆ admissibleWindow p := fun k => (hUp k).2.1
  have hMuMem : ∀ k, μ k ∈ admissibleWindow p := fun k => hUI k (hμU k)
  set cf : Option J → ι → Fin (r + 1) → ℕ → ℝ≥0 := fun o k => normalizedProfileAt (a o) (μ k) with hcf
  have hCfAdmissible : ∀ o k, IsTruncatedAntitone n (cf o k) := fun o k => specialized_coeff_truncated (ha o) (μ k)
  set l : List ι := (Finset.univ : Finset ι).toList with hl
  have hListNodup : l.Nodup := Finset.nodup_toList _
  have hDisjointOnList : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k') := fun k _ k' _ h => hUSpec h
  have hCombAdmissible : ∀ e : ι → Fin (r + 1) → ℕ → ℝ≥0, (∀ k, IsTruncatedAntitone n (e k)) → IsDecreasingTable n (listTableSum l e U) := fun e he =>
    isDecreasingTable_listTableSum l (fun k _ => he k) (fun k _ => hUMeas k) (fun k _ => hUI k)
  have hRestrictValid : ∀ e : Fin (r + 1) → ℕ → ℝ≥0, IsTruncatedAntitone n e → ∀ k, IsDecreasingTable n (windowProfileFamily2 e (U k)) := fun e he k =>
    isDecreasingTable_restrict he (hUMeas k) (hUI k)
  have hListSumEq : ∀ {β : Type} [AddCommMonoid β] (s : Finset ι) (f : ι → β),
      (s.toList.map f).sum = ∑ k ∈ s, f k := fun s f => by
    rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList s, Multiset.map_coe, Multiset.sum_coe]
  have hListSumReal : ∀ (s : Finset ι) (f : ι → ℝ), (s.toList.map f).sum = ∑ k ∈ s, f k := fun s f => hListSumEq s f
  have hConeBound : ∀ o, ∑ i, ZeroEstimates.Cone.logDistanceSq p n (a o i) (listTableSum l (cf o) U i) ≤ δ₀ := fun o => by
    have h := happ o
    have e : ∀ i, listTableSum l (cf o) U i = ∑ k, windowProfileFamily2 (cf o k) (U k) i := fun i => by
      show ((l.map fun k => windowProfileFamily2 (cf o k) (U k)).sum) i = _
      rw [hl, hListSumEq, Finset.sum_apply]
    simp only [e]
    exact h
  have hdist : ∀ o (v : IntegralProjectivePoint), dist (nodeShellPoint S n (a o) Z v) (nodeShellPoint S n (listTableSum l (cf o) U) Z v) ≤ ε := fun o v => by
    have h := dist_sq_shellPoint_eq S hDataZ (ha o) (hCombAdmissible _ (hCfAdmissible o)) v
    calc dist (nodeShellPoint S n (a o) Z v) (nodeShellPoint S n (listTableSum l (cf o) U) Z v)
        = √(dist (nodeShellPoint S n (a o) Z v) (nodeShellPoint S n (listTableSum l (cf o) U) Z v) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ = √(∑ i, ZeroEstimates.Cone.logDistanceSq p n (a o i) (listTableSum l (cf o) U i)) := by rw [h]
      _ ≤ ε := Real.sqrt_le_sqrt (hConeBound o)
  have hdiag : ∀ e e' : ι → Fin (r + 1) → ℕ → ℝ≥0, (∀ k, IsTruncatedAntitone n (e k)) → (∀ k, IsTruncatedAntitone n (e' k)) →
      tableGram p n (listTableSum l e U) (listTableSum l e' U) = ∑ k, tableGram p n (windowProfileFamily2 (e k) (U k)) (windowProfileFamily2 (e' k) (U k)) := by
    intro e e' he hEPrime
    rw [tableGram_listTableSum_left l (fun k _ => he k) (fun k _ => hUMeas k) (fun k _ => hUI k) (hCombAdmissible e' hEPrime), hl, hListSumReal]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [tableGram_listTableSum_right l (fun k _ => hEPrime k) (fun k _ => hUMeas k) (fun k _ => hUI k) (hRestrictValid _ (he k) k), hl,
      hListSumReal]
    refine Finset.sum_eq_single k (fun k' _ hk' => tableGram_disjoint_eq_zero (hUSpec (Ne.symm hk')) _ _) (by simp)
  have hExistsF : ∀ k, ∃ F : ℤ → (Fin (r + 1) → ℕ → ℝ≥0) → FrobeniusProjectiveFiltration p W.M,
      (∀ v₀ c, IsTruncatedAntitone n c → IsShellFiltration S n (U k) Z v₀ c (F v₀ c)) ∧
      ∀ v₀ c shift7 c', IsTruncatedAntitone n c → IsTruncatedAntitone n c' → isInterlaced p (windowProfileFamily2 c' (U k)) →
        pairing2 (F v₀ c) (F shift7 c') = tableGram p n (windowProfileFamily2 c (U k)) (windowProfileFamily2 c' (U k)) := fun k => by
    obtain ⟨lam, ok⟩ := (hUp k).2.2
    exact exists_projective_family_preserving_gram S hW (hUp k).1 (hUI k) ok hDataZ hn
  choose F hControlled4 hFi using hExistsF
  set c : ι → Fin (r + 1) → ℕ → ℝ≥0 := cf none with hc
  have hFixed : ∀ k, isInterlaced p (windowProfileFamily2 (c k) (U k)) := fun k => isInterlaced_restrict_specialized hScaledAdmissible (hMuMem k) (U k)
  set T : ι → FrobeniusProjectiveFiltration p W.M := fun k => F k 0 (c k) with hT
  have hLocalSpec : ∀ k, IsShellFiltration S n (U k) Z 0 (c k) (T k) := fun k => hControlled4 k 0 (c k) (hCfAdmissible none k)
  obtain ⟨hfin, hJoint, hfix, hCompat, hLimit⟩ := listBoxSum_shell_properties S hDataZ l hListNodup (fun k _ => (hUp k).1) (fun k _ => hUI k)
    hDisjointOnList (fun k _ => hCfAdmissible none k) (fun k _ => hFixed k) (fun k _ => hLocalSpec k)
  set η := listBoxSum l T with hη
  have hGramSumLe : ∀ ξ : FrobeniusProjectiveFiltration p W.M, ∑ k, pairing2 ξ (T k) ≤ pairing2 ξ η := fun ξ => by
    have h := hLimit ξ
    rwa [hl, hListSumReal] at h
  have hGramTNonneg : ∀ k (u : W.M.F), FixedByFiniteCoordStabilizer u → 0 ≤ pairing2 (ProjectiveFiltration.constantLift _ u) (T k) := fun k => (hLocalSpec k).pos
  have hGramEtaNonneg : ∀ u : W.M.F, FixedByFiniteCoordStabilizer u → 0 ≤ pairing2 (ProjectiveFiltration.constantLift _ u) η := fun u hu =>
    (Finset.sum_nonneg fun k _ => hGramTNonneg k u hu).trans (hGramSumLe _)
  have hNormEtaLe : norm2 η ≤ forwardNorm + ε := by
    have h1 : dist (nodeShellPoint S n σ Z none) (nodeShellPoint S n (listTableSum l c U) Z none) ≤ ε := hdist none none
    rw [← ProjectiveFiltration.normFromZero_genericFiber (ξ := η) (s := IntegralProjectivePoint.point2 p none), hCompat none]
    have h2 := dist_triangle (nodeShellPoint S n (listTableSum l c U) Z none) (nodeShellPoint S n σ Z none) 0
    have e1 : norm2 (nodeShellPoint S n (listTableSum l c U) Z none) = dist (nodeShellPoint S n (listTableSum l c U) Z none) 0 := rfl
    have e2 : forwardNorm = dist (nodeShellPoint S n σ Z none) 0 := rfl
    rw [dist_comm] at h1
    linarith
  have hFixedAll : ∀ (e : Fin (r + 1) → ℕ → ℝ≥0), IsTruncatedAntitone n e → ∀ k (v : IntegralProjectivePoint), FixedByFiniteCoordStabilizer (nodeShellPoint S n (windowProfileFamily2 e (U k)) Z v) :=
    fun e he k v => (nodeShellPoint_fixedByStabilizer S (hRestrictValid e he k) hDataZ v).fixed_by_finite_coord_stabilizer hloc
  have hPairBound : ∀ (b b' : ProfileFamily r), IsDecreasingTable n b → IsDecreasingTable n b' → ∀ j,
      tableGram p n (y j) b - tableGram p n (listTableSum l (cf (some j)) U) b' ≤
        ε * norm2 (nodeShellPoint S n b Z none) + (chart_base_eq_zero + ε) * dist (nodeShellPoint S n b Z none) (nodeShellPoint S n b' Z none) := by
    intro b b' hb hb' j
    rw [← gram_nodeShellPoint_same S (hy j) hb hDataZ none, ← gram_nodeShellPoint_same S (hCombAdmissible _ (hCfAdmissible (some j))) hb' hDataZ none]
    have h1 := gram_sub_le_dist (nodeShellPoint S n (y j) Z none) (nodeShellPoint S n (listTableSum l (cf (some j)) U) Z none)
      (nodeShellPoint S n b Z none) (nodeShellPoint S n b' Z none)
    have h2 : dist (nodeShellPoint S n (y j) Z none) (nodeShellPoint S n (listTableSum l (cf (some j)) U) Z none) ≤ ε := hdist (some j) none
    have h3 : norm2 (nodeShellPoint S n (listTableSum l (cf (some j)) U) Z none) ≤ chart_base_eq_zero + ε := by
      have h4 := dist_triangle (nodeShellPoint S n (listTableSum l (cf (some j)) U) Z none) (nodeShellPoint S n (y j) Z none) 0
      have e1 : norm2 (nodeShellPoint S n (listTableSum l (cf (some j)) U) Z none) =
          dist (nodeShellPoint S n (listTableSum l (cf (some j)) U) Z none) 0 := rfl
      have e2 : norm2 (nodeShellPoint S n (y j) Z none) = dist (nodeShellPoint S n (y j) Z none) 0 := rfl
      rw [dist_comm] at h2
      linarith [hny j none]
    have h5 := mul_le_mul_of_nonneg_right h2 (normOf_nonneg (nodeShellPoint S n b Z none))
    have h6 := mul_le_mul_of_nonneg_right h3 (dist_nonneg (x := nodeShellPoint S n b Z none) (y := nodeShellPoint S n b' Z none))
    linarith
  refine ⟨⟨η, hfin, hfix, ?_, hGramEtaNonneg, ?_, ?_, ?_, ?_⟩⟩
  ·
    intro v
    have h1 : dist (nodeShellPoint S n σ Z v) (nodeShellPoint S n (listTableSum l c U) Z v) ≤ ε := hdist none v
    have h2 : η.eval2 (embed2 (K := PrimeFieldClosure p) p (v.weightLevelSet p)) = nodeShellPoint S n (listTableSum l c U) Z v := hCompat v
    rw [h2, dist_comm]
    exact h1.trans ((le_mul_of_one_le_right hε0 (by rw [hM]; linarith)).trans hEpsMulLe)
  ·
    intro B
    have h1 := hGramSumLe (ProjectiveFiltration.constantLift _ (B.neg2 W))
    have h2 : ∑ k, -hCellDim p n (windowProfileFamily2 (c k) (U k)) ≤ ∑ k, pairing2 (ProjectiveFiltration.constantLift _ (B.neg2 W)) (T k) :=
      Finset.sum_le_sum fun k _ => (hLocalSpec k).neg B
    have h3 : hCellDim p n (listTableSum l c U) = ∑ k, hCellDim p n (windowProfileFamily2 (c k) (U k)) := by
      rw [cellDim_listTableSum l (fun k _ => hCfAdmissible none k) (fun k _ => hUMeas k) (fun k _ => hUI k), hl, hListSumReal]
    have h4 := hBoundSpec (listTableSum l c U) σ (hCombAdmissible _ (hCfAdmissible none)) hσ
    have h5 : √(∑ i, ZeroEstimates.Cone.logDistanceSq p n (σ i) (listTableSum l c U i)) ≤ ε := Real.sqrt_le_sqrt (hConeBound none)
    have h6 := mul_le_mul_of_nonneg_left h5 hKSpec4
    have h7 := hEpsMulLeOf firstBound (by rw [hM]; linarith)
    rw [Finset.sum_neg_distrib] at h2
    linarith
  ·
    have h1 : ∑ k, (T k).degree4 ≤ ∑ k, rhoWeightedEnergy p n (windowProfileFamily2 (c k) (U k)) :=
      Finset.sum_le_sum fun k _ => (hLocalSpec k).dg (hFixed k).1
    have h0 : (l.map fun k => (T k).degree4).sum = ∑ k, (T k).degree4 := by rw [hl, hListSumReal]
    have h3 : rhoWeightedEnergy p n (listTableSum l c U) = ∑ k, rhoWeightedEnergy p n (windowProfileFamily2 (c k) (U k)) := by
      rw [rhoEnergy_listTableSum l (fun k _ => hCfAdmissible none k) (fun k _ => hUMeas k) (fun k _ => hUI k), hl, hListSumReal]
    have h4 := hPairwise (listTableSum l c U) σ (hCombAdmissible _ (hCfAdmissible none)) hσ
    have h5 : √(∑ i, ZeroEstimates.Cone.logDistanceSq p n (σ i) (listTableSum l c U i)) ≤ ε := Real.sqrt_le_sqrt (hConeBound none)
    have h6 := mul_le_mul_of_nonneg_left h5 hSquareCoordsSpec
    have h7 := hEpsMulLeOf squareCoords (by rw [hM]; linarith)
    rw [h0] at hJoint
    linarith
  ·
    intro j hj2 v
    have hFibreMem : ∀ k, isModuliDominated p (windowProfileFamily2 (cf (some j) k) (U k)) := fun k => isModuliDominated_restrict_specialized hj2 (hMuMem k) (U k)
    have hPairwiseY : dist (nodeShellPoint S n (y j) Z v) (nodeShellPoint S n (listTableSum l (cf (some j)) U) Z v) ≤ ε := hdist (some j) v
    have h1 : pairing2 (ProjectiveFiltration.constantLift _ (nodeShellPoint S n (listTableSum l (cf (some j)) U) Z v)) η -
        pairing2 (ProjectiveFiltration.constantLift _ (nodeShellPoint S n (y j) Z v)) η ≤ norm2 η * ε := by
      have h := abs_inner_sub_le_norm_mul_dist η (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) (nodeShellPoint S n (listTableSum l (cf (some j)) U) Z v))
        (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) (nodeShellPoint S n (y j) Z v))
      rw [dist_constantLift, inner_comm η, inner_comm η, dist_comm] at h
      have h' := (abs_le.1 h).2
      have h'' := mul_le_mul_of_nonneg_left hPairwiseY (normOf_nonneg η)
      linarith
    have hInterp := shellPoint_listTableSum S hDataZ l (fun k _ => hCfAdmissible (some j) k) (fun k _ => hUMeas k) (fun k _ => hUI k) v
    have h2 : ∀ k, tableGramRev p n (windowProfileFamily2 (cf (some j) k) (U k)) (windowProfileFamily2 (c k) (U k)) ≤
        pairing2 (ProjectiveFiltration.constantLift _ (nodeShellPoint S n (listTableSum l (cf (some j)) U) Z v)) (T k) := fun k => by
      rw [hInterp]
      refine le_trans ?_ (sum_gram_constantLift_le l (fun k' => nodeShellPoint S n (windowProfileFamily2 (cf (some j) k') (U k')) Z v) (T k))
      rw [hl, hListSumReal]
      have hg := (hLocalSpec k).gen (hFixed k).1 (cf (some j) k) (hCfAdmissible (some j) k) (hFibreMem k) v
      rw [← hg]
      exact Finset.single_le_sum
        (f := fun k' => pairing2 (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) (nodeShellPoint S n (windowProfileFamily2 (cf (some j) k') (U k')) Z v)) (T k))
        (fun k' _ => hGramTNonneg k _ (hFixedAll _ (hCfAdmissible (some j) k') k' v)) (Finset.mem_univ k)
    have h3 := hGramSumLe (ProjectiveFiltration.constantLift _ (nodeShellPoint S n (listTableSum l (cf (some j)) U) Z v))
    have h4 : tableGramRev p n (listTableSum l (cf (some j)) U) (listTableSum l c U) =
        ∑ k, tableGramRev p n (windowProfileFamily2 (cf (some j) k) (U k)) (windowProfileFamily2 (c k) (U k)) := by
      have hCRev : ∀ k, IsTruncatedAntitone n (c k ∘ Fin.rev) := fun k =>
        ⟨fun i => (hCfAdmissible none k).1 (Fin.rev i), fun i m hm => (hCfAdmissible none k).2 (Fin.rev i) m hm⟩
      show tableGram p n (listTableSum l (cf (some j)) U) (listTableSum l c U ∘ Fin.rev) = _
      rw [listTableSum_comp_rev, hdiag _ _ (hCfAdmissible (some j)) hCRev]
      rfl
    have h5 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h2 k
    have hCombRev : IsDecreasingTable n (listTableSum l c U ∘ Fin.rev) := fun i => hCombAdmissible _ (hCfAdmissible none) (Fin.rev i)
    have h6 := hPairBound (σ ∘ Fin.rev) (listTableSum l c U ∘ Fin.rev) hSigmaRev hCombRev j
    rw [← hARhoLeSq] at h6
    have h7 : dist (nodeShellPoint S n (σ ∘ Fin.rev) Z none) (nodeShellPoint S n (listTableSum l c U ∘ Fin.rev) Z none) ≤ ε := by
      have h := dist_sq_shellPoint_eq S hDataZ hSigmaRev hCombRev none
      have e : ∑ i, ZeroEstimates.Cone.logDistanceSq p n ((σ ∘ Fin.rev) i) ((listTableSum l c U ∘ Fin.rev) i) =
          ∑ i, ZeroEstimates.Cone.logDistanceSq p n (σ i) (listTableSum l c U i) :=
        Equiv.sum_comp Fin.revPerm (fun i => ZeroEstimates.Cone.logDistanceSq p n (σ i) (listTableSum l c U i))
      calc dist (nodeShellPoint S n (σ ∘ Fin.rev) Z none) (nodeShellPoint S n (listTableSum l c U ∘ Fin.rev) Z none)
          = √(dist (nodeShellPoint S n (σ ∘ Fin.rev) Z none) (nodeShellPoint S n (listTableSum l c U ∘ Fin.rev) Z none) ^ 2) :=
            (Real.sqrt_sq dist_nonneg).symm
        _ = √(∑ i, ZeroEstimates.Cone.logDistanceSq p n (σ i) (listTableSum l c U i)) := by rw [h, e]
        _ ≤ ε := Real.sqrt_le_sqrt (hConeBound none)
    have hCancel8 := mul_le_mul_of_nonneg_left h7 (by linarith : (0 : ℝ) ≤ chart_base_eq_zero + ε)
    have hEtaMulLe := mul_le_mul_of_nonneg_right hNormEtaLe hε0
    have hPowerLowerBound := hEpsMulLeOf (reverseNorm + chart_base_eq_zero + forwardNorm + 2) (by rw [hM]; linarith)
    show tableGramRev p n (y j) σ - δ ≤ _
    have e1 : tableGramRev p n (y j) σ = tableGram p n (y j) (σ ∘ Fin.rev) := rfl
    have e2 : tableGramRev p n (listTableSum l (cf (some j)) U) (listTableSum l c U) =
        tableGram p n (listTableSum l (cf (some j)) U) (listTableSum l c U ∘ Fin.rev) := rfl
    rw [e1]
    rw [e2] at h4
    linarith
  ·
    intro j hj v hvMem
    show tableGram p n (y j) σ - δ ≤ ProjectiveFiltration.localPairing (IntegralProjectivePoint.point2 p v) (nodeShellPoint S n (y j) Z v) η
    have hConjugateProp : ∀ k, c k ≠ 0 → isGapBounded p (indicatorWeight (U k)) (windowProfileFamily2 (cf (some j) k) (U k)) := fun k hk => by
      apply isGapBounded_restrict_specialized (hMuMem k)
      intro i m
      apply hj i m (μ k) (hMuMem k)
      by_contra hNonzero
      simp only [not_exists, ne_eq, not_not] at hNonzero
      apply hk
      funext i' m'
      show σ i' m' (μ k) / (μ k).toNNReal = 0
      rw [hNonzero i' m', zero_div]
    have hτ : ∀ (v' : ℤ) k, tableGram p n (windowProfileFamily2 (cf (some j) k) (U k)) (windowProfileFamily2 (c k) (U k)) ≤ pairing2 (F k v' (cf (some j) k)) η :=
      fun v' k => by
        have h1 := hGramSumLe (F k v' (cf (some j) k))
        have h2 : ∀ k', 0 ≤ pairing2 (F k v' (cf (some j) k)) (T k') := fun k' =>
          gram_nonneg_of_fixed_positive hloc (hControlled4 k v' (cf (some j) k) (hCfAdmissible (some j) k)).fix (hGramTNonneg k')
        have h3 := Finset.single_le_sum (f := fun k' => pairing2 (F k v' (cf (some j) k)) (T k'))
          (fun k' _ => h2 k') (Finset.mem_univ k)
        have h4 := hFi k v' (cf (some j) k) 0 (c k) (hCfAdmissible (some j) k) (hCfAdmissible none k) (hFixed k)
        have h5 : pairing2 (F k v' (cf (some j) k)) (T k) = tableGram p n (windowProfileFamily2 (cf (some j) k) (U k)) (windowProfileFamily2 (c k) (U k)) := h4
        linarith
    set P : Finset ι := Finset.univ.filter fun k => c k ≠ 0 with hP
    set Q : Finset ι := Finset.univ.filter fun k => ¬ c k ≠ 0 with hQ
    have hPc : ∀ k ∈ P.toList, c k ≠ 0 := fun k hk => (Finset.mem_filter.1 (Finset.mem_toList.1 hk)).2
    have hRestrictedSumLe : ∑ k ∈ P, tableGram p n (windowProfileFamily2 (cf (some j) k) (U k)) (windowProfileFamily2 (c k) (U k)) ≤
        ProjectiveFiltration.localPairing (IntegralProjectivePoint.point2 p v) (nodeShellPoint S n (listTableSum P.toList (cf (some j)) U) Z v) η := by
      rcases v with _ | v'
      · have hfy := hvMem rfl
        have hFibreMem : ∀ k, isModuliDominated p (windowProfileFamily2 (cf (some j) k) (U k)) := fun k => isModuliDominated_restrict_specialized hfy (hMuMem k) (U k)
        have h := sum_gram_le_localPairing_none S hW hDataZ P.toList (Finset.nodup_toList _) (fun k _ => (hUp k).1)
          (fun k _ => hUI k) (fun k _ k' _ h => hUSpec h) (fun k _ => hCfAdmissible (some j) k) (fun k _ => hFibreMem k)
          (fun k hk => hConjugateProp k (hPc k hk)) (v := 0) (τ := fun k => F k 0 (cf (some j) k))
          (fun k _ => hControlled4 k 0 (cf (some j) k) (hCfAdmissible (some j) k)) hfin
        rw [hListSumReal] at h
        exact le_trans (Finset.sum_le_sum fun k _ => hτ 0 k) h
      · have h := sum_gram_le_localPairing_some S hW hDataZ P.toList (Finset.nodup_toList _) (fun k _ => (hUp k).1)
          (fun k _ => hUI k) (fun k _ k' _ h => hUSpec h) (fun k _ => hCfAdmissible (some j) k)
          (fun k hk => hConjugateProp k (hPc k hk)) (v := v') (τ := fun k => F k v' (cf (some j) k))
          (fun k _ => hControlled4 k v' (cf (some j) k) (hCfAdmissible (some j) k)) hfin
        rw [hListSumReal] at h
        exact le_trans (Finset.sum_le_sum fun k _ => hτ v' k) h
    have hsplit : listTableSum l (cf (some j)) U = listTableSum P.toList (cf (some j)) U + listTableSum Q.toList (cf (some j)) U := by
      simp only [listTableSum]
      rw [hl, hListSumEq, hListSumEq, hListSumEq]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hSubAdmissible : ∀ s : Finset ι, IsDecreasingTable n (listTableSum s.toList (cf (some j)) U) := fun s =>
      isDecreasingTable_listTableSum _ (fun k _ => hCfAdmissible (some j) k) (fun k _ => hUMeas k) (fun k _ => hUI k)
    have hPProp := hSubAdmissible P
    have hQProp := hSubAdmissible Q
    have hInterpBound := nodeShellPoint_add S hPProp hQProp hDataZ v
    have hPairingLimit := ProjectiveFiltration.local_pairing_add_limit_le (ξ := η) (s := IntegralProjectivePoint.point2 p v) (z := nodeShellPoint S n (listTableSum P.toList (cf (some j)) U) Z v)
      (z' := nodeShellPoint S n (listTableSum Q.toList (cf (some j)) U) Z v)
    have hLocal := hGramEtaNonneg _ ((nodeShellPoint_fixedByStabilizer S hQProp hDataZ v).fixed_by_finite_coord_stabilizer hloc)
    rw [← hInterpBound, ← hsplit] at hPairingLimit
    have hSumEq : ∑ k ∈ P, tableGram p n (windowProfileFamily2 (cf (some j) k) (U k)) (windowProfileFamily2 (c k) (U k)) =
        tableGram p n (listTableSum l (cf (some j)) U) (listTableSum l c U) := by
      rw [hdiag _ _ (hCfAdmissible (some j)) (hCfAdmissible none), hP]
      refine Finset.sum_filter_of_ne fun k _ hNonzero => ?_
      intro hPremise
      apply hNonzero
      rw [hPremise]
      simp [tableGram, ZeroEstimates.Cone.blockMinGram, windowProfileFamily2, logInner, ZeroEstimates.cut2]
    have hlip := ProjectiveFiltration.local_pairing_sub_le_dist_mul_norm (ξ := η) (s := IntegralProjectivePoint.point2 p v) (z := nodeShellPoint S n (listTableSum l (cf (some j)) U) Z v)
      (z' := nodeShellPoint S n (y j) Z v)
    have hPairwiseY : dist (nodeShellPoint S n (y j) Z v) (nodeShellPoint S n (listTableSum l (cf (some j)) U) Z v) ≤ ε := hdist (some j) v
    rw [dist_comm] at hlip
    have hm1 := mul_le_mul_of_nonneg_right hPairwiseY (normOf_nonneg η)
    have hMulLe := mul_le_mul_of_nonneg_left hNormEtaLe hε0
    have h6 := hPairBound σ (listTableSum l c U) hσ (hCombAdmissible _ (hCfAdmissible none)) j
    rw [← hAEval] at h6
    have h7 : dist (nodeShellPoint S n σ Z none) (nodeShellPoint S n (listTableSum l c U) Z none) ≤ ε := hdist none none
    have hCancel8 := mul_le_mul_of_nonneg_left h7 (by linarith : (0 : ℝ) ≤ chart_base_eq_zero + ε)
    have hPowerLowerBound := hEpsMulLeOf (2 * forwardNorm + chart_base_eq_zero + 2) (by rw [hM]; linarith)
    linarith

end ZetaTheory.ProjectiveLineShells.RenamingEquivariance
