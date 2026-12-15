/- Reading edition
Combines disjoint partition decompositions and stage distance estimates to bound a common
pairing lower bound multiplied by the number of nondegenerate coordinates.
-/

module
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.W.WeightedSupportMassFunctional
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.AuxiliaryBounds.I.IndependentPartitionMixtures
public import P.AuxiliaryBounds.B.BusemannAdditivityForSplitVectors
public import P.Auxiliary.V.ValuationPairingPrimeSums

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem partitionElement_list_eq_foldr {K : Type} [Field K] (W : EquivariantModel K) {ι : Type} {Γ : ι → Type}
    {Z : ∀ j, SampleDomain → Γ j} {I : ι → Finset CoordSlot} (hCoordinateDependence : ∀ j, DependsOn (Z j) (I j : Set CoordSlot))
    (hd : Pairwise fun j k => Disjoint (I j) (I k)) (l : List ι) (hl : l.Nodup) :
    partitionValue W (fun ω (j : {j // j ∈ l}) => Z j.1 ω) = List.foldr (· ⊞₂ ·) 0 (l.map fun j => partitionValue W (Z j)) := by
  classical
  induction l with
  | nil =>
    rw [List.map_nil, List.foldr_nil, ← partitionElement_const (W := W) ()]
    exact partitionElement_eq_of_refines (fun _ _ _ => funext fun j => absurd j.2 (by simp)) fun _ _ _ => rfl
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have hdl : DependsOn (fun ω (j : {j // j ∈ l}) => Z j.1 ω) (l.toFinset.biUnion I : Set CoordSlot) := by
      intro x y hxy
      funext j
      exact hCoordinateDependence j.1 fun i hi => hxy i (Finset.mem_coe.2 (Finset.mem_biUnion.2
        ⟨j.1, List.mem_toFinset.2 j.2, Finset.mem_coe.1 hi⟩))
    have hdis : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hd fun h => hl.1 (h ▸ List.mem_toFinset.1 hj)
    rw [List.map_cons, List.foldr_cons, ← ih hl.2, ← (partitionElement_pair_of_indep (W := W) (indep_of_disjoint_supports (hCoordinateDependence a) hdl hdis)).1]
    apply partitionElement_eq_of_refines
    · intro ω ω' e
      simp only [pair2, Prod.ext_iff] at e
      funext ⟨j, hj⟩
      rcases List.mem_cons.1 hj with rfl | hj'
      · exact e.1
      · exact congrFun e.2 ⟨j, hj'⟩
    · intro ω ω' e
      exact Prod.ext (congrFun e ⟨a, by simp⟩) (funext fun j => congrFun e ⟨j.1, List.mem_cons_of_mem a j.2⟩)

private theorem loc_pi_of_finite {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, SampleDomain → Γ j}
    (hL : ∀ j, Loc (Z j)) : Loc fun ω j => Z j ω := by
  classical
  choose I hI using hL
  refine ⟨Finset.univ.biUnion I, fun x y hxy => funext fun j => hI j fun i hi => hxy i ?_⟩
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_coe.1 hi⟩)

private theorem dist_nu_smul_adapted_paths (w : Setup2 L) (p : Place2 L) {x x' : PartitionPath CoordSlot} (hx : x.IsAdapted2) (hx' : x'.IsAdapted2)
    (t : ℝ≥0) : dist ((w.stageFactor p).nu2 (t • w.W.F x)) ((w.stageFactor p).nu2 (t • w.W.F x')) =
      t * dist (w.W.F x) (w.W.F x') := by
  by_cases ht : t = 0
  · subst ht
    rw [((w.stageFactor p).center_properties (w.W.F x) (w.W.F x)).2.2.2.1,
      ((w.stageFactor p).center_properties (w.W.F x') (w.W.F x)).2.2.2.1]
    simp
  · have hTRealPos : (0 : ℝ) < t := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
    obtain ⟨K, hK⟩ := hx
    obtain ⟨K', hK'⟩ := hx'
    have hxs : (x.scale_transfer_props t).IsAdapted2 := ⟨K, hK.scale_transfer_props hTRealPos⟩
    have hxs' : (x'.scale_transfer_props t).IsAdapted2 := ⟨K', hK'.scale_transfer_props hTRealPos⟩
    have hsx := w.W.scale t x ht ⟨K, hK⟩
    have hScale := w.W.scale t x' ht ⟨K', hK'⟩
    rw [← hsx, ← hScale, w.toLocalExpansionData.dist_nu_eq_dist_centered p hxs hxs', centered_of_first_moment_zero (w.W.degree_norm_embed hxs).1,
      centered_of_first_moment_zero (w.W.degree_norm_embed hxs').1, hsx, hScale, MetricCone.dist_smul_smul]

private theorem sum_pairing_le_pairing_foldr (w : Setup2 L) (p : Place2 L) {n : (w.stageFactor p).T.toMeasuredLattice.X}
    (hn : (w.stageFactor p).volume3 n = 0) {N : ℕ} {Γ : Type} {Z : Fin N → SampleDomain → Γ} {I : Fin N → Finset CoordSlot}
    (hd : Pairwise fun j k => Disjoint (I j) (I k)) (hCoordinateDependence : ∀ j, DependsOn (Z j) (I j : Set CoordSlot))
    (l : List (Fin N)) (hl : l.Nodup) :
    (l.map fun j => (w.stageFactor p).b (partitionValue w.W (Z j)) n).sum ≤
      (w.stageFactor p).b ((l.map fun j => partitionValue w.W (Z j)).foldr (· ⊞₂ ·) 0) n := by
  induction l with
  | nil => simp [IndexSet.busemann_zero_left]
  | cons a l ih =>
    have hl' := List.nodup_cons.mp hl
    have ht : partitionValue w.W (fun ω (j : {j // j ∈ l}) => Z j.1 ω) =
        (l.map fun j => partitionValue w.W (Z j)).foldr (· ⊞₂ ·) 0 := partitionElement_list_eq_foldr w.W hCoordinateDependence hd l hl'.2
    have hLocZ : Loc (Z a) := ⟨I a, hCoordinateDependence a⟩
    have hLocSub : Loc (fun ω (j : {j // j ∈ l}) => Z j.1 ω) := by
      refine ⟨Finset.univ.biUnion I, fun x y hxy => funext fun j => hCoordinateDependence j.1 fun i hi => hxy i ?_⟩
      exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j.1, Finset.mem_univ _, Finset.mem_coe.1 hi⟩)
    have hb := busemann_add_le_copySum (w.stageFactor p) (w.W.degree_norm_embed (partitionPath_isAdapted hLocZ)).1 (w.W.degree_norm_embed (partitionPath_isAdapted hLocSub)).1
      (dist_nu_smul_adapted_paths w p (partitionPath_isAdapted hLocZ) (partitionPath_isAdapted hLocSub)) hn
    have hb' : (w.stageFactor p).b (partitionValue w.W (Z a)) n + (w.stageFactor p).b (partitionValue w.W (fun ω (j : {j // j ∈ l}) => Z j.1 ω)) n ≤
        (w.stageFactor p).b (partitionValue w.W (Z a) ⊞₂ partitionValue w.W (fun ω (j : {j // j ∈ l}) => Z j.1 ω)) n := hb
    have hIH := ih hl'.2
    rw [← ht] at hIH
    rw [List.map_cons, List.sum_cons, List.map_cons, List.foldr_cons, ← ht]
    linarith

theorem card_mul_partition_pairing_le (w : Setup2 L) (p : Place2 L) (n : (w.stageFactor p).T.toMeasuredLattice.X) (hn : (w.stageFactor p).volume3 n = 0)
    {N : ℕ} {Γ : Type} [Fintype Γ] (Y : Fin N → SampleDomain → Γ) (hY : Uniform2 fun ω j => Y j ω) {θ T ε : ℝ} (hT : 0 ≤ T)
    (hcard : Real.log (Fintype.card Γ) ≤ T) (hε : 0 < ε) (hkAux4 : ε ≤ 1)
    (hθ : ∀ j, θ ≤ (w.stageFactor p).b (partitionValue w.W (Y j)) n) :
    N * θ ≤ (√(N * T) + 10 * N * ε) * dist n ImportedChain.o +
      10 ^ 6 * w.supportedSet * (N : ℝ) ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨hUNondeg, hIndependence⟩ := nondegenerate_family_iff.mp hY
  have hLoc : ∀ j, Loc (Y j) := fun j => (hUNondeg j).1
  have hLocJoint : Loc (fun ω j => Y j ω) := loc_pi_of_finite hLoc
  have hEntropyEq : H (fun ω j => Y j ω) = N * Real.log (Fintype.card Γ) := by
    rw [hY.H, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [Real.log_pow]
  have hBoxSumEq : coneSum (Finset.univ : Finset (Fin N)) (fun j => partitionValue w.W (Y j)) = partitionValue w.W (fun ω j => Y j ω) := by
    rw [← mix_rows_one_eq_partition_element w.W hIndependence hLoc]
    unfold mixRows
    simp
  obtain ⟨g, I, hd, hCoordinateDependence⟩ := hIndependence.exists_injective_variable_code
  set n' := (w.localAction p).actOnChains g n
  have hn' : (w.stageFactor p).volume3 n' = 0 := by
    rw [← hn]
    exact (w.localAction p).volume3 g n.pt.2
  have hlist := sum_pairing_le_pairing_foldr w p hn' hd hCoordinateDependence (Finset.univ : Finset (Fin N)).toList (Finset.nodup_toList _)
  have e1 : ∀ j, (w.stageFactor p).b (partitionValue w.W (rename2 g (Y j))) n' = (w.stageFactor p).b (partitionValue w.W (Y j)) n := fun j => by
    rw [← smul_partitionElement g (hLoc j), EquivariantModel.smul_eq_actOn]
    exact w.toLocalExpansionData.pairing_action_invariant p g _ n
  have e2 : g • coneSum Finset.univ (fun j => partitionValue w.W (Y j)) =
      ((Finset.univ : Finset (Fin N)).toList.map fun j => partitionValue w.W (rename2 g (Y j))).foldr (· ⊞₂ ·) 0 := by
    rw [smul_finset_box_sum]
    unfold coneSum
    congr 1
    apply List.map_congr_left
    intro j _
    exact smul_partitionElement g (hLoc j)
  simp only [e1] at hlist
  rw [Finset.sum_map_toList, ← e2, EquivariantModel.smul_eq_actOn, w.toLocalExpansionData.pairing_action_invariant p g _ n, hBoxSumEq] at hlist
  have h0 : (partitionValue w.W (fun ω j => Y j ω)).mean2 = 0 := (w.W.degree_norm_embed (partitionPath_isAdapted hLocJoint)).1
  have hnb : norm2 (partitionValue w.W (fun ω j => Y j ω)) ≤ √(N * T) := by
    have h2 := normFromZero_partitionElement_sq (W := w.W) hY.1
    rw [hEntropyEq] at h2
    rw [← Real.sqrt_sq (normOf_nonneg _), h2]
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left hcard (by positivity)
  have hdn : 0 ≤ dist n ImportedChain.o := dist_nonneg
  have hbv : (w.stageFactor p).b (partitionValue w.W (fun ω j => Y j ω)) n ≤ √(N * T) * dist n ImportedChain.o := by
    calc (w.stageFactor p).b (partitionValue w.W (fun ω j => Y j ω)) n ≤ |(w.stageFactor p).b (partitionValue w.W (fun ω j => Y j ω)) n| :=
          le_abs_self _
      _ ≤ norm2 (partitionValue w.W (fun ω j => Y j ω)).center2 * dist n ImportedChain.o := (w.stageFactor p).abs_busemann_le _ n
      _ = norm2 (partitionValue w.W (fun ω j => Y j ω)) * dist n ImportedChain.o := by rw [centered_of_first_moment_zero h0]
      _ ≤ √(N * T) * dist n ImportedChain.o := mul_le_mul_of_nonneg_right hnb hdn
  have hθs : N * θ ≤ ∑ j : Fin N, (w.stageFactor p).b (partitionValue w.W (Y j)) n := by
    have := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) => hθ j)
    simpa using this
  have hWNonneg : 0 ≤ w.supportedSet := le_trans (by positivity) w.card_index_le_scale
  have hEpsSqPos : 0 < ε ^ 2 := by positivity
  have hLogNonneg : 0 ≤ Real.log (100 * N * (T + 1) / ε ^ 2) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hEpsSqPos]
    nlinarith
  have hTermNonneg : 0 ≤ 10 ^ 6 * w.supportedSet * (N : ℝ) ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hWNonneg) (by positivity))
      (by linarith)) hε.le) hLogNonneg
  have hε0 : 0 ≤ 10 * N * ε * dist n ImportedChain.o := by positivity
  have hDistExpand : (√(N * T) + 10 * N * ε) * dist n ImportedChain.o = √(N * T) * dist n ImportedChain.o + 10 * N * ε * dist n ImportedChain.o := by
    ring
  linarith

end ZeroEstimates.Field.Quantitative2
