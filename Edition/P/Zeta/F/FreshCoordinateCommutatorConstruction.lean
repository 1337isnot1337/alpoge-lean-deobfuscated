/- Reading edition
Constructs permutations on fresh coordinates to express certain renamings as commutators
and bounds their displacement by four times the translating renaming’s displacement.
-/

module
public import P.Zeta.C.ControlledRenamingDecomposition

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ZetaTheory.TransferCertificate.RenamingCommutators
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

section Metric

variable {X : Type} [MetricSpace X] [MulAction RenamingGroup X] [IsIsometricSMul RenamingGroup X]

theorem dist_inv_smul_self (c : RenamingGroup) (u : X) : dist (c⁻¹ • u) u = dist (c • u) u := by
  calc dist (c⁻¹ • u) u = dist (c • c⁻¹ • u) (c • u) := (dist_smul c (c⁻¹ • u) u).symm
    _ = dist u (c • u) := by rw [smul_inv_smul]
    _ = dist (c • u) u := dist_comm _ _

theorem dist_conj_smul_le_of_fixed (ς b : RenamingGroup) {u : X} (hb : b • u = u) : dist ((ς * b * ς⁻¹) • u) u ≤ 2 * dist (ς • u) u := by
  have e1 : dist ((ς * b * ς⁻¹) • u) (ς • u) = dist (ς⁻¹ • u) u := by
    rw [mul_smul, mul_smul, dist_smul]
    calc dist (b • ς⁻¹ • u) u = dist (b • ς⁻¹ • u) (b • u) := by rw [hb]
      _ = dist (ς⁻¹ • u) u := dist_smul b (ς⁻¹ • u) u
  calc dist ((ς * b * ς⁻¹) • u) u ≤ dist ((ς * b * ς⁻¹) • u) (ς • u) + dist (ς • u) u := dist_triangle _ _ _
    _ = 2 * dist (ς • u) u := by rw [e1, dist_inv_smul_self]; ring

theorem dist_commutator_smul_le_of_fixed (π c : RenamingGroup) {u : X} (hπ : π • u = u) :
    dist ((π⁻¹ * c⁻¹ * π * c) • u) u ≤ 2 * dist (c • u) u := by
  have hπ' : π⁻¹ • u = u := by rw [inv_smul_eq_iff, hπ]
  simp only [mul_smul]
  have e1 : dist (π⁻¹ • c⁻¹ • π • c • u) u = dist (c⁻¹ • π • c • u) u := by
    have e := dist_smul π⁻¹ (c⁻¹ • π • c • u) u
    rwa [hπ'] at e
  have e2 : dist (c⁻¹ • π • c • u) (c⁻¹ • u) = dist (c • u) u := by
    rw [dist_smul]
    have e := dist_smul π (c • u) u
    rwa [hπ] at e
  rw [e1]
  calc dist (c⁻¹ • π • c • u) u ≤ dist (c⁻¹ • π • c • u) (c⁻¹ • u) + dist (c⁻¹ • u) u := dist_triangle _ _ _
    _ = 2 * dist (c • u) u := by rw [e2, dist_inv_smul_self]; ring

end Metric

section Preliminaries11

def top (F : Finset CoordSlot) : ℕ := F.sup (fun m : CoordSlot => m.2) + 1

theorem not_mem_of_top_le_snd {F : Finset CoordSlot} {n : CoordSlot} (h : top F ≤ n.2) : n ∉ F := fun hn => by
  have := Finset.le_sup (f := fun m : CoordSlot => m.2) hn
  unfold top at h
  exact Nat.not_succ_le_self _ (h.trans this)

variable {G : Type} [AddCommGroup G] [Fintype G]

def encodeGroupIndex (F : Finset CoordSlot) (s : ℕ) (α : G) : CoordSlot := (s, top F + (Fintype.equivFin G α : ℕ))

def freshBlock (G : Type) [Fintype G] (F : Finset CoordSlot) (s : ℕ) : Finset CoordSlot :=
  Finset.univ.image fun α : G => ((s, top F + (Fintype.equivFin G α : ℕ)) : CoordSlot)

def decodeGroupIndex (F : Finset CoordSlot) (n : CoordSlot) : G :=
  (Fintype.equivFin G).symm ⟨(n.2 - top F) % Fintype.card G, Nat.mod_lt _ Fintype.card_pos⟩

theorem decode_fresh_index (F : Finset CoordSlot) (s : ℕ) (α : G) : decodeGroupIndex F (encodeGroupIndex F s α) = α := by
  unfold decodeGroupIndex encodeGroupIndex
  rw [Equiv.symm_apply_eq]
  exact Fin.ext (by simp [Nat.mod_eq_of_lt (Fintype.equivFin G α).2])

omit [AddCommGroup G] in
theorem fresh_index_mem_block (F : Finset CoordSlot) (s : ℕ) (α : G) : encodeGroupIndex F s α ∈ freshBlock G F s :=
  Finset.mem_image_of_mem _ (Finset.mem_univ α)

omit [AddCommGroup G] in
theorem fresh_index_not_mem (F : Finset CoordSlot) (s : ℕ) (α : G) : encodeGroupIndex F s α ∉ F :=
  not_mem_of_top_le_snd (by simp [encodeGroupIndex])

omit [AddCommGroup G] in
theorem exists_fresh_index_of_mem {F : Finset CoordSlot} {s : ℕ} {n : CoordSlot} (h : n ∈ freshBlock G F s) : ∃ α : G, encodeGroupIndex F s α = n := by
  obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 h
  exact ⟨α, rfl⟩

omit [AddCommGroup G] in
theorem not_mem_of_mem_fresh_block {F : Finset CoordSlot} {s : ℕ} {n : CoordSlot} (h : n ∈ freshBlock G F s) : n ∉ F := by
  obtain ⟨α, rfl⟩ := exists_fresh_index_of_mem h
  exact fresh_index_not_mem F s α

omit [AddCommGroup G] in
theorem size_of_mem_fresh_block {F : Finset CoordSlot} {s : ℕ} {n : CoordSlot} (h : n ∈ freshBlock G F s) : SizedIndex.size n = s + 2 := by
  obtain ⟨α, rfl⟩ := exists_fresh_index_of_mem h
  rfl

end Preliminaries11

section AuxiliaryResults4

variable {G : Type} [AddCommGroup G] [Fintype G] {Q : Type} [Group Q] [Fintype Q]
  (F : Finset CoordSlot) (s : ℕ) (hs : s + 2 = Fintype.card Q) (hf : G → Q)

def coordinateEquiv (n : CoordSlot) (hn : SizedIndex.size n = s + 2) : Fin (SizedIndex.size n) ≃ Q :=
  (finCongr (hn.trans hs)).trans (Fintype.equivFin Q).symm

def transferCoord (ω : SampleDomain) (α : G) : Q := coordinateEquiv s hs (encodeGroupIndex F s α) rfl (ω (encodeGroupIndex F s α))

def shiftPerm (x : G) (n : CoordSlot) : Equiv.Perm (Fin (SizedIndex.size n)) :=
  if h : n ∈ freshBlock G F s then (coordinateEquiv s hs n (size_of_mem_fresh_block h)).symm.permCongr (Equiv.mulRight (hf (x - decodeGroupIndex F n)))
  else 1

theorem fresh_coordinate_perm_eq_one (x : G) {n : CoordSlot} (h : n ∉ freshBlock G F s) : shiftPerm F s hs hf x n = 1 := dif_neg h

def freshShearPerm (a : SampleDomain → G) (ha : ∀ ω ω', (∀ n ∉ freshBlock G F s, ω n = ω' n) → a ω = a ω') : Equiv.Perm SampleDomain :=
  conditionalCoordinatePerm (freshBlock G F s) (fun ω => shiftPerm F s hs hf (a ω)) (fun _ _ hn => fresh_coordinate_perm_eq_one F s hs hf _ hn)
    (fun ω ω' h => congrArg (shiftPerm F s hs hf) (ha ω ω' h))

variable {a : SampleDomain → G} {ha : ∀ ω ω', (∀ n ∉ freshBlock G F s, ω n = ω' n) → a ω = a ω'}

theorem coordinate_action_apply (ω : SampleDomain) (n : CoordSlot) : freshShearPerm F s hs hf a ha ω n = shiftPerm F s hs hf (a ω) n (ω n) := rfl

theorem fresh_shear_symm_apply (ω : SampleDomain) (n : CoordSlot) :
    (freshShearPerm F s hs hf a ha).symm ω n = (shiftPerm F s hs hf (a ω) n).symm (ω n) := rfl

theorem fresh_shear_apply_of_not_mem (ω : SampleDomain) {n : CoordSlot} (h : n ∉ freshBlock G F s) : freshShearPerm F s hs hf a ha ω n = ω n :=
  coordinate_perm_apply_of_not_mem ω h

theorem read_fresh_block_shear (ω : SampleDomain) (α : G) :
    transferCoord F s hs (freshShearPerm F s hs hf a ha ω) α = transferCoord F s hs ω α * hf (a ω - α) := by
  simp only [transferCoord, coordinate_action_apply, shiftPerm, dif_pos (fresh_index_mem_block F s α), Equiv.permCongr_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply, Equiv.coe_mulRight, decode_fresh_index]

theorem read_fresh_block_congr {ω ω' : SampleDomain} (h : ∀ n ∈ freshBlock G F s, ω n = ω' n) : transferCoord (G := G) F s hs ω = transferCoord F s hs ω' := by
  funext α
  unfold transferCoord
  rw [h _ (fresh_index_mem_block F s α)]

end AuxiliaryResults4

section Core

variable {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]

theorem exists_commutator_of_disjoint_renamings {I J I' : Finset CoordSlot} (hIJ : Disjoint I J) (hDisjIIPrime : Disjoint I I') (hDisjJI : Disjoint J I')
    {T : SampleDomain → Γ} (hT : (SignedDigitExpansion.copySupport I).Is T) {A : SampleDomain → G} (hDependsA : DependsOn A (J : Set CoordSlot)) {ι : Γ → G}
    (hι : Function.Injective ι) {ς : RenamingGroup} (hRenamingUnion2 : Renaming ς.1 (I ∪ J))
    (hRenameA : rename2 ς A = fun ω => A ω + ι (T ω)) {g : RenamingGroup} (hg : ControlledRenaming g I I') :
    ∃ π b : RenamingGroup, (∃ S : Finset CoordSlot, Renaming π.1 S ∧ Disjoint I S) ∧
      (∃ S : Finset CoordSlot, Renaming b.1 S ∧ Disjoint I S) ∧ g = π⁻¹ * (ς * b * ς⁻¹)⁻¹ * π * (ς * b * ς⁻¹) := by
  classical
  by_cases hQ : Fintype.card (Equiv.Perm (BlockValues I')) ≤ 1
  · have hsub : Subsingleton (Equiv.Perm (BlockValues I')) := Fintype.card_le_one_iff_subsingleton.1 hQ
    have hg1 : g = 1 := by
      refine Subtype.ext (Equiv.ext fun ω => ?_)
      rw [hg.apply_eq_replace_block, Subsingleton.elim (inducedBlockPerm hg ω) 1]
      exact replace_block_restrict I' ω
    refine ⟨1, 1, ⟨∅, Renaming.one2 _, Finset.disjoint_empty_right _⟩,
      ⟨∅, Renaming.one2 _, Finset.disjoint_empty_right _⟩, ?_⟩
    rw [hg1]
    group
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s + 2 = Fintype.card (Equiv.Perm (BlockValues I')) :=
    ⟨Fintype.card (Equiv.Perm (BlockValues I')) - 2, by omega⟩
  set F : Finset CoordSlot := I ∪ J ∪ I'
  set K : Finset CoordSlot := freshBlock G F s
  have hKI : ∀ n ∈ K, n ∉ I := fun n hn h => not_mem_of_mem_fresh_block hn (by simp [F, h])
  have hKDisjointJ : ∀ n ∈ K, n ∉ J := fun n hn h => not_mem_of_mem_fresh_block hn (by simp [F, h])
  have hKDisjointIPrime : ∀ n ∈ K, n ∉ I' := fun n hn h => not_mem_of_mem_fresh_block hn (by simp [F, h])
  have hTDependsOnI : DependsOn T (I : Set CoordSlot) := Locality.dependsOn_of_copySupport_is hT
  have hKerTEqAgreeOn : Setoid.ker T = agreeOn I := Locality.copySupport_is_iff_ker_eq_agreeOn.1 hT
  let hf : G → Equiv.Perm (BlockValues I') := fun x => if h : ∃ ω, ι (T ω) = x then inducedBlockPerm hg h.choose else 1
  have hFactorThroughT : ∀ ω, hf (ι (T ω)) = inducedBlockPerm hg ω := by
    intro ω
    have hex : ∃ ω', ι (T ω') = ι (T ω) := ⟨ω, rfl⟩
    simp only [hf, dif_pos hex]
    apply hg.induced_block_perm_eq_of_eq_on
    have e : T hex.choose = T ω := hι hex.choose_spec
    have hChosenAgrees : (agreeOn I) hex.choose ω := by
      rw [← hKerTEqAgreeOn]
      exact e
    exact agree_on_iff.1 hChosenAgrees
  have hAInvariantOnK : ∀ ω ω', (∀ n ∉ K, ω n = ω' n) → A ω = A ω' := fun ω ω' h =>
    hDependsA fun i hi => h i fun hk => hKDisjointJ i hk hi
  let a₁ : SampleDomain → G := fun ω => A ω + ι (T ω)
  have hA1 : ∀ ω ω', (∀ n ∉ K, ω n = ω' n) → a₁ ω = a₁ ω' := fun ω ω' h => by
    simp only [a₁]
    rw [hAInvariantOnK ω ω' h, hTDependsOnI fun i hi => h i fun hk => hKI i hk hi]
  let β := freshShearPerm F s hs hf A hAInvariantOnK
  let β' := freshShearPerm F s hs hf a₁ hA1
  let Φ : SampleDomain → Equiv.Perm (BlockValues I') := fun ω => transferCoord F s hs ω (A ω)
  have hΦ : ∀ ω ω', (∀ n ∉ I', ω n = ω' n) → Φ ω = Φ ω' := fun ω ω' h => by
    simp only [Φ]
    rw [read_fresh_block_congr F s hs fun n hn => h n (hKDisjointIPrime n hn), hDependsA fun i hi => h i fun hk => Finset.disjoint_left.1 hDisjJI hi hk]
  let π := conditionalBlockPerm I' Φ hΦ
  have hBetaRenaming : Renaming β (J ∪ K) :=
    renaming_coordinate_perm Finset.subset_union_right fun ω ω' h =>
      congrArg (shiftPerm F s hs hf) (hDependsA fun i hi => h i (Finset.mem_union_left _ hi))
  have hPiRenaming : Renaming π (J ∪ K ∪ I') := by
    refine renaming_block_perm Finset.subset_union_right fun ω ω' h => ?_
    simp only [Φ]
    rw [read_fresh_block_congr F s hs fun n hn => h n (Finset.mem_union_left _ (Finset.mem_union_right _ hn)),
      hDependsA fun i hi => h i (Finset.mem_union_left _ (Finset.mem_union_left _ hi))]
  let b : RenamingGroup := ⟨β, J ∪ K, hBetaRenaming⟩
  let renaming2 : RenamingGroup := ⟨π, J ∪ K ∪ I', hPiRenaming⟩
  have hDisjIJK : Disjoint I (J ∪ K) := Finset.disjoint_union_right.2 ⟨hIJ, Finset.disjoint_left.2 fun n hn hk => hKI n hk hn⟩
  have hconj : (ς * b * ς⁻¹).1 = β' := by
    refine Equiv.ext fun ω => funext fun n => ?_
    show ς.1 (β (ς.1.symm ω)) n = β' ω n
    have hoff : ∀ (x : SampleDomain) (k : CoordSlot), k ∉ I ∪ J → ς.1 x k = x k := fun x k hk => agree_off_iff.1 (hRenamingUnion2.1 x) k hk
    have hSymmFixesOutside : ∀ (x : SampleDomain) (k : CoordSlot), k ∉ I ∪ J → ς.1.symm x k = x k := fun x k hk =>
      agree_off_iff.1 (hRenamingUnion2.inv2.1 x) k hk
    by_cases hn : n ∈ I ∪ J
    · have hNNotMemK : n ∉ K := fun hk => by
        rcases Finset.mem_union.1 hn with h | h
        · exact hKI n hk h
        · exact hKDisjointJ n hk h
      have e1 : ∀ k ∈ I ∪ J, β (ς.1.symm ω) k = ς.1.symm ω k := fun k hk => by
        apply fresh_shear_apply_of_not_mem
        intro hk'
        rcases Finset.mem_union.1 hk with h | h
        · exact hKI k hk' h
        · exact hKDisjointJ k hk' h
      rw [agree_on_iff.1 (hRenamingUnion2.2 _ _ (agree_on_iff.2 e1)) n hn, Equiv.apply_symm_apply, fresh_shear_apply_of_not_mem _ _ _ _ _ hNNotMemK]
    · have hA' : A (ς.1.symm ω) = a₁ ω := congrFun hRenameA ω
      rw [hoff _ n hn, coordinate_action_apply, coordinate_action_apply, hA', hSymmFixesOutside ω n hn]
  have hCommutatorEqG : ∀ ω, π.symm (β'.symm (π (β' ω))) = g.1 ω := by
    intro ω
    have h1 : ∀ n ∉ K, β' ω n = ω n := fun n hn => fresh_shear_apply_of_not_mem _ _ _ _ ω hn
    have hABetaInvariant : A (β' ω) = A ω := hAInvariantOnK _ _ h1
    have hTBetaInvariant : T (β' ω) = T ω := hTDependsOnI fun i hi => h1 i fun hk => hKI i hk hi
    have hx1 : restrictTo I' (β' ω) = restrictTo I' ω := funext fun m => h1 m.1 fun hk => hKDisjointIPrime m.1 hk m.2
    have hBetaTransform : transferCoord F s hs (β' ω) (A ω) = transferCoord F s hs ω (A ω) * inducedBlockPerm hg ω := by
      rw [read_fresh_block_shear]
      simp only [a₁, add_sub_cancel_left, hFactorThroughT]
    have h2 : π (β' ω) = replaceOn I' (β' ω) ((transferCoord F s hs ω (A ω) * inducedBlockPerm hg ω) (restrictTo I' ω)) := by
      show replaceOn I' (β' ω) (transferCoord F s hs (β' ω) (A (β' ω)) (restrictTo I' (β' ω))) = _
      rw [hABetaInvariant, hBetaTransform, hx1]
    have h3 : β'.symm (π (β' ω)) = replaceOn I' ω ((transferCoord F s hs ω (A ω) * inducedBlockPerm hg ω) (restrictTo I' ω)) := by
      have ha : a₁ (π (β' ω)) = a₁ ω := by
        rw [← hA1 _ _ h1]
        simp only [a₁]
        rw [h2, hDependsA fun i hi => replace_block_of_not_mem _ _ fun h => Finset.disjoint_left.1 hDisjJI hi h,
          hTDependsOnI fun i hi => replace_block_of_not_mem _ _ fun h => Finset.disjoint_left.1 hDisjIIPrime hi h]
      funext n
      rw [fresh_shear_symm_apply, ha]
      by_cases hNNotMem : n ∈ I'
      · have hNNotMemK : n ∉ K := fun hk => hKDisjointIPrime n hk hNNotMem
        rw [fresh_coordinate_perm_eq_one F s hs hf _ hNNotMemK, h2, replace_block_of_mem _ _ hNNotMem, replace_block_of_mem _ _ hNNotMem]
        rfl
      · rw [h2, replace_block_of_not_mem _ _ hNNotMem, replace_block_of_not_mem _ _ hNNotMem, coordinate_action_apply, Equiv.symm_apply_apply]
    rw [h3, hg.apply_eq_replace_block]
    show replaceOn I' (replaceOn I' ω _) ((transferCoord F s hs (replaceOn I' ω _) (A (replaceOn I' ω _))).symm (restrictTo I' (replaceOn I' ω _))) = _
    rw [read_fresh_block_congr F s hs (fun n hn => replace_block_of_not_mem _ _ fun h => hKDisjointIPrime n hn h),
      hDependsA fun i hi => replace_block_of_not_mem _ _ fun h => Finset.disjoint_left.1 hDisjJI hi h, restrict_replace_block, replace_block_twice,
      Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
  refine ⟨renaming2, b, ⟨J ∪ K ∪ I', hPiRenaming, Finset.disjoint_union_right.2 ⟨hDisjIJK, hDisjIIPrime⟩⟩, ⟨J ∪ K, hBetaRenaming, hDisjIJK⟩, ?_⟩
  generalize hc : ς * b * ς⁻¹ = c at hconj
  refine Subtype.ext (Equiv.ext fun ω => ?_)
  show g.1 ω = π.symm (c.1.symm (π (c.1 ω)))
  rw [hconj]
  exact (hCommutatorEqG ω).symm

theorem controlled_renaming_dist_le_four_mul {X : Type} [MetricSpace X] [MulAction RenamingGroup X] [IsIsometricSMul RenamingGroup X]
    {I J I' : Finset CoordSlot} (hIJ : Disjoint I J) (hDisjIIPrime : Disjoint I I') (hDisjJI : Disjoint J I')
    {T : SampleDomain → Γ} (hT : (SignedDigitExpansion.copySupport I).Is T) {A : SampleDomain → G} (hDependsA : DependsOn A (J : Set CoordSlot)) {ι : Γ → G}
    (hι : Function.Injective ι) {ς : RenamingGroup} (hRenamingUnion2 : Renaming ς.1 (I ∪ J))
    (hRenameA : rename2 ς A = fun ω => A ω + ι (T ω)) {u : X} (hu : SupportedOn I u) {δ : ℝ} (hδ : dist (ς • u) u ≤ δ)
    {g : RenamingGroup} (hg : ControlledRenaming g I I') : dist (g • u) u ≤ 4 * δ := by
  obtain ⟨π, b, ⟨S, hS, hIS⟩, ⟨S', hS', hISPrime⟩, rfl⟩ := exists_commutator_of_disjoint_renamings hIJ hDisjIIPrime hDisjJI hT hDependsA hι hRenamingUnion2 hRenameA hg
  have hπ : π • u = u := hu π S hS hIS
  have hb : b • u = u := hu b S' hS' hISPrime
  calc dist ((π⁻¹ * (ς * b * ς⁻¹)⁻¹ * π * (ς * b * ς⁻¹)) • u) u ≤ 2 * dist ((ς * b * ς⁻¹) • u) u :=
        dist_commutator_smul_le_of_fixed π _ hπ
    _ ≤ 2 * (2 * dist (ς • u) u) := by gcongr; exact dist_conj_smul_le_of_fixed ς b hb
    _ ≤ 4 * δ := by linarith

end Core

end ZetaTheory.TransferCertificate.RenamingCommutators
