/- Reading edition
Characterizes finite renaming supports through coordinate agreement, proves that
disjointly supported renamings commute, and tracks supports under conjugation by
coordinate swaps.
-/

module

public import P.Analytic.S.SevenModuleAggregateImport
@[expose] public section
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.RenamingInvariance
variable {Γ Δ : Type}
theorem agree_on_iff {I : Finset CoordSlot} {ω ω' : SampleDomain} : agreeOn I ω ω' ↔ ∀ n ∈ I, ω n = ω' n := by
  rw [agreeOn, Setoid.ker_def, funext_iff, Subtype.forall]
theorem agree_off_iff {I : Finset CoordSlot} {ω ω' : SampleDomain} : agreeOff I ω ω' ↔ ∀ n ∉ I, ω n = ω' n := by
  rw [agreeOff, Setoid.ker_def, funext_iff, Subtype.forall]
theorem renaming_iff_coord_agreement {g : Equiv.Perm SampleDomain} {I : Finset CoordSlot} : Renaming g I ↔
    (∀ ω, ∀ n ∉ I, g ω n = ω n) ∧ ∀ ω ω', (∀ n ∈ I, ω n = ω' n) → ∀ n ∈ I, g ω n = g ω' n := by
  simp only [Renaming, agree_off_iff, agree_on_iff]
theorem rename_mul (g h : RenamingGroup) (Z : SampleDomain → Γ) : rename2 (g * h) Z = rename2 g (rename2 h Z) := rfl
theorem rename_one (Z : SampleDomain → Γ) : rename2 1 Z = Z := rfl
theorem rename_inv_rename (g : RenamingGroup) (Z : SampleDomain → Γ) : rename2 g⁻¹ (rename2 g Z) = Z :=
  funext fun _ => by simp [rename2, Equiv.Perm.inv_def]
theorem rename_pair (g : RenamingGroup) (Z : SampleDomain → Γ) (Z' : SampleDomain → Δ) :
    rename2 g (pair2 Z Z') = pair2 (rename2 g Z) (rename2 g Z') := rfl
theorem rename_eq_of_determinedBy {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (hDataZ : determinedBy Z Z') {g : RenamingGroup}
    (hg : rename2 g Z' = Z') : rename2 g Z = Z := funext fun _ => hDataZ _ _ (congrFun hg _)
theorem pair_index_mutual_dependence {Z : SampleDomain → Γ} {I : Finset CoordSlot} (hDataZ : DependsOn Z (I : Set CoordSlot)) :
    determinedBy Z (restrictTo I) := fun _ _ hω => hDataZ fun n hn => congrFun hω ⟨n, hn⟩
theorem restrict_dependsOn (I : Finset CoordSlot) : DependsOn (restrictTo I) (I : Set CoordSlot) :=
  fun _ _ h => funext fun n => h n n.2
theorem dependsOn_of_determinedBy {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (hDataZ : determinedBy Z Z') {I : Set CoordSlot}
    (h : DependsOn Z' I) : DependsOn Z I := fun _ _ hω => hDataZ _ _ (h hω)
theorem pair_dependsOn_support {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} {I I' : Finset CoordSlot}
    (h : DependsOn Z (I : Set CoordSlot)) (h' : DependsOn Z' (I' : Set CoordSlot)) :
    DependsOn (pair2 Z Z') ((I ∪ I' : Finset CoordSlot) : Set CoordSlot) :=
  fun _ _ hω => Prod.ext (h fun n hn => hω n (by simp [hn])) (h' fun n hn => hω n (by simp [hn]))
theorem disjoint_renamings_commute {g h : RenamingGroup} {I I' : Finset CoordSlot} (hg : Renaming g.1 I)
    (hh : Renaming h.1 I') (hd : Disjoint I I') : g * h = h * g := by
  rw [renaming_iff_coord_agreement] at hg hh
  refine Subtype.ext (Equiv.ext fun ω => funext fun n => ?_)
  simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply]
  by_cases hn : n ∈ I
  · rw [hh.1 _ n (Finset.disjoint_left.1 hd hn)]
    exact hg.2 _ _ (fun m hm => hh.1 ω m (Finset.disjoint_left.1 hd hm)) n hn
  by_cases hn' : n ∈ I'
  · rw [hg.1 _ n hn]
    exact hh.2 _ _ (fun m hm => (hg.1 ω m (Finset.disjoint_right.1 hd hm)).symm) n hn'
  rw [hg.1 _ n hn, hh.1 _ n hn', hh.1 _ n hn', hg.1 _ n hn]
def FixesAndPreserves (Y Y' : ConfigPartition CoordSlot) (g : RenamingGroup) : Prop :=
  (∀ ω, Y (g.1 ω) ω) ∧ ∀ ω ω', Y' ω ω' → Y' (g.1 ω) (g.1 ω')
theorem fixesAndPreserves_iff_disjoint {I : Finset CoordSlot} {g : RenamingGroup} :
    FixesAndPreserves (agreeOn I) (agreeOff I) g ↔ ∃ I', Renaming g.1 I' ∧ Disjoint I I' := by
  simp only [FixesAndPreserves, agree_on_iff, agree_off_iff]
  refine ⟨fun ⟨hfix, hoff⟩ => ?_, fun ⟨I', hg, hI⟩ => ?_⟩
  · obtain ⟨J, hIndexJ⟩ := g.2; rw [renaming_iff_coord_agreement] at hIndexJ
    refine ⟨J \ I, renaming_iff_coord_agreement.2 ⟨fun ω n hn => ?_, fun ω ω' h n hn => ?_⟩, Finset.disjoint_sdiff⟩
    · by_cases hnI : n ∈ I
      exacts [hfix ω n hnI, hIndexJ.1 ω n fun hnLeJ => hn (Finset.mem_sdiff.2 ⟨hnLeJ, hnI⟩)]
    obtain ⟨hnLeJ, hnI⟩ := Finset.mem_sdiff.1 hn
    let ν : SampleDomain := fun m => if m ∈ I then ω m else ω' m
    rw [← hIndexJ.2 ν ω (fun m hm => ?_) n hnLeJ]
    · exact hoff ν ω' (fun m hm => by simp [ν, hm]) n hnI
    simp only [ν]; split_ifs with hFactorNeZero6
    exacts [rfl, (h m (Finset.mem_sdiff.2 ⟨hm, hFactorNeZero6⟩)).symm]
  rw [renaming_iff_coord_agreement] at hg
  refine ⟨fun ω n hn => hg.1 ω n (Finset.disjoint_left.1 hI hn), fun ω ω' h n hn => ?_⟩
  by_cases hn' : n ∈ I'
  · exact hg.2 ω ω' (fun m hm => h m (Finset.disjoint_right.1 hI hm)) n hn'
  simpa [hg.1 ω n hn', hg.1 ω' n hn'] using h n hn
private theorem move_iff_symm_apply {Y : ConfigPartition CoordSlot} {k : Equiv.Perm SampleDomain} {a b : SampleDomain} :
    Y.move k a b ↔ Y (k.symm a) (k.symm b) := Iff.rfl
theorem fixesAndPreserves_move_iff_conj {Y Y' : ConfigPartition CoordSlot} (k g : RenamingGroup) :
    FixesAndPreserves (Y.move k.1) (Y'.move k.1) g ↔ FixesAndPreserves Y Y' (k⁻¹ * g * k) := by
  simp only [FixesAndPreserves, move_iff_symm_apply, Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply]
  exact ⟨fun ⟨h1, h2⟩ => ⟨fun ω => by simpa using h1 (k.1 ω), fun ω ω' h => by
      simpa using h2 (k.1 ω) (k.1 ω') (by simpa using h)⟩,
    fun ⟨h1, h2⟩ => ⟨fun ω => by simpa using h1 (k.1⁻¹ ω), fun ω ω' h => by simpa using h2 _ _ h⟩⟩
theorem renaming_conj_of_move_agreement {σ g : RenamingGroup} {τ : ℕ → Equiv.Perm ℕ} (hσ : σ.1 = permuteSample τ) {I' I'' : Finset CoordSlot}
    (hI : ∀ n, n ∈ I'' ↔ permuteIndex τ n ∈ I') (hg : Renaming g.1 I') :
    Renaming (σ⁻¹ * g * σ).1 I'' := by
  rw [renaming_iff_coord_agreement] at hg ⊢
  have hc : ∀ (ω : SampleDomain) n, (σ⁻¹ * g * σ).1 ω n = g.1 (permuteSample τ ω) (permuteIndex τ n) := fun ω n => by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply, hσ]; rfl
  have hb : ∀ (ω : SampleDomain) n, permuteSample τ ω (permuteIndex τ n) = ω n := fun ω n =>
    show ω (n.1, (τ n.1).symm (τ n.1 n.2)) = ω n by rw [Equiv.symm_apply_apply]; rfl
  refine ⟨fun ω n hn => by rw [hc, hg.1 _ _ fun h' => hn ((hI n).2 h'), hb], fun ω ω' h n hn => ?_⟩
  rw [hc, hc]; refine hg.2 _ _ (fun m hm => ?_) _ ((hI n).1 hn)
  obtain ⟨m₀, rfl⟩ : ∃ m₀, permuteIndex τ m₀ = m :=
    ⟨(m.1, (τ m.1).symm m.2), Prod.ext rfl (Equiv.apply_symm_apply _ _)⟩
  rw [hb, hb]; exact h m₀ ((hI m₀).2 hm)
theorem exists_conj_support_of_swap {σ g : RenamingGroup} {J J' : Finset CoordSlot} (hσ : isInvolutiveSwap σ J J') {I' : Finset CoordSlot}
    (hg : Renaming g.1 I') :
    ∃ I'', Renaming (σ⁻¹ * g * σ).1 I'' ∧ (Disjoint I' J' → Disjoint I'' J) ∧
      ∀ A, Disjoint A (J ∪ J') → Disjoint A I' → Disjoint A I'' := by
  obtain ⟨τ, hστ, hinv, hIndexJ, hfix⟩ := hσ
  have hI : ∀ n, n ∈ I'.image (permuteIndex τ) ↔ permuteIndex τ n ∈ I' := fun n =>
    ⟨fun hn => by obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn; rwa [hinv],
      fun hn => Finset.mem_image.2 ⟨_, hn, hinv n⟩⟩
  refine ⟨_, renaming_conj_of_move_agreement hστ hI hg, fun hd => Finset.disjoint_left.2 fun n hn hnLeJ =>
      Finset.disjoint_left.1 hd ((hI n).1 hn) (hIndexJ ▸ Finset.mem_image_of_mem _ hnLeJ),
    fun A hA hAI => Finset.disjoint_left.2 fun n hnA hn => ?_⟩
  obtain ⟨h1, h2⟩ := Finset.notMem_union.1 (Finset.disjoint_left.1 hA hnA)
  exact Finset.disjoint_left.1 hAI hnA (by simpa [hfix n h1 h2] using (hI n).1 hn)
end AuxiliaryTheory.PrimeCoordinates.RenamingInvariance
