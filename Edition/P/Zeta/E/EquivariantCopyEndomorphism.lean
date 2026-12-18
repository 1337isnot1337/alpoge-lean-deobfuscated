/- Reading edition
Assuming generated subobjects are dense, constructs a dimension preserving
endomorphism agreeing with copy permutations on supported generators. It also proves
generated-on monotonicity and renaming, equality of copied step dimensions, agreement on
dense sets, and that the chosen copy embedding intertwines the group action with the
copy homomorphism and moves support to copied coordinates. Names to read with care: the
`ScalarExtensionEquiv` namespace states no scalar extension equivalence, and `hIndexJ`
carries different renaming and disjointness meanings in different proofs.
-/

module
public import P.Zeta.C.CopyZeroPermutationEmbedding
public import P.Zeta.C.ConfigurationRenamingsForZeroCopies
public import P.Auxiliary.E.EquivariantModelPermutationAction
public import P.Auxiliary.G.GroupActionsOnFiltrationSpaces
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.Auxiliary.P.PartitionEntropyAndWeightedPathCopies
public import P.Auxiliary.S.SubmoduleSystemDimensionFormulas
public import P.Auxiliary.V.ValuedLatticeMetricAndCompleteness

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates
open ZetaTheory.ScalarExtensionEquiv.CopyRenamings

variable {K : Type} [Field K] (W : EquivariantModel K)

def GeneratedOn (I : Finset CoordSlot) {κ : Type} [Fintype κ] (S : W.M.Sub κ) : Prop :=
  SubmoduleModel.Generated {U | ∃ (x : PartitionPath CoordSlot) (a : ℝ), x.AdaptedTo I ∧ U = (W.F x).step a} κ S

def IsGeneratedDense : Prop :=
  ∀ (κ : Type) [Fintype κ] (S : W.M.Sub κ), ∀ ε > 0, ∃ S', W.Generated S' ∧ ValuedLattice.dist2 S S' < ε

theorem generatedOver_mono {I J : Finset CoordSlot} (hIJ : I ⊆ J) {κ : Type} [Fintype κ] {S : W.M.Sub κ}
    (hS : GeneratedOn W I S) : GeneratedOn W J S := by
  unfold GeneratedOn at hS ⊢
  refine generated_mono2 ?_ hS
  rintro _ ⟨x, a, hx, hU⟩
  exact ⟨x, a, hx.mono2 hIJ, hU⟩

theorem exists_finset_generated_on {κ : Type} [Fintype κ] {S : W.M.Sub κ} (hS : W.Generated S) : ∃ I, GeneratedOn W I S := by
  unfold EquivariantModel.Generated at hS
  induction hS with
  | gen hU =>
    obtain ⟨x, a, ⟨I, hx⟩, rfl⟩ := hU
    exact ⟨I, SubmoduleModel.Generated.gen ⟨x, a, hx, rfl⟩⟩
  | bot ι => exact ⟨∅, SubmoduleModel.Generated.bot ι⟩
  | inf _ _ ihx2 hIndRight =>
    obtain ⟨I, hA⟩ := ihx2
    obtain ⟨J, hB⟩ := hIndRight
    exact ⟨I ∪ J, SubmoduleModel.Generated.inf (generatedOver_mono W Finset.subset_union_left hA)
      (generatedOver_mono W Finset.subset_union_right hB)⟩
  | sup _ _ ihx2 hIndRight =>
    obtain ⟨I, hA⟩ := ihx2
    obtain ⟨J, hB⟩ := hIndRight
    exact ⟨I ∪ J, SubmoduleModel.Generated.sup (generatedOver_mono W Finset.subset_union_left hA)
      (generatedOver_mono W Finset.subset_union_right hB)⟩
  | map t _ ih =>
    obtain ⟨I, hA⟩ := ih
    exact ⟨I, SubmoduleModel.Generated.map t hA⟩
  | comap t _ ih =>
    obtain ⟨I, hA⟩ := ih
    exact ⟨I, SubmoduleModel.Generated.comap t hA⟩

theorem generatedOver_renaming {I : Finset CoordSlot} {g : finiteRenamingGroup CoordSlot} (hg : Renaming g.1 I) {κ : Type} [Fintype κ]
    {S : W.M.Sub κ} (hS : GeneratedOn W I S) : GeneratedOn W I ((W.act.hom g).app κ S) := by
  unfold GeneratedOn at hS ⊢
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [W.act_filtration_step g x a ⟨I, hx⟩]
    exact SubmoduleModel.Generated.gen ⟨x.move g.1, a, hx.move (Renaming.agreeOn_move hg).1 (Renaming.agreeOn_move hg).2, rfl⟩
  | bot ι => rw [BotHomClass.map_bot]; exact SubmoduleModel.Generated.bot ι
  | inf _ _ ihx2 hIndRight => rw [InfHomClass.map_inf]; exact SubmoduleModel.Generated.inf ihx2 hIndRight
  | sup _ _ ihx2 hIndRight => rw [SupHomClass.map_sup]; exact SubmoduleModel.Generated.sup ihx2 hIndRight
  | map t _ ih => rw [(W.act.hom g).mapComm]; exact SubmoduleModel.Generated.map t ih
  | comap t _ ih => rw [(W.act.hom g).comapComm]; exact SubmoduleModel.Generated.comap t ih

abbrev AdaptedPathLevel : Type := {p : PartitionPath CoordSlot × ℝ // p.1.IsFinitelyAdapted}

def stepOrTop (o : Option AdaptedPathLevel) : W.M.Sub Unit := o.elim ⊤ fun p => (W.F p.1.1).step p.1.2

def copiedStepSub (o : Option AdaptedPathLevel) : W.M.Sub Unit := o.elim ⊤ fun p => (W.F (p.1.1.copyFiltration 0)).step p.1.2

theorem exists_group_elem_copy_steps {ι : Type} [Finite ι] (a : ι → Option AdaptedPathLevel) :
    ∃ s : finiteRenamingGroup CoordSlot, ∀ i, copiedStepSub W (a i) = (W.act.hom s).app Unit (stepOrTop W (a i)) := by
  obtain ⟨I, hI⟩ := PartitionPath.exists_common_support (fun i => (a i).elim PartitionPath.zeroPath fun p => p.1.1) (fun i => by
    show ((a i).elim PartitionPath.zeroPath fun p => p.1.1).IsFinitelyAdapted
    cases a i with
    | none => exact ⟨∅, PartitionPath.topPath_adapted⟩
    | some p => exact p.2)
  obtain ⟨σ, s, -, hs, hσ, -⟩ := exists_renaming_copy_zero I
  refine ⟨s, fun i => ?_⟩
  have hx : ((a i).elim PartitionPath.zeroPath fun p => p.1.1).AdaptedTo I := hI i
  revert hx
  cases a i with
  | none =>
    intro _
    show (⊤ : W.M.Sub Unit) = (W.act.hom s).app Unit ⊤
    exact (TopHomClass.map_top _).symm
  | some p =>
    intro hx
    change p.1.1.AdaptedTo I at hx
    show (W.F (p.1.1.copyFiltration 0)).step p.1.2 = (W.act.hom s).app Unit ((W.F p.1.1).step p.1.2)
    rw [W.act_filtration_step s p.1.1 p.1.2 p.2, copy_zero_eq_move_of_agree hx hs hσ]

theorem dim_map_copied_steps_eq {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option AdaptedPathLevel) (t : Matrix κ ι K) :
    FiniteRankModel.size2 (M := W.M) (⨆ i, SubmoduleModel.Sub.mapVector (fun k => t k i) (stepOrTop W (a i))) =
      FiniteRankModel.size2 (M := W.M) (⨆ i, SubmoduleModel.Sub.mapVector (fun k => t k i) (copiedStepSub W (a i))) := by
  obtain ⟨s, hs⟩ := exists_group_elem_copy_steps W a
  have hk : FiniteRankModel.PreservesDim (W.act.hom s) := fun ι _ S => W.hActDim s ι S
  have e : (⨆ i, SubmoduleModel.Sub.mapVector (fun k => t k i) (copiedStepSub W (a i)) : W.M.Sub κ) =
      (W.act.hom s).app κ (⨆ i, SubmoduleModel.Sub.mapVector (fun k => t k i) (stepOrTop W (a i))) := by
    rw [hk.app_iSup]
    refine iSup_congr fun i => ?_
    rw [hs i]
    exact ((W.act.hom s).mapComm _ _).symm
  rw [e, W.hActDim]

theorem eq_of_agree_on_dense {κ : Type} [Fintype κ] {f f' : W.M.Sub κ → W.M.Sub κ}
    (hf : ∀ a b, ValuedLattice.dist2 (f a) (f b) = ValuedLattice.dist2 a b) (hf' : ∀ a b, ValuedLattice.dist2 (f' a) (f' b) = ValuedLattice.dist2 a b)
    {D : Set (W.M.Sub κ)} (hD : ∀ a, ∀ ε > 0, ∃ b ∈ D, ValuedLattice.dist2 a b < ε) (h : ∀ b ∈ D, f b = f' b)
    (a : W.M.Sub κ) : f a = f' a := by
  refine ValuedLattice.eq_of_valDist_eq_zero (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (ValuedLattice.valDist_nonneg _ _))
  obtain ⟨b, hb, hab⟩ := hD a (ε / 2) (half_pos hε)
  calc ValuedLattice.dist2 (f a) (f' a) ≤ ValuedLattice.dist2 (f a) (f b) + ValuedLattice.dist2 (f b) (f' a) := ValuedLattice.valDist_triangle _ _ _
    _ = ValuedLattice.dist2 a b + ValuedLattice.dist2 a b := by rw [hf, h b hb, hf', ValuedLattice.valDist_comm b a]
    _ < 0 + ε := by linarith

theorem copyHom_equivariant_of_agree (χ : W.M.toSubmoduleModel.Hom W.M.toSubmoduleModel)
    (hχ : ∀ (I : Finset CoordSlot) (s : finiteRenamingGroup CoordSlot) (σ : Equiv.Perm CoordSlot),
      (∀ (ω : Config CoordSlot) (n : CoordSlot), (s.1 ω (σ n) : ℕ) = ω n) → (∀ n ∈ I, σ n = CoordSlot.copyIndex 0 n) →
      ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), GeneratedOn W I S → χ.app κ S = (W.act.hom s).app κ S)
    (g : finiteRenamingGroup CoordSlot) {κ : Type} [Fintype κ] {S : W.M.Sub κ} (hS : W.Generated S) :
    χ.app κ ((W.act.hom g).app κ S) = (W.act.hom (copyIndex g)).app κ (χ.app κ S) := by
  obtain ⟨I, hI⟩ := exists_finset_generated_on W hS
  obtain ⟨J, hIndexJ⟩ := g.2
  obtain ⟨σ, s, -, hs, hσ, -⟩ := exists_renaming_copy_zero (I ∪ J)
  have hg : Renaming g.1 (I ∪ J) := hIndexJ.mono Finset.subset_union_right
  have hS' : GeneratedOn W (I ∪ J) S := generatedOver_mono W Finset.subset_union_left hI
  rw [hχ _ s σ hs hσ _ (generatedOver_renaming W hg hS'), hχ _ s σ hs hσ _ hS', ← W.act.mul, ← W.act.mul,
    ← conj_eq_copyHom hg σ s hs hσ, inv_mul_cancel_right]

theorem exists_copy_endomorphism (hd : IsGeneratedDense W) :
    ∃ cp : W.M.toSubmoduleModel.Hom W.M.toSubmoduleModel, FiniteRankModel.PreservesDim cp ∧
      (∀ (I : Finset CoordSlot) (s : finiteRenamingGroup CoordSlot) (σ : Equiv.Perm CoordSlot),
        (∀ (ω : Config CoordSlot) (n : CoordSlot), (s.1 ω (σ n) : ℕ) = ω n) → (∀ n ∈ I, σ n = CoordSlot.copyIndex 0 n) →
        ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), GeneratedOn W I S → cp.app κ S = (W.act.hom s).app κ S) ∧
      ∀ (g : finiteRenamingGroup CoordSlot) {κ : Type} [Fintype κ] (S : W.M.Sub κ),
        cp.app κ ((W.act.hom g).app κ S) = (W.act.hom (copyIndex g)).app κ (cp.app κ S) := by
  have hgen : ∀ (ι : Type) [Fintype ι],
      ValuedLattice.valClosure (L := W.M.Sub ι) {A | SubmoduleModel.Generated (Set.range (stepOrTop W)) ι A} = Set.univ := by
    intro ι _
    refine Set.eq_univ_of_forall fun S => ?_
    simp only [ValuedLattice.valClosure, Set.mem_setOf_eq]
    intro ε hε
    obtain ⟨S', hS', hd'⟩ := hd ι S ε hε
    refine ⟨S', generated_mono2 ?_ hS', hd'⟩
    rintro _ ⟨x, a, hx, rfl⟩
    exact ⟨some ⟨(x, a), hx⟩, rfl⟩
  obtain ⟨χ, hχ, hk⟩ := FiniteRankModel.exists_hom_of_dense_generators (M := W.M) (N := W.M) (U := stepOrTop W) (V := copiedStepSub W)
    rfl rfl (fun a t => dim_map_copied_steps_eq W a t) hgen
  have h2 : ∀ (I : Finset CoordSlot) (s : finiteRenamingGroup CoordSlot) (σ : Equiv.Perm CoordSlot),
      (∀ (ω : Config CoordSlot) (n : CoordSlot), (s.1 ω (σ n) : ℕ) = ω n) → (∀ n ∈ I, σ n = CoordSlot.copyIndex 0 n) →
      ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), GeneratedOn W I S → χ.app κ S = (W.act.hom s).app κ S := by
    intro I s σ hs hσ κ _ S hS
    unfold GeneratedOn at hS
    induction hS with
    | gen hU =>
      obtain ⟨x, a, hx, rfl⟩ := hU
      have e : χ.app Unit ((W.F x).step a) = (W.F (x.copyFiltration 0)).step a := hχ (some ⟨(x, a), ⟨I, hx⟩⟩)
      rw [e, W.act_filtration_step s x a ⟨I, hx⟩, copy_zero_eq_move_of_agree hx hs hσ]
    | bot ι => rw [BotHomClass.map_bot, BotHomClass.map_bot]
    | inf _ _ ihx2 hIndRight => rw [InfHomClass.map_inf, InfHomClass.map_inf, ihx2, hIndRight]
    | sup _ _ ihx2 hIndRight => rw [SupHomClass.map_sup, SupHomClass.map_sup, ihx2, hIndRight]
    | map t _ ih => rw [χ.mapComm, (W.act.hom s).mapComm, ih]
    | comap t _ ih => rw [χ.comapComm, (W.act.hom s).comapComm, ih]
  refine ⟨χ, hk, h2, fun g κ _ S => ?_⟩
  have hg : FiniteRankModel.PreservesDim (W.act.hom g) := fun ι _ S => W.hActDim g ι S
  have hg' : FiniteRankModel.PreservesDim (W.act.hom (copyIndex g)) := fun ι _ S => W.hActDim (copyIndex g) ι S
  exact eq_of_agree_on_dense W (f := fun S => χ.app κ ((W.act.hom g).app κ S))
    (f' := fun S => (W.act.hom (copyIndex g)).app κ (χ.app κ S))
    (fun a b => by simp only [hk.dist2, hg.dist2]) (fun a b => by simp only [hk.dist2, hg'.dist2])
    (D := {S | W.Generated S}) (fun a ε hε => hd κ a ε hε) (fun b hb => copyHom_equivariant_of_agree W χ h2 g hb) S

variable {W} (hd : IsGeneratedDense W)

def chosenEndomorphism : W.M.toSubmoduleModel.Hom W.M.toSubmoduleModel := (exists_copy_endomorphism W hd).choose

theorem copyEndo_preservesDim : FiniteRankModel.PreservesDim (chosenEndomorphism hd) := (exists_copy_endomorphism W hd).choose_spec.1

def copyEmbed (y : W.M.F) : W.M.F := FiniteRankModel.mapFiltration (chosenEndomorphism hd) (fun A => copyEndo_preservesDim hd Unit A) y

theorem copyEmbed_eq_smul_of_supported {I S₀ : Finset CoordSlot} {σ : Equiv.Perm CoordSlot} {s : finiteRenamingGroup CoordSlot}
    (hs : ∀ (ω : Config CoordSlot) (n : CoordSlot), (s.1 ω (σ n) : ℕ) = ω n) (hσ : ∀ n ∈ I, σ n = CoordSlot.copyIndex 0 n)
    (hFixOutside : ∀ n ∉ S₀, σ n = n) {y : W.M.F} (hy : SupportedOn I y) : copyEmbed hd y = s • y := by
  refine Filtration2.ext (funext fun a => ?_)
  simp only [copyEmbed, FiniteRankModel.isoTransfer_step, EquivariantModel.smul_eq_actOn, EquivariantModel.actOn_step]
  have hfix : ∀ (h : finiteRenamingGroup CoordSlot) (J : Finset CoordSlot), Renaming h.1 J → Disjoint I J →
      (W.act.hom h).app Unit (y.step a) = y.step a := fun h J hh hIndexJ => by
    have e := congrArg (fun z : W.M.F => z.step a) (hy h J hh hIndexJ)
    simpa only [EquivariantModel.smul_eq_actOn, EquivariantModel.actOn_step] using e
  refine ValuedLattice.eq_of_valDist_eq_zero (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (ValuedLattice.valDist_nonneg _ _))
  obtain ⟨S', hS', hZS⟩ := hd Unit (y.step a) (ε / 2) (half_pos hε)
  obtain ⟨K', hK'⟩ := exists_finset_generated_on W hS'
  obtain ⟨σ', s', S₁, hs', hσ', hS₁⟩ := exists_renaming_copy_zero (K' ∪ I)
  have hcp : (chosenEndomorphism hd).app Unit S' = (W.act.hom s').app Unit S' :=
    (exists_copy_endomorphism W hd).choose_spec.2.1 (K' ∪ I) s' σ' hs' hσ' S' (generatedOver_mono W Finset.subset_union_left hK')
  have hIndexJ : Renaming (s⁻¹ * s').1 ((S₀ ∪ S₁) \ I) :=
    renaming_inv_mul_of_agree hs hs' (fun n hn => (hσ' n (Finset.mem_union_right _ hn)).trans (hσ n hn).symm) hFixOutside hS₁
  have hss : (W.act.hom s').app Unit (y.step a) = (W.act.hom s).app Unit (y.step a) := by
    calc (W.act.hom s').app Unit (y.step a) = (W.act.hom (s * (s⁻¹ * s'))).app Unit (y.step a) := by
          rw [mul_inv_cancel_left]
      _ = (W.act.hom s).app Unit (y.step a) := by rw [W.act.mul, hfix _ _ hIndexJ Finset.disjoint_sdiff]
  have hka : FiniteRankModel.PreservesDim (W.act.hom s') := fun ι _ S => W.hActDim s' ι S
  calc ValuedLattice.dist2 ((chosenEndomorphism hd).app Unit (y.step a)) ((W.act.hom s).app Unit (y.step a))
      ≤ ValuedLattice.dist2 ((chosenEndomorphism hd).app Unit (y.step a)) ((chosenEndomorphism hd).app Unit S') +
        ValuedLattice.dist2 ((chosenEndomorphism hd).app Unit S') ((W.act.hom s).app Unit (y.step a)) := ValuedLattice.valDist_triangle _ _ _
    _ = ValuedLattice.dist2 (y.step a) S' + ValuedLattice.dist2 S' (y.step a) := by
        rw [(copyEndo_preservesDim hd).dist2, hcp, ← hss, hka.dist2]
    _ < 0 + ε := by rw [ValuedLattice.valDist_comm S']; linarith

theorem exists_smul_eq_copyEmbed (I : Finset CoordSlot) : ∃ g : finiteRenamingGroup CoordSlot, ∀ y : W.M.F, SupportedOn I y → copyEmbed hd y = g • y := by
  obtain ⟨σ, s, S₀, hs, hσ, hFixOutside⟩ := exists_renaming_copy_zero I
  exact ⟨s, fun y hy => copyEmbed_eq_smul_of_supported hd hs hσ hFixOutside hy⟩

theorem copyEmbed_group_smul (g : finiteRenamingGroup CoordSlot) (y : W.M.F) : copyEmbed hd (g • y) = copyIndex g • copyEmbed hd y := by
  refine Filtration2.ext (funext fun a => ?_)
  simp only [copyEmbed, FiniteRankModel.isoTransfer_step, EquivariantModel.smul_eq_actOn, EquivariantModel.actOn_step]
  exact (exists_copy_endomorphism W hd).choose_spec.2.2 g (y.step a)

theorem supportedOn_copyEmbed {I : Finset CoordSlot} {y : W.M.F} (hy : SupportedOn I y) :
    SupportedOn (I.image (CoordSlot.copyIndex 0)) (copyEmbed hd y) := by
  obtain ⟨σ, s, S₀, hs, hσ, hFixOutside⟩ := exists_renaming_copy_zero I
  rw [copyEmbed_eq_smul_of_supported hd hs hσ hFixOutside hy]
  intro g I' hg hd'
  have hk : Renaming (s⁻¹ * g * s).1 (I'.image σ.symm) := renaming_conj_of_move_agreement hs hg
  have hdisj : Disjoint I (I'.image σ.symm) := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn'
    exact Finset.disjoint_left.1 hd' (Finset.mem_image_of_mem (CoordSlot.copyIndex 0) hn)
      (by rw [← hσ _ hn, σ.apply_symm_apply]; exact hm)
  calc g • s • y = s • (s⁻¹ * g * s) • y := by
        rw [smul_smul, smul_smul]
        congr 1
        group
    _ = s • y := by rw [hy _ _ hk hdisj]

end ZetaTheory.ScalarExtensionEquiv
