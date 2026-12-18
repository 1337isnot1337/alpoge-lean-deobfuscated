/- Reading edition
Combines cancellation for finite box sums, transport of singleton supports and
transvection identities to construct compatible gradings for shared columns and weighted
basis lines.
-/

import P.NumberFields.W.WittFrameGradingsFromOrbitLines

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

namespace TransportedGradingCancellation

theorem cancels_on_steps_finset_box_sum {K : Type} [Field K] {M : FiniteRankModel.{0} K} (N : GradingRep M) {σ : Type} (s : Finset σ)
    (u : σ → M.F)
    (hu : ∀ α ∈ s, N.CancelsOnSteps (u α)) : N.CancelsOnSteps (PrimeCoordinates.coneSum s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.CancelsOnSteps (u α)) → N.CancelsOnSteps ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.up_down_opposite.compatible_smul N.up_down_opposite.compatible_left 0
    | cons a l ih =>
      intro hl
      exact N.up_down_opposite.compatible_box (hl a (List.mem_cons_self ..))
          (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

theorem basis_line_positively_homogeneous {p m : ℕ} (a c : ℕ) (i : ℕ) :
    SplitsByLevel (Finsupp.single a 1) (cyclicSubmodule (basisVector c : LevelVector p m) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_)
      (le_iSup (fun d => cyclicSubmodule (basisVector c : LevelVector p m) i ⊓ levelSet p m _ d)
    ((Finsupp.single a 1 : ℕ →₀ ℤ) c))) (iSup_le fun _ => inf_le_left)
  refine Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ ?_))
  exact Finsupp.single_mem_supported _ _ rfl

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {Dg : WeightedSupportSystem W} [W.IsDense] (S : WindowWeightScheme Dg) {U : Set ℝ}
  {lam : ℝ≥0}
  (ok : withinBounds p (identityIndicatorWeight U) lam)
include ok

private theorem smul_extended_rep_linear_combo4 {m : ℕ} (ι : ℕ ↪ ℕ) (g : PrimeCoordinates.RenamingGroup) {a : LevelVector p m}
    (ha : IsPrimitive2 a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.extendedRep (identityIndicatorWeight U) lam ι (cyclicSubmodule a i) =
        S.G (identityIndicatorWeight U) (m + 1) i (rename2 g (coordForm ι a)) := by
  rw [S.extendedRep_of_fg (linePoint_fg a i), S.finiteBlockFiltration_linePoint ok.pf ha hi, (S.up_symmetric ok.pf hi).eqv g _ (nondegenerate_of_primitive ha)]

end TransportedGradingCancellation

open TransportedGradingCancellation in
theorem tagged_grading_cancels_combination : TransportedGradingCancellation := by
  intro p _ _ W _ D S U lam m _ _ ok R A _ _ Z h g l _ _ _ hLam5 a
  refine cancels_on_steps_finset_box_sum _ _ _ fun k _ => cancels_on_steps_finset_box_sum _ _ _ fun j _ =>
      (transportedCoordGrading R h g (positiveIndex A l)).up_down_opposite.compatible_smul ?_ _
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  have e : S.G (identityIndicatorWeight U) (m + 1) ((j : ℕ) + 1) (Z k) = FiniteRankModel.mapFiltration _ ((R.hφ.comp (W.hActDim h)) Unit)
      (R.X.act.actOnFiltration g (R.X.ζ (cyclicSubmodule (basisVector (positiveIndex A k)) ((j : ℕ) + 1)))) := by
    rw [← hLam5 k, ← smul_extended_rep_linear_combo4 S ok _ h (basis_isPrimitive g _) hj, ← R.val _ (.inl (linePoint_fg _ _)),
      R.X.hEquivariant g _ (.inl (linePoint_fg _ _)), act_linePoint]
    rfl
  rw [e]
  refine (PrimeCoordinates.mapFiltration_cancelsOnSteps_iff _ _).2 ((PrimeCoordinates.mapFiltration_cancelsOnSteps_iff _ _).2 ?_)
  exact R.X.gradingOf_cancels_zeta (.inl (linePoint_fg _ _)) (basis_line_positively_homogeneous _ _ _)

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

namespace CommonCompatibleColumnExtension

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W}

theorem renamed_grading_one_up {S : WindowWeightScheme D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : OrbitLineRealization S U lam m) (h : finiteRenamingGroup)
    (a : ℕ) :
    (transportedCoordGrading R h 1 a).up = h • S.extendedRep (identityIndicatorWeight U) lam (Function.Embedding.refl ℕ)
        (spanSingleton (basisVector a : LevelVector p m)) := by
  have one : mapFilt (R.X.act.hom_preserves_rank 1) (R.X.coordGrading a).up = (R.X.coordGrading a).up :=
      Filtration2.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inl (Submodule.fg_span_singleton _)), ← EquivariantGaussianEmbedding.coordGrading_up, ← one]
  exact Filtration2.ext (funext fun _ => rfl)

theorem renamed_grading_one_down {S : WindowWeightScheme D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : OrbitLineRealization S U lam m) (h : finiteRenamingGroup)
    (a : ℕ) :
    (transportedCoordGrading R h 1 a).down2 = h • S.extendedRep (identityIndicatorWeight U) lam (Function.Embedding.refl ℕ)
        (hyp (1 : LinearGroup p m) a) := by
  have one : mapFilt (R.X.act.hom_preserves_rank 1) (R.X.coordGrading a).down2 = (R.X.coordGrading a).down2 :=
      Filtration2.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inr (cofinite_hyp 1 a)), ← EquivariantGaussianEmbedding.coordGrading_down, ← one]
  exact Filtration2.ext (funext fun _ => rfl)

theorem extendedRep_basis_line_supported [W.IsDense] (S : WindowWeightScheme D) {γ : ℝ → ℝ≥0} (hγ : isWindowWeight p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ)
    (m a : ℕ) :
    PrimeCoordinates.SupportedOn {pairIndex p m ι a} (S.extendedRep γ lam ι (spanSingleton (basisVector a : LevelVector p m))) := by
  rw [S.extendedRep_of_fg (Submodule.fg_span_singleton _)]
  refine (S.finiteBlockFiltration_properties hγ (Submodule.fg_span_singleton _)).2.1.supported_on_of_depends_on fun ω ω' e =>
      funext fun v => ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 v.2
  show coordForm ι v.1 ω = coordForm ι v.1 ω'
  rw [← hc, coordForm, PrimeCoordinates.linear_form_smul]
  exact congrArg (c * ·) (basis_form_dependsOn_of_mem (Finset.mem_singleton_self _) e)

theorem supportedOn_singleton_of_rename {X : Type} [MulAction PrimeCoordinates.RenamingGroup X] {y : X} {n : CoordSlot}
    (hy : PrimeCoordinates.SupportedOn {n} y)
    (σ : Equiv.Perm CoordSlot) (g : PrimeCoordinates.RenamingGroup)
    (hg : ∀ I : Finset CoordSlot, ConfigPartition.move g.1 (agreeOn I) = agreeOn (I.image σ) ∧
      ConfigPartition.move g.1 (agreeOff I) = agreeOff (I.image σ)) :
    PrimeCoordinates.SupportedOn {σ n} (g • y) := by
  have hB : (PrimeCoordinates.CoordBlock.mk g {n}).On2 (g • y) := by
    show PrimeCoordinates.SupportedOn {n} (g⁻¹ • g • y)
    rwa [inv_smul_smul]
  have := (PrimeCoordinates.CoordBlock.on_iff_of_relations_eq (B := ⟨g, {n}⟩) (B' := PrimeCoordinates.CoordBlock.ofFinset {σ n}) ?_ ?_
      (g • y)).1 hB
  · simpa [PrimeCoordinates.CoordBlock.On2, PrimeCoordinates.CoordBlock.ofFinset] using this
  · show ConfigPartition.move g.1 (agreeOn {n}) = ConfigPartition.move (1 : PrimeCoordinates.RenamingGroup).1 (agreeOn {σ n})
    rw [(hg _).1, Finset.image_singleton]
    rfl
  · show ConfigPartition.move g.1 (agreeOff {n}) = ConfigPartition.move (1 : PrimeCoordinates.RenamingGroup).1 (agreeOff {σ n})
    rw [(hg _).2, Finset.image_singleton]
    rfl

end CommonCompatibleColumnExtension

open CommonCompatibleColumnExtension in
theorem common_extension_column_gradings : CommonCompatibleColumnExtension := by
  intro cs slotIndex postEquiv tm hz _ p _ _ W _ D S U lam m hU hUI ok R A B _ _ _ _ Z Z' hDataZ hZ'
  let ι := Function.Embedding.refl ℕ
  let E : ℕ → PrimeCoordinates.SampleDomain → ZMod (p ^ (m + 1)) := fun l => coordForm ι (basisVector l : LevelVector p m)
  obtain ⟨I, hI⟩ := (chooseBasisRenaming m Z).2
  obtain ⟨I', hI'⟩ := (chooseBasisRenaming m Z').2
  set M := (I ∪ I').sup (fun n : CoordSlot => n.2) + Fintype.card A + 1 with hM
  let F : B → ℕ := fun b => M + Fintype.equivFin B b
  have hNotMemUnion : ∀ b, PrimeCoordinates.digitIndex (p ^ (m + 1)) (F b) ∉ I ∪ I' := fun b hb => by
    have := Finset.le_sup (f := fun n : CoordSlot => n.2) hb
    simp only [PrimeCoordinates.digitIndex, F] at this
    omega
  let t : A ⊕ B → ℕ := Sum.elim (positiveIndex A) F
  have hTInjective : Function.Injective t := by
    have low : ∀ x, positiveIndex A x ≤ Fintype.card A := fun x => (Fintype.equivFin A x).isLt
    rintro (x | x) (y | y) e
    · exact congrArg Sum.inl ((positiveIndex A).injective e)
    · have := low x
      simp only [t, Sum.elim_inl, Sum.elim_inr, F] at e
      omega
    · have := low y
      simp only [t, Sum.elim_inl, Sum.elim_inr, F] at e
      omega
    · simp only [t, Sum.elim_inr, F] at e
      exact congrArg Sum.inr ((Fintype.equivFin B).injective (Fin.ext (by omega)))
  set c := positiveIndex (A ⊕ B)
  let τ : ℕ → ℕ := fun l => if h : ∃ k, c k = l then t h.choose else l
  have hτ : ∀ k, τ (c k) = t k := fun k => by
    have ex : ∃ k', c k' = c k := ⟨k, rfl⟩
    simp only [τ, ex, ↓reduceDIte]
    exact congrArg t (c.injective ex.choose_spec)
  let f : CoordSlot → CoordSlot := fun n => (n.1, τ n.2)
  let I₀ : Finset CoordSlot := Finset.univ.image fun k => PrimeCoordinates.digitIndex (p ^ (m + 1)) (c k)
  have inj : Set.InjOn f I₀ := by
    intro n₁ h₁ n₂ h₂ e
    obtain ⟨k₁, -, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨k₂, -, rfl⟩ := Finset.mem_image.1 h₂
    have : t k₁ = t k₂ := by
      rw [← hτ, ← hτ]
      exact congrArg Prod.snd e
    rw [hTInjective this]
  obtain ⟨σ, S₀, keep, hS0Spec, fix⟩ := ConfigRenaming.exists_finite_perm_extending_inj I₀ f inj fun _ _ => rfl
  have hσ : ∀ k, σ (PrimeCoordinates.digitIndex (p ^ (m + 1)) (c k)) = PrimeCoordinates.digitIndex (p ^ (m + 1)) (t k) :=
      fun k => by
    rw [hS0Spec _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    show (_, τ (c k)) = _
    rw [hτ]
    rfl
  obtain ⟨g₀, hg₀, act, hG0Act⟩ := exists_renaming_of_index_perm σ
    (fun n => by show (σ n).1 + 2 = n.1 + 2; rw [keep]) S₀ fix
  let π : PrimeCoordinates.RenamingGroup := ⟨g₀, S₀, hg₀⟩
  have hπ : ∀ k, PrimeCoordinates.rename2 π (E (c k)) = E (t k) := fun k => by
    funext ω
    show coordForm ι (basisVector (c k)) (g₀.symm ω) = coordForm ι (basisVector (t k)) ω
    simp only [coordForm, basisVector, PrimeCoordinates.linear_form_single_one]
    show (((g₀.symm ω (PrimeCoordinates.digitIndex (p ^ (m + 1)) (c k))) : ℕ) : ZMod (p ^ (m + 1))) =
        ((ω (PrimeCoordinates.digitIndex (p ^ (m + 1)) (t k)) : ℕ) : ZMod (p ^ (m + 1)))
    have := act (g₀.symm ω) (PrimeCoordinates.digitIndex (p ^ (m + 1)) (c k))
    rw [Equiv.apply_symm_apply, hσ] at this
    rw [this]
  let V : B → PrimeCoordinates.SampleDomain → ZMod (p ^ (m + 1)) := fun b => E (F b)
  have hRenamingSubset : ∀ {J : Finset CoordSlot} {g : PrimeCoordinates.RenamingGroup}, Renaming g.1 J → J ⊆ I ∪ I' →
      ∀ b, PrimeCoordinates.rename2 g (V b) = V b := fun hIndexJ sub b =>
    PrimeCoordinates.Renaming.rename_eq_of_disjoint hIndexJ (Finset.disjoint_singleton_right.2 fun h => hNotMemUnion b (sub h))
      (basis_form_dependsOn_of_mem (Finset.mem_singleton_self _))
  have carry : ∀ (Y : A → PrimeCoordinates.SampleDomain → ZMod (p ^ (m + 1))), PrimeCoordinates.Uniform2 (fun ω α => Y α ω) →
      (∀ b, PrimeCoordinates.rename2 (chooseBasisRenaming m Y) (V b) = V b) →
      ∀ k, PrimeCoordinates.rename2 (chooseBasisRenaming m Y * π) (E (c k)) = Sum.elim Y V k := by
    intro Y hY hc k
    show PrimeCoordinates.rename2 (chooseBasisRenaming m Y) (PrimeCoordinates.rename2 π (E (c k))) = _
    rw [hπ]
    cases k with
    | inl x => exact cs p m Y hY x
    | inr b => exact hc b
  have hNondegTranspose : ∀ (Y : A → PrimeCoordinates.SampleDomain → ZMod (p ^ (m + 1))), PrimeCoordinates.Uniform2 (fun ω α => Y α ω) →
      (∀ b, PrimeCoordinates.rename2 (chooseBasisRenaming m Y) (V b) = V b) →
          PrimeCoordinates.Uniform2 (fun ω α => Sum.elim Y V α ω) := by
    intro Y hY hc
    have := (PrimeCoordinates.ShearSymmetry.nondegenerate_coord_forms_of_embedding ι (1 : LinearGroup p m) c).rename2 (chooseBasisRenaming m Y * π)
    convert this using 1
    funext ω α
    exact (congrFun (carry Y hY hc α) ω).symm
  have level : ∀ (Y : A → PrimeCoordinates.SampleDomain → ZMod (p ^ (m + 1)))
      (hY : PrimeCoordinates.Uniform2 (fun ω α => Y α ω))
      (hc : ∀ b, PrimeCoordinates.rename2 (chooseBasisRenaming m Y) (V b) = V b) (b : B),
      ColumnTorusCompatibility (S.windowGeneratorSum (identityIndicatorWeight U) (m + 1)) (orbitFrameCombination R) (Sum.elim Y V) (.inr b)
        (transportedCoordGrading R (chooseBasisRenaming m Y * π) 1 (c (.inr b))) := fun Y hY hc b =>
    ⟨postEquiv p W D S U lam m hU hUI ok R (Sum.elim Y V) (chooseBasisRenaming m Y * π) 1 (.inr b) (hNondegTranspose Y hY hc) rfl
             (actOn_one _)
             (carry Y hY hc),
      tm cs slotIndex p W D S U lam m hU hUI ok R (Sum.elim Y V) (chooseBasisRenaming m Y * π) 1 (.inr b)
          (hNondegTranspose Y hY hc) rfl (actOn_one _)
        (carry Y hY hc)⟩
  have hV := hRenamingSubset hI Finset.subset_union_left
  have hV' := hRenamingSubset hI' Finset.subset_union_right
  refine ⟨V, hNondegTranspose Z hDataZ hV, hNondegTranspose Z' hZ' hV', fun b => ⟨_, level Z hDataZ hV b, ?_⟩⟩
  convert level Z' hZ' hV' b using 1
  have move : ∀ {J : Finset CoordSlot} {g : PrimeCoordinates.RenamingGroup}, Renaming g.1 J → J ⊆ I ∪ I' → ∀ {y : W.M.F},
      PrimeCoordinates.SupportedOn {PrimeCoordinates.digitIndex (p ^ (m + 1)) (c (.inr b))} y → (g * π) • y = π • y := by
    intro J g hIndexJ sub y hy
    rw [mul_smul]
    refine supportedOn_singleton_of_rename hy σ π hG0Act g J hIndexJ
        (Finset.disjoint_singleton_left.2 fun h => hNotMemUnion b (sub ?_))
    rw [hσ] at h
    exact h
  have up := extendedRep_basis_line_supported S ok.pf lam ι m (c (.inr b))
  have down2 := (hz p W D S U lam m ι (c (.inr b)) hU hUI ok).2
  refine GradingRep.ext ?_ ?_
  · rw [renamed_grading_one_up, renamed_grading_one_up, move hI Finset.subset_union_left up,
        move hI' Finset.subset_union_right up]
  · rw [renamed_grading_one_down, renamed_grading_one_down, move hI Finset.subset_union_left down2,
        move hI' Finset.subset_union_right down2]

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

namespace UpdatedCoordinateGradingExistence

variable {p m : ℕ}

theorem coordForm_sum_smul (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1)))
    (u : A → LevelVector p m) :
    coordForm ι (∑ k, c k • u k) = fun ω => ∑ k, c k * coordForm ι (u k) ω := by
  funext ω
  let L : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) :=
    { toFun := fun a => coordForm ι a ω
      map_add' := fun a b => congrFun (PrimeCoordinates.linear_form_add ι a b) ω
      map_smul' := fun r a => congrFun (PrimeCoordinates.linear_form_smul ι r a) ω }
  change L (∑ k, c k • u k) = ∑ k, c k * L (u k)
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

theorem positive_index_ne_zero {A : Type} [Fintype A] (k : A) : positiveIndex A k ≠ 0 := by
  simp [positiveIndex]

theorem sum_smul_basisVector_apply_embedding {A : Type} [Fintype A] (j : A ↪ ℕ) (c : A → ZMod (p ^ (m + 1))) (k : A) :
    (∑ k', c k' • basisVector (j k') : LevelVector p m) (j k) = c k := by
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, basisVector, Finsupp.single_apply, smul_eq_mul,
      mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single k (fun b _ hb => ite_eq_right fun e => hb (j.injective e))
    (fun hk => absurd (Finset.mem_univ k) hk), ite_eq_left rfl]

theorem sum_smul_tagged_basis_zero {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) :
    (∑ k, c k • basisVector (positiveIndex A k) : LevelVector p m) 0 = 0 := by
  simp [Finsupp.finsetSum_apply, fun k => (positive_index_ne_zero k).symm]

theorem transvection_basisVector_of_ne {a b : ℕ} (u : LevelVector p m) (h : b ≠ a) : (transvectionElem a u).1 (basisVector b) = basisVector b := by
  rw [transvectionElem_apply]
  simp [h]

theorem transvection_basisVector_of_coord_one {a : ℕ} {u : LevelVector p m} (h : u a = 1) : (transvectionElem a u).1 (basisVector a) = u := by
  rw [transvectionElem_apply]
  conv_rhs => rw [← Finsupp.single_add_erase a u, h]
  simp

theorem transvection_fixes_hyp (a : ℕ) (u : LevelVector p m) : modularAction (transvectionElem a u) (hyp 1 a) = hyp 1 a := by
  ext w
  simp only [modularAction, Submodule.mem_map, mem_hyp_one_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ((transvectionElem a u).1 x) a = 0
    rw [transvectionElem_apply]
    simp [hx]
  · intro hw
    exact ⟨w, hw, by change (transvectionElem a u).1 w = w; rw [transvectionElem_apply, hw, zero_smul, add_zero]⟩

theorem transvection_fixes_hyp_zero {a : ℕ} {u : LevelVector p m} (ha : a ≠ 0) (hu : u 0 = 0) :
    modularAction (transvectionElem a u) (hyp 1 0) = hyp 1 0 := by
  ext w
  simp only [modularAction, Submodule.mem_map, mem_hyp_one_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ((transvectionElem a u).1 x) 0 = 0
    rw [transvectionElem_apply]
    simp [hx, hu, Finsupp.erase_ne (Ne.symm ha)]
  · intro hw
    refine ⟨(transvectionElem a (-u)).1 w, ?_, ?_⟩
    · rw [transvectionElem_apply]
      simp [hw, hu, Finsupp.erase_ne (Ne.symm ha)]
    · change (transvectionElem a u).1 ((transvectionElem a (-u)).1 w) = w
      rw [transvectionElem_apply, transvectionElem_apply]
      simp

variable [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W}

theorem extended_rep_to_family_of_is_primitive (S : WindowWeightScheme D) {γ : ℝ → ℝ≥0} (hγ : isWindowWeight p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) {u : LevelVector p m}
    (hu : IsPrimitive2 u) :
    S.extendedRep γ lam ι (spanSingleton u) = S.G γ (m + 1) (m + 1) (coordForm ι u) := by
  rw [show spanSingleton u = cyclicSubmodule u (m + 1) from (linePoint_full u).symm, S.extendedRep_of_fg (linePoint_fg _ _), S.finiteBlockFiltration_linePoint hγ hu le_rfl]

end UpdatedCoordinateGradingExistence

open UpdatedCoordinateGradingExistence in
theorem weighted_basis_line_grading : UpdatedCoordinateGradingExistence := by
  intro hInitial move hPairingCancels hFirst hz _ p _ _ W _ D S U lam m hU hI ok R ι A _ _ i l c hc
  set v : LevelVector p m := ∑ k, c k • basisVector (i k) with hVDef3
  set v' : LevelVector p m := ∑ k, c k • basisVector (positiveIndex A k) with hVdef
  have hVAtIL : v (i l) = 1 := by rw [hVDef3, sum_smul_basisVector_apply_embedding, hc]
  have hv' : v' (positiveIndex A l) = 1 := by rw [hVdef, sum_smul_basisVector_apply_embedding, hc]
  have extend_apply : ∀ k, Function.extend (positiveIndex A) (fun k => ι (i k)) id (positiveIndex A k) =
      ι (i k) :=
    fun k => (positiveIndex A).injective.extend_apply _ _ k
  have inj : Set.InjOn (fun n : CoordSlot => (n.1, Function.extend (positiveIndex A) (fun k => ι (i k)) id n.2))
      ↑(Finset.univ.image fun k => PrimeCoordinates.digitIndex (p ^ (m + 1)) (positiveIndex A k)) := by
    intro n hn n' hn' e
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hn hn'
    obtain ⟨k, rfl⟩ := hn
    obtain ⟨k', rfl⟩ := hn'
    have e2 := congrArg Prod.snd e
    simp only [PrimeCoordinates.digitIndex, extend_apply] at e2
    rw [i.injective (ι.injective e2)]
  obtain ⟨σ, T, hσ1, hSigmaExtends, hCardSigma⟩ := ConfigRenaming.exists_finite_perm_extending_inj _ _ inj fun _ _ => rfl
  have hSigmaEq : ∀ k, σ (PrimeCoordinates.digitIndex (p ^ (m + 1)) (positiveIndex A k)) =
      PrimeCoordinates.digitIndex (p ^ (m + 1)) (ι (i k)) := fun k => by
    rw [hSigmaExtends _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    exact Prod.ext rfl (extend_apply k)
  obtain ⟨h₀, hLam5, happ, hRenamingSupport⟩ := exists_renaming_of_index_perm σ
    (fun n => show (σ n).1 + 2 = n.1 + 2 by rw [hσ1]) T hCardSigma
  let h : PrimeCoordinates.RenamingGroup := ⟨h₀, ⟨T, hLam5⟩⟩
  have hRenameCoordEq : ∀ k, PrimeCoordinates.rename2 h (coordForm (Function.Embedding.refl ℕ) (basisVector (positiveIndex A k) : LevelVector p m)) =
      coordForm ι (basisVector (i k)) := by
    intro k
    funext ω
    simp only [coordForm, basisVector, PrimeCoordinates.linear_form_single_one, PrimeCoordinates.rename2, Function.comp_apply, PrimeCoordinates.coord2,
      Function.Embedding.refl_apply]
    rw [← hSigmaEq k, ← happ (h₀.symm ω)]
    simp
  have hRenameVCoord : PrimeCoordinates.rename2 h (coordForm (Function.Embedding.refl ℕ) v') = coordForm ι v := by
    rw [hVdef, hVDef3, coordForm_sum_smul, coordForm_sum_smul]
    funext ω
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hRenameCoordEq k]
    rfl
  set g : LinearGroup p m := transvectionElem (positiveIndex A l) v'
  have hg0 : g.1 (basisVector 0) = basisVector 0 := transvection_basisVector_of_ne v' (positive_index_ne_zero l).symm
  have hg1 : modularAction g (hyp 1 0) = hyp 1 0 :=
      transvection_fixes_hyp_zero (positive_index_ne_zero l) (by rw [hVdef]; exact sum_smul_tagged_basis_zero c)
  have hDataZ : ∀ k, PrimeCoordinates.rename2 h (coordForm (Function.Embedding.refl ℕ) (g.1 (basisVector (positiveIndex A k)))) =
      Function.update (fun k => coordForm ι (basisVector (i k) : LevelVector p m)) l (coordForm ι v) k := by
    intro k
    by_cases hk : k = l
    · subst hk
      rw [transvection_basisVector_of_coord_one hv', Function.update_self, hRenameVCoord]
    · rw [transvection_basisVector_of_ne v' ((positiveIndex A).injective.ne hk), Function.update_of_ne hk, hRenameCoordEq k]
  have hUpdateNondegenerate : PrimeCoordinates.Uniform2 (fun ω α => Function.update (fun k => coordForm ι (basisVector (i k) : LevelVector p m)) l
      (coordForm ι v) α ω) := by
    have := (PrimeCoordinates.ShearSymmetry.nondegenerate_coord_forms_of_embedding (Function.Embedding.refl ℕ) g (positiveIndex A)).rename2 h
    convert this using 1
    funext ω α
    rw [← hDataZ α]
    rfl
  refine ⟨transportedCoordGrading R h g (positiveIndex A l), ⟨hPairingCancels p W D S U lam m hU hI ok R _ h g l hUpdateNondegenerate hg0 hg1 hDataZ,
    hFirst hInitial move p W D S U lam m hU hI ok R _ h g l hUpdateNondegenerate hg0 hg1 hDataZ⟩, ?_, ?_⟩
  · change h • mapFilt R.hφ (R.X.a g • (R.X.coordGrading (positiveIndex A l)).up) = _
    rw [EquivariantGaussianEmbedding.coordGrading_up, R.X.action_smul_zeta g (.inl (Submodule.fg_span_singleton _)), spanSingleton, act_span,
        Set.image_singleton,
      transvection_basisVector_of_coord_one hv', R.val _ (.inl (Submodule.fg_span_singleton _)),
          extended_rep_to_family_of_is_primitive S ok.pf lam _ (isPrimitive2_of_coord_eq_one hv'),
      extended_rep_to_family_of_is_primitive S ok.pf lam _ (isPrimitive2_of_coord_eq_one hVAtIL),
          (S.up_symmetric ok.pf le_rfl).eqv h _ (nondegenerate_of_primitive (isPrimitive2_of_coord_eq_one hv')), hRenameVCoord]
  · change h • mapFilt R.hφ (R.X.a g • (R.X.coordGrading (positiveIndex A l)).down2) = _
    have hneg : h • PrimeCoordinates.indexElement W {pairIndex p m (Function.Embedding.refl ℕ) (positiveIndex A l)} =
        PrimeCoordinates.indexElement W {pairIndex p m ι (i l)} := by
      have e := PrimeCoordinates.CoordBlock.neg_eq_of_agreeOff_eq (W := W)
          (B := ⟨h, {pairIndex p m (Function.Embedding.refl ℕ) (positiveIndex A l)}⟩)
        (B' := PrimeCoordinates.CoordBlock.ofFinset {pairIndex p m ι (i l)}) (by
          show ConfigPartition.move h₀ (agreeOff _) = ConfigPartition.move (1 : Equiv.Perm SampleDomain) (agreeOff _)
          rw [(hRenamingSupport _).2, Finset.image_singleton, ConfigPartition.move_one]
          exact congrArg (fun n => agreeOff ({n} : Finset CoordSlot)) (hSigmaEq l))
      simpa [PrimeCoordinates.CoordBlock.neg2, PrimeCoordinates.CoordBlock.ofFinset] using e
    rw [EquivariantGaussianEmbedding.coordGrading_down, R.X.action_smul_zeta g (.inr (cofinite_hyp 1 _)), transvection_fixes_hyp,
        R.val _ (.inr (cofinite_hyp 1 _)),
      (hz p W D S U lam m (Function.Embedding.refl ℕ) (positiveIndex A l) hU hI ok).1,
      (hz p W D S U lam m ι (i l) hU hI ok).1, PrimeCoordinates.smul_box2, smul_comm h lam,
      (S.co_symmetric ok.pf lam (m + 1)).eqv h _ (nondegenerate_of_primitive basisVector_isPrimitive), hRenameCoordEq l, hneg]

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

end
