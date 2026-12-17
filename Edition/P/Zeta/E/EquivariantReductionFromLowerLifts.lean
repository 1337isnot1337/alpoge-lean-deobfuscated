/- Reading edition
Constructs a reduction compatible with group actions using lower lifts, preservation of
relative dimension, and scalar extension to an algebraic closure of the residue field.
Warning: `above_pulledSignature` and `pulledSignature_monotone` state facts about the
image of the reduced submodule under `above`. No signature is involved.
-/

module
public import P.Zeta.T.TransportOfLiftedGroupActions

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory ZeroEstimates.Field

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O}

variable {Γ : Type} [Group Γ]


namespace LiftedReduction

variable {B : IntegralModelData 𝔽 O M P 𝔓}

def toLowerLift2 (l : IntervalDimensionTheory B) : LowerBlock.Lift B.T O where
  M := l.N
  above := l.above
  range := l.range
  size2 := l.size2
  map t X := by
    have h := l.map (toCoordPolynomial t) X
    have h2 : B.map25 (toCoordPolynomial t) (l.above X) = (l.above X).map t := by
      unfold IntegralModelData.map25; rw [B.iso_map, OrderIso.apply_symm_apply]
    rw [h2] at h; exact h
  comap t X := by
    have h := l.comap (toCoordPolynomial t) X
    have h2 : B.comap9 (toCoordPolynomial t) (l.above X) = (l.above X).comap2 t := by
      unfold IntegralModelData.comap9; rw [B.invIso, OrderIso.apply_symm_apply]
    rw [h2] at h; exact h

theorem exists_above_join_frobenius (l : IntervalDimensionTheory B) {κ : Type} [Fintype κ] (S : M.Sub κ) :
    ∃ X : l.N.Sub κ, l.above X = B.T.joinShiftedUnit 1 (B.placeImage S) := by
  have hp := (B.pure2 S).1
  exact (l.range _).2 ⟨LowerBlock.lowSup_mem hp.1, le_sup_right, LowerBlock.lowSup_le_pow hp.2.1⟩

def reduceSubmodule (l : IntervalDimensionTheory B) {κ : Type} [Fintype κ] (S : M.Sub κ) : l.N.Sub κ :=
  Classical.choose (exists_above_join_frobenius l S)

theorem above_pulledSignature (l : IntervalDimensionTheory B) {κ : Type} [Fintype κ] (S : M.Sub κ) :
    l.above (reduceSubmodule l S) = B.T.joinShiftedUnit 1 (B.placeImage S) :=
  Classical.choose_spec (exists_above_join_frobenius l S)

theorem reduce_submodule_eq_of_above_eq (l : IntervalDimensionTheory B) {κ : Type} [Fintype κ] {S : M.Sub κ} {X : l.N.Sub κ}
    (h : l.above X = B.T.joinShiftedUnit 1 (B.placeImage S)) : reduceSubmodule l S = X :=
  l.above.injective ((above_pulledSignature l S).trans h.symm)

theorem pulledSignature_monotone (l : IntervalDimensionTheory B) {κ : Type} [Fintype κ] : Monotone (reduceSubmodule l (κ := κ)) := by
  intro S S' h
  rw [← l.above.le_iff_le, above_pulledSignature, above_pulledSignature]
  exact sup_le_sup_right (B.placeImage.monotone h) _

theorem growthRate_join_shifted_unit {κ : Type} [Fintype κ] (A : B.T.Sub κ) : B.T.growthRate (B.T.joinShiftedUnit 1 A) = B.T.growthRate A := by
  unfold Closed2.growthRate Closed2.joinShiftedUnit
  rw [MeasuredSystem.rel_sup_left]

theorem rel_eq_ofReal_dim_sup_sub {R' : Type} [CommRing R'] {N : FiniteRankModel.{0} R'} {κ : Type} [Fintype κ] (X Y : N.Sub κ) :
    N.rel X Y = ENNReal.ofReal (FiniteRankModel.size2 (X ⊔ Y) - FiniteRankModel.size2 Y) := by
  rw [FiniteRankModel.rel_eq_ofReal, ValuedLattice.rel_eq_val_sup_sub, FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim]

theorem rel_eq_rel_above (l : IntervalDimensionTheory B) {κ : Type} [Fintype κ] (X Y : l.N.Sub κ) :
    l.N.rel X Y = B.T.rel (l.above X) (l.above Y) := by
  have hs : l.above (X ⊔ Y) = l.above X ⊔ l.above Y := (toLowerLift2 l).above_sup X Y
  have hY : LowerBlock.low B.T κ ≤ l.above Y := (toLowerLift2 l).low_le Y
  have hAboveXLePow : l.above X ≤ B.T.o.pow κ := (toLowerLift2 l).above_le_pow X
  have hAboveYLePow : l.above Y ≤ B.T.o.pow κ := (toLowerLift2 l).above_le_pow Y
  have hXY : l.above Y ≤ l.above X ⊔ l.above Y := le_sup_right
  have hRelAdd := B.T.rel_add hY hXY
  have hne1 : B.T.rel (l.above X ⊔ l.above Y) (l.above Y) ≠ ⊤ :=
    ne_top_of_le_ne_top (LowerBlock.rel_low_ne_top (sup_le hAboveXLePow hAboveYLePow))
      (MeasuredSystem.rel_anti_right _ _ hY)
  have hne2 : B.T.rel (l.above Y) (LowerBlock.low B.T κ) ≠ ⊤ :=
    LowerBlock.rel_low_ne_top hAboveYLePow
  rw [rel_eq_ofReal_dim_sup_sub, l.size2, l.size2, hs]
  unfold Closed2.growthRate
  change ENNReal.ofReal ((B.T.rel (l.above X ⊔ l.above Y) (LowerBlock.low B.T κ)).toReal -
    (B.T.rel (l.above Y) (LowerBlock.low B.T κ)).toReal) = _
  rw [hRelAdd, ENNReal.toReal_add hne1 hne2, add_sub_cancel_right, ENNReal.ofReal_toReal hne1, MeasuredSystem.rel_sup_left]

theorem rel_map_of_sup_dim {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] {N₁ : FiniteRankModel.{0} R₁} {N₂ : FiniteRankModel.{0} R₂}
    {κ : Type} [Fintype κ] (f : N₁.Sub κ → N₂.Sub κ) (hs : ∀ X Y, f (X ⊔ Y) = f X ⊔ f Y)
    (hl : ∀ X, FiniteRankModel.size2 (f X) = FiniteRankModel.size2 X) (X Y : N₁.Sub κ) : N₂.rel (f X) (f Y) = N₁.rel X Y := by
  rw [rel_eq_ofReal_dim_sup_sub, rel_eq_ofReal_dim_sup_sub, ← hs, hl, hl]

theorem isAlgebraic_over_residue_field (hP : ((P : ℕ) : O) ∈ 𝔓) [𝔓.IsMaximal] (ι' : O ⧸ 𝔓 →+* algClosureZMod P) :
    @Algebra.IsAlgebraic (O ⧸ 𝔓) (algClosureZMod P) _ _ ι'.toAlgebra := by
  letI : Field (O ⧸ 𝔓) := Ideal.Quotient.field 𝔓
  letI : Algebra (O ⧸ 𝔓) (algClosureZMod P) := ι'.toAlgebra
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : CharP (O ⧸ 𝔓) P := (CharP.charP_iff_prime_eq_zero P.2).2 (by
    rw [← map_natCast (Ideal.Quotient.mk 𝔓), Ideal.Quotient.eq_zero_iff_mem]; exact hP)
  letI := ZMod.algebra (O ⧸ 𝔓) P
  haveI : IsScalarTower (ZMod P) (O ⧸ 𝔓) (algClosureZMod P) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact Algebra.IsAlgebraic.tower_top (K := ZMod P) (L := O ⧸ 𝔓) (A := algClosureZMod P)

theorem app_blockSum2 {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ R₂] {N₁ : FiniteRankModel.{0} R₁}
    {N₂ : FiniteRankModel.{0} R₂} (e : FiniteRankModel.ScalarExtensionEquiv N₁ N₂) {κ κ' : Type} [Fintype κ] [Fintype κ'] (X : N₁.Sub κ)
    (Y : N₁.Sub κ') : e.app _ (X.blockSum Y) = (e.app κ X).blockSum (e.app κ' Y) := by
  rw [SubmoduleModel.Sub.prod_eq_inf_comap, SubmoduleModel.Sub.prod_eq_inf_comap, OrderIso.map_inf, e.comapComm, e.comapComm]
  congr 2 <;> ext i j <;> simp [selectionMatrix]

end LiftedReduction

theorem exists_equivariant_reduction (B : IntegralModelData 𝔽 O M P 𝔓) (ι : O →+* algClosureZMod P) (hKer : RingHom.ker ι = 𝔓) [𝔓.IsMaximal]
    (a : B.T.GroupAction2 Γ) (actionM : FiniteRankModel.GroupAction2 Γ M)
    (hLiftEquivariant : ∀ (g : Γ) {κ : Type} [Fintype κ] (S : M.Sub κ), a.app g (B.placeImage S) = B.placeImage ((actionM.hom g).app κ S))
    (hMapEquivariant : ∀ (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
      ∀ S ∈ B.T.C κ, a.app g (B.map25 t S) = B.map25 t (a.app g S)) :
    ∃ (R : FiniteRankModel.{0} (algClosureZMod P)) (Z : ReductionData6 B ι R) (reducedAction : FiniteRankModel.GroupAction2 Γ R),
      ∀ (g : Γ) {κ : Type} [Fintype κ] (S : M.Sub κ), Z.red ((actionM.hom g).app κ S) = (reducedAction.hom g).app κ (Z.red S) := by
  classical
  obtain ⟨l⟩ := nonempty_intervalDimensionTheory B
  obtain ⟨N', ⟨e⟩⟩ := exists_scalar_extension_equiv_quotient (𝔓 := 𝔓) l.N l.map_top_eq_bot_of_mem_ideal
  letI : Field (O ⧸ 𝔓) := Ideal.Quotient.field 𝔓
  have hmem : ∀ a ∈ 𝔓, ι a = 0 := fun a ha => by rw [← RingHom.mem_ker, hKer]; exact ha
  let ι' : O ⧸ 𝔓 →+* algClosureZMod P := Ideal.Quotient.lift 𝔓 ι hmem
  letI : Algebra (O ⧸ 𝔓) (algClosureZMod P) := ι'.toAlgebra
  have hP : ((P : ℕ) : O) ∈ 𝔓 := hKer ▸ ZeroEstimates.Field.natCast_mem_ker ι
  haveI : Algebra.IsAlgebraic (O ⧸ 𝔓) (algClosureZMod P) := LiftedReduction.isAlgebraic_over_residue_field hP ι'
  obtain ⟨R, ⟨scalarEquiv⟩⟩ := FiniteRankModel.exists_algebraic_base_change (K := O ⧸ 𝔓) (K' := algClosureZMod P) N'
  obtain ⟨liftedAction, haN⟩ := l.exists_lifted_group_action a hMapEquivariant
  obtain ⟨groupAction, hActionCompat⟩ := exists_scalar_extension_action e liftedAction
  obtain ⟨reducedAction, hLiftedActionCompat⟩ := scalarEquiv.exists_lifted_group_action groupAction
  have hcomp : ∀ {κ κ' : Type} (t : Matrix κ' κ O),
      (t.map (algebraMap O (O ⧸ 𝔓))).map (algebraMap (O ⧸ 𝔓) (algClosureZMod P)) = t.map ι := by
    intro κ κ' t
    rw [Matrix.map_map]
    congr 1
  have hMatrixSubPair : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (A C : B.T.Sub κ),
      B.map25 t (A ⊔ C) = B.map25 t A ⊔ B.map25 t C := by
    intro κ κ' _ _ t A C
    unfold IntegralModelData.map25
    rw [OrderIso.map_sup, SubmoduleModel.Sub.map_sup2, OrderIso.map_sup]
  have hMatrixMap : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
      B.map25 t (LowerBlock.low B.T κ) ≤ LowerBlock.low B.T κ' := by
    intro κ κ' _ _ t
    have h := l.map t ⊥
    have hb : ∀ {μ : Type} [Fintype μ], l.above (⊥ : l.N.Sub μ) = LowerBlock.low B.T μ :=
      fun {μ} _ => (LiftedReduction.toLowerLift2 l).above_bot
    rw [SubmoduleModel.Sub.map_bot2, hb, hb] at h
    exact h ▸ le_sup_left
  have hMapCompat2 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
      l.above ((LiftedReduction.reduceSubmodule l S).map t) = B.map25 t (B.placeImage S) ⊔ LowerBlock.low B.T κ' := by
    intro κ κ' _ _ t S
    rw [l.map, LiftedReduction.above_pulledSignature]
    change B.map25 t (B.placeImage S ⊔ LowerBlock.low B.T κ) ⊔ _ = _
    rw [hMatrixSubPair, sup_assoc, sup_eq_right.2 (hMatrixMap t)]
  have hDimPreserved2 : ∀ {κ : Type} [Fintype κ] (X : l.N.Sub κ), FiniteRankModel.size2 (scalarEquiv.app κ (e.app κ X)) = FiniteRankModel.size2 X :=
    fun X => by rw [scalarEquiv.hDimPreserved, e.hDimPreserved]
  have hR : R.mass2 = 1 := by
    have h1 : scalarEquiv.app Unit (e.app Unit (⊤ : l.N.Sub Unit)) = ⊤ := by
      rw [OrderIso.map_top]; exact (scalarEquiv.app Unit).map_top'
    have h2 := hDimPreserved2 (⊤ : l.N.Sub Unit)
    rw [h1] at h2
    unfold FiniteRankModel.mass2
    rw [h2]
    exact l.mass2
  let red : ∀ {κ : Type} [Fintype κ], M.Sub κ →o R.toSubmoduleModel.Sub κ := fun {κ} _ =>
    ⟨fun S => scalarEquiv.app κ (e.app κ (LiftedReduction.reduceSubmodule l S)),
      fun S S' h => OrderHomClass.mono (scalarEquiv.app κ) ((e.app κ).monotone (LiftedReduction.pulledSignature_monotone l h))⟩
  have hRedEqComp : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), red S = scalarEquiv.app κ (e.app κ (LiftedReduction.reduceSubmodule l S)) :=
    fun _ => rfl
  have hMapCompat : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
      (red S).map (t.map ι) = scalarEquiv.app κ' (e.app κ' ((LiftedReduction.reduceSubmodule l S).map t)) := by
    intro κ κ' _ _ t S
    rw [e.mapComm, scalarEquiv.mapComm, hcomp, hRedEqComp]
  have hRedDim : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), FiniteRankModel.size2 (M := R) (red S) = FiniteRankModel.size2 S := by
    intro κ _ S
    rw [hRedEqComp, hDimPreserved2, l.size2, LiftedReduction.above_pulledSignature, LiftedReduction.growthRate_join_shifted_unit, (B.pure2 S).2]
  refine ⟨R,
    { ker := hKer
      residueMass := hR
      red := red
      dim_red := hRedDim
      red_top := ?_
      red_add := ?_
      red_shift_bounds := ?_
      mapImage := ?_
      mapPreimage := ?_ }, reducedAction, ?_⟩
  · by_contra h
    have hlt := FiniteRankModel.dim_strictMono (M := R) (lt_of_le_of_ne le_top h)
    rw [hRedDim] at hlt
    have h1 : FiniteRankModel.size2 (⊤ : M.Sub Unit) = 1 := B.mass_eq_one
    have h2 : FiniteRankModel.size2 (⊤ : R.Sub Unit) = 1 := hR
    linarith
  · intro κ κ' _ _ S S'
    rw [hRedEqComp, hRedEqComp, hRedEqComp, ← scalarEquiv.app_prod, ← LiftedReduction.app_blockSum2]
    congr 2
    apply LiftedReduction.reduce_submodule_eq_of_above_eq
    have ho : l.above (SubmoduleModel.Sub.blockSum (LiftedReduction.reduceSubmodule l S) (LiftedReduction.reduceSubmodule l S')) =
        (l.above (LiftedReduction.reduceSubmodule l S)).blockSum (l.above (LiftedReduction.reduceSubmodule l S')) :=
      (LiftedReduction.toLowerLift2 l).above_sum _ _
    have hw : B.T.joinShiftedUnit 1 ((B.placeImage S).blockSum (B.placeImage S')) =
        (B.T.joinShiftedUnit 1 (B.placeImage S)).blockSum (B.T.joinShiftedUnit 1 (B.placeImage S')) := by
      show _ ⊔ LowerBlock.low B.T (κ ⊕ κ') = (_ ⊔ LowerBlock.low B.T κ).blockSum (_ ⊔ LowerBlock.low B.T κ')
      rw [LowerBlock.low_sum, SubmoduleModel.Sub.prod_sup]
    rw [ho, LiftedReduction.above_pulledSignature, LiftedReduction.above_pulledSignature,
      ← hw, B.blockSum3]
  · intro κ κ' _ _ t S
    rw [hMapCompat, hRedEqComp]
    refine OrderHomClass.mono (scalarEquiv.app κ') ((e.app κ').monotone ?_)
    rw [← l.above.le_iff_le, hMapCompat2, LiftedReduction.above_pulledSignature]
    exact sup_le_sup_right (B.map_frobenius_lift2 t S) _
  · intro κ κ' _ _ t S
    rw [hMapCompat, hRedEqComp]
    rw [LiftedReduction.rel_map_of_sup_dim (fun X => scalarEquiv.app κ' (e.app κ' X))
      (fun X Y => by rw [OrderIso.map_sup]; exact (scalarEquiv.app κ').map_sup' _ _) hDimPreserved2, LiftedReduction.rel_eq_rel_above, hMapCompat2, LiftedReduction.above_pulledSignature]
    exact MeasuredSystem.rel_sup_le _ _ _ _
  · intro κ κ' _ _ t S
    rw [hMapCompat, hDimPreserved2, l.size2, hMapCompat2]
    exact LiftedReduction.growthRate_join_shifted_unit _
  · intro g κ _ S
    change scalarEquiv.app κ (e.app κ (LiftedReduction.reduceSubmodule l ((actionM.hom g).app κ S))) =
      (reducedAction.hom g).app κ (scalarEquiv.app κ (e.app κ (LiftedReduction.reduceSubmodule l S)))
    have hx : LiftedReduction.reduceSubmodule l ((actionM.hom g).app κ S) = (liftedAction.hom g).app κ (LiftedReduction.reduceSubmodule l S) := by
      apply LiftedReduction.reduce_submodule_eq_of_above_eq
      rw [haN, LiftedReduction.above_pulledSignature]
      change a.app g (B.placeImage S ⊔ LowerBlock.low B.T κ) = B.placeImage _ ⊔ LowerBlock.low B.T κ
      rw [a.sup g _ (B.pure2 S).1.1 _ LowerBlock.low_mem, hLiftEquivariant, a.app_tensorPow_base]
    rw [hx, hActionCompat, hLiftedActionCompat]

end ZetaTheory.ScalarExtensionEquiv
