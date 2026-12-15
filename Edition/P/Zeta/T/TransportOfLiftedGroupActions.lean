/- Reading edition
Lifts compatible group actions through an order embedding and transports group actions
across a scalar extension equivalence to the residue field.
-/

module
public import P.Zeta.Q.QuotientByAnnihilatedIdeal
import P.Auxiliary.G.GroupActionsOnClosedTheories
import P.Auxiliary.S.ShiftCalculusOnClosedSubobjects

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory ZeroEstimates.Field

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O}

variable {Γ : Type} [Group Γ]

theorem IntervalDimensionTheory.exists_lifted_group_action {B : IntegralModelData 𝔽 O M P 𝔓} (l : IntervalDimensionTheory B) (a : B.T.GroupAction2 Γ)
    (hEquivariant7 : ∀ (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
      ∀ S ∈ B.T.C κ, a.app g (B.map25 t S) = B.map25 t (a.app g S)) :
    ∃ groupAction3 : FiniteRankModel.GroupAction2 Γ l.N, ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ),
      l.above ((groupAction3.hom g).app κ X) = a.app g (l.above X) := by
  have hC : ∀ {κ : Type} [Fintype κ] (X : l.N.Sub κ), l.above X ∈ B.T.C κ :=
    fun X => ((l.range _).1 ⟨X, rfl⟩).1
  have hLowFixed : ∀ (g : Γ) {κ : Type} [Fintype κ],
      a.app g (LowerBlock.low B.T κ) = LowerBlock.low B.T κ := by
    intro g κ _
    exact a.app_tensorPow_base g 1
  have hR : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ), ∃ Y, l.above Y = a.app g (l.above X) := by
    intro g κ _ X
    obtain ⟨hX, hlo, hhi⟩ := (l.range (l.above X)).1 ⟨X, rfl⟩
    refine (l.range _).2 ⟨a.mem g _ hX, ?_, ?_⟩
    · have h := (a.app_le_app_iff g LowerBlock.low_mem hX).2 hlo
      rwa [hLowFixed] at h
    · have h := (a.app_le_app_iff g hX Closed2.base_pow_mem_closed).2 hhi
      rwa [a.o g κ] at h
  have hspec : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ),
      l.above (hR g X).choose = a.app g (l.above X) := by
    intro g κ _ X
    exact (hR g X).choose_spec
  have hinv : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ), (hR g⁻¹ (hR g X).choose).choose = X := by
    intro g κ _ X
    apply l.above.injective
    rw [hspec, hspec, a.inv_app_app g (hC X)]
  have hinv' : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ), (hR g (hR g⁻¹ X).choose).choose = X := by
    intro g κ _ X
    apply l.above.injective
    rw [hspec, hspec, a.app_inv_app g (hC X)]
  let φ : Γ → ∀ (κ : Type) [Fintype κ], l.N.Sub κ ≃o l.N.Sub κ := fun g κ _ =>
    { toFun := fun X => (hR g X).choose
      invFun := fun X => (hR g⁻¹ X).choose
      left_inv := fun X => hinv g X
      right_inv := fun X => hinv' g X
      map_rel_iff' := by
        intro X Y
        change (hR g X).choose ≤ (hR g Y).choose ↔ X ≤ Y
        rw [← l.above.le_iff_le, hspec, hspec, a.app_le_app_iff g (hC X) (hC Y), l.above.le_iff_le] }
  have hφ : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ), l.above (φ g κ X) = a.app g (l.above X) := by
    intro g κ _ X
    exact hspec g X
  have hMatrixSource : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (Y : B.T.Sub κ)
      (S' : B.T.Sub κ'), Y ≤ B.comap9 t S' ↔ B.map25 t Y ≤ S' := by
    intro κ κ' _ _ t Y S'
    have h1 : Y ≤ B.comap9 t S' ↔ (B.iso κ).symm Y ≤ ((B.iso κ').symm S').comap2 t :=
      (B.iso κ).symm.le_symm_apply
    have h2 : B.map25 t Y ≤ S' ↔ ((B.iso κ).symm Y).map t ≤ (B.iso κ').symm S' :=
      (B.iso κ').le_symm_apply.symm
    rw [h1, h2]
    exact Submodule.map_le_iff_le_comap.symm
  have hMatrixTarget : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S' : B.T.Sub κ'),
      S' ∈ B.T.C κ' → B.comap9 t S' ⊓ B.T.o.pow κ ∈ B.T.C κ := by
    intro κ κ' _ _ t S' hS'
    rw [inf_comm]
    exact B.shift8 t _ Closed2.base_pow_mem_closed S' hS'
  have hActionMatrixTarget : ∀ (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S' : B.T.Sub κ'),
      S' ∈ B.T.C κ' → a.app g (B.comap9 t S' ⊓ B.T.o.pow κ) ≤ B.comap9 t (a.app g S') ⊓ B.T.o.pow κ := by
    intro g κ κ' _ _ t S' hS'
    have hU := hMatrixTarget t S' hS'
    refine le_inf ?_ ?_
    · rw [hMatrixSource, ← hEquivariant7 g t _ hU, a.app_le_app_iff g (show B.map25 t _ ∈ B.T.C κ' from B.weight5 t _ hU) hS', ← hMatrixSource]
      exact inf_le_left
    · have h := (a.app_le_app_iff g hU Closed2.base_pow_mem_closed).2 inf_le_right
      rwa [a.o g κ] at h
  have hcop : ∀ (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S' : B.T.Sub κ'),
      S' ∈ B.T.C κ' → a.app g (B.comap9 t S' ⊓ B.T.o.pow κ) = B.comap9 t (a.app g S') ⊓ B.T.o.pow κ := by
    intro g κ κ' _ _ t S' hS'
    refine le_antisymm (hActionMatrixTarget g t S' hS') ?_
    have hS'' := a.mem g S' hS'
    have hV := hMatrixTarget t _ hS''
    have h1 := hActionMatrixTarget g⁻¹ t _ hS''
    rw [a.inv_app_app g hS'] at h1
    rw [← a.app_inv_app g hV]
    exact (a.app_le_app_iff g (a.mem g⁻¹ _ hV) (hMatrixTarget t S' hS')).2 h1
  let hom : Γ → l.N.toSubmoduleModel.Hom l.N.toSubmoduleModel := fun g =>
    { app := fun κ _ =>
        { toFun := φ g κ
          map_sup' := fun X Y => SupHomClass.map_sup (φ g κ) X Y
          map_inf' := fun X Y => InfHomClass.map_inf (φ g κ) X Y
          map_top' := TopHomClass.map_top (φ g κ)
          map_bot' := BotHomClass.map_bot (φ g κ) }
      mapComm := by
        intro κ κ' _ _ t X
        change φ g κ' (X.map t) = (φ g κ X).map t
        apply l.above.injective
        rw [hφ, l.map, l.map, hφ, a.sup g _ (show B.map25 t (l.above X) ∈ B.T.C κ' from B.weight5 t _ (hC X)) _ LowerBlock.low_mem, hEquivariant7 g t _ (hC X),
          hLowFixed]
      comapComm := by
        intro κ κ' _ _ t X
        change φ g κ (X.comap2 t) = (φ g κ' X).comap2 t
        apply l.above.injective
        rw [hφ, l.comap, l.comap, hφ, hcop g t _ (hC X)] }
  refine ⟨{ hom := hom, one := ?_, mul := ?_, size2 := ?_ }, ?_⟩
  · intro κ _ X
    change φ 1 κ X = X
    apply l.above.injective
    rw [hφ, a.one _ (hC X)]
  · intro g g' κ _ X
    change φ (g * g') κ X = φ g κ (φ g' κ X)
    apply l.above.injective
    rw [hφ, hφ, hφ, a.mul g g' _ (hC X)]
  · intro g κ _ X
    change FiniteRankModel.size2 (φ g κ X) = FiniteRankModel.size2 X
    rw [l.size2, l.size2, hφ]
    have h := a.rel g _ (hC X) _ (LowerBlock.low_mem (T := B.T) (ι := κ))
    rw [hLowFixed] at h
    exact congrArg ENNReal.toReal h
  · intro g κ _ X
    exact hφ g X

theorem exists_scalar_extension_action {N : FiniteRankModel.{0} O} {N' : FiniteRankModel.{0} (O ⧸ 𝔓)} (e : FiniteRankModel.ScalarExtensionEquiv N N')
    (groupAction3 : FiniteRankModel.GroupAction2 Γ N) :
    ∃ groupAction : FiniteRankModel.GroupAction2 Γ N', ∀ (g : Γ) {κ : Type} [Fintype κ] (X : N.Sub κ),
      e.app κ ((groupAction3.hom g).app κ X) = (groupAction.hom g).app κ (e.app κ X) := by
  have hlift : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (O ⧸ 𝔓)),
      ∃ t₀ : Matrix κ ι O, t₀.map (algebraMap O (O ⧸ 𝔓)) = t := by
    intro ι κ _ _ t
    refine ⟨fun i j => (Ideal.Quotient.mk_surjective (t i j)).choose, ?_⟩
    ext i j
    simp only [Matrix.map_apply, Ideal.Quotient.algebraMap_eq]
    exact (Ideal.Quotient.mk_surjective (t i j)).choose_spec
  have hSourceMatrix : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t₀ : Matrix κ ι O) (A : N'.Sub ι),
      (e.app κ).symm (A.map (t₀.map (algebraMap O (O ⧸ 𝔓)))) = ((e.app ι).symm A).map t₀ := by
    intro ι κ _ _ t₀ A
    rw [OrderIso.symm_apply_eq, e.mapComm, OrderIso.apply_symm_apply]
  have hTargetMatrix : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t₀ : Matrix κ ι O) (B : N'.Sub κ),
      (e.app ι).symm (B.comap2 (t₀.map (algebraMap O (O ⧸ 𝔓)))) = ((e.app κ).symm B).comap2 t₀ := by
    intro ι κ _ _ t₀ B
    rw [OrderIso.symm_apply_eq, e.comapComm, OrderIso.apply_symm_apply]
  let h : Γ → N'.toSubmoduleModel.Hom N'.toSubmoduleModel := fun g =>
    { app := fun ι _ =>
        { toFun := fun A => e.app ι ((groupAction3.hom g).app ι ((e.app ι).symm A))
          map_sup' := fun A B => by
            change e.app ι ((groupAction3.hom g).app ι ((e.app ι).symm (A ⊔ B))) = _
            rw [SupHomClass.map_sup, SupHomClass.map_sup, SupHomClass.map_sup]
          map_inf' := fun A B => by
            change e.app ι ((groupAction3.hom g).app ι ((e.app ι).symm (A ⊓ B))) = _
            rw [InfHomClass.map_inf, InfHomClass.map_inf, InfHomClass.map_inf]
          map_top' := by
            change e.app ι ((groupAction3.hom g).app ι ((e.app ι).symm ⊤)) = ⊤
            rw [TopHomClass.map_top, TopHomClass.map_top, TopHomClass.map_top]
          map_bot' := by
            change e.app ι ((groupAction3.hom g).app ι ((e.app ι).symm ⊥)) = ⊥
            rw [BotHomClass.map_bot, BotHomClass.map_bot, BotHomClass.map_bot] }
      mapComm := by
        intro ι κ _ _ t A
        obtain ⟨t₀, rfl⟩ := hlift t
        show e.app κ ((groupAction3.hom g).app κ ((e.app κ).symm (A.map _))) =
          (e.app ι ((groupAction3.hom g).app ι ((e.app ι).symm A))).map _
        rw [hSourceMatrix, (groupAction3.hom g).mapComm, e.mapComm]
      comapComm := by
        intro ι κ _ _ t B
        obtain ⟨t₀, rfl⟩ := hlift t
        show e.app ι ((groupAction3.hom g).app ι ((e.app ι).symm (B.comap2 _))) =
          (e.app κ ((groupAction3.hom g).app κ ((e.app κ).symm B))).comap2 _
        rw [hTargetMatrix, (groupAction3.hom g).comapComm, e.comapComm] }
  refine ⟨{ hom := h, one := ?_, mul := ?_, size2 := ?_ }, ?_⟩
  · intro ι _ A
    show e.app ι ((groupAction3.hom 1).app ι ((e.app ι).symm A)) = A
    rw [groupAction3.one, OrderIso.apply_symm_apply]
  · intro g g' ι _ A
    show e.app ι ((groupAction3.hom (g * g')).app ι ((e.app ι).symm A)) =
      e.app ι ((groupAction3.hom g).app ι ((e.app ι).symm (e.app ι ((groupAction3.hom g').app ι ((e.app ι).symm A)))))
    rw [groupAction3.mul, OrderIso.symm_apply_apply]
  · intro g ι _ A
    show FiniteRankModel.size2 (e.app ι ((groupAction3.hom g).app ι ((e.app ι).symm A))) = FiniteRankModel.size2 A
    rw [e.hDimPreserved, groupAction3.size2, ← e.hDimPreserved, OrderIso.apply_symm_apply]
  · intro g κ _ X
    show _ = e.app κ ((groupAction3.hom g).app κ ((e.app κ).symm (e.app κ X)))
    rw [OrderIso.symm_apply_apply]

end ZetaTheory.ScalarExtensionEquiv
