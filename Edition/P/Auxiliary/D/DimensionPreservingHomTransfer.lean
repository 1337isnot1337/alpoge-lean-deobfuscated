/- Reading edition
Shows that dimension-preserving homomorphisms are injective and distance-preserving,
commute with finite suprema, and transport filtrations while keeping Gram pairing, first
moment and opposition. Also relates approximate closure to generated subobjects.
-/

module

public import P.Auxiliary.A.ApproximationClosureDimensionTheory
public import P.Auxiliary.F.FiltrationSupportAndDensity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.FiniteRankModel
open MetricCone
universe u
variable {R : Type} [CommRing R]

section Isometric
variable {M N : FiniteRankModel.{u} R} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel) {ι : Type} [Fintype ι]

theorem dist_app_of_preserves_dim (h : ∀ A : M.Sub ι, size2 (M := N) (φ.app ι A) = size2 A) (A B : M.Sub ι) :
    ValuedLattice.dist2 (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = ValuedLattice.dist2 A B := by
  unfold ValuedLattice.dist2
  rw [← SupHomClass.map_sup, ← InfHomClass.map_inf, val_eq_dim, val_eq_dim, h, h,
    val_eq_dim, val_eq_dim]

theorem injective_app_of_preserves_dim (h : ∀ A : M.Sub ι, size2 (M := N) (φ.app ι A) = size2 A) :
    Function.Injective (φ.app ι) := fun A B e =>
  ValuedLattice.eq_of_valDist_eq_zero (by rw [← dist_app_of_preserves_dim φ h, e, ValuedLattice.valDist_self])

theorem app_iSup_finite {J : Type} [Fintype J] (A : J → M.Sub ι) :
    φ.app ι (⨆ i, A i : M.Sub ι) = (⨆ i, φ.app ι (A i) : N.Sub ι) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup, map_finset_sup]
  rfl

theorem app_eq_of_approxClosure_eq_univ {ψ : M.toSubmoduleModel.Hom N.toSubmoduleModel} {𝒰 : Set (M.Sub Unit)} (hgen : M.approxClosure 𝒰 ι = Set.univ)
    (hφ : ∀ A : M.Sub ι, size2 (M := N) (φ.app ι A) = size2 A)
    (hψ : ∀ A : M.Sub ι, size2 (M := N) (ψ.app ι A) = size2 A)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) (A : M.Sub ι) : φ.app ι A = ψ.app ι A := by
  have hw : ∀ {κ : Type} [Fintype κ] {B : M.Sub κ}, SubmoduleModel.Generated 𝒰 κ B → φ.app κ B = ψ.app κ B := by
    intro κ _ B hB
    induction hB with
    | gen hU => exact h _ hU
    | bot => rw [BotHomClass.map_bot, BotHomClass.map_bot]
    | inf _ _ ha hb => rw [InfHomClass.map_inf, InfHomClass.map_inf, ha, hb]
    | sup _ _ ha hb => rw [SupHomClass.map_sup, SupHomClass.map_sup, ha, hb]
    | map t _ ha => rw [φ.mapComm, ψ.mapComm, ha]
    | comap t _ ha => rw [φ.comapComm, ψ.comapComm, ha]
  have hA : A ∈ M.approxClosure 𝒰 ι := hgen ▸ Set.mem_univ A
  refine ValuedLattice.eq_of_valDist_eq_zero (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_)
    (ValuedLattice.valDist_nonneg _ _))
  obtain ⟨B, hB, hd⟩ := hA (ε / 2) (half_pos hε)
  have t := ValuedLattice.valDist_triangle (φ.app ι A) (φ.app ι B) (ψ.app ι A)
  rw [dist_app_of_preserves_dim φ hφ, hw hB, dist_app_of_preserves_dim ψ hψ, ValuedLattice.valDist_comm B A] at t
  linarith

variable (h : ∀ A : M.Sub Unit, size2 (M := N) (φ.app Unit A) = size2 A)

theorem gram_mapFiltration (x y : M.F) : pairing2 (mapFiltration φ h x) (mapFiltration φ h y) = pairing2 x y := inner_isoTransfer φ h x y

theorem firstMoment_mapFiltration (x : M.F) : (mapFiltration φ h x).mean2 = x.mean2 := by
  simp only [Filtration2.mean2, isoTransfer_preserves_total]

theorem isOpposite_mapFiltration_iff {x y : M.F} : Filtration2.IsOpposite (mapFiltration φ h x) (mapFiltration φ h y) ↔ Filtration2.IsOpposite x y := by
  unfold Filtration2.IsOpposite
  rw [← isoTransfer_add, ← isoTransfer_zero φ h]
  exact (isometry_isoTransfer φ h).injective.eq_iff

private theorem boolIndicator_app_eq_mapFiltration (S : M.Sub Unit) : Filtration2.indicator2 (φ.app Unit S) = mapFiltration φ h (Filtration2.indicator2 S) :=
  by unfold mapFiltration; rw [Filtration2.map_indicator]; rfl

theorem mapFiltration_cancelsOnSteps_iff {n n' x : M.F} (o : Filtration2.IsOpposite n n') (k : Filtration2.CancelsOnSteps n n' x) :
    Filtration2.CancelsOnSteps (mapFiltration φ h n) (mapFiltration φ h n') (mapFiltration φ h x) := by
  intro a
  have hKa := k a
  unfold Filtration2.IsCellSplit at hKa ⊢
  rw [isoTransfer_step, boolIndicator_app_eq_mapFiltration φ h, gram_mapFiltration, gram_mapFiltration]
  exact hKa

theorem exists_mapFiltration_of_steps_in_range {y : N.F} (hy : ∀ a, y.step a ∈ Set.range (φ.app Unit)) :
    ∃ x : M.F, mapFiltration φ h x = y := by
  set e := φ.app Unit
  choose g hg using hy
  have inj : Function.Injective e := injective_app_of_preserves_dim φ h
  have hle : ∀ A B, e A ≤ e B → A ≤ B := fun A B hAB =>
    inf_eq_left.mp (inj (by rw [InfHomClass.map_inf, inf_eq_left.mpr hAB]))
  have hValGEqStep : ∀ a, val (g a) = val (y.step a) := fun a => by
    rw [← hg a, val_eq_dim, val_eq_dim, h]
  have hm : AuxiliaryTheory.mass2 (M.Sub Unit) = AuxiliaryTheory.mass2 (N.Sub Unit) := by
    unfold AuxiliaryTheory.mass2
    rw [val_eq_dim, val_eq_dim, ← h, TopHomClass.map_top]
  have hs : IsFiltration g :=
    { anti := fun a b hab => hle _ _ (by rw [hg, hg]; exact y.anti hab)
      left := fun a => le_antisymm
        (le_iInf₂ fun b hb => hle _ _ (by rw [hg, hg]; exact y.anti hb.le))
        (hle _ _ (by
          rw [hg a, y.left a]
          exact le_iInf₂ fun b hb => by rw [← hg b]; exact OrderHomClass.mono e (iInf₂_le b hb)))
      top := eq_top_iff.mpr (hle _ _ (by
        rw [TopHomClass.map_top, ← y.top]
        exact iSup_le fun a => by rw [← hg a]; exact OrderHomClass.mono e (le_iSup g a)))
      bot := eq_bot_iff.mpr (hle _ _ (by
        rw [BotHomClass.map_bot, ← y.bot]
        exact le_iInf fun a => by rw [← hg a]; exact OrderHomClass.mono e (iInf_le g a)))
      stepCondition2 := by simp only [hValGEqStep]; exact y.stepCondition2
      massCondition := by simp only [hValGEqStep, hm]; exact y.massCondition }
  exact ⟨Filtration2.of_dist_le2 g hs, Filtration2.ext (funext fun a => by rw [isoTransfer_step]; exact hg a)⟩
end Isometric

section Gen
variable (M : FiniteRankModel.{u} R) (𝒰 : Set (M.Sub Unit)) {ι : Type} [hι : Fintype ι]

theorem dim_closureInclusion (A : (M.gen 𝒰).Sub ι) : size2 (M := M) ((M.closureInclusion 𝒰).app ι A) = size2 A := rfl

theorem mem_range_closureInclusion_iff {A : M.Sub ι} :
    A ∈ Set.range ((M.closureInclusion 𝒰).app ι) ↔ A ∈ M.approxClosure 𝒰 ι := by
  rw [range_inclusion_eq_approxClosure]

theorem generated_mem_approxClosure2 {A : M.Sub ι} (h : SubmoduleModel.Generated 𝒰 ι A) : A ∈ M.approxClosure 𝒰 ι := generated_mem_approxClosure h

variable {M 𝒰}
theorem exists_generated_preimage2 {N : FiniteRankModel.{u} R} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel) {𝒱 : Set (M.Sub Unit)}
    {𝒰 : Set (N.Sub Unit)} (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι}
    (hB : SubmoduleModel.Generated 𝒰 ι B) : ∃ A, SubmoduleModel.Generated 𝒱 ι A ∧ φ.app ι A = B := by
  induction hB with
  | gen hU =>
    obtain ⟨V, hV, e⟩ := h _ hU
    exact ⟨V, .gen hV, e⟩
  | bot κ => exact ⟨⊥, .bot κ, BotHomClass.map_bot _⟩
  | inf _ _ ha hb =>
    obtain ⟨A, hA, rfl⟩ := ha
    obtain ⟨A', hA', rfl⟩ := hb
    exact ⟨A ⊓ A', .inf hA hA', InfHomClass.map_inf _ _ _⟩
  | sup _ _ ha hb =>
    obtain ⟨A, hA, rfl⟩ := ha
    obtain ⟨A', hA', rfl⟩ := hb
    exact ⟨A ⊔ A', .sup hA hA', SupHomClass.map_sup _ _ _⟩
  | map t _ ha =>
    obtain ⟨A, hA, rfl⟩ := ha
    exact ⟨A.map t, .map t hA, φ.mapComm t A⟩
  | comap t _ ha =>
    obtain ⟨A, hA, rfl⟩ := ha
    exact ⟨A.comap2 t, .comap t hA, φ.comapComm t A⟩

theorem approxClosure_eq_univ_of_lifts {𝒱 : Set ((M.gen 𝒰).Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, (M.closureInclusion 𝒰).app Unit V = U) :
    (M.gen 𝒰).approxClosure 𝒱 ι = Set.univ := by
  refine Set.eq_univ_of_univ_subset ?_
  rw [← approxClosure_preimage_eq_univ (M := M) (𝒰 := 𝒰) (ι := ι)]
  refine approxClosure.mono fun W hW => ?_
  obtain ⟨V, hV, e⟩ := h _ hW
  exact (closureInclusion_preserves.injective_apply_zero e) ▸ generated_mem_approxClosure (.gen hV)
end Gen

end AuxiliaryTheory.FiniteRankModel
