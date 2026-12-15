/- Reading edition
Defines an interval dimension theory embedded inside a grid geometry between low and
origin-power bounds and proves its existence by restricting a strict measured interval to
the closed admissible subfamily.
-/

module
public import P.ZeroEstimates.L.LocalPlaceAndReductionStructures
public import P.Auxiliary.L.LowerLiftsOfClosedDimensionTheories

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory ZeroEstimates.Field

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O}

structure IntervalDimensionTheory (B : IntegralModelData 𝔽 O M P 𝔓) where
  N : FiniteRankModel.{0} O
  above : ∀ {κ : Type} [Fintype κ], N.Sub κ ↪o B.T.Sub κ
  range : ∀ {κ : Type} [Fintype κ] (S : B.T.Sub κ),
    (∃ X, above X = S) ↔ S ∈ B.T.C κ ∧ LowerBlock.low B.T κ ≤ S ∧ S ≤ B.T.o.pow κ
  size2 : ∀ {κ : Type} [Fintype κ] (X : N.Sub κ), FiniteRankModel.size2 X = B.T.growthRate (above X)
  map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (X : N.Sub κ),
    above (X.map t) = B.map25 t (above X) ⊔ LowerBlock.low B.T κ'
  comap : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (X : N.Sub κ'),
    above (X.comap2 t) = B.comap9 t (above X) ⊓ B.T.o.pow κ

namespace IntervalConstruction

variable (B : IntegralModelData 𝔽 O M P 𝔓) {ι ι' : Type} [Fintype ι] [Fintype ι']

theorem selectionMatrix_eq_map_int {κ ι : Type} (f : κ → ι) : selectionMatrix O f = toCoordPolynomial (selectionMatrix ℤ f) := by
  ext k i
  simp [selectionMatrix, toCoordPolynomial, Matrix.map_apply, apply_ite]

theorem iso_pow2 (U : B.embed6.toSubmoduleModel.Sub Unit) : B.iso ι (U.pow ι) = (B.iso Unit U).pow ι := by
  rw [SubmoduleModel.Sub.pow_eq_finset_inf_comap, SubmoduleModel.Sub.pow_eq_finset_inf_comap, map_finset_inf]
  refine Finset.inf_congr rfl fun i _ => ?_
  rw [Function.comp_apply, selectionMatrix_eq_map_int, B.invIso]

@[reducible] def strictSystem : StrictMeasuredSystem.{0} O where
  toMeasuredSystem := B.embed6
  strict := by
    intro κ _ A A' h
    rw [← B.mapRefl] at h
    exact (B.iso κ).le_iff_le.1 (B.T.strict h)
  complete :=
    { up := by
        intro κ _ A hA hfin
        obtain ⟨C, h0, h1⟩ := B.T.complete.up (fun n => B.iso κ (A n))
          (fun m n hmn => (B.iso κ).monotone (hA hmn)) (by simpa only [B.mapRefl] using hfin)
        refine ⟨(B.iso κ).symm C, fun n => ?_, ?_⟩
        · rw [← B.mapRefl, OrderIso.apply_symm_apply]
          exact h0 n
        · simpa only [← B.mapRefl, OrderIso.apply_symm_apply] using h1
      down := by
        intro κ _ A hA hfin
        obtain ⟨C, h0, h1⟩ := B.T.complete.down (fun n => B.iso κ (A n))
          (fun m n hmn => (B.iso κ).monotone (hA hmn)) (by simpa only [B.mapRefl] using hfin)
        refine ⟨(B.iso κ).symm C, fun n => ?_, ?_⟩
        · rw [← B.mapRefl, OrderIso.apply_symm_apply]
          exact h0 n
        · simpa only [← B.mapRefl, OrderIso.apply_symm_apply] using h1 }

abbrev basePoint7 : B.embed6.toSubmoduleModel.Sub Unit := (B.iso Unit).symm B.T.o

abbrev integralBasis2 : B.embed6.toSubmoduleModel.Sub Unit := (B.iso Unit).symm (B.T.scale2 1 B.T.o)

theorem lowerEndpoint_le_upperEndpoint : integralBasis2 B ≤ basePoint7 B := (B.iso Unit).symm.monotone LowerBlock.lowOne_le_base

theorem rel_endpoints_ne_top : (strictSystem B).rel (basePoint7 B) (integralBasis2 B) ≠ ∞ := by
  show B.embed6.rel _ _ ≠ ∞
  rw [← B.mapRefl, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
  exact LowerBlock.rel_lowOne_ne_top

abbrev rawIntervalTheory : FiniteRankModel.{0} O := (strictSystem B).exists_lattice_matrix_factorization (basePoint7 B) (integralBasis2 B) (lowerEndpoint_le_upperEndpoint B) (rel_endpoints_ne_top B)

def embedInterval : (rawIntervalTheory B).Sub ι ↪o B.T.Sub ι :=
  OrderEmbedding.ofMapLEIff (fun X => B.iso ι ((SubobjectBounds.up ι).symm (StrictMeasuredSystem.lift X)))
    fun _ _ => (B.iso ι).le_iff_le.trans ((SubobjectBounds.up ι).symm.le_iff_le.trans StrictMeasuredSystem.lift_le_lift_iff)

theorem embedInterval_apply (X : (rawIntervalTheory B).Sub ι) :
    embedInterval B X = B.iso ι ((SubobjectBounds.up ι).symm (StrictMeasuredSystem.lift X)) := rfl

theorem embed_interval_bot : embedInterval B (⊥ : (rawIntervalTheory B).Sub ι) = LowerBlock.low B.T ι := by
  rw [embedInterval_apply, StrictMeasuredSystem.lift_bot2, ← SubobjectBounds.up_pow_eq_replicate, OrderIso.symm_apply_apply, iso_pow2,
    OrderIso.apply_symm_apply]
  exact LowerBlock.low_eq_pow.symm

theorem embed_interval_top : embedInterval B (⊤ : (rawIntervalTheory B).Sub ι) = B.T.o.pow ι := by
  rw [embedInterval_apply, StrictMeasuredSystem.lift_top3, ← SubobjectBounds.up_pow_eq_replicate, OrderIso.symm_apply_apply, iso_pow2,
    OrderIso.apply_symm_apply]

theorem embed_interval_inf (X Y : (rawIntervalTheory B).Sub ι) : embedInterval B (X ⊓ Y) = embedInterval B X ⊓ embedInterval B Y := by
  rw [embedInterval_apply, embedInterval_apply, embedInterval_apply, StrictMeasuredSystem.lift_inf3, OrderIso.map_inf, OrderIso.map_inf]

theorem embed_interval_sup (X Y : (rawIntervalTheory B).Sub ι) : embedInterval B (X ⊔ Y) = embedInterval B X ⊔ embedInterval B Y := by
  rw [embedInterval_apply, embedInterval_apply, embedInterval_apply, StrictMeasuredSystem.lift_sup2, OrderIso.map_sup, OrderIso.map_sup]

theorem embed_interval_map (t : Matrix ι' ι O) (X : (rawIntervalTheory B).Sub ι) :
    embedInterval B (X.map t) = B.map25 t (embedInterval B X) ⊔ LowerBlock.low B.T ι' := by
  obtain ⟨Y, hY⟩ := (SubobjectBounds.up ι).surjective (StrictMeasuredSystem.lift X)
  rw [embedInterval_apply, embedInterval_apply, StrictMeasuredSystem.lift_map2, ← hY, ← SubobjectBounds.up_map, ← SubobjectBounds.up_pow_eq_replicate,
    ← OrderIso.map_sup, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply, OrderIso.map_sup, iso_pow2,
    OrderIso.apply_symm_apply, ← LowerBlock.low_eq_pow]
  simp only [IntegralModelData.map25, OrderIso.symm_apply_apply]

theorem embed_interval_comap (t : Matrix ι' ι O) (X : (rawIntervalTheory B).Sub ι') :
    embedInterval B (X.comap2 t) = B.comap9 t (embedInterval B X) ⊓ B.T.o.pow ι := by
  obtain ⟨Y, hY⟩ := (SubobjectBounds.up ι').surjective (StrictMeasuredSystem.lift X)
  rw [embedInterval_apply, embedInterval_apply, StrictMeasuredSystem.lift_comap, ← hY, ← SubobjectBounds.up_comap, ← SubobjectBounds.up_pow_eq_replicate,
    ← OrderIso.map_inf, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply, OrderIso.map_inf, iso_pow2,
    OrderIso.apply_symm_apply]
  simp only [IntegralModelData.comap9, OrderIso.symm_apply_apply]

theorem rel_embed_interval (X Y : (rawIntervalTheory B).Sub ι) : B.T.rel (embedInterval B X) (embedInterval B Y) = (rawIntervalTheory B).rel X Y := by
  rw [embedInterval_apply, embedInterval_apply, B.mapRefl, StrictMeasuredSystem.rel_eq_rel_lift, ← SubobjectBounds.rel_up B.embed6, OrderIso.apply_symm_apply,
    OrderIso.apply_symm_apply]

theorem exists_embedInterval_eq {S : B.T.Sub ι} (hLowLe3 : LowerBlock.low B.T ι ≤ S) (ho : S ≤ B.T.o.pow ι) :
    ∃ X : (rawIntervalTheory B).Sub ι, embedInterval B X = S := by
  have h1 : (integralBasis2 B).pow ι ≤ (B.iso ι).symm S := by
    rw [← (B.iso ι).le_iff_le, iso_pow2, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply,
      ← LowerBlock.low_eq_pow]
    exact hLowLe3
  have h2 : (B.iso ι).symm S ≤ (basePoint7 B).pow ι := by
    rw [← (B.iso ι).le_iff_le, iso_pow2, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
    exact ho
  refine ⟨StrictMeasuredSystem.upper_companion (lowerEndpoint_le_upperEndpoint B) (rel_endpoints_ne_top B) (SubobjectBounds.up ι ((B.iso ι).symm S)), ?_⟩
  rw [embedInterval_apply, StrictMeasuredSystem.lift_project, ← SubobjectBounds.up_pow_eq_replicate, ← SubobjectBounds.up_pow_eq_replicate,
    inf_eq_left.2 ((SubobjectBounds.up ι).monotone h2), sup_eq_left.2 ((SubobjectBounds.up ι).monotone h1),
    OrderIso.symm_apply_apply, OrderIso.apply_symm_apply]

theorem origin_pow_mem_closed : B.T.o.pow ι ∈ B.T.C ι := B.T.closure3 ι (B.T.base_mem_closed ι)

def weightLevelSet (ι : Type) [Fintype ι] : Set ((rawIntervalTheory B).Sub ι) := {X | embedInterval B X ∈ B.T.C ι}

theorem is_closed_family_weight_level_set : SubmoduleModel.IsClosedFamily (M := (rawIntervalTheory B).toSubmoduleModel) (weightLevelSet B) where
  bot := by
    intro κ _
    show embedInterval B (⊥ : (rawIntervalTheory B).Sub κ) ∈ B.T.C κ
    rw [embed_interval_bot]
    exact LowerBlock.low_mem
  inf := by
    intro κ _ X Y hX hY
    show embedInterval B (X ⊓ Y) ∈ B.T.C κ
    rw [embed_interval_inf]
    exact (B.T.C κ).inf_mem hX hY
  sup := by
    intro κ _ X Y hX hY
    show embedInterval B (X ⊔ Y) ∈ B.T.C κ
    rw [embed_interval_sup]
    exact (B.T.C κ).sup_mem hX hY
  map := by
    intro κ κ' _ _ t X hX
    show embedInterval B (X.map t) ∈ B.T.C κ'
    rw [embed_interval_map]
    exact (B.T.C κ').sup_mem (B.weight5 t _ hX) LowerBlock.low_mem
  comap := by
    intro κ κ' _ _ t X hX
    show embedInterval B (X.comap2 t) ∈ B.T.C κ
    rw [embed_interval_comap, inf_comm]
    exact B.shift8 t _ (origin_pow_mem_closed B) _ hX

theorem closedFamily_closure_subset (ι : Type) [Fintype ι] : ValuedLattice.valClosure (L := (rawIntervalTheory B).Sub ι) (weightLevelSet B ι) ⊆ weightLevelSet B ι := by
  intro X hX
  have hε : ∀ n : ℕ, ∃ Y ∈ weightLevelSet B ι, ValuedLattice.dist2 X Y < 1 / ((n : ℝ) + 1) := fun n =>
    hX _ Nat.one_div_pos_of_nat
  choose Y hY hd using hε
  have hL : ∀ n, embedInterval B (Y n) ∈ B.T.L ι := by
    intro n
    have h1 : LowerBlock.low B.T ι ≤ embedInterval B (Y n) :=
      (embed_interval_bot B).symm.trans_le ((embedInterval B).monotone bot_le)
    have h2 := B.T.supShiftedOriginMem 1 (embedInterval B (Y n)) (hY n)
    rwa [sup_eq_left.2 h1] at h2
  refine B.T.closure3 ι (B.T.closed (fun n => embedInterval B (Y n)) (embedInterval B X) hL ?_)
  simp only [rel_embed_interval]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) ?_ (fun _ => zero_le) (fun n => ?_)
  · simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  · rw [FiniteRankModel.rel_eq_ofReal, FiniteRankModel.rel_eq_ofReal,
      ← ENNReal.ofReal_add (ValuedLattice.rel_nonneg _ _) (ValuedLattice.rel_nonneg _ _), ← ValuedLattice.valDist_eq_rel_add_rel, ValuedLattice.valDist_comm]
    exact ENNReal.ofReal_le_ofReal (hd n).le

def closedIntervalTheory : FiniteRankModel.{0} O :=
  FiniteRankModel.of_dist_le2 (MeasuredSystem.of_dist_le2 _ _ (FiniteRankModel.isMeasuredSystem_projection (is_closed_family_weight_level_set B))) (FiniteRankModel.subsystem_isStrictCompleteFinite (is_closed_family_weight_level_set B) (closedFamily_closure_subset B))

def embedClosedInterval {κ : Type} [Fintype κ] : (closedIntervalTheory B).Sub κ ↪o B.T.Sub κ :=
  OrderEmbedding.ofMapLEIff (fun X => embedInterval B ((is_closed_family_weight_level_set B).genericFiberProjection.app κ X)) fun _ _ =>
    (embedInterval B).le_iff_le.trans Iff.rfl

theorem embedClosedInterval_apply {κ : Type} [Fintype κ] (X : (closedIntervalTheory B).Sub κ) :
    embedClosedInterval B X = embedInterval B ((is_closed_family_weight_level_set B).genericFiberProjection.app κ X) := rfl

end IntervalConstruction

open IntervalConstruction in
theorem nonempty_intervalDimensionTheory (B : IntegralModelData 𝔽 O M P 𝔓) : Nonempty (IntervalDimensionTheory B) := by
  refine ⟨{ N := closedIntervalTheory B, above := embedClosedInterval B, range := ?_, size2 := ?_, map := ?_, comap := ?_ }⟩
  · intro κ _ S
    constructor
    · rintro ⟨X, rfl⟩
      have hX : (is_closed_family_weight_level_set B).genericFiberProjection.app κ X ∈ weightLevelSet B κ := by
        rw [← (is_closed_family_weight_level_set B).range_projection_eq]
        exact ⟨X, rfl⟩
      refine ⟨hX, ?_, ?_⟩
      · exact (embed_interval_bot B).symm.trans_le ((embedInterval B).monotone bot_le)
      · exact ((embedInterval B).monotone le_top).trans_eq (embed_interval_top B)
    · rintro ⟨hS, hLowLe3, ho⟩
      obtain ⟨X', hX'⟩ := exists_embedInterval_eq B hLowLe3 ho
      have hmem : X' ∈ weightLevelSet B κ := by
        show embedInterval B X' ∈ B.T.C κ
        rw [hX']
        exact hS
      rw [← (is_closed_family_weight_level_set B).range_projection_eq] at hmem
      obtain ⟨X, rfl⟩ := hmem
      exact ⟨X, hX'⟩
  · intro κ _ X
    show ((rawIntervalTheory B).rel ((is_closed_family_weight_level_set B).genericFiberProjection.app κ X) ⊥).toReal =
      B.T.growthRate (embedInterval B ((is_closed_family_weight_level_set B).genericFiberProjection.app κ X))
    rw [← rel_embed_interval, embed_interval_bot]
    rfl
  · intro κ κ' _ _ t X
    rw [embedClosedInterval_apply, embedClosedInterval_apply, ← embed_interval_map]
    rfl
  · intro κ κ' _ _ t X
    rw [embedClosedInterval_apply, embedClosedInterval_apply, ← embed_interval_comap]
    rfl

theorem IntervalDimensionTheory.mass2 {B : IntegralModelData 𝔽 O M P 𝔓} (l : IntervalDimensionTheory B) : l.N.mass2 = 1 := by
  have htop : l.above (⊤ : l.N.Sub Unit) = B.T.o.pow Unit := by
    refine le_antisymm ((l.range _).1 ⟨⊤, rfl⟩).2.2 ?_
    obtain ⟨X, hX⟩ := (l.range (B.T.o.pow Unit)).2
      ⟨IntervalConstruction.origin_pow_mem_closed B, LowerBlock.low_le, le_rfl⟩
    rw [← hX]
    exact l.above.monotone le_top
  rw [FiniteRankModel.mass2, l.size2, htop, (Closed2.saturated_origin_pow_growth_rate (T := B.T) (ι := Unit)).2]
  simp

end ZetaTheory.ScalarExtensionEquiv
