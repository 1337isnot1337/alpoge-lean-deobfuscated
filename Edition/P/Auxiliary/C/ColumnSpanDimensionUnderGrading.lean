/- Reading edition
Bounds columnSpan relativeDimension under DimensionPreservingMap. For HasStandardBasisColumns
v, proves box-step bounds, grading equality on same-side flag inputs, and loss bounds.
-/

module

public import P.Auxiliary.C.ColumnSpanFiltrationOfShiftedSteps

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.ColumnSpanTheory2
open MetricCone ColumnSpanTheory SubmoduleModel.Sub FiniteRankModel
universe u

variable {K : Type} [Field K] {M M' : FiniteRankModel.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ ℤ}

theorem mapVector_inf_le_pow_inf (w : ρ → K) (Z U : M.Sub Unit) : mapVector w (Z ⊓ U) ≤ Z.pow ρ ⊓ mapVector w U := by
  refine le_inf ?_ (vectorImage_mono w inf_le_right)
  have h := map_pow_le (Matrix.of fun j (_ : Unit) => w j) Z
  rw [pow_unit] at h
  exact (vectorImage_mono w inf_le_left).trans h

theorem firstMoment_powFiltration (z : M.F) : (powFiltration ρ z).firstMoment = Fintype.card ρ * z.firstMoment := by
  rw [Filtration2.firstMoment_eq_integral, Filtration2.firstMoment_eq_integral, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [powFiltration_step, val_eq_dim, dim_pow, FiniteRankModel.lattice_unitDim_pi, Fintype.card_unit, Nat.cast_one, one_mul]
  split_ifs <;> ring

theorem columnSpan_box_step_le_box_step [DecidableEq ρ] (hBasisCols : HasStandardBasisColumns v) (z : M.F) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (columnSpanFiltration hBasisCols (fun i => z ⊞₂ y i) β).step b ≤ (powFiltration ρ z ⊞₂ columnSpanFiltration hBasisCols y β).step b := by
  rw [Filtration2.box_step_eq_iInf_iSup_inf]
  refine le_iInf₂ fun c hc => (columnSpanFiltration_step_le_iff hBasisCols).2 fun i => ?_
  have split : (z ⊞₂ y i).step (b - β i) ≤ ⨆ a, z.step a ⊓ (y i).step (c - β i - a) := by
    rw [Filtration2.box_step_eq_iInf_iSup_inf]
    exact iInf₂_le (c - β i) (sub_lt_sub_right (Set.mem_Iio.1 hc) (β i))
  refine (vectorImage_mono _ split).trans ((FiniteRankModel.map_iSup2 _ _).trans_le (iSup_mono fun a => ?_))
  refine (mapVector_inf_le_pow_inf _ _ _).trans (inf_le_inf_left _ ?_)
  rw [sub_right_comm]
  exact (columnSpanFiltration_step_le_iff hBasisCols).1 le_rfl i

omit [Fintype κ] in
theorem columnSpan_map_le_map_columnSpan (d : DimensionPreservingMap M M') (U : κ → M.Sub Unit) :
    columnSpan v (fun i => d.inducedMap Unit (U i)) ≤ d.inducedMap ρ (columnSpan v U) :=
  columnSpan_le fun i => (d.map_le _ (U i)).trans ((d.inducedMap ρ).mono (mapVector_le_columnSpan2 v U i))

omit [Fintype κ] in
theorem dim_columnSpan_map_le (d : DimensionPreservingMap M M') (U : κ → M.Sub Unit) :
    relativeDimension (columnSpan v fun i => d.inducedMap Unit (U i)) ≤ relativeDimension (columnSpan v U) :=
  (dim_mono (columnSpan_map_le_map_columnSpan d U)).trans_eq (d.rank_split_eq ρ _)

theorem gradedMap_map_le_of_comparable {ι : Type} [Fintype ι] (C : M.DescendingFlag) {t : Matrix ρ ι K}
    (hMapTop : ∀ N : FiniteRankModel.{u} K, (⊤ : N.Sub ι).map t = ⊤) {S : M.Sub ι}
    (h : ∀ j, (C.c j).pow ι ≤ S ∨ S ≤ (C.c j).pow ι) : C.gradedMap ρ (S.map t) ≤ (C.gradedMap ι S).map t := by
  obtain ⟨φ, -, hφ⟩ := C.exists_chain_product_hom
  rw [← hφ, ← hφ]
  refine (φ.mono ((SubmoduleModel.piSub_le_iff.2 fun j => ?_).trans_eq (SubmoduleModel.piSub_map t _))).trans_eq (φ.mapComm t _)
  rcases h j.castSucc with hj | hj
  · have top : intervalMap (C.succ_le_castSucc j) ι S = ⊤ := by
      rw [← top_le_iff, ← interval_map_top (C.succ_le_castSucc j) ι, quotient_le_iff, top_inf_eq]
      exact le_sup_of_le_left (le_inf hj le_rfl)
    exact le_top.trans_eq ((hMapTop _).symm.trans (by rw [top]))
  · exact (quotient_map_of_le _ t hj).le

theorem dim_columnSpan_graded_eq [DecidableEq ρ] (hBasisCols : HasStandardBasisColumns v) (C : M.DescendingFlag) {U : κ → M.Sub Unit}
    (h : ∀ j, (∀ i, C.c j ≤ U i) ∨ ∀ i, U i ≤ C.c j) :
    relativeDimension (columnSpan v fun i => C.gradedMap Unit (U i)) = relativeDimension (columnSpan v U) := by
  refine le_antisymm (dim_columnSpan_map_le C.pushforward2 U) ((C.pushforward2.rank_split_eq ρ _).ge.trans (dim_mono ?_))
  have image : ∀ {N : FiniteRankModel.{u} K} (V : κ → N.Sub Unit),
      columnSpan v V = (SubmoduleModel.Sub.stack V).map (Matrix.of fun j (p : Unit × κ) => (v j p.2 : K)) :=
    fun V => iSup_scaled_eq_map (intMatrixCast K v) V
  have pow : ∀ c : M.Sub Unit, c.pow (Unit × κ) = SubmoduleModel.Sub.stack fun _ => c := fun c =>
    SubmoduleModel.Sub.ext fun x => by
      rw [mem_pow, mem_pi2]
      exact ⟨fun hx i => hx ((), i), fun hx p => hx p.2⟩
  rw [image, image]
  refine (gradedMap_map_le_of_comparable C (fun N => ?_) fun j => ?_).trans_eq (congrArg _ (C.pushforward2.split_replicate U))
  · rw [← pi_top, ← image]
    exact columnSpan_top_of_has_basis_columns hBasisCols
  · rw [pow]
    exact (h j).imp pi_mono2 pi_mono2

theorem dim_columnSpan_graded_loss_le [DecidableEq ρ] (hBasisCols : HasStandardBasisColumns v) (C : M.DescendingFlag) {U : κ → M.Sub Unit}
    {A B : M.Sub Unit} (hB : ∀ i, B ≤ U i) (hA : ∀ i, U i ≤ A) (h : ∀ j, C.c j ≤ B ∨ B ≤ C.c j) :
    relativeDimension (columnSpan v U) - relativeDimension (columnSpan v fun i => C.gradedMap Unit (U i)) ≤ Fintype.card κ * (relativeDimension A - relativeDimension B) := by
  have up : relativeDimension (columnSpan v U) - relativeDimension (columnSpan v fun _ => B) ≤ Fintype.card κ * (relativeDimension A - relativeDimension B) := by
    refine (dim_columnSpan_sub_le_sum_sub v U _ hB).trans ?_
    rw [← nsmul_eq_mul, ← Finset.card_univ]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => sub_le_sub_right (dim_mono (hA i)) _
  have keep := dim_columnSpan_graded_eq hBasisCols C (U := fun _ => B) fun j => (h j).imp (fun l _ => l) fun l _ => l
  have low : relativeDimension (columnSpan v fun _ => C.gradedMap Unit B) ≤ relativeDimension (columnSpan v fun i => C.gradedMap Unit (U i)) :=
    dim_mono (columnSpan_mono v fun i => (C.gradedMap Unit).mono (hB i))
  linarith

end AuxiliaryTheory.ColumnSpanTheory2
