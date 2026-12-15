/- Reading edition
Proves inequalities for column spans built from vector maps and tensor powers, showing
that graded flag maps respect joins and pushforwards for comparable inputs. It bounds the
dimension change of a column span under such refinement.
-/

module
public import P.Auxiliary.C.ColumnSpanFiltration

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.LimitTheory
open MetricCone ColumnSpan SubmoduleModel.Sub FiniteRankModel
universe u

variable {K : Type} [Field K] {M M' : FiniteRankModel.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ ℤ}

theorem mapVector_inf_le_pow_inf (w : ρ → K) (Z U : M.Sub Unit) : mapVector w (Z ⊓ U) ≤ Z.pow ρ ⊓ mapVector w U := by
  have hImageLePow : mapVector w Z ≤ Z.pow ρ := by
    have := SubmoduleModel.Sub.map_pow_le (M := M.toSubmoduleModel) (Matrix.of fun i (_ : Unit) => w i) Z
    rwa [SubmoduleModel.Sub.pow_unit] at this
  exact le_inf ((vectorImage_mono w inf_le_left).trans hImageLePow) (vectorImage_mono w inf_le_right)

theorem firstMoment_powFiltration (z : M.F) : (powFiltration ρ z).mean2 = Fintype.card ρ * z.mean2 := by
  rw [Filtration2.firstMoment_eq_integral, Filtration2.firstMoment_eq_integral, ← integral_const_mul]
  congr 1 with a
  simp only [powFiltration_step, val_eq_dim, dim_pow, FiniteRankModel.lattice_unitDim_pi, Fintype.card_unit, Nat.cast_one]
  split_ifs <;> ring

theorem columnSpan_box_step_le_box_step [DecidableEq ρ] (hWitness : HasStandardBasisColumns v) (z : M.F) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (columnSpanFiltration hWitness (fun i => z ⊞₂ y i) β).step b ≤ (powFiltration ρ z ⊞₂ columnSpanFiltration hWitness y β).step b := by
  rw [columnSpanFiltration_step]
  refine columnSpan_le fun i => ?_
  rw [Filtration2.box_step_eq_iSup_int, Filtration2.box_step_eq_iSup_int]
  refine le_iInf₂ fun b' hb' => ?_
  have hc : b' - β i ∈ Set.Iio (b - β i) := sub_lt_sub_right hb' _
  refine (vectorImage_mono _ (iInf₂_le _ hc)).trans ?_
  show SubmoduleModel.Sub.map _ (⨆ a, _) ≤ _
  rw [FiniteRankModel.map_iSup2]
  refine iSup_le fun a => le_iSup_of_le a ((mapVector_inf_le_pow_inf _ _ _).trans (inf_le_inf le_rfl ?_))
  rw [columnSpanFiltration_step]
  convert mapVector_le_columnSpan2 v (fun k => (y k).step (b' - a - β k)) i using 3
  ring

private theorem gradedMap_sup_le_of_comparable {ι : Type} [Fintype ι] (C : M.DescendingFlag) {S : M.Sub ι}
    (h : ∀ j, (C.c j).pow ι ≤ S ∨ S ≤ (C.c j).pow ι) (T : M.Sub ι) :
    C.gradedMap ι (S ⊔ T) ≤ C.gradedMap ι S ⊔ C.gradedMap ι T := by
  have hChainStepLe : ∀ j : Fin C.n, (S ⊔ T) ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι ≤
      (S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι) ⊔ (T ⊓ (C.c j.castSucc).pow ι ⊔ (C.c
          j.succ).pow ι) := by
    intro j
    refine sup_le ?_ (le_sup_right.trans le_sup_left)
    rcases h j.castSucc with hj | hj
    · exact le_sup_of_le_left (le_sup_of_le_left (inf_le_right.trans (le_inf hj le_rfl)))
    · rw [sup_inf_assoc_of_le T hj]
      exact sup_le_sup (le_sup_of_le_left (le_inf le_rfl hj)) le_sup_left
  refine StrictMeasuredSystem.lift_le_lift_iff.1 ?_
  refine le_of_le_of_eq ?_ (StrictMeasuredSystem.lift_sup2 _ _).symm
  refine SubmoduleModel.Sub.le_iff_pointwise.2 fun x hx => ?_
  have := fun j => Submodule.mem_sup.1 (SubmoduleModel.Sub.le_iff_pointwise.1 (hChainStepLe j) ((C.mem_lift_graded_map_iff _ x).1 hx j))
  choose a ha b hb hab using this
  refine Submodule.mem_sup.2 ⟨fun p => a p.2.2 p.1, (C.mem_lift_graded_map_iff S _).2 ha,
    fun p => b p.2.2 p.1, (C.mem_lift_graded_map_iff T _).2 hb, funext fun p => ?_⟩
  obtain ⟨i, u, j⟩ := p
  cases u
  exact congrFun (hab j) i

omit [Fintype κ] in
theorem columnSpan_map_le_map_columnSpan (d : DimensionPreservingMap M M') (U : κ → M.Sub Unit) :
    columnSpan v (fun i => d.inducedMap Unit (U i)) ≤ d.inducedMap ρ (columnSpan v U) :=
  columnSpan_le fun i => (d.map_le _ (U i)).trans ((d.inducedMap ρ).mono (mapVector_le_columnSpan2 v U i))

omit [Fintype κ] in
theorem dim_columnSpan_map_le (d : DimensionPreservingMap M M') (U : κ → M.Sub Unit) :
    size2 (columnSpan v fun i => d.inducedMap Unit (U i)) ≤ size2 (columnSpan v U) :=
  (dim_mono (columnSpan_map_le_map_columnSpan d U)).trans_eq (d.rank_split_eq ρ _)

theorem gradedMap_map_le_of_comparable {ι : Type} [Fintype ι] (C : M.DescendingFlag) {t : Matrix ρ ι K}
    (jet_block_map_eq_top : ∀ N : FiniteRankModel.{u} K, (⊤ : N.Sub ι).map t = ⊤) {S : M.Sub ι}
    (h : ∀ j, (C.c j).pow ι ≤ S ∨ S ≤ (C.c j).pow ι) : C.gradedMap ρ (S.map t) ≤ (C.gradedMap ι S).map t := by
  have hDimSub2 : ∀ {μ : Type} [Fintype μ] (A : M.Sub μ), size2 (C.gradedMap μ
      A) = size2 A := fun A => C.pushforward2.rank_split_eq _ A
  have finitePlace_ext_of_lt_one_iff : ∀ {N : FiniteRankModel.{u} K} {A B : N.Sub ρ}, A ≤ B → size2 B ≤ size2 A → A = B :=
    fun l e => eq_of_le_of_not_lt l fun hlt => (dim_strictMono hlt).not_ge e
  have ker : ∀ N : FiniteRankModel.{u} K,
      size2 ((⊥ : N.Sub ρ).comap2 t) = Fintype.card ι * N.mass2 - Fintype.card ρ * N.mass2 := by
    intro N
    have := FiniteRankModel.dim_eq_map_add_ker t (⊤ : N.Sub ι)
    rw [jet_block_map_eq_top N, top_inf_eq, dim_top, dim_top] at this
    linarith
  have hbot : C.gradedMap ρ ⊥ = ⊥ := (finitePlace_ext_of_lt_one_iff bot_le (by rw [hDimSub2, dim_bot, dim_bot])).symm
  have hGraphDimEq : C.inducedMap.mass2 = M.mass2 := by rw [FiniteRankModel.mass2, ← C.pushforward2.graph_subgroup_top_eq Unit]; exact hDimSub2 _
  have hY := SubmoduleModel.Sub.comap_map_eq2 t S
  have hMapComapMap : ((S.map t).comap2 t).map t = S.map t := by rw [SubmoduleModel.Sub.map_comap_eq2, jet_block_map_eq_top M, top_inf_eq]
  have hMapDim := FiniteRankModel.dim_eq_map_add_ker t ((S.map t).comap2 t)
  rw [hMapComapMap, inf_eq_right.2 (le_sup_right.trans hY.ge)] at hMapDim
  have hChainMapDim := FiniteRankModel.dim_eq_map_add_ker t (C.gradedMap ι ((S.map t).comap2 t))
  have hi : size2 (C.gradedMap ι ((S.map t).comap2 t) ⊓ SubmoduleModel.Sub.comap2 t ⊥) ≤ size2 ((⊥ : C.inducedMap.Sub ρ).comap2 t) :=
    dim_mono inf_le_right
  rw [ker, hGraphDimEq, ← ker M] at hi
  have hle : (C.gradedMap ι ((S.map t).comap2 t)).map t ≤ C.gradedMap ρ (S.map t) :=
    (C.map_graded_map_le t _).trans_eq (by rw [hMapComapMap])
  rw [← finitePlace_ext_of_lt_one_iff hle (by rw [hDimSub2] at hChainMapDim ⊢; linarith), hY]
  have hK : C.gradedMap ι ((⊥ : M.Sub ρ).comap2 t) ≤ (⊥ : C.inducedMap.Sub ρ).comap2 t := by
    simpa [hbot] using C.graded_map_comap_le t (⊥ : M.Sub ρ)
  refine (SubmoduleModel.Sub.map_mono2 t (gradedMap_sup_le_of_comparable C h _)).trans ?_
  rw [SubmoduleModel.Sub.map_sup2]
  exact sup_le le_rfl ((SubmoduleModel.Sub.map_mono2 t hK).trans ((SubmoduleModel.Sub.map_comap_le2 t ⊥).trans bot_le))

theorem dim_columnSpan_graded_eq [DecidableEq ρ] (hWitness : HasStandardBasisColumns v) (C : M.DescendingFlag) {U : κ → M.Sub Unit}
    (h : ∀ j, (∀ i, C.c j ≤ U i) ∨ ∀ i, U i ≤ C.c j) :
    size2 (columnSpan v fun i => C.gradedMap Unit (U i)) = size2 (columnSpan v U) := by
  refine le_antisymm (dim_columnSpan_map_le C.pushforward2 U) ?_
  have hSubmoduleFamily : ∀ {N : FiniteRankModel.{u} K} (W : κ → N.Sub Unit),
      columnSpan v W = (SubmoduleModel.Sub.stack W).map (Matrix.of fun k (p : Unit × κ) => (v k p.2 : K)) :=
    fun W => iSup_scaled_eq_map (Matrix.of fun k i => (v k i : K)) W
  have jet_block_map_eq_top : ∀ N : FiniteRankModel.{u} K,
      (⊤ : N.Sub (Unit × κ)).map (Matrix.of fun k (p : Unit × κ) => (v k p.2 :
          K)) = ⊤ := fun N => by
    convert columnSpan_top_of_has_basis_columns (M := N) hWitness using 1
    rw [hSubmoduleFamily]
    exact congrArg _ SubmoduleModel.Sub.pi_top.symm
  have hcomp : ∀ j, (C.c j).pow (Unit × κ) ≤ SubmoduleModel.Sub.stack U ∨ SubmoduleModel.Sub.stack U ≤ (C.c j).pow (Unit ×
      κ) := fun j =>
    (h j).imp (fun hj x hx => SubmoduleModel.Sub.mem_pi2.2 fun i => hj i (SubmoduleModel.Sub.mem_step_iff_fixed.1 hx ((), i)))
      (fun hj x hx => SubmoduleModel.Sub.mem_step_iff_fixed.2 fun p => hj p.2 (SubmoduleModel.Sub.mem_pi2.1 hx p.2))
  have hpi : C.gradedMap (Unit × κ) (SubmoduleModel.Sub.stack U) ≤ SubmoduleModel.Sub.stack fun i => C.gradedMap Unit (U i) := by
    rw [SubmoduleModel.Sub.pi_eq_finset_inf_comap (fun i => C.gradedMap Unit (U i))]
    refine Finset.le_inf fun i _ => ((C.gradedMap _).mono ?_).trans (C.graded_map_comap_le _ _)
    exact (SubmoduleModel.Sub.pi_eq_finset_inf_comap U).le.trans (Finset.inf_le (Finset.mem_univ i))
  rw [hSubmoduleFamily, hSubmoduleFamily]
  exact (C.pushforward2.rank_split_eq ρ _).symm.le.trans
    ((dim_mono (gradedMap_map_le_of_comparable C jet_block_map_eq_top hcomp)).trans (dim_mono (SubmoduleModel.Sub.map_mono2 _ hpi)))

theorem dim_columnSpan_graded_loss_le [DecidableEq ρ] (hWitness : HasStandardBasisColumns v) (C : M.DescendingFlag) {U : κ → M.Sub Unit}
    {A B : M.Sub Unit} (hB : ∀ i, B ≤ U i) (hA : ∀ i, U i ≤ A) (h : ∀ j, C.c j ≤ B ∨ B ≤ C.c j) :
    size2 (columnSpan v U) - size2 (columnSpan v fun i => C.gradedMap Unit (U i)) ≤ Fintype.card κ * (size2 A - size2 B) := by
  have hconst := dim_columnSpan_graded_eq (v := v) hWitness C (U := fun _ : κ => B)
    fun j => (h j).imp (fun l _ => l) (fun l _ => l)
  have hsum := Finset.sum_le_card_nsmul Finset.univ (fun i => size2 (U i) - size2 B) _
    fun i _ => sub_le_sub_right (dim_mono (hA i)) _
  rw [Finset.card_univ, nsmul_eq_mul] at hsum
  linarith [dim_columnSpan_sub_le_sum_sub v U (fun _ => B) hB,
    dim_mono (columnSpan_mono v fun i => (C.gradedMap Unit).mono (hB i))]

end AuxiliaryTheory.LimitTheory
