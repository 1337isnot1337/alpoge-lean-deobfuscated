/- Reading edition
Lifts dimension-preserving maps keeping matrixColumnSpan sizes on dense
generators with top to homomorphisms. Uses ultralimits and Zorn's lemma to build
a minimal mappedSpanDimension equivariant map preserving given opposite pairs.
-/

module

public import P.PrimeCoordinates.D.DimensionUltraproductsAndExtensions
public import P.PrimeCoordinates.E.EquivariantFiltrationPairOperations
public import P.Auxiliary.D.DimensionPreservingMapsAndGenerators
public import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMaps
public import P.Auxiliary.D.DenseExtensionsBetweenValuedLattices

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

section Sums
variable {K : Type} [Field K] {M N P : FiniteRankModel.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev matrixColumnSpan (t : Matrix κ ι K) (A : ι → M.Sub Unit) : M.Sub κ := ⨆ i, SubmoduleModel.Sub.mapVector (fun k => t k i) (A i)

omit [Fintype ι] in
theorem dim_matrix_column_span_map_le (c : FiniteRankModel.DimensionPreservingMap M N) (t : Matrix κ ι K) (A : ι → M.Sub Unit) :
    FiniteRankModel.relativeDimension (matrixColumnSpan t fun i => c.inducedMap Unit (A i)) ≤ FiniteRankModel.relativeDimension (matrixColumnSpan t A) := by
  rw [← c.rank_split_eq κ]
  exact FiniteRankModel.dim_strictMono.monotone (iSup_le fun i => (c.map_le _ _).trans ((c.inducedMap κ).mono (le_iSup_of_le i le_rfl)))

omit [Fintype ι] in
theorem dim_matrix_column_span_reindex {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (r : κ' ≃ κ) (s : ι' ≃ ι) (t : Matrix κ ι K)
    (A : ι → M.Sub Unit) : FiniteRankModel.relativeDimension (matrixColumnSpan (t.submatrix r s) (A ∘ s)) = FiniteRankModel.relativeDimension (matrixColumnSpan t A) := by
  classical
  have ker : SubmoduleModel.Sub.comap2 (coordinateMatrix K r) (⊥ : M.Sub κ') = ⊥ :=
    SubmoduleModel.Sub.comap_bot_of_leftInverse (s := coordinateMatrix K r.symm) (by ext i j; simp [coordinateMatrix_mul, coordinateMatrix, Matrix.one_apply, eq_comm])
  rw [FiniteRankModel.dim_eq_map_add_ker (coordinateMatrix K r) (matrixColumnSpan t A), ker, inf_bot_eq, FiniteRankModel.dim_bot, add_zero]
  congr 1
  rw [matrixColumnSpan, matrixColumnSpan, ← s.iSup_comp, ← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup,
    Finset.apply_sup_eq_sup_comp (SubmoduleModel.Sub.map (coordinateMatrix K r)) (SubmoduleModel.Sub.map_sup2 _) (SubmoduleModel.Sub.map_bot2 _)]
  refine congrArg _ (funext fun i => ?_)
  rw [Function.comp_apply, Function.comp_apply, SubmoduleModel.Sub.map_vectorImage]
  congr 1
  funext k
  simp [coordinateMatrix, Matrix.mulVec, dotProduct]

theorem app_eq_inducedMap_of_generated (c : FiniteRankModel.DimensionPreservingMap M N) (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ ι [Fintype ι] (A : M.Sub ι), FiniteRankModel.relativeDimension (M := N) (φ.app ι A) = FiniteRankModel.relativeDimension A) {𝒰 : Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, φ.app Unit U = c.inducedMap Unit U) {A : M.Sub κ} (hA : SubmoduleModel.Generated 𝒰 κ A) : φ.app κ A = c.inducedMap κ A := by
  have of_le : ∀ {ι} [Fintype ι] {A : M.Sub ι}, φ.app ι A ≤ c.inducedMap ι A → φ.app ι A = c.inducedMap ι A :=
    fun h => ValuedLattice.eq_of_le_of_val_le (L := N.Sub _) h ((c.rank_split_eq _ _).trans (hφ _ _).symm).le
  have eqOfLe : ∀ {ι} [Fintype ι] {A : M.Sub ι}, c.inducedMap ι A ≤ φ.app ι A → φ.app ι A = c.inducedMap ι A :=
    fun h => (ValuedLattice.eq_of_le_of_val_le (L := N.Sub _) h ((hφ _ _).trans (c.rank_split_eq _ _).symm).le).symm
  induction hA with
  | gen hU => exact h _ hU
  | bot => exact of_le (by rw [φ.app_bot]; exact bot_le)
  | inf _ _ x y => exact eqOfLe (by rw [φ.app_inf, x, y]; exact (c.inducedMap _).mono.map_inf_le _ _)
  | sup _ _ x y => exact of_le (by rw [φ.app_sup, x, y]; exact (c.inducedMap _).mono.le_map_sup _ _)
  | map t _ x => exact of_le (by rw [φ.mapComm, x]; exact c.map_le t _)
  | comap t _ x => exact eqOfLe (by rw [φ.comapComm, x]; exact c.le_comap t _)

theorem exists_hom_of_span_dim_eq (c : FiniteRankModel.DimensionPreservingMap M N) {𝒰 : Set (M.Sub Unit)} (top : ⊤ ∈ 𝒰)
    (hgen : ∀ κ [Fintype κ], M.approxClosure 𝒰 κ = Set.univ)
    (h : ∀ (m n : ℕ) (t : Matrix (Fin m) (Fin n) K) (A : Fin n → M.Sub Unit), (∀ i, A i ∈ 𝒰) →
      FiniteRankModel.relativeDimension (matrixColumnSpan t fun i => c.inducedMap Unit (A i)) = FiniteRankModel.relativeDimension (matrixColumnSpan t A)) :
    ∃ φ : M.toSubmoduleModel.Hom N.toSubmoduleModel, ∀ κ [Fintype κ] (A : M.Sub κ), φ.app κ A = c.inducedMap κ A := by
  let U : Option 𝒰 → M.Sub Unit := fun x => x.elim ⊤ Subtype.val
  have hU : Set.range U = 𝒰 := Set.Subset.antisymm
    (Set.range_subset_iff.2 fun x => by cases x with | none => exact top | some x => exact x.2)
    fun A hA => ⟨some ⟨A, hA⟩, rfl⟩
  obtain ⟨φ, hφ, hDim⟩ := FiniteRankModel.exists_hom_of_generators M N U (fun x => c.inducedMap Unit (U x)) rfl (c.split_top Unit)
    (by rw [hU]; exact hgen) fun {ι κ} _ _ x t => by
      rw [← dim_matrix_column_span_reindex (Fintype.equivFin κ).symm (Fintype.equivFin ι).symm t,
        ← dim_matrix_column_span_reindex (Fintype.equivFin κ).symm (Fintype.equivFin ι).symm t]
      exact (h _ _ _ _ fun i => hU ▸ Set.mem_range_self _).symm
  refine ⟨φ, fun κ _ => ValuedLattice.eq_of_agree_on_dense (L := M.Sub κ) (L' := N.Sub κ) (s := {A | SubmoduleModel.Generated 𝒰 κ A})
    (fun A => (hgen κ).ge (Set.mem_univ A)) (fun A B => (FiniteRankModel.dist_app_of_preserves_dim φ (hDim κ) A B).le)
    (ValuedLattice.valDist_map_le (c.inducedMap κ).mono (c.rank_split_eq κ)) fun A hA => app_eq_inducedMap_of_generated c φ hDim (fun V hV => ?_) hA⟩
  exact hφ (some ⟨V, hV⟩)

abbrev MatrixSpanTest (M : FiniteRankModel.{0} K) : Type := Σ m n : ℕ, Matrix (Fin m) (Fin n) K × (Fin n → M.Sub Unit)
def mappedSpanDimension (d : FiniteRankModel.DimensionPreservingMap M N) (q : MatrixSpanTest M) : ℝ := FiniteRankModel.relativeDimension (matrixColumnSpan q.2.2.1 fun i => d.inducedMap Unit (q.2.2.2 i))

variable {I : Type} {𝒰 : Ultrafilter I} {N' : I → FiniteRankModel.{0} K} {Ω : FiniteRankModel.{0} K} (U : DimensionUltraproduct 𝒰 N' Ω)
theorem DimensionUltraproduct.cls_matrix_column_span (t : Matrix κ ι K) (A : ι → ∀ i, (N' i).Sub Unit) :
    U.cls κ (fun i => matrixColumnSpan t fun k => A k i) = matrixColumnSpan t fun k => U.cls Unit (A k) := by
  have bot : U.cls κ ⊥ = ⊥ := by
    have := U.class_map (0 : Matrix κ κ K) ⊥
    simp only [SubmoduleModel.Sub.map_zero2] at this
    exact this
  have := Finset.apply_sup_eq_sup_comp (s := Finset.univ) (f := fun k i => SubmoduleModel.Sub.mapVector (fun l => t l k) (A k i))
    (U.cls κ) (U.class_sup κ) bot
  rw [Finset.sup_univ_eq_iSup, Finset.sup_univ_eq_iSup] at this
  refine (congrArg _ (funext fun i => (iSup_apply ..).symm)).trans (this.trans ?_)
  exact iSup_congr fun k => U.class_map _ _
end Sums

variable {K : Type} [Field K] {G : Type} [Group G]

theorem exists_ultralimit_dimension_map (O : AdmissibleData K G) {I : Type} (𝒰 : Ultrafilter I) (O' : I → AdmissibleData K G)
    (d : ∀ i, EquivariantDimensionMap O.a (O' i).a) : ∃ (Ω : AdmissibleData K G) (D : EquivariantDimensionMap O.a Ω.a),
      (∀ x x', (∀ i, Filtration2.IsOpposite ((d i).toFiltration3 x) ((d i).toFiltration3 x')) → Filtration2.IsOpposite (D.toFiltration3 x) (D.toFiltration3 x')) ∧
      ∀ q, Tendsto (fun i => mappedSpanDimension (d i).toDimensionPreservingMap q) 𝒰 (𝓝 (mappedSpanDimension D.toDimensionPreservingMap q)) := by
  have one := fun i => (O' i).one
  obtain ⟨Ω, ⟨U⟩⟩ := exists_dimension_ultraproduct 𝒰 (fun i => (O' i).M) one
  obtain ⟨a, ha⟩ := U.exists_lifted_group_action one (fun _ => ⊤) (fun _ => .of_forall fun _ => trivial)
    fun i => (O' i).a.comp (Subgroup.subtype ⊤)
  obtain ⟨D, inducedMap, toFiltration3⟩ := U.exists_pushforward one Set.univ univ_mem fun i _ => (d i).toDimensionPreservingMap
  have hInducedMapCls : ∀ κ [Fintype κ] S, D.inducedMap κ S = U.cls κ fun i => (d i).inducedMap κ S := fun κ _ S => inducedMap κ S _ fun _ _ => rfl
  refine ⟨⟨Ω, a, U.mass2 one⟩, ⟨D, fun g κ _ S => ?_⟩, fun x x' of_equiv2 => ?_, fun q => ?_⟩
  · rw [hInducedMapCls, hInducedMapCls]
    exact ha g κ _ _ (.of_forall fun i => ⟨trivial, (d i).hEquivariant g κ S⟩)
  · obtain ⟨filtrationWitness, ex⟩ := toFiltration3 x (fun i => (d i).toFiltration3 x) fun _ _ => rfl
    obtain ⟨filtWitness, ex'⟩ := toFiltration3 x' (fun i => (d i).toFiltration3 x') fun _ _ => rfl
    have zero := U.ultraproduct_smul one 0 filtrationWitness
    simp only [MetricCone.zero_smul2] at zero
    change D.toFiltration3 x ⊞₂ D.toFiltration3 x' = 0
    rw [ex, ex', ← U.ultraproduct_boxplus one filtrationWitness filtWitness, ← zero]
    exact congrArg _ (funext of_equiv2)
  · have e : mappedSpanDimension D q = ultrafilterLimit 𝒰 fun i => mappedSpanDimension (d i).toDimensionPreservingMap q := by
      simp only [mappedSpanDimension, hInducedMapCls]
      rw [← U.cls_matrix_column_span, U.measure_class_eq_ultralimit]
    rw [e]
    refine tendsto_ultrafilterLimit_of_bounded 𝒰 (C := FiniteRankModel.relativeDimension (matrixColumnSpan q.2.2.1 q.2.2.2)) (.of_forall fun i => ?_)
    rw [abs_of_nonneg (show 0 ≤ mappedSpanDimension (d i).toDimensionPreservingMap q from ENNReal.toReal_nonneg)]
    exact dim_matrix_column_span_map_le _ _ _

theorem exists_directed_dimension_lower_bound (O : AdmissibleData K G) {I : Type} [Nonempty I] (O' : I → AdmissibleData K G) (d : ∀ i, EquivariantDimensionMap O.a (O' i).a)
    (dir : Directed (· ≥ ·) fun i => mappedSpanDimension (d i).toDimensionPreservingMap) : ∃ (Ω : AdmissibleData K G) (D : EquivariantDimensionMap O.a Ω.a),
      (∀ x x', (∀ i, Filtration2.IsOpposite ((d i).toFiltration3 x) ((d i).toFiltration3 x')) → Filtration2.IsOpposite (D.toFiltration3 x) (D.toFiltration3 x')) ∧
      ∀ i, mappedSpanDimension D.toDimensionPreservingMap ≤ mappedSpanDimension (d i).toDimensionPreservingMap := by
  let _ : Preorder I := .lift fun i => mappedSpanDimension (d i).toDimensionPreservingMap
  have : IsCodirectedOrder I := ⟨dir⟩
  obtain ⟨Ω, D, hOpp, lim⟩ := exists_ultralimit_dimension_map O (Ultrafilter.of atBot) O' d
  refine ⟨Ω, D, hOpp, fun i q => le_of_tendsto (lim q) ?_⟩
  exact ((eventually_le_atBot i).filter_mono (Ultrafilter.of_le _)).mono fun k hk => hk q

private theorem exists_minimal_of_chains {α : Type*} [Preorder α] (s : Set α) (ne : s.Nonempty)
    (h : ∀ c ⊆ s, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ r ∈ s, ∀ z ∈ c, r ≤ z) : ∃ m ∈ s, ∀ y ∈ s, y ≤ m → m ≤ y :=
  let ⟨m, _, hm⟩ := zorn_le_nonempty₀ (α := αᵒᵈ) s h _ ne.some_mem
  ⟨m, hm.1, fun _ hy => hm.2 hy⟩

theorem exists_minimal_opposite_preserving_map (O : AdmissibleData K G) {J : Type} (x x' : J → O.M.F) (h : ∀ j, Filtration2.IsOpposite (x j) (x' j)) :
    ∃ (O₁ : AdmissibleData K G) (d : EquivariantDimensionMap O.a O₁.a), (∀ j, Filtration2.IsOpposite (d.toFiltration3 (x j)) (d.toFiltration3 (x' j))) ∧
      ∀ (O₂ : AdmissibleData K G) (c : EquivariantDimensionMap O₁.a O₂.a), (∀ j, Filtration2.IsOpposite (c.toFiltration3 (d.toFiltration3 (x j))) (c.toFiltration3 (d.toFiltration3 (x' j)))) →
        mappedSpanDimension (d.trans c).toDimensionPreservingMap = mappedSpanDimension d.toDimensionPreservingMap := by
  let s : Set (MatrixSpanTest O.M → ℝ) := {r | ∃ (O₁ : AdmissibleData K G) (d : EquivariantDimensionMap O.a O₁.a),
    (∀ j, Filtration2.IsOpposite (d.toFiltration3 (x j)) (d.toFiltration3 (x' j))) ∧ mappedSpanDimension d.toDimensionPreservingMap = r}
  have chain : ∀ c ⊆ s, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ r ∈ s, ∀ z ∈ c, r ≤ z := fun c hs hc y hy => by
    choose O' d hd e using fun i : c => hs i.2
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    obtain ⟨Ω, D, hOpp, le⟩ := exists_directed_dimension_lower_bound O O' d (by simpa only [e] using hc.directedOn.directed_val)
    exact ⟨_, ⟨Ω, D, fun j => hOpp _ _ fun i => hd i j, rfl⟩, fun z hz => (le ⟨z, hz⟩).trans_eq (e _)⟩
  obtain ⟨_, ⟨O₁, d, hd, rfl⟩, min⟩ := exists_minimal_of_chains s ⟨_, O, (EquivariantEmbedding.refl2 O.a).pushforward2, h, rfl⟩ chain
  refine ⟨O₁, d, hd, fun O₂ c hc => ?_⟩
  have le : mappedSpanDimension (d.trans c).toDimensionPreservingMap ≤ mappedSpanDimension d.toDimensionPreservingMap := fun q => dim_matrix_column_span_map_le c.toDimensionPreservingMap _ _
  exact le_antisymm le (min _ ⟨O₂, d.trans c, hc, rfl⟩ le)

end AuxiliaryTheory.PrimeCoordinates
