/- Reading edition
Studies dimensions of matrix column spans of subobjects and their invariance under
reindexing and dimension-preserving maps. Ultrafilter, directed and maximality arguments
then produce limiting equivariant dimension maps.
-/

module

public import P.PrimeCoordinates.D.DimensionUltraproductLimits
public import P.PrimeCoordinates.E.EquivariantFiltrationPairOperationsPart2
public import P.Auxiliary.D.DimensionPreservingHomTransfer
public import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMapsPart2
public import P.Auxiliary.V.ValuedLatticeMapExtension

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

section Sums
variable {K : Type} [Field K] {M N P : FiniteRankModel.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev matrixColumnSpan (t : Matrix κ ι K) (A : ι → M.Sub Unit) : M.Sub κ :=
  ⨆ i, SubmoduleModel.Sub.mapVector (fun k => t k i) (A i)

private theorem eq_of_le_of_dim_eq {μ : Type} [Fintype μ] {A B : M.Sub μ} (h : A ≤ B)
    (h' : FiniteRankModel.size2 B = FiniteRankModel.size2 A) : A = B :=
  h.eq_or_lt.resolve_right fun hlt => (FiniteRankModel.dim_strictMono hlt).ne' h'

omit [Fintype ι] in
theorem dim_matrix_column_span_map_le (c : FiniteRankModel.DimensionPreservingMap M N) (t : Matrix κ ι K) (A : ι → M.Sub Unit) :
    FiniteRankModel.size2 (matrixColumnSpan t fun i => c.inducedMap Unit (A i)) ≤ FiniteRankModel.size2 (matrixColumnSpan t A) := by
  rw [← c.rank_split_eq κ (matrixColumnSpan t A)]
  refine FiniteRankModel.dim_strictMono.monotone (iSup_le fun i => (c.map_le _ (A i)).trans ((c.inducedMap κ).mono ?_))
  exact le_iSup (fun j => SubmoduleModel.Sub.mapVector (fun k => t k j) (A j)) i

omit [Fintype ι] in
theorem dim_matrix_column_span_reindex {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (r : κ' ≃ κ) (s : ι' ≃ ι)
    (t : Matrix κ ι K) (A : ι → M.Sub Unit) :
    FiniteRankModel.size2 (matrixColumnSpan (t.submatrix r s) (A ∘ s)) = FiniteRankModel.size2 (matrixColumnSpan t A) := by
  classical
  have hsum : matrixColumnSpan (t.submatrix r s) (A ∘ s) = (matrixColumnSpan t A).map (selectionMatrix K r) := by
    rw [matrixColumnSpan, matrixColumnSpan, FiniteRankModel.map_iSup2, ← s.surjective.iSup_comp]
    refine iSup_congr fun i => ?_
    rw [SubmoduleModel.Sub.mapVector, SubmoduleModel.Sub.mapVector, SubmoduleModel.Sub.map_map2]
    congr 1
    ext k' u
    simp [selectionMatrix, Matrix.mul_apply]
  have hCompSymm : selectionMatrix K r.symm * selectionMatrix K r = 1 := by rw [selection_mul_selection, r.self_comp_symm, selection_id]
  rw [hsum, FiniteRankModel.dim_eq_map_add_ker (selectionMatrix K r) (matrixColumnSpan t A), SubmoduleModel.Sub.comap_bot_of_leftInverse hCompSymm, inf_bot_eq, FiniteRankModel.dim_bot,
    add_zero]

theorem dim_matrix_column_span_eq_of_hom (c : FiniteRankModel.DimensionPreservingMap M N) (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ ι [Fintype ι] (A : M.Sub ι), FiniteRankModel.size2 (M := N) (φ.app ι A) = FiniteRankModel.size2 A)
    {𝒰 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, φ.app Unit U = c.inducedMap Unit U) {A : M.Sub κ}
    (hA : SubmoduleModel.Generated 𝒰 κ A) : φ.app κ A = c.inducedMap κ A := by
  induction hA with
  | gen hU => exact h _ hU
  | bot ι => rw [SubmoduleModel.Hom.app_bot, FiniteRankModel.DimensionPreservingMap.split_bot]
  | inf _ _ hA hB =>
    refine (eq_of_le_of_dim_eq ?_ (by rw [hφ, c.rank_split_eq])).symm
    rw [φ.app_inf, hA, hB]
    exact le_inf ((c.inducedMap _).mono inf_le_left) ((c.inducedMap _).mono inf_le_right)
  | sup _ _ hA hB =>
    refine eq_of_le_of_dim_eq ?_ (by rw [hφ, c.rank_split_eq])
    rw [φ.app_sup, hA, hB]
    exact sup_le ((c.inducedMap _).mono le_sup_left) ((c.inducedMap _).mono le_sup_right)
  | map t _ hA =>
    exact eq_of_le_of_dim_eq (by rw [φ.mapComm, hA]; exact c.map_le t _) (by rw [hφ, c.rank_split_eq])
  | comap t _ hB =>
    exact (eq_of_le_of_dim_eq (by rw [φ.comapComm, hB]; exact c.le_comap t _) (by rw [hφ, c.rank_split_eq])).symm

theorem exists_hom_of_span_dim_eq (c : FiniteRankModel.DimensionPreservingMap M N) {𝒰 : Set (M.Sub Unit)} (top : ⊤ ∈ 𝒰)
    (hgen : ∀ κ [Fintype κ], M.approxClosure 𝒰 κ = Set.univ)
    (h : ∀ (m n : ℕ) (t : Matrix (Fin m) (Fin n) K) (A : Fin n → M.Sub Unit), (∀ i, A i ∈ 𝒰) →
      FiniteRankModel.size2 (matrixColumnSpan t fun i => c.inducedMap Unit (A i)) = FiniteRankModel.size2 (matrixColumnSpan t A)) :
    ∃ φ : M.toSubmoduleModel.Hom N.toSubmoduleModel, ∀ κ [Fintype κ] (A : M.Sub κ), φ.app κ A = c.inducedMap κ A := by
  classical
  let V : Option 𝒰 → M.Sub Unit := fun o => o.elim ⊤ Subtype.val
  obtain ⟨φ, hPhi, hφ⟩ := FiniteRankModel.exists_hom_preservesDim M N V (fun o => c.inducedMap Unit (V o)) rfl (c.graph_subgroup_top_eq Unit)
    (fun ι _ => Set.eq_univ_of_univ_subset ((hgen ι).ge.trans (FiniteRankModel.approxClosure.mono fun u hu =>
      FiniteRankModel.generated_mem_approxClosure (.gen ⟨some ⟨u, hu⟩, rfl⟩))))
    fun {ι κ} _ _ a t => by
      let e := (Fintype.equivFin ι).symm
      let f := (Fintype.equivFin κ).symm
      have hl := h _ _ (t.submatrix f e) (fun i => V (a (e i))) fun i => by
        rcases a (e i) with _ | ⟨u, hu⟩; exacts [top, hu]
      exact (dim_matrix_column_span_reindex f e t fun i => V (a i)).symm.trans
        (hl.symm.trans (dim_matrix_column_span_reindex f e t fun i => c.inducedMap Unit (V (a i))))
  refine ⟨φ, fun κ _ A => ValuedLattice.eq_of_agree_on_dense (s := {B | SubmoduleModel.Generated 𝒰 κ B}) (f := φ.app κ)
    (g := c.inducedMap κ) (fun A => (hgen κ).ge (Set.mem_univ A)) (fun A B => (FiniteRankModel.dist_app_of_preserves_dim φ (hφ κ) A B).le)
    (ValuedLattice.dist_le_of_val_sub_le (c.inducedMap κ).monotone fun A B _ => by
      simp only [FiniteRankModel.val_eq_dim, c.rank_split_eq, le_refl])
    (fun B hB => dim_matrix_column_span_eq_of_hom c φ hφ (fun U hU => hPhi (some ⟨U, hU⟩)) hB) A⟩

abbrev MatrixSpanTest (M : FiniteRankModel.{0} K) : Type := Σ m n : ℕ, Matrix (Fin m) (Fin n) K × (Fin n → M.Sub Unit)
def mappedSpanDimension (d : FiniteRankModel.DimensionPreservingMap M N) (q : MatrixSpanTest M) : ℝ :=
  FiniteRankModel.size2 (matrixColumnSpan q.2.2.1 fun i => d.inducedMap Unit (q.2.2.2 i))

variable {I : Type} {𝒰 : Ultrafilter I} {N' : I → FiniteRankModel.{0} K} {Ω : FiniteRankModel.{0} K} (U : DimensionUltraproduct 𝒰 N' Ω)
theorem DimensionUltraproduct.cls_matrix_column_span (t : Matrix κ ι K) (A : ι → ∀ i, (N' i).Sub Unit) :
    U.cls κ (fun i => matrixColumnSpan t fun k => A k i) = matrixColumnSpan t fun k => U.cls Unit (A k) := by
  classical
  have key : ∀ (B : ι → ∀ i, (N' i).Sub κ) (s : Finset ι),
      U.cls κ (fun i => s.sup fun k => B k i) = s.sup fun k => U.cls κ (B k) := by
    intro B s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sup_empty] using U.class_bot κ
    | insert k s _ ih => simp only [Finset.sup_insert]; rw [U.class_sup, ih]
  simp only [matrixColumnSpan, ← Finset.sup_univ_eq_iSup]
  rw [key]
  exact congrArg _ (funext fun k => U.class_map _ _)

end Sums

variable {K : Type} [Field K] {G : Type} [Group G]

theorem exists_ultralimit_dimension_map (O : AdmissibleData K G) {I : Type} (𝒰 : Ultrafilter I) (O' : I → AdmissibleData K G)
    (d : ∀ i, EquivariantDimensionMap O.a (O' i).a) : ∃ (Ω : AdmissibleData K G) (D : EquivariantDimensionMap O.a Ω.a),
      (∀ x x', (∀ i, Filtration2.IsOpposite ((d i).toFiltration3 x) ((d i).toFiltration3 x')) → Filtration2.IsOpposite (D.toFiltration3 x) (D.toFiltration3 x')) ∧
      ∀ q, Tendsto (fun i => mappedSpanDimension (d i).toDimensionPreservingMap q) 𝒰 (𝓝 (mappedSpanDimension D.toDimensionPreservingMap q)) := by
  have hOne : ∀ i, (O' i).M.mass2 = 1 := fun i => (O' i).one
  obtain ⟨Ω, ⟨U⟩⟩ := exists_dimension_ultraproduct 𝒰 (fun i => (O' i).M) hOne
  obtain ⟨a, ha⟩ := U.exists_lifted_group_action hOne (fun _ => ⊤) (fun _ => .of_forall fun _ => Subgroup.mem_top _)
    fun i => (O' i).a.comp (⊤ : Subgroup G).subtype
  obtain ⟨D, hgr, hDProp⟩ := U.exists_pushforward hOne Set.univ Filter.univ_mem fun i _ => (d i).toDimensionPreservingMap
  have hD : ∀ ι [Fintype ι] (S : O.M.Sub ι), D.inducedMap ι S = U.cls ι fun i => (d i).inducedMap ι S :=
    fun ι _ S => hgr ι S (fun i => (d i).inducedMap ι S) fun _ _ => rfl
  refine ⟨⟨Ω, a, U.mass2 hOne⟩, ⟨D, fun g ι _ S => ?_⟩, fun y y' hy => ?_, fun q => ?_⟩
  · rw [hD, hD]
    exact ha g ι _ _ (.of_forall fun i => ⟨Subgroup.mem_top g, (d i).hEquivariant g ι S⟩)
  · obtain ⟨ht, e⟩ := hDProp y _ fun _ _ => rfl
    obtain ⟨ht', e'⟩ := hDProp y' _ fun _ _ => rfl
    have hz := U.ultraproduct_smul hOne 0 ht
    simp only [MetricCone.zero_smul2] at hz
    show D.toFiltration3 y ⊞₂ D.toFiltration3 y' = 0
    rw [e, e', ← U.ultraproduct_boxplus hOne ht ht', ← hz]
    exact congrArg _ (funext hy)
  · obtain ⟨m, n, t, A⟩ := q
    simp only [mappedSpanDimension, hD Unit]
    rw [← U.cls_matrix_column_span t fun k i => (d i).inducedMap Unit (A k), U.measure_class_eq_ultralimit]
    refine tendsto_ultrafilterLimit_of_bounded 𝒰 (C := m) (.of_forall fun i => abs_le.2 ⟨(neg_nonpos.2 m.cast_nonneg).trans
      ENNReal.toReal_nonneg, (FiniteRankModel.dim_strictMono.monotone le_top).trans_eq ?_⟩)
    rw [FiniteRankModel.dim_top, hOne]
    simp

theorem exists_directed_dimension_lower_bound (O : AdmissibleData K G) {I : Type} [Nonempty I] (O' : I → AdmissibleData K G)
    (d : ∀ i, EquivariantDimensionMap O.a (O' i).a) (dir : Directed (· ≥ ·) fun i => mappedSpanDimension (d i).toDimensionPreservingMap) :
    ∃ (Ω : AdmissibleData K G) (D : EquivariantDimensionMap O.a Ω.a),
      (∀ x x', (∀ i, Filtration2.IsOpposite ((d i).toFiltration3 x) ((d i).toFiltration3 x')) → Filtration2.IsOpposite (D.toFiltration3 x) (D.toFiltration3 x')) ∧
      ∀ i, mappedSpanDimension D.toDimensionPreservingMap ≤ mappedSpanDimension (d i).toDimensionPreservingMap := by
  let L := fun i => mappedSpanDimension (d i).toDimensionPreservingMap
  let F : Filter I := ⨅ i, 𝓟 {j | L j ≤ L i}
  have : F.NeBot := by
    refine iInf_neBot_of_directed' (fun i i' => ?_)
      fun i => principal_neBot_iff.2 ⟨i, le_refl (L i)⟩
    obtain ⟨k, hk, hk'⟩ := dir i i'
    exact ⟨k, principal_mono.2 fun j hj => le_trans hj hk,
      principal_mono.2 fun j hj => le_trans hj hk'⟩
  obtain ⟨Ω, D, hTopNegCompatible, hlim⟩ := exists_ultralimit_dimension_map O (Ultrafilter.of F) O' d
  refine ⟨Ω, D, hTopNegCompatible, fun i q => le_of_tendsto (hlim q) ?_⟩
  exact mem_of_superset (Ultrafilter.of_le F (mem_iInf_of_mem i (mem_principal_self _)))
    fun j (hj : L j ≤ L i) => hj q

private theorem exists_minimal_of_chains {α : Type*} [Preorder α] (s : Set α) (ne : s.Nonempty)
    (h : ∀ c ⊆ s, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ r ∈ s, ∀ z ∈ c, r ≤ z) :
    ∃ m ∈ s, ∀ y ∈ s, y ≤ m → m ≤ y := by
  obtain ⟨x, hx⟩ := ne
  obtain ⟨m, -, hm⟩ := zorn_le_nonempty₀ (α := αᵒᵈ) s (fun c hc hch y hy => h c hc hch y hy) x hx
  exact ⟨m, hm.1, fun y hy hyProp => hm.2 hy hyProp⟩

theorem exists_minimal_opposite_preserving_map (O : AdmissibleData K G) {J : Type} (x x' : J → O.M.F)
    (h : ∀ j, Filtration2.IsOpposite (x j) (x' j)) :
    ∃ (O₁ : AdmissibleData K G) (d : EquivariantDimensionMap O.a O₁.a), (∀ j, Filtration2.IsOpposite (d.toFiltration3 (x j)) (d.toFiltration3 (x' j))) ∧
      ∀ (O₂ : AdmissibleData K G) (c : EquivariantDimensionMap O₁.a O₂.a),
        (∀ j, Filtration2.IsOpposite (c.toFiltration3 (d.toFiltration3 (x j))) (c.toFiltration3 (d.toFiltration3 (x' j)))) →
        mappedSpanDimension (d.trans c).toDimensionPreservingMap = mappedSpanDimension d.toDimensionPreservingMap := by
  let S : Set (MatrixSpanTest O.M → ℝ) := {f | ∃ (O₁ : AdmissibleData K G) (d : EquivariantDimensionMap O.a O₁.a),
    (∀ j, Filtration2.IsOpposite (d.toFiltration3 (x j)) (d.toFiltration3 (x' j))) ∧ mappedSpanDimension d.toDimensionPreservingMap = f}
  obtain ⟨f, ⟨O₁, d, hd, rfl⟩, hfSpec⟩ := exists_minimal_of_chains S ⟨_, O, (EquivariantEmbedding.refl2 O.a).pushforward2, h, rfl⟩
    fun c hc hch y hy => by
    choose O' d hd e using fun z : c => hc z.2
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    have dir : Directed (· ≥ ·) fun z : c => mappedSpanDimension (d z).toDimensionPreservingMap := by
      simp only [e]
      exact hch.directedOn.directed_val
    obtain ⟨Ω, D, hTopNegCompatible, hle⟩ := exists_directed_dimension_lower_bound O O' d dir
    exact ⟨_, ⟨Ω, D, fun j => hTopNegCompatible _ _ fun z => hd z j, rfl⟩,
      fun z hz => (hle ⟨z, hz⟩).trans_eq (e ⟨z, hz⟩)⟩
  refine ⟨O₁, d, hd, fun O₂ c hc => ?_⟩
  have hle : mappedSpanDimension (d.trans c).toDimensionPreservingMap ≤ mappedSpanDimension d.toDimensionPreservingMap := fun q =>
    dim_matrix_column_span_map_le c.toDimensionPreservingMap q.2.2.1 fun i => d.inducedMap Unit (q.2.2.2 i)
  exact le_antisymm hle (hfSpec _ ⟨O₂, d.trans c, hc, rfl⟩ hle)

end AuxiliaryTheory.PrimeCoordinates
