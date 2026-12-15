/- Reading edition
Builds composite transition maps along ℕ-indexed directed systems by recursion on n ≤ m
and proves their composition laws. It then shows colimits exist that preserve compatible
gram values, with an analogous result for extension systems.
-/

module

public import P.PrimeCoordinates.E.EquivariantUltraproducts

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ChartMaximization
open MetricCone CompleteCATZeroSpace
variable {K : Type} [Field K] {G : Type} [Group G]
theorem ici_mem_nat_hyperfilter (n : ℕ) : Set.Ici n ∈ hyperfilter ℕ :=
  mem_hyperfilter_of_finite_compl (by simp [Set.finite_Iio n])

section DimensionPreservingMap
variable {O : ℕ → AdmissibleData K G} (d : ∀ n, EquivariantDimensionMap (O n).a (O (n + 1)).a)
def ultrafilterProd {n m : ℕ} (h : n ≤ m) : EquivariantDimensionMap (O n).a (O m).a :=
  Nat.leRec (motive := fun m _ => EquivariantDimensionMap (O n).a (O m).a) (EquivariantEmbedding.refl2 _).pushforward2
    (fun k _ D => D.trans (d k)) h
theorem transitionMap_refl_apply (n : ℕ) (x) : (ultrafilterProd d (le_refl n)).toFiltration3 x = x := by
  simp [ultrafilterProd, Nat.leRec_self]
theorem transitionMap_succ_right_apply {n m : ℕ} (h : n ≤ m) (x) :
    (ultrafilterProd d (h.trans m.le_succ)).toFiltration3 x = (d m).toFiltration3 ((ultrafilterProd d h).toFiltration3 x) := by
  simp only [ultrafilterProd, Nat.leRec_succ _ _ h]; rfl
theorem compatible_seq_eq_transitionMap {n : ℕ} {x : ∀ m, (O m).M.F} (hx : ∀ m ≥ n, x (m + 1) = (d m).toFiltration3 (x m)) {m : ℕ}
    (h : n ≤ m) : x m = (ultrafilterProd d h).toFiltration3 (x n) := by
  induction m, h using Nat.le_induction with
  | base => rw [transitionMap_refl_apply]
  | succ m h ih => rw [transitionMap_succ_right_apply, hx m h, ih]
theorem transitionMap_succ_left_apply {n m : ℕ} (h : n + 1 ≤ m) (x) :
    (ultrafilterProd d (n.le_succ.trans h)).toFiltration3 x = (ultrafilterProd d h).toFiltration3 ((d n).toFiltration3 x) := by
  induction m, h using Nat.le_induction with
  | base => rw [transitionMap_succ_right_apply d le_rfl, transitionMap_refl_apply, transitionMap_refl_apply]
  | succ m h ih => rw [transitionMap_succ_right_apply d (n.le_succ.trans h), transitionMap_succ_right_apply d h, ih]

end DimensionPreservingMap

theorem exists_maximizing_filtration (O : ℕ → AdmissibleData K G) (d : ∀ n, EquivariantDimensionMap (O n).a (O (n + 1)).a) :
    ∃ (Ω : AdmissibleData K G) (l : ∀ n, EquivariantDimensionMap (O n).a Ω.a),
      (∀ n x, (l (n + 1)).toFiltration3 ((d n).toFiltration3 x) = (l n).toFiltration3 x) ∧
      ∀ (n : ℕ) (x y : ∀ m, (O m).M.F) (t : ℝ),
        (∀ m ≥ n, x (m + 1) = (d m).toFiltration3 (x m) ∧ y (m + 1) = (d m).toFiltration3 (y m) ∧ pairing2 (x m) (y m) = t) →
        pairing2 ((l n).toFiltration3 (x n)) ((l n).toFiltration3 (y n)) = t := by
  obtain ⟨Ω, ⟨U⟩⟩ := exists_equivariant_ultraproduct (hyperfilter ℕ) O
  choose l hl using fun n => U.exists_equivariant_dimension_map (ici_mem_nat_hyperfilter n) fun m hm => ultrafilterProd d (Set.mem_Ici.1 hm)
  refine ⟨Ω, l, fun n x => ?_, fun n x y t h => ?_⟩
  · let z : ∀ m, (O m).M.F := fun m => if hm : n ≤ m then (ultrafilterProd d hm).toFiltration3 x else 0
    rw [(hl n x z fun m hm => dite_eq_left hm).2, (hl (n + 1) _ z fun m hm => ?_).2]
    exact (dite_eq_left (n.le_succ.trans hm)).trans (transitionMap_succ_left_apply d hm x)
  · obtain ⟨nextVal, hx⟩ := hl n (x n) x fun m hm => compatible_seq_eq_transitionMap d (fun k hk => (h k hk).1) hm
    obtain ⟨ty, hy⟩ := hl n (y n) y fun m hm => compatible_seq_eq_transitionMap d (fun k hk => (h k hk).2.1) hm
    rw [hx, hy]
    refine tendsto_nhds_unique (U.toDimensionUltraproduct.tendsto_scaled_inner (fun m => (O m).one) nextVal ty)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [ici_mem_nat_hyperfilter n] with m hm using ((h m hm).2.2).symm

section Ext
variable {S : ℕ → admissibleDefect K G} (E : ∀ n, Ext (S n) (S (n + 1)))
def iteratedExt {n m : ℕ} (h : n ≤ m) : Ext (S n) (S m) :=
  Nat.leRec (motive := fun m _ => Ext (S n) (S m)) (Ext.refl2 _) (fun k _ D => D.trans (E k)) h
theorem iteratedExt_refl (n : ℕ) : iteratedExt E (le_refl n) = Ext.refl2 _ := by
  simp [iteratedExt, Nat.leRec_self]
theorem iteratedExt_succ_right {n m : ℕ} (h : n ≤ m) :
    iteratedExt E (h.trans m.le_succ) = (iteratedExt E h).trans (E m) := by
  simp only [iteratedExt, Nat.leRec_succ _ _ h]
theorem iteratedExt_succ_left {n m : ℕ} (h : n + 1 ≤ m) :
    iteratedExt E (n.le_succ.trans h) = (E n).trans (iteratedExt E h) := by
  induction m, h using Nat.le_induction with
  | base => rw [iteratedExt_succ_right E le_rfl, iteratedExt_refl, iteratedExt_refl]; rfl
  | succ m h ih => rw [iteratedExt_succ_right E (n.le_succ.trans h), iteratedExt_succ_right E h, ih]; rfl

end Ext

theorem exists_colimit_ext (S : ℕ → admissibleDefect K G) (E : ∀ n, Ext (S n) (S (n + 1))) :
    ∃ (T : admissibleDefect K G) (l : ∀ n, Ext (S n) T), ∀ n,
      (∀ ι [Fintype ι] A, (l (n + 1)).i.hom.app ι ((E n).i.hom.app ι A) = (l n).i.hom.app ι A) ∧
      ∀ ι [Fintype ι] A,
        (l (n + 1)).i'.hom.app ι ((E n).i'.hom.app ι A) = (l n).i'.hom.app ι A := by
  obtain ⟨P, ⟨U⟩⟩ := exists_equivariant_ultraproduct (hyperfilter ℕ) fun n => (S n).src
  obtain ⟨P', ⟨U'⟩⟩ := exists_equivariant_ultraproduct (hyperfilter ℕ) fun n => (S n).tgt
  obtain ⟨D, hgr, hD⟩ :=
    U.toDimensionUltraproduct.exists_induced_dimension_map (fun n => (S n).src.one) U'.toDimensionUltraproduct fun n => (S n).d.toDimensionPreservingMap
  have hEquivariant : ∀ g ι [Fintype ι] A,
      D.inducedMap ι ((P.a.hom g).app ι A) = (P'.a.hom g).app ι (D.inducedMap ι A) := by
    intro g ι _ A
    obtain ⟨B, rfl⟩ := U.surj ι A
    rw [U.act, hgr, hgr, U'.act]
    exact congrArg _ (funext fun n => (S n).d.hEquivariant g ι (B n))
  let T : admissibleDefect K G := ⟨P, P', { D with hEquivariant }⟩
  choose J hIndexJ using fun n => U.exists_equivariant_embedding (ici_mem_nat_hyperfilter n) fun m hm => (iteratedExt E hm).i
  choose J' hJ' using fun n => U'.exists_equivariant_embedding (ici_mem_nat_hyperfilter n) fun m hm => (iteratedExt E hm).i'
  refine ⟨T, fun n => ⟨J n, J' n, fun x => ?_⟩, fun n => ⟨fun ι _ A => ?_, fun ι _ A => ?_⟩⟩
  · let y : ∀ m, (S m).src.M.F := fun m => if hm : n ≤ m then (iteratedExt E hm).i.toFiltration3 x else 0
    obtain ⟨ty, hy⟩ := (hIndexJ n).2 x y fun m hm => dite_eq_left hm
    refine (congrArg D.toFiltration3 hy).trans ((hD y ty).trans ((hJ' n).2 _ _ fun m hm => ?_).2.symm)
    exact (congrArg _ (dite_eq_left hm)).trans ((iteratedExt E hm).comm x)
  · rw [(hIndexJ n).1 ι A _ fun m hm => dite_eq_left (c := n ≤ m) (e := fun _ => ⊤) hm,
      (hIndexJ (n + 1)).1 ι _ _ fun m hm => ?_]
    exact (dite_eq_left (n.le_succ.trans hm)).trans (by rw [iteratedExt_succ_left]; rfl)
  · rw [(hJ' n).1 ι A _ fun m hm => dite_eq_left (c := n ≤ m) (e := fun _ => ⊤) hm,
      (hJ' (n + 1)).1 ι _ _ fun m hm => ?_]
    exact (dite_eq_left (n.le_succ.trans hm)).trans (by rw [iteratedExt_succ_left]; rfl)

end AuxiliaryTheory.PrimeCoordinates.ChartMaximization
