/- Reading edition
Defines group actions on dimension theories with equivariant dimension maps and
embeddings, including composition, identity and restriction, and proves induced filtration
maps are isometric, action compatible and additive.
-/

module

public import P.Analytic.L.LibraryRootAggregator
import P.Auxiliary.D.DimensionPreservingHomTransfer

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K]
structure GroupAction2 (G : Type) [Group G] (M : FiniteRankModel.{0} K) extends SubmoduleModel.GroupAction2 G M.toSubmoduleModel where
  size2 : ∀ g ι [Fintype ι] (S : M.Sub ι), FiniteRankModel.size2 (M := M) ((hom g).app ι S) = FiniteRankModel.size2 S
variable {G G' : Type} [Group G] [Group G'] {M N P : FiniteRankModel.{0} K}
def GroupAction2.toFiltration3 (a : GroupAction2 G M) (g : G) (x : M.F) : M.F := FiniteRankModel.mapFiltration (a.hom g) (a.size2 g Unit) x
def GroupAction2.comp (a : GroupAction2 G M) (ρ : G' →* G) : GroupAction2 G' M where
  hom g := a.hom (ρ g)
  one ι _ A := by rw [map_one, a.one]
  mul g h ι _ A := by rw [map_mul, a.mul]
  size2 g := a.size2 (ρ g)
@[simp] theorem GroupAction2.induced_comp (a : GroupAction2 G M) (ρ : G' →* G) (g x) :
    (a.comp ρ).toFiltration3 g x = a.toFiltration3 (ρ g) x := rfl
structure EquivariantDimensionMap (a : GroupAction2 G M) (b : GroupAction2 G N) extends FiniteRankModel.DimensionPreservingMap M N where
  hEquivariant : ∀ g ι [Fintype ι] (S : M.Sub ι), inducedMap ι ((a.hom g).app ι S) = (b.hom g).app ι (inducedMap ι S)
structure EquivariantEmbedding (a : GroupAction2 G M) (b : GroupAction2 G N) where
  hom : M.toSubmoduleModel.Hom N.toSubmoduleModel
  size2 : ∀ ι [Fintype ι] (S : M.Sub ι), FiniteRankModel.size2 (M := N) (hom.app ι S) = FiniteRankModel.size2 S
  hEquivariant : ∀ g ι [Fintype ι] (S : M.Sub ι),
    hom.app ι ((a.hom g).app ι S) = (b.hom g).app ι (hom.app ι S)
variable {a : GroupAction2 G M} {b : GroupAction2 G N} {c : GroupAction2 G P}
def EquivariantDimensionMap.toFiltration3 (d : EquivariantDimensionMap a b) (x : M.F) : N.F := d.toDimensionPreservingMap.toFiltration3 x
def EquivariantEmbedding.toFiltration3 (i : EquivariantEmbedding a b) (x : M.F) : N.F := FiniteRankModel.mapFiltration i.hom (i.size2 Unit) x
theorem map_blockSum (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel) {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι)
    (B : M.Sub κ) : φ.app (ι ⊕ κ) (A.blockSum B) = (φ.app ι A).blockSum (φ.app κ B) := φ.app_prod A B
def EquivariantEmbedding.pushforward2 (i : EquivariantEmbedding a b) : EquivariantDimensionMap a b where
  inducedMap ι _ := ⟨i.hom.app ι, OrderHomClass.mono (i.hom.app ι)⟩
  rank_split_eq := i.size2
  graph_subgroup_top_eq ι _ := (i.hom.app ι).map_top'
  map_le t A := (i.hom.mapComm t A).ge
  le_comap t B := (i.hom.comapComm t B).le
  split_sum A B := map_blockSum i.hom A B
  hEquivariant := i.hEquivariant
@[simp] theorem EquivariantEmbedding.induced_eq_graded_filtration (i : EquivariantEmbedding a b) (x) : i.pushforward2.toFiltration3 x = i.toFiltration3 x := rfl
def EquivariantDimensionMap.trans (d : EquivariantDimensionMap a b) (d' : EquivariantDimensionMap b c) : EquivariantDimensionMap a c where
  inducedMap ι _ := (d'.inducedMap ι).comp (d.inducedMap ι)
  rank_split_eq ι _ A := (d'.rank_split_eq ι _).trans (d.rank_split_eq ι A)
  graph_subgroup_top_eq ι _ := by simp [d.graph_subgroup_top_eq, d'.graph_subgroup_top_eq]
  map_le t A := (d'.map_le t _).trans ((d'.inducedMap _).mono (d.map_le t A))
  le_comap t B := ((d'.inducedMap _).mono (d.le_comap t B)).trans (d'.le_comap t _)
  split_sum A B := by simp [d.split_sum, d'.split_sum]
  hEquivariant g ι _ S := by simp [d.hEquivariant, d'.hEquivariant]
@[simp] theorem EquivariantDimensionMap.toFiltration_trans (d : EquivariantDimensionMap a b) (d' : EquivariantDimensionMap b c) (x) :
    (d.trans d').toFiltration3 x = d'.toFiltration3 (d.toFiltration3 x) := rfl
def EquivariantEmbedding.trans (i : EquivariantEmbedding a b) (i' : EquivariantEmbedding b c) : EquivariantEmbedding a c where
  hom := { app ι _ := (i'.hom.app ι).comp (i.hom.app ι)
           mapComm t A := by simp [i.hom.mapComm, i'.hom.mapComm]
           comapComm t A := by simp [i.hom.comapComm, i'.hom.comapComm] }
  size2 ι _ S := (i'.size2 ι _).trans (i.size2 ι S)
  hEquivariant g ι _ S := by simp [i.hEquivariant, i'.hEquivariant]
@[simp] theorem EquivariantEmbedding.toFiltration_trans (i : EquivariantEmbedding a b) (i' : EquivariantEmbedding b c) (x) :
    (i.trans i').toFiltration3 x = i'.toFiltration3 (i.toFiltration3 x) := rfl
def EquivariantEmbedding.refl2 (a : GroupAction2 G M) : EquivariantEmbedding a a where
  hom := { app ι _ := BoundedLatticeHom.id _, mapComm _ _ := rfl, comapComm _ _ := rfl }
  size2 _ _ _ := rfl
  hEquivariant _ _ _ _ := rfl
@[simp] theorem EquivariantEmbedding.toFiltration_refl (x) : (EquivariantEmbedding.refl2 a).toFiltration3 x = x := rfl
def EquivariantDimensionMap.upper_companion (d : EquivariantDimensionMap a b) (ρ : G' →* G) : EquivariantDimensionMap (a.comp ρ) (b.comp ρ) :=
  { d.toDimensionPreservingMap with hEquivariant := fun g => d.hEquivariant (ρ g) }
def EquivariantEmbedding.upper_companion (i : EquivariantEmbedding a b) (ρ : G' →* G) : EquivariantEmbedding (a.comp ρ) (b.comp ρ) :=
  { hom := i.hom, size2 := i.size2, hEquivariant := fun g => i.hEquivariant (ρ g) }
@[simp] theorem EquivariantDimensionMap.toFiltration_restrict (d : EquivariantDimensionMap a b) (ρ : G' →* G) (x) : (d.upper_companion ρ).toFiltration3 x = d.toFiltration3 x := rfl
@[simp] theorem EquivariantEmbedding.toFiltration_restrict (i : EquivariantEmbedding a b) (ρ : G' →* G) (x) : (i.upper_companion ρ).toFiltration3 x = i.toFiltration3 x := rfl

theorem GroupAction2.act_one (x : M.F) : a.toFiltration3 1 x = x := Filtration2.ext <| funext fun s => a.one Unit (x.step s)
theorem GroupAction2.act_mul (g h) (x : M.F) : a.toFiltration3 (g * h) x = a.toFiltration3 g (a.toFiltration3 h x) :=
  Filtration2.ext <| funext fun s => a.mul g h Unit (x.step s)
theorem EquivariantDimensionMap.toFiltration_equivariant (d : EquivariantDimensionMap a b) (g x) : d.toFiltration3 (a.toFiltration3 g x) = b.toFiltration3 g (d.toFiltration3 x) :=
  Filtration2.ext <| funext fun s => d.hEquivariant g Unit (x.step s)
theorem EquivariantEmbedding.toFiltration_equivariant (i : EquivariantEmbedding a b) (g x) : i.toFiltration3 (a.toFiltration3 g x) = b.toFiltration3 g (i.toFiltration3 x) :=
  Filtration2.ext <| funext fun s => i.hEquivariant g Unit (x.step s)
theorem mass_eq_of_dimensionMap (d : FiniteRankModel.DimensionPreservingMap M N) : N.mass2 = M.mass2 := d.mass2
section DimensionPreserving
variable (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel) (h : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A)
theorem isometry_mapFiltration : Isometry (FiniteRankModel.mapFiltration φ h) := FiniteRankModel.isometry_isoTransfer φ h
theorem gram_mapFiltration (x y) : pairing2 (FiniteRankModel.mapFiltration φ h x) (FiniteRankModel.mapFiltration φ h y) = pairing2 x y := FiniteRankModel.inner_isoTransfer φ h x y
theorem norm_mapFiltration (x) : norm2 (FiniteRankModel.mapFiltration φ h x) = norm2 x := by
  have e := (isometry_mapFiltration φ h).dist_eq x 0
  rwa [FiniteRankModel.isoTransfer_zero] at e
theorem isoTransfer_add (x y) : FiniteRankModel.mapFiltration φ h (x ⊞₂ y) = FiniteRankModel.mapFiltration φ h x ⊞₂ FiniteRankModel.mapFiltration φ h y :=
  FiniteRankModel.isoTransfer_add φ h x y
theorem isoTransfer_smul (t : ℝ≥0) (x) : FiniteRankModel.mapFiltration φ h (t • x) = t • FiniteRankModel.mapFiltration φ h x :=
  FiniteRankModel.isoTransfer_smul φ h t x
theorem isoTransfer_zero : FiniteRankModel.mapFiltration φ h 0 = 0 := FiniteRankModel.isoTransfer_zero φ h
theorem firstMoment_mapFiltration (x) : (FiniteRankModel.mapFiltration φ h x).mean2 = x.mean2 := Filtration2.degree_map2 _ _ _ x
theorem mapFiltration_indicator (S) : FiniteRankModel.mapFiltration φ h (Filtration2.indicator2 S) = Filtration2.indicator2 (φ.app Unit S) := Filtration2.map_indicator _ _ _ S
theorem isoTransfer_truncate (A x) : FiniteRankModel.mapFiltration φ h (Filtration2.truncate2 A x) = Filtration2.truncate2 A (FiniteRankModel.mapFiltration φ h x) :=
  FiniteRankModel.isoTransfer_truncate φ h A x
theorem isoTransfer_equiv {x y} : Filtration2.IsOpposite (FiniteRankModel.mapFiltration φ h x) (FiniteRankModel.mapFiltration φ h y) ↔ Filtration2.IsOpposite x y :=
  ⟨fun e => (isometry_mapFiltration φ h).injective (by rwa [isoTransfer_add, isoTransfer_zero]), FiniteRankModel.isoTransfer_equiv φ h⟩
theorem mapFiltration_cancelsOnSteps_iff {x y z} :
    Filtration2.CancelsOnSteps (FiniteRankModel.mapFiltration φ h x) (FiniteRankModel.mapFiltration φ h y) (FiniteRankModel.mapFiltration φ h z) ↔ Filtration2.CancelsOnSteps x y z := by
  unfold Filtration2.CancelsOnSteps Filtration2.IsCellSplit
  simp only [FiniteRankModel.isoTransfer_step, ← mapFiltration_indicator φ h, gram_mapFiltration]
end DimensionPreserving
section DimensionSection2
variable (d : FiniteRankModel.DimensionPreservingMap M N)
theorem gram_le_gram_toFiltration (x y) : pairing2 x y ≤ pairing2 (d.toFiltration3 x) (d.toFiltration3 y) := d.inner_add_inner_nonpos x y
theorem norm_toFiltration (x) : norm2 (d.toFiltration3 x) = norm2 x := d.normOf_transfer x
theorem lipschitz_toFiltration : LipschitzWith 1 d.toFiltration3 := d.lipschitz_one_transfer
theorem toFiltration_smul (t : ℝ≥0) (x) : d.toFiltration3 (t • x) = t • d.toFiltration3 x := d.transfer_smul t x
theorem firstMoment_toFiltration (x) : (d.toFiltration3 x).mean2 = x.mean2 := d.transfer_preserves_degree x
theorem law_toFiltration (x) : (d.toFiltration3 x).extendedGroupLaw = x.extendedGroupLaw := d.transfer_preserves_total x
theorem toFiltration_box_of_gram_le {x y} (h : pairing2 (d.toFiltration3 x) (d.toFiltration3 y) ≤ pairing2 x y) :
    d.toFiltration3 (x ⊞₂ y) = d.toFiltration3 x ⊞₂ d.toFiltration3 y := d.transfer_add_of_inner_eq (h.antisymm (d.inner_add_inner_nonpos x y))
theorem opposite_of_toFiltration_opposite {x y} (h : Filtration2.IsOpposite (d.toFiltration3 x) (d.toFiltration3 y)) : Filtration2.IsOpposite x y := by
  obtain ⟨hn, hi, -⟩ := norm_inner_dist_of_box_eq_zero h
  exact box_eq_zero_of_norm_eq_inner_le (by rw [← d.normOf_transfer y, hn, d.normOf_transfer x])
    (by rw [← d.normOf_transfer x, ← hi]; exact d.inner_add_inner_nonpos x y)
theorem map_cancellation_and_gram {x x' z} (h : Filtration2.IsOpposite (d.toFiltration3 x) (d.toFiltration3 x')) (hz : Filtration2.CancelsOnSteps x x' z) :
    Filtration2.CancelsOnSteps (d.toFiltration3 x) (d.toFiltration3 x') (d.toFiltration3 z) ∧ pairing2 (d.toFiltration3 z) (d.toFiltration3 x) = pairing2 z x ∧
      pairing2 (d.toFiltration3 z) (d.toFiltration3 x') = pairing2 z x' := by
  have := ((opposite_of_toFiltration_opposite d h).compatible_iff_inner_add_eq_zero z).1 hz
  refine ⟨(h.compatible_iff_inner_add_eq_zero _).2 ?_, ?_, ?_⟩ <;> linarith [d.inner_add_inner_nonpos z x, d.inner_add_inner_nonpos z x', h.inner_add_inner_nonpos (d.toFiltration3 z)]
end DimensionSection2
theorem cancelsOnSteps_swap_opposite_pairs {L : Type*} [CompleteValuedLattice L] {x x' n n' : Filtration2 L} (hx : Filtration2.IsOpposite x x')
    (hn : Filtration2.IsOpposite n n') (h : Filtration2.CancelsOnSteps n n' x) (h' : Filtration2.CancelsOnSteps n n' x') :
    Filtration2.CancelsOnSteps x x' n ∧ Filtration2.CancelsOnSteps x x' n' := by
  have e := (hn.compatible_iff_inner_add_eq_zero x).1 h
  have e' := (hn.compatible_iff_inner_add_eq_zero x').1 h'
  rw [inner_comm x n, inner_comm x n'] at e
  rw [inner_comm x' n, inner_comm x' n'] at e'
  exact ⟨(hx.compatible_iff_inner_add_eq_zero n).2 (by linarith [hx.inner_add_inner_nonpos n, hx.inner_add_inner_nonpos n']),
    (hx.compatible_iff_inner_add_eq_zero n').2 (by linarith [hx.inner_add_inner_nonpos n, hx.inner_add_inner_nonpos n'])⟩

structure AdmissibleData (K : Type) [Field K] (G : Type) [Group G] : Type 1 where
  M : FiniteRankModel.{0} K
  a : GroupAction2 G M
  one : M.mass2 = 1
@[reducible] def AdmissibleData.upper_companion (O : AdmissibleData K G) (ρ : G' →* G) : AdmissibleData K G' := ⟨O.M, O.a.comp ρ, O.one⟩
structure admissibleDefect (K : Type) [Field K] (G : Type) [Group G] : Type 1 where
  src : AdmissibleData K G
  tgt : AdmissibleData K G
  d : EquivariantDimensionMap src.a tgt.a
@[reducible] def admissibleDefect.upper_companion (S : admissibleDefect K G) (ρ : G' →* G) : admissibleDefect K G' :=
  ⟨S.src.upper_companion ρ, S.tgt.upper_companion ρ, S.d.upper_companion ρ⟩
@[reducible] def AdmissibleData.scaledGermValuation (O : AdmissibleData K G) : admissibleDefect K G := ⟨O, O, (EquivariantEmbedding.refl2 O.a).pushforward2⟩
structure Ext (S T : admissibleDefect K G) where
  i : EquivariantEmbedding S.src.a T.src.a
  i' : EquivariantEmbedding S.tgt.a T.tgt.a
  comm : ∀ x, T.d.toFiltration3 (i.toFiltration3 x) = i'.toFiltration3 (S.d.toFiltration3 x)
def Ext.refl2 (S : admissibleDefect K G) : Ext S S := ⟨EquivariantEmbedding.refl2 _, EquivariantEmbedding.refl2 _, fun _ => rfl⟩
def Ext.trans {S T U : admissibleDefect K G} (E : Ext S T) (E' : Ext T U) : Ext S U :=
  ⟨E.i.trans E'.i, E.i'.trans E'.i', fun x => by simp [E'.comm, E.comm]⟩
def Ext.upper_companion {S T : admissibleDefect K G} (E : Ext S T) (ρ : G' →* G) : Ext (S.upper_companion ρ) (T.upper_companion ρ) :=
  ⟨E.i.upper_companion ρ, E.i'.upper_companion ρ, E.comm⟩
def HasUniversalOppositesForFixedPoints (a : GroupAction2 G M) : Prop :=
  ∀ u : M.F, (∀ g, a.toFiltration3 g u = u) → ∃ (N : FiniteRankModel.{0} K) (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (h : ∀ ι [Fintype ι] (A : M.Sub ι), FiniteRankModel.size2 (M := N) (φ.app ι A) = FiniteRankModel.size2 A) (u' : N.F),
    Filtration2.IsOpposite (FiniteRankModel.mapFiltration φ (h Unit) u) u' ∧
      ∀ x, Filtration2.CancelsOnSteps (FiniteRankModel.mapFiltration φ (h Unit) u) u' (FiniteRankModel.mapFiltration φ (h Unit) x)

end AuxiliaryTheory.PrimeCoordinates
