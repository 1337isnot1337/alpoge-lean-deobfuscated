/- Reading edition
Define equivariant dimension maps and embeddings. Dimension maps are 1-Lipschitz
on filtrations, cannot decrease pairings and reflect opposition. Embeddings give
isometries. State the extension property for opposites of fixed points.
-/

module

public import P.AdditionalResults.L.LibraryRootAggregator
import P.Auxiliary.D.DimensionPreservingMapsAndGenerators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K]
structure GroupAction2 (G : Type) [Group G] (M : FiniteRankModel.{0} K) extends SubmoduleModel.GroupAction2 G M.toSubmoduleModel where
  size2 : ∀ g ι [Fintype ι] (S : M.Sub ι), FiniteRankModel.relativeDimension (M := M) ((hom g).app ι S) = FiniteRankModel.relativeDimension S
variable {G G' : Type} [Group G] [Group G'] {M N P : FiniteRankModel.{0} K}
def GroupAction2.toFiltration3 (a : GroupAction2 G M) (g : G) (x : M.F) : M.F := FiniteRankModel.mapFiltration (a.hom g) (a.size2 g Unit) x
def GroupAction2.comp (a : GroupAction2 G M) (ρ : G' →* G) : GroupAction2 G' M where
  hom g := a.hom (ρ g)
  one ι _ A := by rw [map_one, a.one]
  mul g h ι _ A := by rw [map_mul, a.mul]
  size2 g := a.size2 (ρ g)
@[simp] theorem GroupAction2.induced_comp (a : GroupAction2 G M) (ρ : G' →* G) (g x) : (a.comp ρ).toFiltration3 g x = a.toFiltration3 (ρ g) x := rfl

structure EquivariantDimensionMap (a : GroupAction2 G M) (b : GroupAction2 G N) extends FiniteRankModel.DimensionPreservingMap M N where
  hEquivariant : ∀ g ι [Fintype ι] (S : M.Sub ι), inducedMap ι ((a.hom g).app ι S) = (b.hom g).app ι (inducedMap ι S)
structure EquivariantEmbedding (a : GroupAction2 G M) (b : GroupAction2 G N) where
  hom : M.toSubmoduleModel.Hom N.toSubmoduleModel
  size2 : ∀ ι [Fintype ι] (S : M.Sub ι), FiniteRankModel.relativeDimension (M := N) (hom.app ι S) = FiniteRankModel.relativeDimension S
  hEquivariant : ∀ g ι [Fintype ι] (S : M.Sub ι), hom.app ι ((a.hom g).app ι S) = (b.hom g).app ι (hom.app ι S)
variable {a : GroupAction2 G M} {b : GroupAction2 G N} {c : GroupAction2 G P}
def EquivariantDimensionMap.toFiltration3 (d : EquivariantDimensionMap a b) (x : M.F) : N.F := d.toDimensionPreservingMap.toFiltration3 x
def EquivariantEmbedding.toFiltration3 (i : EquivariantEmbedding a b) (x : M.F) : N.F := FiniteRankModel.mapFiltration i.hom (i.size2 Unit) x
theorem map_blockSum (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel) {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ) :
    φ.app (ι ⊕ κ) (A.blockSum B) = (φ.app ι A).blockSum (φ.app κ B) := φ.app_prod A B
def EquivariantEmbedding.pushforward2 (i : EquivariantEmbedding a b) : EquivariantDimensionMap a b where
  inducedMap ι _ := ⟨i.hom.app ι, OrderHomClass.mono (i.hom.app ι)⟩
  rank_split_eq := i.size2
  split_top ι _ := (i.hom.app ι).map_top'
  map_le t A := (i.hom.mapComm t A).ge
  le_comap t B := (i.hom.comapComm t B).le
  split_sum A B := map_blockSum i.hom A B
  hEquivariant := i.hEquivariant
@[simp] theorem EquivariantEmbedding.toFiltration_pushforward (i : EquivariantEmbedding a b) (x) : i.pushforward2.toFiltration3 x = i.toFiltration3 x := rfl
def EquivariantDimensionMap.trans (d : EquivariantDimensionMap a b) (d' : EquivariantDimensionMap b c) : EquivariantDimensionMap a c where
  inducedMap ι _ := (d'.inducedMap ι).comp (d.inducedMap ι)
  rank_split_eq ι _ A := (d'.rank_split_eq ι _).trans (d.rank_split_eq ι A)
  split_top ι _ := by simp [d.split_top, d'.split_top]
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
@[simp] theorem EquivariantEmbedding.toFiltration_trans (i : EquivariantEmbedding a b) (i' : EquivariantEmbedding b c) (x) : (i.trans i').toFiltration3 x = i'.toFiltration3 (i.toFiltration3 x) := rfl
def EquivariantEmbedding.refl2 (a : GroupAction2 G M) : EquivariantEmbedding a a where
  hom := { app ι _ := BoundedLatticeHom.id _, mapComm _ _ := rfl, comapComm _ _ := rfl }
  size2 _ _ _ := rfl
  hEquivariant _ _ _ _ := rfl
@[simp] theorem EquivariantEmbedding.toFiltration_refl (x) : (EquivariantEmbedding.refl2 a).toFiltration3 x = x := rfl
def EquivariantDimensionMap.restrictAction (d : EquivariantDimensionMap a b) (ρ : G' →* G) : EquivariantDimensionMap (a.comp ρ) (b.comp ρ) :=
  { d.toDimensionPreservingMap with hEquivariant := fun g => d.hEquivariant (ρ g) }
def EquivariantEmbedding.restrictAction (i : EquivariantEmbedding a b) (ρ : G' →* G) : EquivariantEmbedding (a.comp ρ) (b.comp ρ) :=
  { hom := i.hom, size2 := i.size2, hEquivariant := fun g => i.hEquivariant (ρ g) }
@[simp] theorem EquivariantDimensionMap.toFiltration_restrict (d : EquivariantDimensionMap a b) (ρ : G' →* G) (x) : (d.restrictAction ρ).toFiltration3 x = d.toFiltration3 x := rfl
@[simp] theorem EquivariantEmbedding.toFiltration_restrict (i : EquivariantEmbedding a b) (ρ : G' →* G) (x) : (i.restrictAction ρ).toFiltration3 x = i.toFiltration3 x := rfl

theorem GroupAction2.act_one (x : M.F) : a.toFiltration3 1 x = x := Filtration2.ext (funext fun _ => a.one Unit _)
theorem GroupAction2.act_mul (g h) (x : M.F) : a.toFiltration3 (g * h) x = a.toFiltration3 g (a.toFiltration3 h x) :=
  Filtration2.ext (funext fun _ => a.mul g h Unit _)
theorem EquivariantDimensionMap.toFiltration_equivariant (d : EquivariantDimensionMap a b) (g x) : d.toFiltration3 (a.toFiltration3 g x) = b.toFiltration3 g (d.toFiltration3 x) :=
  Filtration2.ext (funext fun _ => d.hEquivariant g Unit _)
theorem EquivariantEmbedding.toFiltration_equivariant (i : EquivariantEmbedding a b) (g x) : i.toFiltration3 (a.toFiltration3 g x) = b.toFiltration3 g (i.toFiltration3 x) :=
  Filtration2.ext (funext fun _ => i.hEquivariant g Unit _)
theorem mass_eq_of_dimensionMap (d : FiniteRankModel.DimensionPreservingMap M N) : N.mass2 = M.mass2 := by
  rw [FiniteRankModel.mass2, FiniteRankModel.mass2, ← d.rank_split_eq Unit ⊤, d.split_top]
section DimensionPreservingMaps
variable (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel) (h : ∀ A : M.Sub Unit, FiniteRankModel.relativeDimension (M := N) (φ.app Unit A) = FiniteRankModel.relativeDimension A)
theorem isometry_mapFiltration : Isometry (FiniteRankModel.mapFiltration φ h) := FiniteRankModel.mapFiltration_isometry φ h
theorem gram_mapFiltration (x y) : pairing2 (FiniteRankModel.mapFiltration φ h x) (FiniteRankModel.mapFiltration φ h y) = pairing2 x y := FiniteRankModel.gram_mapFiltration φ h x y
theorem norm_mapFiltration (x) : norm2 (FiniteRankModel.mapFiltration φ h x) = norm2 x := (Filtration2.inner_le_map_and_norm_map _ _ _ x x).2
theorem isoTransfer_add (x y) : FiniteRankModel.mapFiltration φ h (x ⊞₂ y) = FiniteRankModel.mapFiltration φ h x ⊞₂ FiniteRankModel.mapFiltration φ h y := FiniteRankModel.mapFiltration_add φ h x y
theorem isoTransfer_smul (t : ℝ≥0) (x) : FiniteRankModel.mapFiltration φ h (t • x) = t • FiniteRankModel.mapFiltration φ h x := Filtration2.map_smul2 _ _ _ t x
theorem isoTransfer_zero : FiniteRankModel.mapFiltration φ h 0 = 0 := FiniteRankModel.mapFiltration_zero φ h
theorem firstMoment_mapFiltration (x) : (FiniteRankModel.mapFiltration φ h x).firstMoment = x.firstMoment := FiniteRankModel.firstMoment_mapFiltration φ h x
theorem mapFiltration_indicator (S) : FiniteRankModel.mapFiltration φ h (Filtration2.indicator2 S) = Filtration2.indicator2 (φ.app Unit S) := Filtration2.map_indicator _ _ _ S
theorem isoTransfer_truncate (A x) : FiniteRankModel.mapFiltration φ h (Filtration2.truncate2 A x) = Filtration2.truncate2 A (FiniteRankModel.mapFiltration φ h x) :=
  Filtration2.map_truncate _ _ _ A x
theorem mapFiltration_isOpposite_iff {x y} : Filtration2.IsOpposite (FiniteRankModel.mapFiltration φ h x) (FiniteRankModel.mapFiltration φ h y) ↔ Filtration2.IsOpposite x y := FiniteRankModel.isOpposite_mapFiltration_iff φ h
theorem mapFiltration_cancelsOnSteps_iff {x y z} :
    Filtration2.CancelsOnSteps (FiniteRankModel.mapFiltration φ h x) (FiniteRankModel.mapFiltration φ h y) (FiniteRankModel.mapFiltration φ h z) ↔ Filtration2.CancelsOnSteps x y z := by
  refine forall_congr' fun t => ?_
  rw [Filtration2.IsCellSplit, Filtration2.IsCellSplit, FiniteRankModel.mapFiltration_step, ← mapFiltration_indicator φ h, gram_mapFiltration, gram_mapFiltration]
end DimensionPreservingMaps
section DimensionPreservingMaps2
variable (d : FiniteRankModel.DimensionPreservingMap M N)
theorem gram_le_gram_toFiltration (x y) : pairing2 x y ≤ pairing2 (d.toFiltration3 x) (d.toFiltration3 y) := (Filtration2.inner_le_map_and_norm_map _ _ _ x y).1
theorem norm_toFiltration (x) : norm2 (d.toFiltration3 x) = norm2 x := (Filtration2.inner_le_map_and_norm_map _ _ _ x x).2
theorem lipschitz_toFiltration : LipschitzWith 1 d.toFiltration3 := Filtration2.lipschitz_map _ (d.rank_split_eq Unit) (d.split_top Unit)
theorem toFiltration_smul (t : ℝ≥0) (x) : d.toFiltration3 (t • x) = t • d.toFiltration3 x := Filtration2.map_smul2 _ _ _ t x
theorem firstMoment_toFiltration (x) : (d.toFiltration3 x).firstMoment = x.firstMoment := Filtration2.firstMoment_map2 _ _ _ x
theorem law_toFiltration (x) : (d.toFiltration3 x).marginalMeasure = x.marginalMeasure := Filtration2.distribution_map _ _ _ x
theorem toFiltration_box_of_gram_le {x y} (h : pairing2 (d.toFiltration3 x) (d.toFiltration3 y) ≤ pairing2 x y) : d.toFiltration3 (x ⊞₂ y) = d.toFiltration3 x ⊞₂ d.toFiltration3 y :=
  Filtration2.map_box_of_inner_eq _ _ _ x y (h.antisymm (gram_le_gram_toFiltration d x y))
theorem opposite_of_toFiltration_opposite {x y} (h : Filtration2.IsOpposite (d.toFiltration3 x) (d.toFiltration3 y)) : Filtration2.IsOpposite x y := by
  obtain ⟨hn, hi, -⟩ := norm_inner_dist_of_box_eq_zero h
  rw [norm_toFiltration, norm_toFiltration] at hn
  rw [norm_toFiltration] at hi
  exact box_eq_zero_of_norm_eq_inner_le hn (hi ▸ gram_le_gram_toFiltration d x y)
theorem map_cancellation_and_gram {x x' z} (h : Filtration2.IsOpposite (d.toFiltration3 x) (d.toFiltration3 x')) (hz : Filtration2.CancelsOnSteps x x' z) :
    Filtration2.CancelsOnSteps (d.toFiltration3 x) (d.toFiltration3 x') (d.toFiltration3 z) ∧ pairing2 (d.toFiltration3 z) (d.toFiltration3 x) = pairing2 z x ∧
      pairing2 (d.toFiltration3 z) (d.toFiltration3 x') = pairing2 z x' := by
  have h₀ := ((opposite_of_toFiltration_opposite d h).compatible_iff_inner_add_eq_zero z).1 hz
  have h₁ := h.inner_add_inner_nonpos (d.toFiltration3 z)
  have h₂ := gram_le_gram_toFiltration d z x
  have h₃ := gram_le_gram_toFiltration d z x'
  exact ⟨(h.compatible_iff_inner_add_eq_zero _).2 (by linarith), by linarith, by linarith⟩
end DimensionPreservingMaps2
theorem cancelsOnSteps_swap_opposite_pairs {L : Type*} [CompleteValuedLattice L] {x x' n n' : Filtration2 L} (hx : Filtration2.IsOpposite x x') (hn : Filtration2.IsOpposite n n')
    (h : Filtration2.CancelsOnSteps n n' x) (h' : Filtration2.CancelsOnSteps n n' x') : Filtration2.CancelsOnSteps x x' n ∧ Filtration2.CancelsOnSteps x x' n' := by
  have h₁ := (hn.compatible_iff_inner_add_eq_zero x).1 h
  have h₂ := (hn.compatible_iff_inner_add_eq_zero x').1 h'
  have h₃ := hx.inner_add_inner_nonpos n
  have h₄ := hx.inner_add_inner_nonpos n'
  rw [inner_comm x, inner_comm x] at h₁
  rw [inner_comm x', inner_comm x'] at h₂
  exact ⟨(hx.compatible_iff_inner_add_eq_zero n).2 (by linarith), (hx.compatible_iff_inner_add_eq_zero n').2 (by linarith)⟩

structure AdmissibleData (K : Type) [Field K] (G : Type) [Group G] : Type 1 where
  M : FiniteRankModel.{0} K
  a : GroupAction2 G M
  one : M.mass2 = 1
@[reducible] def AdmissibleData.restrictAction (O : AdmissibleData K G) (ρ : G' →* G) : AdmissibleData K G' := ⟨O.M, O.a.comp ρ, O.one⟩
structure AdmissibleDimensionMap (K : Type) [Field K] (G : Type) [Group G] : Type 1 where
  src : AdmissibleData K G
  tgt : AdmissibleData K G
  d : EquivariantDimensionMap src.a tgt.a
@[reducible] def AdmissibleDimensionMap.restrictAction (S : AdmissibleDimensionMap K G) (ρ : G' →* G) : AdmissibleDimensionMap K G' := ⟨S.src.restrictAction ρ, S.tgt.restrictAction ρ, S.d.restrictAction ρ⟩
@[reducible] def AdmissibleData.identityDefect (O : AdmissibleData K G) : AdmissibleDimensionMap K G := ⟨O, O, (EquivariantEmbedding.refl2 O.a).pushforward2⟩
structure Ext (S T : AdmissibleDimensionMap K G) where
  i : EquivariantEmbedding S.src.a T.src.a
  i' : EquivariantEmbedding S.tgt.a T.tgt.a
  comm : ∀ x, T.d.toFiltration3 (i.toFiltration3 x) = i'.toFiltration3 (S.d.toFiltration3 x)
def Ext.refl2 (S : AdmissibleDimensionMap K G) : Ext S S := ⟨EquivariantEmbedding.refl2 _, EquivariantEmbedding.refl2 _, fun _ => rfl⟩
def Ext.trans {S T U : AdmissibleDimensionMap K G} (E : Ext S T) (E' : Ext T U) : Ext S U :=
  ⟨E.i.trans E'.i, E.i'.trans E'.i', fun x => by simp [E'.comm, E.comm]⟩
def Ext.restrictAction {S T : AdmissibleDimensionMap K G} (E : Ext S T) (ρ : G' →* G) : Ext (S.restrictAction ρ) (T.restrictAction ρ) :=
  ⟨E.i.restrictAction ρ, E.i'.restrictAction ρ, E.comm⟩
def HasUniversalOppositesForFixedPoints (a : GroupAction2 G M) : Prop :=
  ∀ u : M.F, (∀ g, a.toFiltration3 g u = u) → ∃ (N : FiniteRankModel.{0} K) (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (h : ∀ ι [Fintype ι] (A : M.Sub ι), FiniteRankModel.relativeDimension (M := N) (φ.app ι A) = FiniteRankModel.relativeDimension A) (u' : N.F),
    Filtration2.IsOpposite (FiniteRankModel.mapFiltration φ (h Unit) u) u' ∧ ∀ x, Filtration2.CancelsOnSteps (FiniteRankModel.mapFiltration φ (h Unit) u) u' (FiniteRankModel.mapFiltration φ (h Unit) x)

end AuxiliaryTheory.PrimeCoordinates
