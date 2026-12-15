/- Reading edition
Shows that group actions preserve filtration operations, that compatible pair systems give
orthogonal and box-interchanging families, and that compatibility and Gram vanishing
persist under convergent limits.
-/

module

public import P.PrimeCoordinates.E.EquivariantFiltrationPairGeometry
public import P.PrimeCoordinates.C.CoordinateFormsAndProjectiveReflection
import P.Auxiliary.O.OrthogonalBoxCommutation
import P.Filtrations.O.OppositePairBoxCompatibility
import P.Auxiliary.O.OppositeFiltrationsAndCellSplits

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.PairCompatibility
open MetricCone EquivariantFiltrationPair
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteRankModel.{0} K}
variable {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N} {X Y : EquivariantFiltrationPair a}

theorem transfer_smul {G : Type} [Group G] (a : GroupAction2 G M) (g : G) (t : ℝ≥0) (x : M.F) :
    a.toFiltration3 g (t • x) = t • a.toFiltration3 g x := isoTransfer_smul _ _ t x

theorem transfer_add_of_inner_eq {G : Type} [Group G] (a : GroupAction2 G M) (g : G) (x y : M.F) :
    a.toFiltration3 g (x ⊞₂ y) = a.toFiltration3 g x ⊞₂ a.toFiltration3 g y := isoTransfer_add _ _ x y

theorem continuous_toFiltration {G : Type} [Group G] (a : GroupAction2 G M) (g : G) : Continuous (a.toFiltration3 g) :=
  (isometry_mapFiltration _ _).continuous

theorem exists_filtration_ultralimit {v : CoordSpace p} {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) (h : φ v ≠ 0) :
    ∃ g : finitaryGL p, ∀ X : EquivariantFiltrationPair a, X.F v = a.toFiltration3 g (X.f 0) ∧ X.H φ = a.toFiltration3 g (X.h 0) := by
  obtain ⟨g, hWitness, hg⟩ := exists_grading_with_upperTails hφ h
  refine ⟨g, fun X => ⟨?_, ?_⟩⟩
  · rw [← hWitness]; exact (X.F_equivariant2 g _ (e_ne_zero2 0)).symm
  · rw [← X.H_smul_weight _ φ (inv_ne_zero h), ← hg]; exact (X.H_equivariant g _ (admissible_coordForm 0)).symm

theorem coordForm_e_ne_zero (i : ℕ) : coordForm2 p i (e p i) ≠ 0 := by simp

theorem isOpposite_f_h (X : EquivariantFiltrationPair a) (i : ℕ) : Filtration2.IsOpposite (X.f i) (X.h i) :=
  X.filtration_compatible (admissible_coordForm i) (coordForm_e_ne_zero i)

theorem cancelsOnSteps_correction (h : Compatible3 X Y) (i j : ℕ) : Y.cancelsAt i (X.f j) :=
  h.cancelsOnSteps_F (admissible_coordForm i) (coordForm_e_ne_zero i) (e_ne_zero2 j) ((eq_or_ne i j).elim
    (fun e => .inr ⟨1, by rw [e, one_smul]⟩) fun hij => .inl (by simp [hij]))

theorem cancelsAt_h_of_compatible (h : Compatible3 X Y) (i j : ℕ) : Y.cancelsAt i (X.h j) :=
  h.cancelsOnSteps_H (admissible_coordForm i) (coordForm_e_ne_zero i) (admissible_coordForm j) ((eq_or_ne i j).elim
    (fun e => .inr ⟨1, by rw [e, one_smul]⟩) fun hij => .inl (by simp [hij.symm]))

theorem gram_f_h_eq_zero_of_ne (h : Compatible3 X Y) {i j : ℕ} (hij : i ≠ j) : pairing2 (X.f i) (Y.h j) = 0 := by
  rw [h.gram_F_H_of_ne_zero (admissible_coordForm j) (e_ne_zero2 i)]; simp [hij.symm]

theorem gram_h_f_eq_zero_of_ne (h : Compatible3 X Y) {i j : ℕ} (hij : i ≠ j) : pairing2 (X.h i) (Y.f j) = 0 := by
  rw [inner_comm, h.symm.gram_F_H_of_ne_zero (admissible_coordForm i) (e_ne_zero2 j)]; simp [hij]

theorem gram_f_f_eq_zero_of_ne (h : Compatible3 X Y) {i j : ℕ} (hij : i ≠ j) : pairing2 (X.f i) (Y.f j) = 0 :=
  h.gram_F_F_of_linearIndependent <| LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa [hij] using congrArg (coordForm2 p i) hst,
      by simpa [hij.symm] using congrArg (coordForm2 p j) hst⟩

theorem gram_h_h_eq_zero_of_ne (h : Compatible3 X Y) {i j : ℕ} (hij : i ≠ j) : pairing2 (X.h i) (Y.h j) = 0 :=
  h.gram_H_H_of_linearIndependent (admissible_coordForm i) (admissible_coordForm j) <| LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa [hij.symm] using LinearMap.congr_fun hst (e p i),
      by simpa [hij] using LinearMap.congr_fun hst (e p j)⟩

section Two
variable {L : Type*} [CompleteValuedLattice L] {n n' m m' x y : Filtration2 L} (hn : Filtration2.IsOpposite n n') (hm : Filtration2.IsOpposite m m')
  (combinedGeneratorSystem : Filtration2.CancelsOnSteps m m' n) (hxPolar : Filtration2.CancelsOnSteps n n' x) (ny : Filtration2.CancelsOnSteps n n' y) (hMax2 : Filtration2.CancelsOnSteps m m' x)
  (my : Filtration2.CancelsOnSteps m m' y)
include hn hm combinedGeneratorSystem hxPolar ny hMax2 my
theorem box_box_comm4 : (n ⊞₂ m) ⊞₂ (x ⊞₂ y) = (n ⊞₂ x) ⊞₂ (m ⊞₂ y) := by
  rw [box_comm (n ⊞₂ m), box_comm n x, box_comm m y]
  exact (Orthogonal2.box_box_comm2 hn hm (hn.admissible_of_choice hxPolar) (hn.admissible_of_choice ny) (hm.admissible_of_choice hMax2) (hm.admissible_of_choice my) (hm.admissible_of_choice combinedGeneratorSystem)).symm

theorem gram_box_box_eq_zero (h₁ : pairing2 n x = 0) (h₂ : pairing2 n y = 0) (h₃ : pairing2 m x = 0)
    (h₄ : pairing2 m y = 0) : pairing2 (n ⊞₂ m) (x ⊞₂ y) = 0 := by
  rw [inner_comm, hm.inner_box_left_of_compatible combinedGeneratorSystem (hm.compatible_box hMax2 my), inner_comm _ n, inner_comm _ m,
    hn.inner_box_of_compatible hxPolar ny, hm.inner_box_of_compatible hMax2 my, h₁, h₂, h₃, h₄, add_zero, add_zero]
end Two

theorem box_interchange_F_F (h : Compatible3 X Y) {u v : CoordSpace p} {φ : CoordDual p} (hφ : IsAdmissibleForm p φ)
    (hu : φ u ≠ 0) (hWitness : v ≠ 0) (h₀ : φ v = 0) :
    (X.F u ⊞₂ Y.F u) ⊞₂ (X.F v ⊞₂ Y.F v) = (X.F u ⊞₂ X.F v) ⊞₂ (Y.F u ⊞₂ Y.F v) := by
  have k := fun {Z W : EquivariantFiltrationPair a} (c : Compatible3 Z W) => c.cancelsOnSteps_F hφ hu hWitness (.inl h₀)
  exact box_box_comm4 (X.filtration_compatible hφ hu) (Y.filtration_compatible hφ hu) (h.cancelsOnSteps_F hφ hu (fun e => hu (by simp [e]))
    (.inr ⟨1, (one_smul _ _).symm⟩)) (k X.compatible_refl) (k h.symm) (k h) (k Y.compatible_refl)

theorem box_interchange_H_H (h : Compatible3 X Y) {u : CoordSpace p} {φ ψ : CoordDual p} (hφ : IsAdmissibleForm p φ)
    (hu : φ u ≠ 0) (hψ : IsAdmissibleForm p ψ) (h₀ : ψ u = 0) :
    (X.H φ ⊞₂ Y.H φ) ⊞₂ (X.H ψ ⊞₂ Y.H ψ) = (X.H φ ⊞₂ X.H ψ) ⊞₂ (Y.H φ ⊞₂ Y.H ψ) := by
  have k := fun {Z W : EquivariantFiltrationPair a} (c : Compatible3 Z W) => (c.cancelsOnSteps_H hφ hu hψ (.inl h₀)).symm
  exact box_box_comm4 (X.filtration_compatible hφ hu).symm (Y.filtration_compatible hφ hu).symm (h.cancelsOnSteps_H hφ hu hφ
    (.inr ⟨1, (one_smul _ _).symm⟩)).symm (k X.compatible_refl) (k h.symm) (k h) (k Y.compatible_refl)

theorem box_interchange_F_H (h : Compatible3 X Y) {u : CoordSpace p} {ψ : CoordDual p} (hu : u ≠ 0)
    (hψ : IsAdmissibleForm p ψ) (h₀ : ψ u = 0) :
    (X.F u ⊞₂ Y.F u) ⊞₂ (X.H ψ ⊞₂ Y.H ψ) = (X.F u ⊞₂ X.H ψ) ⊞₂ (Y.F u ⊞₂ Y.H ψ) := by
  obtain ⟨i, hi⟩ := exists_coordForm_ne_zero hu
  have hφ := admissible_coordForm (p := p) i
  have k := fun {Z W : EquivariantFiltrationPair a} (c : Compatible3 Z W) => c.cancelsOnSteps_H hφ hi hψ (.inl h₀)
  exact box_box_comm4 (X.filtration_compatible hφ hi) (Y.filtration_compatible hφ hi) (h.cancelsOnSteps_F hφ hi hu
    (.inr ⟨1, (one_smul _ _).symm⟩)) (k X.compatible_refl) (k h.symm) (k h) (k Y.compatible_refl)

theorem dist_h_eq_dist_f_of_compatible (h : Compatible3 X Y) : dist (X.h 0) (Y.h 0) = dist (X.f 0) (Y.f 0) :=
  X.of_equiv2.dist_eq2 Y.of_equiv2 h.2.1 h.symm.1

section DimensionPreservingMap
variable (d : EquivariantDimensionMap a b) (hX : Filtration2.IsOpposite (d.toFiltration3 (X.f 0)) (d.toFiltration3 (X.h 0)))
include hX
theorem isOpposite_map_F_H {v : CoordSpace p} {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) (h : φ v ≠ 0) :
    Filtration2.IsOpposite (d.toFiltration3 (X.F v)) (d.toFiltration3 (X.H φ)) := by
  obtain ⟨g, hg⟩ := exists_filtration_ultralimit (a := a) hφ h
  rw [(hg X).1, (hg X).2, d.toFiltration_equivariant, d.toFiltration_equivariant]
  exact (isoTransfer_equiv _ _).2 hX

theorem map_box_F_of_cancels {v : CoordSpace p} {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) (h : φ v ≠ 0) {z : M.F}
    (hz : Filtration2.CancelsOnSteps (X.F v) (X.H φ) z) : d.toFiltration3 (z ⊞₂ X.F v) = d.toFiltration3 z ⊞₂ d.toFiltration3 (X.F v) :=
  toFiltration_box_of_gram_le d.toDimensionPreservingMap (map_cancellation_and_gram d.toDimensionPreservingMap (isOpposite_map_F_H d hX hφ h) hz).2.1.le

theorem map_box_H_of_cancels {v : CoordSpace p} {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) (h : φ v ≠ 0) {z : M.F}
    (hz : Filtration2.CancelsOnSteps (X.F v) (X.H φ) z) : d.toFiltration3 (z ⊞₂ X.H φ) = d.toFiltration3 z ⊞₂ d.toFiltration3 (X.H φ) :=
  toFiltration_box_of_gram_le d.toDimensionPreservingMap (map_cancellation_and_gram d.toDimensionPreservingMap (isOpposite_map_F_H d hX hφ h).symm hz.symm).2.1.le
end DimensionPreservingMap

section HasTaggedMatrixLimit
variable {S : ℕ → EquivariantFiltrationPair a}
theorem tendsto_F_of_tendsto_f_zero {x : M.F} (h : Tendsto (fun n => (S n).f 0) atTop (𝓝 x)) {v : CoordSpace p}
    (hWitness : v ≠ 0) :
    ∃ y, Tendsto (fun n => (S n).F v) atTop (𝓝 y) ∧ ∀ X : EquivariantFiltrationPair a, X.f 0 = x → X.F v = y := by
  obtain ⟨g, hg⟩ := exists_filtration_ultralimit (a := a) (admissible_coordForm _) (exists_coordForm_ne_zero hWitness).choose_spec
  exact ⟨a.toFiltration3 g x, (((continuous_toFiltration a g).tendsto x).comp h).congr fun n => (hg (S n)).1.symm,
    fun X hX => by rw [(hg X).1, hX]⟩

theorem tendsto_H_of_tendsto_h_zero {x : M.F} (h : Tendsto (fun n => (S n).h 0) atTop (𝓝 x)) {φ : CoordDual p}
    (hφ : IsAdmissibleForm p φ) :
    ∃ y, Tendsto (fun n => (S n).H φ) atTop (𝓝 y) ∧ ∀ X : EquivariantFiltrationPair a, X.h 0 = x → X.H φ = y := by
  obtain ⟨g, hg⟩ := exists_filtration_ultralimit (a := a) hφ (exists_eval_ne_zero_of_admissible2 hφ).choose_spec
  exact ⟨a.toFiltration3 g x, (((continuous_toFiltration a g).tendsto x).comp h).congr fun n => (hg (S n)).2.symm,
    fun X hX => by rw [(hg X).2, hX]⟩

theorem compatible_of_tendsto (hf : Tendsto (fun n => (S n).f 0) atTop (𝓝 (X.f 0)))
    (hh : Tendsto (fun n => (S n).h 0) atTop (𝓝 (X.h 0))) (h : ∀ n, Compatible3 (S n) Y) :
    Compatible3 X Y := by
  have closed : IsClosed {z | Y.cancelsAt 0 z} := by
    simp only [cancelsAt, Y.of_equiv2.compatible_iff_params_ok]; exact isClosed_compatible _ _
  obtain ⟨y, hy, hX⟩ := tendsto_F_of_tendsto_f_zero hf (e_ne_zero2 1)
  obtain ⟨y', hy', hX'⟩ := tendsto_H_of_tendsto_h_zero hh (admissible_coordForm 1)
  have k₃ := closed.mem_of_tendsto hy (.of_forall fun n => (h n).2.2.1)
  have k₄ := closed.mem_of_tendsto hy' (.of_forall fun n => (h n).2.2.2)
  rw [← hX X rfl] at k₃; rw [← hX' X rfl] at k₄
  exact ⟨closed.mem_of_tendsto hf (.of_forall fun n => (h n).1),
    closed.mem_of_tendsto hh (.of_forall fun n => (h n).2.1), k₃, k₄⟩
end HasTaggedMatrixLimit
section Cont
variable {E : Type*} [MetricSpace E] [MetricCone E] {x y : ℕ → E} {x' y' : E}
theorem tendsto_scaled_inner (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => pairing2 (x n) (y n)) atTop (𝓝 (pairing2 x' y')) := by
  have hc : Continuous fun q : E × E => pairing2 q.1 q.2 := by unfold pairing2 norm2; fun_prop
  exact ((hc.tendsto (x', y')).comp (hx.prodMk_nhds hy) :)

theorem gram_eq_zero_of_tendsto (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y'))
    (h : ∀ n, pairing2 (x n) (y n) = 0) : pairing2 x' y' = 0 :=
  tendsto_nhds_unique (tendsto_scaled_inner hx hy) (by simp only [h]; exact tendsto_const_nhds)

theorem tendsto_translated_box_error_zero [CompleteCATZeroSpace E] (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (x' ⊞₂ y')) :=
  ((continuous_box.tendsto (x', y')).comp (hx.prodMk_nhds hy) :)
end Cont

end AuxiliaryTheory.PrimeCoordinates.PairCompatibility
