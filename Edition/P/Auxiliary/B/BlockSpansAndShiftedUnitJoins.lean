/- Reading edition
Proves matrix span and block substitution identities, then uses volume comparisons and
joins with shifted units to characterize membership in the measured sublattice.
-/

module

public import P.AdditionalResults.S.SingleModuleReexportI
public import P.Auxiliary.M.MeasuredSubmodulePowersAndRelativeBounds

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace SubmoduleModel.Sub
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem mapVector_const_eq_map_smul_one (q : R) (U : M.Sub Unit) : U.mapVector (fun _ : Unit => q) = U.map (q • (1 : Matrix Unit Unit R)) := by
  rw [mapVector]
  congr 1
  ext
  simp
theorem mapVector_one (U : M.Sub Unit) : U.mapVector (fun _ : Unit => 1) = U := by rw [mapVector_const_eq_map_smul_one, one_smul, map_one2]
theorem span_bool_eq_sup (v : Matrix ρ Bool R) (U : Bool → M.Sub Unit) :
    span_bounded_elements_eq_top v U = (U false).mapVector (fun j => v j false) ⊔ (U true).mapVector fun j => v j true := by
  simp [span_bounded_elements_eq_top, sup_comm]
theorem span_one_unit (U : M.Sub Unit) : span_bounded_elements_eq_top (1 : Matrix Unit Unit R) (fun _ => U) = U := by
  simpa [span_bounded_elements_eq_top] using mapVector_one U
theorem columnSpan_fromCols (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    span_bounded_elements_eq_top (fromCols v v') (Sum.elim U U') = span_bounded_elements_eq_top v U ⊔ span_bounded_elements_eq_top v' U' := by
  simp only [span_bounded_elements_eq_top, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl
theorem span_one_eq_pow [DecidableEq ρ] (U : M.Sub Unit) : span_bounded_elements_eq_top (1 : Matrix ρ ρ R) (fun _ => U) = U.pow ρ := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) fun x hx => ?_
  · exact (map_mono2 _ (pow_unit U).ge).trans (map_pow_le _ U)
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ => ?_
    refine (Finset.le_sup (f := fun i => mapVector (fun j => (1 : Matrix ρ ρ R) j i) U) (Finset.mem_univ i) :) ?_
    refine mem_vectorImage.2 ⟨x i, mem_step_iff_fixed.1 hx i, funext fun j => ?_⟩
    simp [one_apply, Pi.single_apply]
end SubmoduleModel.Sub

theorem BlockExpr.exists_eval_of_generator_substitution {R : Type} [CommRing R] {A B : Type} {M : SubmoduleModel.{u} R} {U : A → M.Sub Unit}
    {V : B → M.Sub Unit} (h : ∀ a, ∃ e : BlockExpr R B Unit, e.eval V = U a) {ι : Type} [Fintype ι] (e : BlockExpr R A ι) :
    ∃ e' : BlockExpr R B ι, e'.eval V = e.eval U := by
  induction e with
  | gen a => exact h a
  | blockSum _ _ ih ih' =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := ih'
    exact ⟨a.blockSum b, by simp only [BlockExpr.eval, ha, hb]⟩
  | map t ht _ ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨a.map t ht, by simp only [BlockExpr.eval, ha]⟩
  | infComap t _ _ ih ih' =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := ih'
    exact ⟨a.infComap t b, by simp only [BlockExpr.eval, ha, hb]⟩

theorem BlockExpr.exists_bounded_sup {R : Type} [CommRing R] {A : Type} {M : SubmoduleModel.{u} R} (U : A → M.Sub Unit) (a b : A) :
    ∃ e : BlockExpr R A Unit, e.eval U = U a ⊔ U b := by
  refine ⟨((BlockExpr.gen a).blockSum (.gen b)).map (fromCols 1 1) ⟨fromRows 1 0, fun _ _ => ?_⟩, ?_⟩
  · simp [fromCols_mul_fromRows]
  · simp only [BlockExpr.eval, SubmoduleModel.Sub.map_blockSum_fromCols, SubmoduleModel.Sub.map_one2]

namespace Closed2
variable {T : Closed2} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem rel_ne_top_of_mem_lattice (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) : T.rel S S' ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin S hS).1, (T.fin S' hS').2⟩) (T.rel_triangle S _ S')

theorem rel_toReal (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    (T.rel S S').toReal = T.toMeasuredLattice.volume3 (S ⊔ S') - T.toMeasuredLattice.volume3 S' := by
  rw [← stepIndex_eq_volume_sub ((T.L ι).sup_mem hS hS') hS', stepIndex, T.rel_sup_left, T.rel_eq_zero_of_le le_sup_right]
  simp

theorem eq_of_le_of_volume_ge (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S ≤ S')
    (h : T.toMeasuredLattice.volume3 S' ≤ T.toMeasuredLattice.volume3 S) : S = S' := by
  by_contra hNonzero
  exact (T.toMeasuredLattice.strictMono_volume ι (show (⟨S, hS⟩ : T.L ι) < ⟨S', hS'⟩ from le.lt_of_ne hNonzero)).not_ge h

theorem joinShiftedUnit_mem_lattice (φ : ℝ) (hS : S ∈ T.C ι) : T.joinShiftedUnit φ S ∈ T.L ι := T.supShiftedOriginMem φ S hS
theorem joinShiftedUnit_mem_closed (φ : ℝ) (hS : S ∈ T.C ι) : T.joinShiftedUnit φ S ∈ T.C ι := T.closure3 ι (joinShiftedUnit_mem_lattice φ hS)
theorem height_le_append_identity (φ : ℝ) (S : T.Sub ι) : S ≤ T.joinShiftedUnit φ S := le_sup_left
theorem joinShiftedUnit_antitone {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.joinShiftedUnit φ' S ≤ T.joinShiftedUnit φ S :=
  sup_le_sup_left (shift_antitone h base_pow_mem_closed) S

theorem mem_lattice_of_join_volume_lower (hS : S ∈ T.C ι) {c : ℝ} (h : ∀ φ, c ≤ T.toMeasuredLattice.volume3 (T.joinShiftedUnit φ S)) : S ∈ T.L ι := by
  rw [mem_lattice_iff_rel_ne_top hS, T.rel_span_sup_level_pow _ base_pow_mem_closed S hS]
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (T.toMeasuredLattice.volume3 (T.joinShiftedUnit 0 S) - c)) ENNReal.ofReal_ne_top
    (iSup_le fun φ => ?_)
  have le : T.joinShiftedUnit φ S ≤ T.joinShiftedUnit 0 S := joinShiftedUnit_antitone φ.cast_nonneg S
  have e : T.o.pow ι ⊔ S ⊔ T.scale2 φ (T.o.pow ι) ≤ T.joinShiftedUnit 0 S :=
    sup_le (sup_le (le_sup_of_le_right (shift_zero base_pow_mem_closed).ge) le_sup_left) (le_sup_right.trans le)
  refine (T.rel_mono_left e _).trans ?_
  have h₀ := joinShiftedUnit_mem_lattice 0 hS
  have h₁ := joinShiftedUnit_mem_lattice φ hS
  refine (ENNReal.le_ofReal_iff_toReal_le (rel_ne_top_of_mem_lattice h₀ h₁) (sub_nonneg.2 (h 0))).2 ?_
  refine (rel_toReal h₀ h₁).trans_le ?_
  rw [sup_eq_left.2 le]
  linarith [h φ]
end Closed2

end AuxiliaryTheory
