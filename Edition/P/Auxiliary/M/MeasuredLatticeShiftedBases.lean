/- Reading edition
Establishes matrix and lattice identities, expresses distance through relative measures,
and proves that negatively shifted bases form an antitone family compatible with powers.
-/

module

public import P.Auxiliary.S.ShiftDataAndRealizations
public import P.Auxiliary.A.AsymptoticOrderFromRelativeBounds
public import P.Auxiliary.M.MeasuredSubmodulePowersAndRelativeBounds

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.TowerCompletion
open SubmoduleModel SubmoduleModel.Sub
universe u
variable {R : Type} [CommRing R] {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

section PP
variable {M : SubmoduleModel.{u} R}

theorem pow_eq_sup_coordinate_maps (U : M.Sub Unit) :
    U.pow ι = Finset.univ.sup fun j : ι => U.map (coordinateMatrix R fun _ : Unit => j).transpose := by
  classical
  refine le_antisymm (le_trans (Finset.le_inf fun j _ x hx => mem_comap_coordinateMatrix.2 (mem_step_iff_fixed.1 hx j))
    (inf_comap_le_of_sum_eq_one _ _ (sum_coordinate_projection_eq_one R ι) fun j =>
      Finset.le_sup (f := fun j : ι => U.map (coordinateMatrix R fun _ : Unit => j).transpose) (Finset.mem_univ j)))
    (Finset.sup_le fun j _ => ?_)
  simpa only [pow_unit] using map_pow_le (coordinateMatrix R fun _ : Unit => j).transpose U

theorem blockSum_eq_sup_map [DecidableEq ι] [DecidableEq κ] (A : M.Sub ι) (B : M.Sub κ) :
    A.blockSum B = A.map (Matrix.fromRows 1 0) ⊔ B.map (Matrix.fromRows 0 1) := by
  rw [← map_blockSum_fromCols, Matrix.fromCols_fromRows_eq_fromBlocks, Matrix.fromBlocks_one, Sub.map_one2]

theorem columnSpan_fromCols (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    span_bounded_elements_eq_top (Matrix.fromCols v v') U = span_bounded_elements_eq_top v (fun i => U (.inl i)) ⊔ span_bounded_elements_eq_top v' fun i => U (.inr i) := by
  classical
  simp only [span_bounded_elements_eq_top, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem columnSpan_sup (v : Matrix ι κ R) (U V : κ → M.Sub Unit) :
    (span_bounded_elements_eq_top v fun i => U i ⊔ V i) = span_bounded_elements_eq_top v U ⊔ span_bounded_elements_eq_top v V := by
  simp only [span_bounded_elements_eq_top, mapVector, Sub.map_sup2]
  exact Finset.sup_sup

theorem mapVector_le_pow (v : ι → R) (U : M.Sub Unit) : U.mapVector v ≤ U.pow ι := by
  have h := map_pow_le (Matrix.of fun i (_ : Unit) => v i) U
  rwa [pow_unit] at h

omit [Fintype ι] in
theorem isRightInvertible_iff_exists_mul_eq_one [DecidableEq ι] {v : Matrix ι κ R} : IsRightInvertible v ↔ ∃ s : Matrix κ ι R, v * s = 1 := by
  refine exists_congr fun s => ?_
  simp only [← Matrix.ext_iff, Matrix.one_apply]
  congr!

theorem isRightInvertible_fromCols_one [DecidableEq ι] (t : Matrix ι κ R) : IsRightInvertible (Matrix.fromCols t (1 : Matrix ι ι R)) :=
  isRightInvertible_iff_exists_mul_eq_one.2 ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩
end PP

variable {N : MeasuredLattice.{u} R}

theorem rel_ne_top (A B : N.L ι) : N.rel A.1 B.1 ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(N.fin _ A.2).1, (N.fin _ B.2).2⟩) (N.rel_triangle _ _ _)

theorem rel_toReal (A B : N.L ι) : (N.rel A.1 B.1).toReal = ValuedLattice.rel A B := by
  let O : N.L ι := ⟨_, N.base_mem_closed ι⟩
  let C := A ⊓ B
  have h₁ : N.rel A.1 C.1 + N.rel C.1 O.1 = N.rel A.1 O.1 + N.rel (A ⊓ O).1 (C ⊓ O).1 := by
    rw [← N.rel_refl C.1, ← N.rel_refl A.1 O.1]
    exact (N.rel_add inf_le_left inf_le_left).symm.trans
      (N.rel_add (inf_le_inf_right _ inf_le_left) inf_le_left)
  have h₂ : N.rel O.1 C.1 = N.rel O.1 A.1 + N.rel (A ⊓ O).1 (C ⊓ O).1 := by
    rw [← N.rel_refl O.1 C.1, ← N.rel_refl O.1 A.1, inf_comm O.1, inf_comm O.1]
    exact N.rel_add (inf_le_inf_right _ inf_le_left) inf_le_right
  have h₁' := congrArg ENNReal.toReal h₁
  have h₂' := congrArg ENNReal.toReal h₂
  rw [ENNReal.toReal_add (rel_ne_top _ _) (rel_ne_top _ _)] at h₁' h₂'
  rw [ENNReal.toReal_add (rel_ne_top _ _) (rel_ne_top _ _)] at h₁'
  rw [← N.rel_refl]
  change (N.rel A.1 C.1).toReal = (N.rel A.1 O.1).toReal - (N.rel O.1 A.1).toReal -
    ((N.rel C.1 O.1).toReal - (N.rel O.1 C.1).toReal)
  linarith

theorem ofReal_dist_eq_add_rel (A B : N.L ι) : ENNReal.ofReal (ValuedLattice.dist2 A B) = N.rel A.1 B.1 + N.rel B.1 A.1 := by
  rw [ValuedLattice.valDist_eq_rel_add_rel, ← rel_toReal, ← rel_toReal, ← ENNReal.toReal_add (rel_ne_top _ _) (rel_ne_top _ _),
    ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨rel_ne_top _ _, rel_ne_top _ _⟩)]

theorem exists_limit_of_cauchy (a : ℕ → N.L ι)
    (h : ∀ ε > (0 : ℝ≥0∞), ∃ k, ∀ m ≥ k, ∀ n ≥ k, N.rel (a m).1 (a n).1 + N.rel (a n).1 (a m).1 < ε) :
    ∃ b : N.L ι, Tendsto (fun n => N.rel (a n).1 b.1 + N.rel b.1 (a n).1) atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := ValuedLattice.exists_limit_of_cauchy a fun ε hε => by
    obtain ⟨k, hk⟩ := h (.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    exact ⟨k, fun m hm n hn => (ENNReal.ofReal_lt_ofReal_iff hε).1 (ofReal_dist_eq_add_rel (a m) (a n) ▸ hk m hm n hn)⟩
  exact ⟨b, by simpa only [ofReal_dist_eq_add_rel, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hb⟩

theorem exists_bounded_inf {a : ℕ → N.toSubmoduleModel.Sub ι} (ha : ∀ n, a n ∈ N.L ι) (anti : Antitone a) (c : N.L ι)
    (hc : ∀ n, c.1 ≤ a n) : ∃ b ∈ N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n => N.rel (a n) b) atTop (𝓝 0) := by
  obtain ⟨b, hb, hb'⟩ := N.complete.down a anti
    (ne_top_of_le_ne_top (rel_ne_top ⟨_, ha 0⟩ c) (iSup_le fun n => N.rel_anti_right _ (hc n)))
  exact ⟨b, N.closed a b ha (by simpa only [hb, add_zero] using hb'), fun n => N.strict (hb n), hb'⟩

theorem shift_zero2 (A : N.L ι) : N.shift 0 ι A = A := ShiftValuedLattice.shift_zero2 A

def shiftedBaseLattice (N : MeasuredLattice.{u} R) (φ : ℝ) (ι : Type) [Fintype ι] : N.L ι := N.shift (-φ) ι ⟨_, N.base_mem_closed ι⟩

@[simp] theorem coe_shiftedBaseLattice (φ : ℝ) : (shiftedBaseLattice N φ ι).1 = N.shiftedBase φ ι := rfl

theorem shiftedBase_mem (φ : ℝ) : N.shiftedBase φ ι ∈ N.L ι := (shiftedBaseLattice N φ ι).2

theorem shiftedBase_zero : N.shiftedBase 0 ι = N.o.pow ι := by rw [MeasuredLattice.shiftedBase, neg_zero, shift_zero2]

theorem shift_shiftedBaseLattice (s φ : ℝ) : N.shift s ι (shiftedBaseLattice N φ ι) = shiftedBaseLattice N (φ - s) ι := by
  rw [shiftedBaseLattice, shiftedBaseLattice, ← N.shift_add, neg_sub, sub_eq_add_neg]

theorem shiftedBase_antitone : Antitone fun φ => N.shiftedBase φ ι := fun φ φ' h => by
  have := (N.shift (-φ') ι).monotone (show (⟨_, N.base_mem_closed ι⟩ : N.L ι) ≤ N.shift (φ' - φ) ι ⟨_, N.base_mem_closed ι⟩ from
    (N.shift_closed (φ' - φ) ι (sub_nonneg.2 h)).1)
  rwa [← N.shift_add, show -φ' + (φ' - φ) = -φ by ring] at this

theorem map_shiftedBase_le (t : Matrix κ ι R) (φ : ℝ) : (N.shiftedBase φ ι).map t ≤ N.shiftedBase φ κ := by
  have h := N.shift_mul (-φ) t ⟨_, N.base_mem_closed ι⟩ ⟨_, N.base_mem_closed κ⟩
  simp only [sup_eq_right.2 (map_pow_le t N.o)] at h
  exact le_sup_left.trans h.ge

theorem pow_shiftedBase_unit (φ : ℝ) : (N.shiftedBase φ Unit).pow ι = N.shiftedBase φ ι := by
  refine le_antisymm ?_ fun x hx => mem_step_iff_fixed.2 fun j => ?_
  · rw [pow_eq_sup_coordinate_maps]
    exact Finset.sup_le fun j _ => map_shiftedBase_le _ φ
  · exact mem_comap_coordinateMatrix.1 (map_le_iff_le_comap2.1 (map_shiftedBase_le (coordinateMatrix R fun _ : Unit => j) φ) hx)

theorem coe_shift_sup_shiftedBase (s φ : ℝ) (A : N.L ι) :
    (N.shift s ι (A ⊔ shiftedBaseLattice N φ ι)).1 = (N.shift s ι A).1 ⊔ N.shiftedBase (φ - s) ι := by
  rw [OrderIso.map_sup, shift_shiftedBaseLattice]
  rfl

end AuxiliaryTheory.TowerCompletion
