/- Reading edition
Defines scalar multiplication on submodules, proves its compatibility with maps, sums, and
powers, and studies eigen submodules whose scalar image equals a shift, including coprime
invariance.
-/

module
public import P.Auxiliary.B.BlockExpressionsAndClosedLattices
public import P.Auxiliary.A.AsymptoticRelationalDefect

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory

namespace SubmoduleModel.Sub
variable {R : Type} [CommRing R] {M : SubmoduleModel.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]

open Classical in
def smul (q : R) (S : M.Sub ι) : M.Sub ι := S.map (q • 1)

theorem smul_eq_map_smul_one [DecidableEq ι] (q : R) (S : M.Sub ι) : S.smul q = S.map (q • (1 : Matrix ι ι R)) :=
  ext2 fun y => by simp [smul, Sub.map, arithmeticAction_smul_apply]
theorem mem_smul2 {q : R} {S : M.Sub ι} {y} : y ∈ (S.smul q).1 ↔ ∃ x ∈ S.1, q • x = y := by
  simp [smul, Sub.map, arithmeticAction_smul_apply]
theorem smul_le2 (q : R) (S : M.Sub ι) : S.smul q ≤ S := fun y hy => by
  obtain ⟨x, hx, rfl⟩ := mem_smul2.1 hy; exact S.1.smul_mem q hx
theorem smul_sup2 (q : R) (S S' : M.Sub ι) : (S ⊔ S').smul q = S.smul q ⊔ S'.smul q :=
  Subtype.ext (Submodule.map_sup S.1 S'.1 _)
theorem smul_one2 (S : M.Sub ι) : S.smul 1 = S := ext2 fun y => by simp [mem_smul2]
theorem smul_mul2 (p q : R) (S : M.Sub ι) : S.smul (p * q) = (S.smul q).smul p :=
  ext2 fun y => by simp [mem_smul2, mul_smul]
theorem map_smul3 (q : R) (t : Matrix κ ι R) (S : M.Sub ι) : (S.map t).smul q = (S.smul q).map t :=
  ext2 fun y => by simp [mem_smul2]
theorem blockSum_smul (q : R) (S : M.Sub ι) (B : M.Sub κ) : (S.blockSum B).smul q = (S.smul q).blockSum (B.smul q) := by
  refine ext2 fun y => ⟨fun hy => ?_, fun ⟨h₁, h₂⟩ => ?_⟩
  · obtain ⟨x, ⟨h₁, h₂⟩, rfl⟩ := mem_smul2.1 hy
    exact ⟨mem_smul2.2 ⟨_, h₁, rfl⟩, mem_smul2.2 ⟨_, h₂, rfl⟩⟩
  · obtain ⟨a, ha, haSmul⟩ := mem_smul2.1 h₁
    obtain ⟨b, hb, expansionSize⟩ := mem_smul2.1 h₂
    exact mem_smul2.2 ⟨Sum.elim a b, ⟨ha, hb⟩, funext (Sum.rec (congrFun haSmul) (congrFun expansionSize))⟩
theorem pow_smul (q : R) (U : M.Sub Unit) : (U.pow ι).smul q = (U.smul q).pow ι := by
  refine ext2 fun y => ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_smul2.1 hy
    exact mem_step_iff_fixed.2 fun i => mem_smul2.2 ⟨_, mem_step_iff_fixed.1 hx i, rfl⟩
  · choose a ha e using fun i => mem_smul2.1 (mem_step_iff_fixed.1 hy i)
    exact mem_smul2.2 ⟨fun i => a i (), mem_step_iff_fixed.2 ha, funext fun i => congrFun (e i) ()⟩
theorem smul_inf_comap [DecidableEq κ] {q : R} (t : Matrix κ ι R) {S : M.Sub ι} {B : M.Sub κ}
    (h : (S.map t ⊔ B) ⊓ comap2 (q • (1 : Matrix κ κ R)) ⊥ = ⊥) :
    (S ⊓ B.comap2 t).smul q = S.smul q ⊓ (B.smul q).comap2 t := by
  refine ext2 fun y => ⟨fun hy => ?_, fun ⟨hy, hy'⟩ => ?_⟩
  · obtain ⟨x, ⟨hx, hx'⟩, rfl⟩ := mem_smul2.1 hy
    exact ⟨mem_smul2.2 ⟨x, hx, rfl⟩, mem_smul2.2 ⟨_, hx', (map_smul _ q x).symm⟩⟩
  obtain ⟨x, hx, rfl⟩ := mem_smul2.1 hy
  obtain ⟨b, hb, expansionSize⟩ := mem_smul2.1 hy'
  have hz : act2 M.W t x - b ∈ (⊥ : M.Sub κ).1 :=
    h ▸ ⟨sub_mem (Submodule.mem_sup_left ⟨x, hx, rfl⟩) (Submodule.mem_sup_right hb), by simp [arithmeticAction_smul_apply, smul_sub, expansionSize]⟩
  exact mem_smul2.2 ⟨x, ⟨hx, show act2 M.W t x ∈ B.1 from sub_eq_zero.1 (mem_bot2.1 hz) ▸ hb⟩, rfl⟩
theorem le_smul_sup_of_coprime {p q : R} (h : IsCoprime p q) (S : M.Sub ι) : S ≤ S.smul p ⊔ S.smul q := by
  obtain ⟨a, b, e⟩ := h
  refine fun x hx => mem_sup2.2 ⟨_, mem_smul2.2 ⟨a • x, S.1.smul_mem a hx, rfl⟩, _,
    mem_smul2.2 ⟨b • x, S.1.smul_mem b hx, rfl⟩, ?_⟩
  rw [smul_smul, smul_smul, ← add_smul, mul_comm p, mul_comm q, e, one_smul]
end SubmoduleModel.Sub

namespace Closed2
open SubmoduleModel.Sub
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι} {q : ℤ} {t : ℝ}

theorem smul_mem_C (q : ℤ) (hS : S ∈ T.C ι) : S.smul q ∈ T.C ι := T.mapMem _ _ hS
theorem shift_smul (t : ℝ) (q : ℤ) (hS : S ∈ T.C ι) : T.scale2 t (S.smul q) = (T.scale2 t S).smul q := shift_map t _ hS
private theorem rel_smul_le (q : ℤ) (X Y : T.Sub ι) : T.rel (X.smul q) (Y.smul q) ≤ T.rel X Y := by
  classical
  rw [smul_eq_map_smul_one, smul_eq_map_smul_one, T.toMeasuredSystem.rel_map_map]; exact T.toMeasuredSystem.rel_anti_right _ le_sup_left

variable (T q t) in
structure IsEigen (S : T.Sub ι) : Prop where
  mem : S ∈ T.C ι
  eq : S.smul q = T.scale2 t S

namespace IsEigen
theorem scale2 (h : T.IsEigen q t S) (s : ℝ) : T.IsEigen q t (T.scale2 s S) :=
  ⟨T.tensorPow_mem s S h.mem, by rw [← shift_smul s q h.mem, h.eq, ← shift_add5 _ _ h.mem, ← shift_add5 _ _ h.mem, add_comm]⟩
theorem sup2 (h : T.IsEigen q t S) (h' : T.IsEigen q t S') : T.IsEigen q t (S ⊔ S') :=
  ⟨(T.C ι).supClosed h.mem h'.mem, by rw [smul_sup2, h.eq, h'.eq, shift_sup t h.mem h'.mem]⟩
theorem map (h : T.IsEigen q t S) (g : Matrix κ ι ℤ) : T.IsEigen q t (S.map g) :=
  ⟨T.mapMem g S h.mem, by rw [map_smul3, h.eq, shift_map t g h.mem]⟩
theorem blockSum (h : T.IsEigen q t S) {B : T.Sub κ} (h' : T.IsEigen q t B) : T.IsEigen q t (S.blockSum B) :=
  ⟨T.sumMem S h.mem B h'.mem, by rw [blockSum_smul, h.eq, h'.eq, shift_blockSum t h.mem h'.mem]⟩
theorem pow {U : T.Sub Unit} (h : T.IsEigen q t U) (ι : Type) [Fintype ι] : T.IsEigen q t (U.pow ι) :=
  ⟨Closed2.pow_mem_scaled_span h.mem, by rw [SubmoduleModel.Sub.pow_smul, h.eq, shift_pow t h.mem]⟩

variable (ho : T.IsEigen q t T.o)
include ho
theorem inf_kernel_eq_bot [DecidableEq ι] (h : T.IsEigen q t S) : S ⊓ comap2 (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  refine le_bot_iff.1 (le_of_le_joinShiftedUnit (T.inf_comap _ S h.mem ⊥ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => ?_)
  have hP := (ho.pow ι).scale2 φ
  have hA := h.sup2 hP
  have e := T.toMeasuredSystem.rel_eq_rel_map_add_rel_kernel (q • (1 : Matrix ι ι ℤ)) (le_sup_right : T.scale2 φ (T.o.pow ι) ≤ S ⊔ _)
  rw [← smul_eq_map_smul_one, ← smul_eq_map_smul_one, hA.eq, hP.eq, rel_tensor_self t hA.mem hP.mem] at e
  have fin := rel_ne_top_of_mem_lattice (joinShiftedUnit_mem_lattice φ h.mem) (shift_mem_lattice φ (T.base_mem_closed ι))
  have z := (ENNReal.add_right_inj fin).1 (e.symm.trans (add_zero _).symm)
  exact (inf_le_inf_right _ le_sup_left).trans ((T.strict z).trans le_sup_right)
theorem inf_comap (h : T.IsEigen q t S) (g : Matrix κ ι ℤ) {B : T.Sub κ} (h' : T.IsEigen q t B) :
    T.IsEigen q t (S ⊓ B.comap2 g) := by
  classical
  refine ⟨T.inf_comap g S h.mem B h'.mem, ?_⟩
  rw [smul_inf_comap g (inf_kernel_eq_bot ho ((h.map g).sup2 h')), h.eq, h'.eq, shift_inf_comap t g h.mem h'.mem]
theorem eval {A : Type} {U : A → T.Sub Unit} (hU : ∀ a, T.IsEigen q t (U a)) (e : BlockExpr ℤ A ι) :
    T.IsEigen q t (e.eval U) := by
  induction e with
  | gen a => exact hU a
  | blockSum e e' ih ih' => exact ih.blockSum ih'
  | map g _ e ih => exact ih.map g
  | infComap g e e' ih ih' => exact inf_comap ho ih g ih'
theorem of_generated_mem_L {A : Type} {U : A → T.Sub Unit} (gen : T.toMeasuredLattice.GeneralPosition2 U) (hU : ∀ a, T.IsEigen q t (U a))
    (hS : S ∈ T.L ι) : T.IsEigen q t S := by
  have hC := T.closure3 ι hS
  refine ⟨hC, le_antisymm (T.toStrictMeasuredSystem.le_of_rel_small fun ε hε => ?_)
    (T.toStrictMeasuredSystem.le_of_rel_small fun ε hε => ?_)⟩ <;> obtain ⟨e, he⟩ := gen.2 ι S hS ε hε
  · have hE := eval ho hU e
    refine (T.rel_triangle _ ((e.eval U).smul q) _).trans ((add_le_add (rel_smul_le q S _) ?_).trans he.le)
    rw [hE.eq, rel_tensor_self t hE.mem hC]
  · have hE := eval ho hU e
    refine (T.rel_triangle _ ((e.eval U).smul q) _).trans ((add_le_add ?_ (rel_smul_le q _ S)).trans he.le)
    rw [hE.eq, rel_tensor_self t hC hE.mem]
theorem of_generated_mem_C {A : Type} {U : A → T.Sub Unit} (gen : T.toMeasuredLattice.GeneralPosition2 U) (hU : ∀ a, T.IsEigen q t (U a))
    (hS : S ∈ T.C ι) : T.IsEigen q t S := by
  have hW : ∀ ψ : ℝ, T.joinShiftedUnit ψ (S.smul q) = T.joinShiftedUnit ψ (T.scale2 t S) := fun ψ => by
    have hP := (ho.pow ι).scale2 (ψ - t)
    have hw := (of_generated_mem_L ho gen hU (joinShiftedUnit_mem_lattice (ψ - t) hS)).eq
    unfold joinShiftedUnit at hw ⊢
    rwa [smul_sup2, hP.eq, shift_sup t hS hP.mem, ← shift_add5 _ _ base_pow_mem_closed, add_sub_cancel] at hw
  exact ⟨hS, le_antisymm (le_of_le_joinShiftedUnit (smul_mem_C q hS) (T.tensorPow_mem t S hS) fun φ => hW φ ▸ height_le_append_identity _ _)
    (le_of_le_joinShiftedUnit (T.tensorPow_mem t S hS) (smul_mem_C q hS) fun φ => hW φ ▸ height_le_append_identity _ _)⟩
end IsEigen

theorem tendsto_rel_shift (hS : S ∈ T.C ι) (φ : ℝ) :
    Tendsto (fun k : ℕ => T.rel (T.scale2 k S) (T.scale2 φ (T.o.pow ι))) atTop (𝓝 0) := by
  have hTails := T.tails _ (joinShiftedUnit_mem_lattice 0 hS)
  have tl' : Tendsto (fun ψ : ℝ => T.rel (T.joinShiftedUnit 0 S) (T.scale2 (-ψ) (T.o.pow ι))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTails (fun _ => zero_le) fun _ => le_self_add
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tl'.comp (tendsto_atTop_add_const_right _ (-φ) tendsto_natCast_atTop_atTop)) (fun _ => zero_le) fun k => ?_
  have e : T.scale2 φ (T.o.pow ι) = T.scale2 k (T.scale2 (-((k : ℝ) + -φ)) (T.o.pow ι)) := by
    rw [← shift_add5 _ _ base_pow_mem_closed]; congr 1; ring
  show _ ≤ T.rel (T.joinShiftedUnit 0 S) (T.scale2 (-((k : ℝ) + -φ)) (T.o.pow ι))
  rw [e, rel_tensor_self _ hS (T.tensorPow_mem _ _ base_pow_mem_closed)]
  exact T.toMeasuredSystem.rel_mono_left (height_le_append_identity 0 S) _

section Prime
variable {ℓ : ℕ} (h : ∀ {ι : Type} [Fintype ι], ∀ S ∈ T.C ι, S.smul (ℓ : ℤ) = T.scale2 1 S)
include h
theorem smul_prime_pow (hS : S ∈ T.C ι) (k : ℕ) : S.smul ((ℓ : ℤ) ^ k) = T.scale2 k S := by
  induction k with
  | zero => simp [SubmoduleModel.Sub.smul_one2, shift_zero hS]
  | succ k ih =>
    rw [pow_succ', SubmoduleModel.Sub.smul_mul2, ih, h _ (T.tensorPow_mem _ _ hS), ← shift_add5 _ _ hS]
    congr 1; push_cast; ring
theorem smul_coprime_eq (hq : IsCoprime q ℓ) (hS : S ∈ T.C ι) : S.smul q = S := by
  refine le_antisymm (smul_le2 q S) (le_of_le_joinShiftedUnit hS (smul_mem_C q hS) fun φ => T.strict ?_)
  refine le_antisymm (ge_of_tendsto' (tendsto_rel_shift hS φ) fun k => ?_) zero_le
  calc T.rel S (T.joinShiftedUnit φ (S.smul q)) ≤ T.rel (S.smul q ⊔ T.scale2 k S) (S.smul q ⊔ T.scale2 φ (T.o.pow ι)) :=
        T.toMeasuredSystem.rel_mono_left (by rw [← smul_prime_pow h hS k]; exact le_smul_sup_of_coprime hq.pow_right S) _
    _ ≤ T.rel (S.smul q) (S.smul q) + T.rel (T.scale2 k S) (T.scale2 φ (T.o.pow ι)) := T.toMeasuredSystem.rel_sup_le_add _ _ _ _
    _ = _ := by rw [T.toMeasuredSystem.rel_self, zero_add]
theorem prime_property (hℓ : ℓ.Prime) : T.isPadicScaling ℓ := by
  intro ι _ _ S hS q hq
  have hp := Nat.prime_iff_prime_int.mp hℓ
  obtain ⟨r, hr, hnd⟩ := (FiniteMultiplicity.of_prime_left hp hq).exists_eq_pow_mul_and_not_dvd
  rw [← smul_eq_map_smul_one, padicValInt.of_ne_one_ne_zero, ← smul_prime_pow h hS]
  nth_rw 1 [hr]
  rw [SubmoduleModel.Sub.smul_mul2, smul_coprime_eq h (hp.coprime_iff_not_dvd.2 hnd).symm hS]
end Prime
end Closed2

end AuxiliaryTheory
