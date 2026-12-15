/- Reading edition
Shows a shift compatible correspondence between generating families extends to closed
subobjects, preserving joins, maps, shifts and relative distance, so each closed subobject
has a unique corresponding partner.
-/

module
public import P.Analytic.S.SingleModuleReexportI
public import P.Auxiliary.E.EvaluationGraphClosureOfBlockExpressions

@[expose] public section

open Filter Topology
open scoped ENNReal AuxiliaryTheory.FiniteCoordinates
noncomputable section
namespace AuxiliaryTheory.ShiftCorrespondence
open Closed2 BlockExpr

variable {T : Closed2} {A : Type} {ι κ : Type} [Fintype ι] [Fintype κ] {U V : A → T.Sub Unit}
  {S S' X X' : T.Sub ι} {B B' : T.Sub κ}

private theorem base_mem_closed_unit : T.o ∈ T.C Unit := by
  simpa only [Closed2.pow_unit] using (base_pow_mem_closed : T.o.pow Unit ∈ T.C Unit)

private theorem eval_mem_closed (hU : ∀ a, U a ∈ T.L Unit) (e : BlockExpr ℤ A ι) : e.eval U ∈ T.C ι :=
  T.closure3 ι (T.toMeasuredLattice.eval_mem2 hU e)

theorem joinShiftedUnit_mem_lattice (φ : ℝ) (hS : S ∈ T.C ι) : T.joinShiftedUnit φ S ∈ T.L ι := T.supShiftedOriginMem φ S hS

theorem joinShiftedUnit_absorb {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.joinShiftedUnit φ (T.joinShiftedUnit φ' S) = T.joinShiftedUnit φ S := by
  unfold Closed2.joinShiftedUnit; rw [sup_assoc, sup_eq_right.2 (shift_antitone h base_pow_mem_closed)]

theorem join_shifted_unit_sup (φ : ℝ) (S X : T.Sub ι) : T.joinShiftedUnit φ (S ⊔ X) = T.joinShiftedUnit φ S ⊔ T.joinShiftedUnit φ X := by
  unfold Closed2.joinShiftedUnit; exact sup_sup_distrib_right _ _ _

theorem joinShiftedUnit_map (φ : ℝ) (t : Matrix κ ι ℤ) (S : T.Sub ι) :
    T.joinShiftedUnit φ (S.map t) = (T.joinShiftedUnit φ S).map t ⊔ T.scale2 φ (T.o.pow κ) := by
  have hle : (T.scale2 φ (T.o.pow ι)).map t ≤ T.scale2 φ (T.o.pow κ) := by
    rw [shift_pow φ base_mem_closed_unit, shift_pow φ base_mem_closed_unit]; exact SubmoduleModel.Sub.map_pow_le t _
  unfold Closed2.joinShiftedUnit; rw [SubmoduleModel.Sub.map_sup2, sup_assoc, sup_eq_right.2 hle]

theorem join_shifted_unit_blockSum (φ : ℝ) (S : T.Sub ι) (B : T.Sub κ) : T.joinShiftedUnit φ (S.blockSum B) =
    (T.joinShiftedUnit φ S).blockSum (T.joinShiftedUnit φ B) := by
  unfold Closed2.joinShiftedUnit; rw [SubmoduleModel.Sub.prod_sup, SubmoduleModel.Sub.pow_sum_eq_block_sum, shift_blockSum φ base_pow_mem_closed base_pow_mem_closed]

theorem joinShiftedUnit_tensorPow (φ t : ℝ) (hS : S ∈ T.C ι) : T.joinShiftedUnit φ (T.scale2 t S) = T.scale2 t (T.joinShiftedUnit (φ - t) S) :=
    T.tensorPow_limit_sup_shiftedBase t φ S hS

theorem limit_eval_mem_lattice (hU : ∀ a, U a ∈ T.L Unit) {e : ℕ → BlockExpr ℤ A ι}
    (h : Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) : S ∈ T.L ι :=
        T.closed _ S (fun n => T.toMeasuredLattice.eval_mem2 hU (e n)) (FiniteCoordinates.tendsto_iff_rel_add_rel.1 h)

theorem mem_generated_closure (gen : T.toMeasuredLattice.GeneralPosition2 U) (hS : S ∈ T.L ι) : S ∈ valClosure (M := T.toStrictMeasuredSystem) U ι := by
  have h : ∀ n : ℕ, ∃ e : BlockExpr ℤ A ι, T.rel S (e.eval U) + T.rel (e.eval U) S < (n : ℝ≥0∞)⁻¹ :=
    fun n => gen.2 ι S hS _ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  choose e he using h
  refine BlockExpr.mem_generated_iff_tendsto.2 ⟨e, FiniteCoordinates.tendsto_iff_rel_add_rel.2 ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero
    (fun _ => zero_le) fun n => ?_
  rw [add_comm]; exact (he n).le

theorem eval_shift (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) (e : BlockExpr ℤ A ι) :
    (e.eval fun a => T.scale2 t (U a)) = T.scale2 t (e.eval U) := by
  induction e with
  | gen a => rfl
  | blockSum e e' ih ih' =>
    simp only [BlockExpr.eval]; rw [ih, ih', shift_blockSum t (eval_mem_closed hU e) (eval_mem_closed hU e')]
  | map g _ e ih => simp only [BlockExpr.eval]; rw [ih, shift_map t g (eval_mem_closed hU e)]
  | infComap g e e' ih ih' =>
    simp only [BlockExpr.eval]; rw [ih, ih', shift_inf_comap t g (eval_mem_closed hU e) (eval_mem_closed hU e')]

theorem tendsto_eval_shift (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) {e : ℕ → BlockExpr ℤ A ι}
    (h : Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) :
    Tendsto (fun n => (e n).eval fun a => T.scale2 t (U a)) atTop (𝓝 (T.scale2 t S)) := by
  have hS := T.closure3 ι (limit_eval_mem_lattice hU h)
  refine (?_ : Tendsto (fun n => T.scale2 t ((e n).eval U)) atTop _).congr
      fun n => (eval_shift hU t (e n)).symm
  rw [FiniteCoordinates.tendsto_iff_rel_add_rel] at h ⊢
  refine h.congr fun n => ?_
  rw [rel_tensor_self t (eval_mem_closed hU _) hS, rel_tensor_self t hS (eval_mem_closed hU _)]

variable (U V) in
structure ShiftCompatibleCorrespondence : Prop where
  gen : T.toMeasuredLattice.GeneralPosition2 U
  mem : ∀ a, V a ∈ T.L Unit
  isom : PreservesEvalRelations (M := T.toStrictMeasuredSystem) U V
  base : ∃ a, U a = T.o ∧ V a = T.o
  shift : ∀ t a, ∃ a', U a' = T.scale2 t (U a) ∧ V a' = T.scale2 t (V a)

namespace ShiftCompatibleCorrespondence
variable (c : ShiftCompatibleCorrespondence U V)
include c

theorem exists_snd_of_mem_generated (hS : S ∈ T.L ι) : ∃ S' ∈ T.L ι, (S, S') ∈ evalGraphClosure (M := T.toStrictMeasuredSystem) U V ι := by
  obtain ⟨S', h⟩ := c.isom.exists_snd_of_mem_generated (mem_generated_closure c.gen hS)
  obtain ⟨e, -, he⟩ := mem_graphClosure_iff_tendsto.1 h
  exact ⟨S', limit_eval_mem_lattice c.mem he, h⟩

theorem base_pow_pair_mem : (T.o.pow ι, T.o.pow ι) ∈ evalGraphClosure (M := T.toStrictMeasuredSystem) U V ι := by
  obtain ⟨a, hU, hV⟩ := c.base
  have h := pow_pair_mem_graphClosure (M := T.toStrictMeasuredSystem) (U := U) (V := V) (ι := ι) a
  rwa [hU, hV] at h

theorem shift_pair_mem (t : ℝ) (h : (S, S') ∈ evalGraphClosure (M := T.toStrictMeasuredSystem) U V ι) :
    (T.scale2 t S, T.scale2 t S') ∈ evalGraphClosure (M := T.toStrictMeasuredSystem) U V ι := by
  obtain ⟨e, hU, hV⟩ := mem_graphClosure_iff_tendsto.1 h
  choose f hfU hQuotDetermined using fun a => c.shift t a
  have hUCompTensorPow : U ∘ f = fun a => T.scale2 t (U a) := funext hfU
  have hVCompTensorPow : V ∘ f = fun a => T.scale2 t (V a) := funext hQuotDetermined
  refine mem_graphClosure_iff_tendsto.2 ⟨fun n => (e n).mapGenerators f, ?_, ?_⟩
  · simp only [BlockExpr.eval_mapGenerators, hUCompTensorPow]; exact tendsto_eval_shift c.gen.1 t hU
  · simp only [BlockExpr.eval_mapGenerators, hVCompTensorPow]; exact tendsto_eval_shift c.mem t hV

theorem join_shifted_unit_pair_mem (φ : ℝ) (h : (S, S') ∈ evalGraphClosure (M := T.toStrictMeasuredSystem) U V ι) :
    (T.joinShiftedUnit φ S, T.joinShiftedUnit φ S') ∈ evalGraphClosure (M := T.toStrictMeasuredSystem) U V ι :=
        sup_mem_graphClosure h (c.shift_pair_mem φ c.base_pow_pair_mem)
end ShiftCompatibleCorrespondence

variable (U V) in
structure Corresponds2 (S S' : T.Sub ι) : Prop where
  left : S ∈ T.C ι
  right : S' ∈ T.C ι
  joinShiftedUnit : ∀ φ, (T.joinShiftedUnit φ S, T.joinShiftedUnit φ S') ∈ evalGraphClosure (M := T.toStrictMeasuredSystem) U V ι

namespace Corresponds2

theorem refl2 (gen : T.toMeasuredLattice.GeneralPosition2 U) (hS : S ∈ T.C ι) : Corresponds2 U U S S :=
    ⟨hS, hS, fun φ => mem_generated_closure gen (joinShiftedUnit_mem_lattice φ hS)⟩

theorem sup2 (h : Corresponds2 U V S S') (h' : Corresponds2 U V X X') : Corresponds2 U V (S ⊔ X) (S' ⊔ X') :=
    ⟨(T.C ι).sup_mem h.left h'.left, (T.C ι).sup_mem h.right h'.right, fun φ => by
  rw [join_shifted_unit_sup, join_shifted_unit_sup]; exact sup_mem_graphClosure (h.joinShiftedUnit φ) (h'.joinShiftedUnit φ)⟩

theorem blockSum (h : Corresponds2 U V S S') (h' : Corresponds2 U V B B') : Corresponds2 U V (S.blockSum B) (S'.blockSum B') :=
    ⟨T.sumMem _ h.left _ h'.left, T.sumMem _ h.right _ h'.right, fun φ => by
  rw [join_shifted_unit_blockSum, join_shifted_unit_blockSum]; exact blockSum_mem_graphClosure (h.joinShiftedUnit φ) (h'.joinShiftedUnit φ)⟩
end Corresponds2

namespace ShiftCompatibleCorrespondence
variable (c : ShiftCompatibleCorrespondence U V)
include c

theorem of_pair_mem (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι)
    (h : (S, S') ∈ evalGraphClosure (M := T.toStrictMeasuredSystem) U V ι) :
    Corresponds2 U V S S' := ⟨hS, hS', fun φ => c.join_shifted_unit_pair_mem φ h⟩

theorem generators_correspond (a : A) : Corresponds2 U V (U a) (V a) :=
    c.of_pair_mem (T.closure3 Unit (c.gen.1 a)) (T.closure3 Unit (c.mem a))
    (eval_pair_mem_graphClosure (M := T.toStrictMeasuredSystem) (BlockExpr.gen a : BlockExpr ℤ A Unit))

theorem corresponding_base_pow : Corresponds2 U V (T.o.pow ι) (T.o.pow ι) :=
    c.of_pair_mem base_pow_mem_closed base_pow_mem_closed c.base_pow_pair_mem

theorem exists_corresponding (hS : S ∈ T.C ι) : ∃ S', Corresponds2 U V S S' := by
  choose W hChainSpec2 hDegLe21 using fun n : ℕ => c.exists_snd_of_mem_generated (joinShiftedUnit_mem_lattice n hS)
  have step : ∀ n : ℕ, W n = W (n + 1) ⊔ T.scale2 n (T.o.pow ι) := fun n => by
    have h := c.join_shifted_unit_pair_mem (n : ℝ) (hDegLe21 (n + 1))
    rw [joinShiftedUnit_absorb (Nat.cast_le.2 n.le_succ)] at h
    exact c.isom.unique2 (hDegLe21 n) h
  obtain ⟨S', hS', hlim⟩ := T.limit W hChainSpec2 step
  refine ⟨S', hS, hS', fun φ => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge φ
  have h := c.join_shifted_unit_pair_mem φ (hDegLe21 n)
  rwa [← hlim n, show S' ⊔ T.scale2 n (T.o.pow ι) = T.joinShiftedUnit n S' from rfl, joinShiftedUnit_absorb hn, joinShiftedUnit_absorb hn] at h

theorem rel_eq_scaled_rel (h : Corresponds2 U V S S') (h' : Corresponds2 U V X X') : T.rel S' X' = T.rel S X := by
  rw [T.rel_span_sup_level_pow S h.left X h'.left, T.rel_span_sup_level_pow S' h.right X' h'.right]
  refine iSup_congr fun n => ?_
  have e := c.isom.rel_eq_scaled_rel (sup_mem_graphClosure (h.joinShiftedUnit n) (h'.joinShiftedUnit n)) (h'.joinShiftedUnit n)
  rw [← join_shifted_unit_sup, ← join_shifted_unit_sup] at e
  exact e

theorem app_le_app_iff (h : Corresponds2 U V S S') (h' : Corresponds2 U V X X') : S' ≤ X' ↔ S ≤ X := by
  have e := c.rel_eq_scaled_rel h h'
  exact ⟨fun hle => T.strict (by rw [← e]; exact T.rel_eq_zero_of_le hle),
    fun hle => T.strict (by rw [e]; exact T.rel_eq_zero_of_le hle)⟩

theorem unique2 (h : Corresponds2 U V S S') (h' : Corresponds2 U V S X') : S' = X' :=
    le_antisymm ((c.app_le_app_iff h h').2 le_rfl) ((c.app_le_app_iff h' h).2 le_rfl)

theorem corresponding_map (t : Matrix κ ι ℤ) (h : Corresponds2 U V S S') : Corresponds2 U V (S.map t) (S'.map t) :=
    ⟨T.mapMem t S h.left, T.mapMem t S' h.right, fun φ => by
  rw [joinShiftedUnit_map, joinShiftedUnit_map]; exact map_sup_mem_graphClosure t (h.joinShiftedUnit φ) (c.shift_pair_mem φ c.base_pow_pair_mem)⟩

theorem corresponding_shift (t : ℝ) (h : Corresponds2 U V S S') : Corresponds2 U V (T.scale2 t S) (T.scale2 t S') :=
    ⟨T.tensorPow_mem t S h.left, T.tensorPow_mem t S' h.right, fun φ => by
  rw [joinShiftedUnit_tensorPow φ t h.left, joinShiftedUnit_tensorPow φ t h.right]; exact c.shift_pair_mem t (h.joinShiftedUnit (φ - t))⟩

theorem comp_reindex {f : A → A} {S'' : T.Sub ι} (h : Corresponds2 U (U ∘ f) S S') (h' : Corresponds2 U V S' S'') :
    Corresponds2 U (V ∘ f) S S'' := ⟨h.left, h'.right, fun φ => c.isom.graphClosure_comp_reindex (h.joinShiftedUnit φ) (h'.joinShiftedUnit φ)⟩

theorem corresponding_inf_comap (jet_block_map_eq_top : ∀ Y' ∈ T.C ι, ∃ Y, Corresponds2 U V Y Y') (t : Matrix κ ι ℤ)
    (h : Corresponds2 U V S S')
    (h' : Corresponds2 U V B B') : Corresponds2 U V (S ⊓ B.comap2 t) (S' ⊓ B'.comap2 t) := by
  obtain ⟨Y', hY⟩ := c.exists_corresponding (T.inf_comap t S h.left B h'.left)
  obtain ⟨Z, hZSpec⟩ := jet_block_map_eq_top _ (T.inf_comap t S' h.right B' h'.right)
  suffices e : Y' = S' ⊓ B'.comap2 t by rwa [← e]
  refine le_antisymm (le_inf ((c.app_le_app_iff hY h).2 inf_le_left) (SubmoduleModel.Sub.map_le_iff_le_comap2.1
    ((c.app_le_app_iff (c.corresponding_map t hY) h').2 (SubmoduleModel.Sub.map_le_iff_le_comap2.2 inf_le_right)))) ?_
  refine (c.app_le_app_iff hZSpec hY).2 (le_inf ((c.app_le_app_iff hZSpec h).1 inf_le_left) (SubmoduleModel.Sub.map_le_iff_le_comap2.1 ?_))
  exact (c.app_le_app_iff (c.corresponding_map t hZSpec) h').1 (SubmoduleModel.Sub.map_le_iff_le_comap2.2 inf_le_right)

open Classical in
def map_mem2 (S : T.Sub ι) : T.Sub ι := if h : S ∈ T.C ι then (c.exists_corresponding h).choose else S

theorem corresponding_image (hS : S ∈ T.C ι) : Corresponds2 U V S (c.map_mem2 S) := by
  unfold ShiftCompatibleCorrespondence.map_mem2; simp only [hS, ↓reduceDIte]; exact (c.exists_corresponding hS).choose_spec

theorem image_eq2 (h : Corresponds2 U V S S') : c.map_mem2 S = S' := c.unique2 (c.corresponding_image h.left) h
end ShiftCompatibleCorrespondence

end AuxiliaryTheory.ShiftCorrespondence
