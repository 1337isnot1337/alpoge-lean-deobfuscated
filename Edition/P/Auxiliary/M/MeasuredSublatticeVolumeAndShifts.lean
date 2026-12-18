/- Reading edition
Defines measured lattices and relative volume. Modularity and monotone completeness
give a valued lattice whose shift by s adds s times the number of coordinates to
volume. Proves additivity for split exact matrices and closure under stacks and powers.
-/

module

public import P.Auxiliary.S.StrictCompletionsOfMeasuredSystems
public import P.Auxiliary.C.ChainSpaceGeodesicStructure
import P.Auxiliary.M.MeasuredSubmodulePowersAndRelativeBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

structure MeasuredLattice (R : Type) [CommRing R] extends StrictMeasuredSystem.{u} R where
  o : toSubmoduleModel.Sub Unit
  L : ∀ (ι : Type) [Fintype ι], Sublattice (toSubmoduleModel.Sub ι)
  base_pow_mem : ∀ ι [Fintype ι], o.pow ι ∈ L ι
  fin : ∀ {ι} [Fintype ι], ∀ A ∈ L ι, rel A (o.pow ι) ≠ ∞ ∧ rel (o.pow ι) A ≠ ∞
  inf_comap_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ, A ⊓ B.comap2 t ∈ L ι
  map_sup_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ, A.map t ⊔ B ∈ L κ
  map_mem' : ∀ {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R) (s : Matrix ι κ R), t * s = 1 →
    (∀ A ∈ L ι, A.map t ∈ L κ) ∧ ∀ A ∈ L ι, A.comap2 s ∈ L κ
  blockSum_mem : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ A ∈ L ι, ∀ B ∈ L κ, A.blockSum B ∈ L (ι ⊕ κ)
  closed : ∀ {ι} [Fintype ι] (A : ℕ → toSubmoduleModel.Sub ι) (B), (∀ n, A n ∈ L ι) →
    Tendsto (fun n => rel (A n) B + rel B (A n)) atTop (𝓝 0) → B ∈ L ι
  shift : ℝ → ∀ (ι : Type) [Fintype ι], L ι ≃o L ι
  shift_add : ∀ s t ι [Fintype ι] A, shift (s + t) ι A = shift s ι (shift t ι A)
  rel_shift : ∀ s ι [Fintype ι] (A B : L ι), rel (shift s ι A).1 (shift s ι B).1 = rel A.1 B.1
  shift_base_nonneg : ∀ s ι [Fintype ι], 0 ≤ s → o.pow ι ≤ (shift s ι ⟨_, base_pow_mem ι⟩).1 ∧
    rel (shift s ι ⟨_, base_pow_mem ι⟩).1 (o.pow ι) = ENNReal.ofReal (s * Fintype.card ι)
  shift_preserves_map_sup : ∀ s {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : L ι) (B : L κ),
    (shift s κ ⟨_, map_sup_mem t A.1 A.2 B.1 B.2⟩).1 = (shift s ι A).1.map t ⊔ (shift s κ B).1
  latticeShift_inf_comap : ∀ s {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : L ι) (B : L κ),
    (shift s ι ⟨_, inf_comap_mem t A.1 A.2 B.1 B.2⟩).1 = (shift s ι A).1 ⊓ (shift s κ B).1.comap2 t
  shift_map_comap : ∀ r {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R) (s : Matrix ι κ R)
    (h : t * s = 1) (A : L ι), (shift r κ ⟨_, (map_mem' t s h).1 A.1 A.2⟩).1 = (shift r ι A).1.map t ∧
      (shift r κ ⟨_, (map_mem' t s h).2 A.1 A.2⟩).1 = (shift r ι A).1.comap2 s
  latticeShift_blockSum : ∀ r {ι κ} [Fintype ι] [Fintype κ] (A : L ι) (B : L κ),
    (shift r (ι ⊕ κ) ⟨_, blockSum_mem A.1 A.2 B.1 B.2⟩).1 = (shift r ι A).1.blockSum (shift r κ B).1

namespace MeasuredLattice
variable {R : Type} [CommRing R] (N : MeasuredLattice.{u} R) (ι : Type) [Fintype ι]
def relativeVolume {ι : Type} [Fintype ι] (A : N.toSubmoduleModel.Sub ι) : ℝ :=
  (N.rel A (N.o.pow ι)).toReal - (N.rel (N.o.pow ι) A).toReal
section Basic
variable {N ι} {A B : N.toSubmoduleModel.Sub ι}
private theorem rel_ne_top_of_mem (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) : N.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(N.fin A hA).1, (N.fin B hB).2⟩) (N.rel_triangle A _ B)
private theorem rel_sub_rel_of_common_lower_bound {D : N.toSubmoduleModel.Sub ι} (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (hD : D ∈ N.L ι) (h : D ≤ A)
    (h' : D ≤ B) : (N.rel A B).toReal - (N.rel B A).toReal = (N.rel A D).toReal - (N.rel B D).toReal := by
  have hAB := (N.L ι).inf_mem hA hB
  have e := N.rel_add (le_inf h h') inf_le_left
  have e' := N.rel_add (le_inf h h') inf_le_right
  rw [N.rel_inf_right] at e
  rw [show N.rel B (A ⊓ B) = N.rel B A by rw [inf_comm, N.rel_inf_right]] at e'
  rw [e, e', ENNReal.toReal_add (rel_ne_top_of_mem hA hB) (rel_ne_top_of_mem hAB hD), ENNReal.toReal_add (rel_ne_top_of_mem hB hA) (rel_ne_top_of_mem hAB hD)]
  ring
private theorem volume_sub_volume_of_mem (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) :
    N.relativeVolume A - N.relativeVolume B = (N.rel A B).toReal - (N.rel B A).toReal := by
  have ho := N.base_pow_mem ι
  have hD := (N.L ι).inf_mem ((N.L ι).inf_mem hA hB) ho
  have hInfLeA : A ⊓ B ⊓ N.o.pow ι ≤ A := inf_le_left.trans inf_le_left
  have hInfLeB : A ⊓ B ⊓ N.o.pow ι ≤ B := inf_le_left.trans inf_le_right
  rw [relativeVolume, relativeVolume, rel_sub_rel_of_common_lower_bound hA ho hD hInfLeA inf_le_right, rel_sub_rel_of_common_lower_bound hB ho hD hInfLeB inf_le_right, rel_sub_rel_of_common_lower_bound hA hB hD hInfLeA hInfLeB]
  ring
private theorem volume_sub_of_le (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.relativeVolume A - N.relativeVolume B = (N.rel A B).toReal := by
  rw [volume_sub_volume_of_mem hA hB, N.rel_eq_zero_of_le h, ENNReal.toReal_zero, sub_zero]
private theorem rel_eq_ofReal_volume_sub_of_le (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.rel A B = ENNReal.ofReal (N.relativeVolume A - N.relativeVolume B) := by
  rw [volume_sub_of_le hA hB h, ENNReal.ofReal_toReal (rel_ne_top_of_mem hA hB)]
private theorem shift_zero2 (A : N.L ι) : N.shift 0 ι A = A :=
  (N.shift 0 ι).injective (by rw [← N.shift_add, add_zero])
private theorem volume_shift_eq_add_base_volume (s : ℝ) (A : N.L ι) :
    N.relativeVolume (N.shift s ι A).1 = N.relativeVolume A.1 + N.relativeVolume (N.shift s ι ⟨_, N.base_pow_mem ι⟩).1 := by
  have h := volume_sub_volume_of_mem (N.shift s ι A).2 (N.shift s ι ⟨_, N.base_pow_mem ι⟩).2
  rw [N.rel_shift, N.rel_shift] at h
  rw [relativeVolume.eq_1 N A.1, ← h, sub_add_cancel]
private theorem volume_shift_of_nonneg {s : ℝ} (hs : 0 ≤ s) (A : N.L ι) :
    N.relativeVolume (N.shift s ι A).1 = N.relativeVolume A.1 + s * Fintype.card ι := by
  obtain ⟨h, h'⟩ := N.shift_base_nonneg s ι hs
  rw [volume_shift_eq_add_base_volume, relativeVolume.eq_1 N (N.shift s ι _).1, h', N.rel_eq_zero_of_le h, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_zero, sub_zero]
end Basic
variable {N ι} in
theorem volume_sup_add_inf (A B : N.L ι) : N.relativeVolume (A ⊔ B).1 + N.relativeVolume (A ⊓ B).1 = N.relativeVolume A.1 + N.relativeVolume B.1 := by
  have h := volume_sub_of_le (A ⊔ B).2 B.2 le_sup_right
  have h' := volume_sub_of_le A.2 (A ⊓ B).2 inf_le_left
  rw [Sublattice.coe_sup, N.toMeasuredSystem.rel_sup_left] at h
  rw [Sublattice.coe_inf, N.rel_inf_right] at h'
  rw [Sublattice.coe_sup, Sublattice.coe_inf]
  linarith
theorem strictMono_volume : StrictMono fun A : N.L ι => N.relativeVolume A.1 := fun A B h => by
  have := ENNReal.toReal_pos (fun e => h.not_ge (N.strict e)) (rel_ne_top_of_mem B.2 A.2)
  rwa [← volume_sub_of_le B.2 A.2 h.le, sub_pos] at this
theorem exists_upper_bound_tendsto_volume (a : ℕ → N.L ι) (h : Monotone a) (hb : BddAbove (Set.range fun n => N.relativeVolume (a n).1)) :
    ∃ b : N.L ι, (∀ n, a n ≤ b) ∧ Tendsto (fun n => N.relativeVolume (a n).1) atTop (𝓝 (N.relativeVolume b.1)) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨B, h₀, hB⟩ := N.complete.up (fun n => (a n).1) h <|
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C - N.relativeVolume (a 0).1)) <| iSup_le fun n => by
      rw [rel_eq_ofReal_volume_sub_of_le (a n).2 (a 0).2 (h n.zero_le)]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (hC ⟨n, rfl⟩) _)
  have mem : B ∈ N.L ι := N.closed _ B (fun n => (a n).2) (by simpa only [h₀, zero_add] using hB)
  refine ⟨⟨B, mem⟩, fun n => N.strict (h₀ n), ?_⟩
  have lim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB).const_sub (N.relativeVolume B)
  rw [ENNReal.toReal_zero, sub_zero] at lim
  refine lim.congr fun n => ?_
  rw [Function.comp_apply, ← volume_sub_of_le mem (a n).2 (N.strict (h₀ n)), sub_sub_cancel]
theorem exists_lower_bound_tendsto_volume (a : ℕ → N.L ι) (h : Antitone a) (hb : BddBelow (Set.range fun n => N.relativeVolume (a n).1)) :
    ∃ b : N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n => N.relativeVolume (a n).1) atTop (𝓝 (N.relativeVolume b.1)) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨B, h₀, hB⟩ := N.complete.down (fun n => (a n).1) h <|
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := N.relativeVolume (a 0).1 - C)) <| iSup_le fun n => by
      rw [rel_eq_ofReal_volume_sub_of_le (a 0).2 (a n).2 (h n.zero_le)]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hC ⟨n, rfl⟩) _)
  have mem : B ∈ N.L ι := N.closed _ B (fun n => (a n).2) (by simpa only [h₀, add_zero] using hB)
  refine ⟨⟨B, mem⟩, fun n => N.strict (h₀ n), ?_⟩
  have lim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB).const_add (N.relativeVolume B)
  rw [ENNReal.toReal_zero, add_zero] at lim
  refine lim.congr fun n => ?_
  rw [Function.comp_apply, ← volume_sub_of_le (a n).2 mem (N.strict (h₀ n)), add_sub_cancel]
theorem volume_shift2 (s : ℝ) (A : N.L ι) : N.relativeVolume (N.shift s ι A).1 = N.relativeVolume A.1 + s * Fintype.card ι := by
  rcases le_total 0 s with hs | hs
  · exact volume_shift_of_nonneg hs A
  · have h := volume_shift_of_nonneg (neg_nonneg.2 hs) (N.shift s ι A)
    rw [← N.shift_add, neg_add_cancel, shift_zero2] at h
    linarith
theorem height_origin : N.relativeVolume (N.o.pow ι) = 0 := sub_self _
instance : ShiftValuedLattice (N.L ι) where
  val A := N.relativeVolume A.1
  val_sup_add_val_inf2 := volume_sup_add_inf
  strict := N.strictMono_volume ι
  up := N.exists_upper_bound_tendsto_volume ι
  down := N.exists_lower_bound_tendsto_volume ι
  rank := Fintype.card ι
  shift s := N.shift s ι
  shift_add s t := N.shift_add s t ι
  volumeShift := N.volume_shift2 ι
  base := ⟨_, N.base_pow_mem ι⟩
  heightOrigin := N.height_origin ι
  baseLeShift s hs := (N.shift_base_nonneg s ι hs).1
abbrev X := IntegrableChain (N.L Unit)
section Laws
variable {N ι} {κ : Type} [Fintype κ]
theorem rel_ne_top (A B : N.L ι) : N.rel A.1 B.1 ≠ ∞ := rel_ne_top_of_mem A.2 B.2
theorem rel_eq_ofReal (A B : N.L ι) : N.rel A.1 B.1 = ENNReal.ofReal (ValuedLattice.rel A B) := by
  rw [← N.rel_inf_right]
  exact rel_eq_ofReal_volume_sub_of_le A.2 (A ⊓ B).2 inf_le_left
theorem volume_sub_volume (A B : N.L ι) : N.relativeVolume A.1 - N.relativeVolume B.1 = (N.rel A.1 B.1).toReal - (N.rel B.1 A.1).toReal :=
  volume_sub_volume_of_mem A.2 B.2
private theorem map_comap_eq_inf_ker {μ : Type} [Fintype μ] [DecidableEq ι] {j : Matrix ι μ R} {p : Matrix κ ι R}
    {r : Matrix μ ι R} {s : Matrix ι κ R} (h₃ : j * r + s * p = 1) (h₄ : p * j = 0) (X : N.toSubmoduleModel.Sub ι) :
    (X.comap2 j).map j = X ⊓ SubmoduleModel.Sub.comap2 p ⊥ := by
  refine SubmoduleModel.Sub.ext fun x => ⟨?_, fun ⟨hx, hp⟩ => ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, SubmoduleModel.Sub.mem_comap2.2 (SubmoduleModel.Sub.mem_bot2.2 (by rw [matrixAction_comp_apply, h₄, matrixAction_zero_apply]))⟩
  · have e : matrixAction N.W j (matrixAction N.W r x) = x := by
      have := matrixAction_one_apply (R := R) x
      rwa [← h₃, matrixAction_add_apply, matrixAction_mul_apply, matrixAction_mul_apply, SubmoduleModel.Sub.mem_bot2.1 (SubmoduleModel.Sub.mem_comap2.1 hp), map_zero, add_zero] at this
    exact ⟨matrixAction N.W r x, SubmoduleModel.Sub.mem_comap2.2 (e.symm ▸ hx), e⟩
theorem volume_eq_add_of_split {μ : Type} [Fintype μ] [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] (j : Matrix ι μ R)
    (p : Matrix κ ι R) (r : Matrix μ ι R) (s : Matrix ι κ R) (h₁ : r * j = 1) (h₂ : p * s = 1)
    (h₃ : j * r + s * p = 1) (h₄ : p * j = 0) {A : N.toSubmoduleModel.Sub ι} (hA : A ∈ N.L ι) :
    N.relativeVolume A = N.relativeVolume (A.comap2 j) + N.relativeVolume (A.map p) := by
  have hj := (N.map_mem' r j h₁).2
  have hp := (N.map_mem' p s h₂).1
  have hVolumeSubEq : ∀ X ∈ N.L ι, ∀ D ∈ N.L ι, D ≤ X → N.relativeVolume X - N.relativeVolume D =
      N.relativeVolume (X.map p) - N.relativeVolume (D.map p) + (N.relativeVolume (X.comap2 j) - N.relativeVolume (D.comap2 j)) := fun X hX D hD h => by
    rw [volume_sub_of_le hX hD h, volume_sub_of_le (hp X hX) (hp D hD) (SubmoduleModel.Sub.map_mono2 p h),
      volume_sub_of_le (hj X hX) (hj D hD) (SubmoduleModel.Sub.comap_mono2 j h),
      ← ENNReal.toReal_add (rel_ne_top_of_mem (hp X hX) (hp D hD)) (rel_ne_top_of_mem (hj X hX) (hj D hD)),
      ← N.toMeasuredSystem.rel_map_eq_rel_comap j, map_comap_eq_inf_ker h₃ h₄, ← N.toMeasuredSystem.rel_eq_rel_map_add_rel_kernel p h]
  have hD := (N.L ι).inf_mem hA (N.base_pow_mem ι)
  have e := hVolumeSubEq A hA _ hD inf_le_left
  have e' := hVolumeSubEq _ (N.base_pow_mem ι) _ hD inf_le_right
  rw [SubmoduleModel.Sub.map_pow2 h₂, SubmoduleModel.Sub.comap_pow_of_left_inverse h₁, height_origin, height_origin, height_origin] at e'
  linarith
omit [Fintype ι] in
private theorem reindex_symm_mul_reindex [DecidableEq ι] (e : κ ≃ ι) : selectionMatrix R e.symm * selectionMatrix R e = 1 := by
  rw [selection_mul_selection, e.self_comp_symm, selection_id]
private theorem comap_reindex_mem (e : κ ≃ ι) {X : N.toSubmoduleModel.Sub κ} (hX : X ∈ N.L κ) : X.comap2 (selectionMatrix R e) ∈ N.L ι := by
  classical
  exact (N.map_mem' _ _ (reindex_symm_mul_reindex e)).2 X hX
private theorem shift_comap_reindex (s : ℝ) (e : κ ≃ ι) (X : N.L κ) :
    (N.shift s ι ⟨_, comap_reindex_mem e X.2⟩).1 = (N.shift s κ X).1.comap2 (selectionMatrix R e) := by
  classical
  exact (N.shift_map_comap s _ _ (reindex_symm_mul_reindex e) X).2
private def prodSumEquivProdOption (ι J : Type) : (ι × J) ⊕ ι ≃ ι × Option J where
  toFun := Sum.elim (fun p => (p.1, some p.2)) fun i => (i, none)
  invFun p := p.2.elim (.inr p.1) fun j => .inl (p.1, j)
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro ⟨_, _ | _⟩ <;> rfl
theorem stack_mem {J : Type} [Fintype J] {A : J → N.toSubmoduleModel.Sub ι} (h : ∀ j, A j ∈ N.L ι) :
    SubmoduleModel.Sub.stack A ∈ N.L (ι × J) := by
  revert A
  refine Fintype.induction_empty_option
    (P := fun J _ => ∀ {A : J → N.toSubmoduleModel.Sub ι}, (∀ j, A j ∈ N.L ι) → SubmoduleModel.Sub.stack A ∈ N.L (ι × J)) ?_ ?_ ?_ J
  · intro α β _ e ih A h
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    convert comap_reindex_mem ((Equiv.refl ι).prodCongr e) (ih fun a => h (e a)) using 1
    refine SubmoduleModel.Sub.ext fun x => ?_
    rw [SubmoduleModel.Sub.mem_comap_reindex, SubmoduleModel.Sub.mem_pi2, SubmoduleModel.Sub.mem_pi2]
    exact e.surjective.forall
  · intro A _
    rw [SubmoduleModel.Sub.eq_of_isEmpty (SubmoduleModel.Sub.stack A) (N.o.pow _)]
    exact N.base_pow_mem _
  · intro α _ ih A h
    convert comap_reindex_mem (prodSumEquivProdOption ι α) (N.blockSum_mem _ (ih fun a => h (some a)) _ (h none)) using 1
    refine SubmoduleModel.Sub.ext fun x => ?_
    rw [SubmoduleModel.Sub.mem_comap_reindex, SubmoduleModel.Sub.mem_prod2, SubmoduleModel.Sub.mem_pi2, SubmoduleModel.Sub.mem_pi2, Option.forall, and_comm]
    rfl
private theorem comap_reindex_pow (e : κ ≃ ι) (U : N.toSubmoduleModel.Sub Unit) : (U.pow κ).comap2 (selectionMatrix R e) = U.pow ι := by
  classical
  exact SubmoduleModel.Sub.comap_pow_of_left_inverse (reindex_symm_mul_reindex e) U
private theorem pow_mem_and_shift (A : N.L Unit) : ∃ h : A.1.pow ι ∈ N.L ι,
    ∀ s, (N.shift s ι ⟨A.1.pow ι, h⟩).1 = (N.shift s Unit A).1.pow ι := by
  have equiv : ∀ {α β : Type} [Fintype α] [Fintype β] (_ : α ≃ β),
      (∃ h : A.1.pow α ∈ N.L α, ∀ s, (N.shift s α ⟨A.1.pow α, h⟩).1 = (N.shift s Unit A).1.pow α) →
      ∃ h : A.1.pow β ∈ N.L β, ∀ s, (N.shift s β ⟨A.1.pow β, h⟩).1 = (N.shift s Unit A).1.pow β := by
    rintro α β _ _ e ⟨h, hs⟩
    refine ⟨comap_reindex_pow e A.1 ▸ comap_reindex_mem e h, fun s => ?_⟩
    have := shift_comap_reindex s e ⟨_, h⟩
    simpa only [hs, comap_reindex_pow] using this
  refine Fintype.induction_empty_option (P := fun ι _ => ∃ h : A.1.pow ι ∈ N.L ι,
    ∀ s, (N.shift s ι ⟨A.1.pow ι, h⟩).1 = (N.shift s Unit A).1.pow ι) ?_ ?_ ?_ ι
  · intro α β _ e ih
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact equiv e ih
  · refine ⟨?_, fun s => SubmoduleModel.Sub.eq_of_isEmpty _ _⟩
    rw [SubmoduleModel.Sub.eq_of_isEmpty (A.1.pow _) (N.o.pow _)]
    exact N.base_pow_mem _
  · rintro α _ ⟨h, hs⟩
    refine equiv (Equiv.optionEquivSumPUnit.{0} α).symm ?_
    have e : ∀ U : N.toSubmoduleModel.Sub Unit, U.pow (α ⊕ Unit) = (U.pow α).blockSum U := fun U => by
      rw [SubmoduleModel.Sub.pow_sum_eq_block_sum, SubmoduleModel.Sub.pow_unit]
    refine ⟨e A.1 ▸ N.blockSum_mem _ h _ A.2, fun s => ?_⟩
    have := N.latticeShift_blockSum s ⟨_, h⟩ A
    simpa only [hs, e] using this
theorem pow_mem {A : N.toSubmoduleModel.Sub Unit} (h : A ∈ N.L Unit) : A.pow ι ∈ N.L ι := (pow_mem_and_shift ⟨A, h⟩).1
end Laws
end MeasuredLattice

end AuxiliaryTheory
