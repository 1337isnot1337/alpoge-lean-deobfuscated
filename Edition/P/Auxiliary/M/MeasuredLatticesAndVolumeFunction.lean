/- Reading edition
Defines measured lattice systems with shifts and a volume difference function, proves
modularity, strict monotonicity, shift formulas and splitting under complementary
projections, and shows stacks of lattice members remain members.
-/

module

public import P.Auxiliary.M.MeasuredSystemRelationCompletion
public import P.Auxiliary.I.ImportedChainsCatZero
import P.Auxiliary.P.PowersOfSubspacesRelativeDimension

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

structure MeasuredLattice (R : Type) [CommRing R] extends StrictMeasuredSystem.{u} R where
  o : toSubmoduleModel.Sub Unit
  L : ∀ (ι : Type) [Fintype ι], Sublattice (toSubmoduleModel.Sub ι)
  base_mem_closed : ∀ ι [Fintype ι], o.pow ι ∈ L ι
  fin : ∀ {ι} [Fintype ι], ∀ A ∈ L ι, rel A (o.pow ι) ≠ ∞ ∧ rel (o.pow ι) A ≠ ∞
  inf_comap_int_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ,
    A ⊓ B.comap2 t ∈ L ι
  map3 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ,
    A.map t ⊔ B ∈ L κ
  map_mem' : ∀ {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R) (s : Matrix ι κ R),
    t * s = 1 → (∀ A ∈ L ι, A.map t ∈ L κ) ∧ ∀ A ∈ L ι, A.comap2 s ∈ L κ
  isClosed2 : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ A ∈ L ι, ∀ B ∈ L κ, A.blockSum B ∈ L (ι ⊕ κ)
  closed : ∀ {ι} [Fintype ι] (A : ℕ → toSubmoduleModel.Sub ι) (B), (∀ n, A n ∈ L ι) →
    Tendsto (fun n => rel (A n) B + rel B (A n)) atTop (𝓝 0) → B ∈ L ι
  shift : ℝ → ∀ (ι : Type) [Fintype ι], L ι ≃o L ι
  shift_add : ∀ s t ι [Fintype ι] A, shift (s + t) ι A = shift s ι (shift t ι A)
  shift5 : ∀ s ι [Fintype ι] (A B : L ι), rel (shift s ι A).1 (shift s ι B).1 = rel A.1 B.1
  shift_closed : ∀ s ι [Fintype ι], 0 ≤ s → o.pow ι ≤ (shift s ι ⟨_, base_mem_closed ι⟩).1 ∧
    rel (shift s ι ⟨_, base_mem_closed ι⟩).1 (o.pow ι) = ENNReal.ofReal (s * Fintype.card ι)
  shift_mul : ∀ s {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : L ι) (B : L κ),
    (shift s κ ⟨_, map3 t A.1 A.2 B.1 B.2⟩).1 = (shift s ι A).1.map t ⊔ (shift s κ B).1
  mul2 : ∀ s {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : L ι) (B : L κ),
    (shift s ι ⟨_, inf_comap_int_mem t A.1 A.2 B.1 B.2⟩).1 = (shift s ι A).1 ⊓ (shift s κ B).1.comap2 t
  restrict3 : ∀ r {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R)
    (s : Matrix ι κ R) (h : t * s = 1) (A : L ι),
    (shift r κ ⟨_, (map_mem' t s h).1 A.1 A.2⟩).1 = (shift r ι A).1.map t ∧
      (shift r κ ⟨_, (map_mem' t s h).2 A.1 A.2⟩).1 = (shift r ι A).1.comap2 s
  prod2 : ∀ r {ι κ} [Fintype ι] [Fintype κ] (A : L ι) (B : L κ),
    (shift r (ι ⊕ κ) ⟨_, isClosed2 A.1 A.2 B.1 B.2⟩).1 = (shift r ι A).1.blockSum (shift r κ B).1

namespace MeasuredLattice
variable {R : Type} [CommRing R] (N : MeasuredLattice.{u} R) (ι : Type) [Fintype ι]
def volume3 {ι : Type} [Fintype ι] (A : N.toSubmoduleModel.Sub ι) : ℝ :=
  (N.rel A (N.o.pow ι)).toReal - (N.rel (N.o.pow ι) A).toReal

theorem height_origin : N.volume3 (N.o.pow ι) = 0 := sub_self _
section Basic
variable {N ι} {A B : N.toSubmoduleModel.Sub ι}

private theorem rel_ne_top_of_mem (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) : N.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(N.fin A hA).1, (N.fin B hB).2⟩)
    (N.rel_triangle A (N.o.pow ι) B)

private theorem rel_sub_rel_of_common_lower_bound {D : N.toSubmoduleModel.Sub ι} (hA : A ∈ N.L ι) (hB : B ∈ N.L ι)
    (hD : D ∈ N.L ι) (h : D ≤ A) (h' : D ≤ B) :
    (N.rel A B).toReal - (N.rel B A).toReal = (N.rel A D).toReal - (N.rel B D).toReal := by
  have hI : A ⊓ B ∈ N.L ι := (N.L ι).infClosed hA hB
  have e1 := N.rel_add (le_inf h h') (inf_le_left : A ⊓ B ≤ A)
  have e2 := N.rel_add (le_inf h h') (inf_le_right : A ⊓ B ≤ B)
  rw [N.rel_refl] at e1
  rw [show N.rel B (A ⊓ B) = N.rel B A by rw [inf_comm]; exact N.rel_refl B A] at e2
  rw [e1, e2, ENNReal.toReal_add (rel_ne_top_of_mem hA hB) (rel_ne_top_of_mem hI hD),
    ENNReal.toReal_add (rel_ne_top_of_mem hB hA) (rel_ne_top_of_mem hI hD)]
  ring

private theorem volume_sub_volume_of_mem (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) :
    N.volume3 A - N.volume3 B = (N.rel A B).toReal - (N.rel B A).toReal := by
  have hO := N.base_mem_closed ι
  have hD : A ⊓ B ⊓ N.o.pow ι ∈ N.L ι := (N.L ι).infClosed ((N.L ι).infClosed hA hB) hO
  unfold volume3
  linarith [rel_sub_rel_of_common_lower_bound hA hO hD (inf_le_left.trans inf_le_left) inf_le_right,
    rel_sub_rel_of_common_lower_bound hB hO hD (inf_le_left.trans inf_le_right) inf_le_right,
    rel_sub_rel_of_common_lower_bound hA hB hD (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)]

private theorem volume_sub_of_le (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.volume3 A - N.volume3 B = (N.rel A B).toReal := by
  rw [volume_sub_volume_of_mem hA hB, N.rel_eq_zero_of_le h, ENNReal.toReal_zero, sub_zero]

private theorem rel_eq_ofReal_volume_sub_of_le (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.rel A B = ENNReal.ofReal (N.volume3 A - N.volume3 B) := by
  rw [volume_sub_of_le hA hB h, ENNReal.ofReal_toReal (rel_ne_top_of_mem hA hB)]

private theorem shift_zero2 (A : N.L ι) : N.shift 0 ι A = A :=
  (N.shift 0 ι).injective (by rw [← N.shift_add, add_zero])

private theorem volume_shift_of_nonneg {s : ℝ} (hs : 0 ≤ s) (A : N.L ι) :
    N.volume3 (N.shift s ι A).1 = N.volume3 A.1 + s * Fintype.card ι := by
  obtain ⟨hle, hrel⟩ := N.shift_closed s ι hs
  have h := volume_sub_of_le (N.shift s ι ⟨_, N.base_mem_closed ι⟩).2 (N.base_mem_closed ι) hle
  rw [hrel, ENNReal.toReal_ofReal (by positivity)] at h
  have h1 := volume_sub_volume_of_mem (N.shift s ι A).2 (N.shift s ι ⟨_, N.base_mem_closed ι⟩).2
  rw [N.shift5, N.shift5, ← volume_sub_volume_of_mem A.2 (N.base_mem_closed ι)] at h1
  linarith [height_origin N ι]
end Basic

variable {N ι} in
theorem volume_sup_add_inf (A B : N.L ι) :
    N.volume3 (A ⊔ B).1 + N.volume3 (A ⊓ B).1 = N.volume3 A.1 + N.volume3 B.1 := by
  have h1 := volume_sub_of_le (A ⊔ B).2 A.2 (le_sup_left : A ≤ A ⊔ B)
  have h2 := volume_sub_of_le B.2 (A ⊓ B).2 (inf_le_right : A ⊓ B ≤ B)
  erw [N.rel_sup_left_comm, ← N.rel_refl B.1, inf_comm] at h1
  linarith [h1.trans h2.symm]

theorem strictMono_volume : StrictMono fun A : N.L ι => N.volume3 A.1 := by
  intro A B hAB
  have := ENNReal.toReal_pos (fun h0 => hAB.not_ge (N.strict h0)) (rel_ne_top_of_mem B.2 A.2)
  dsimp only
  linarith [volume_sub_of_le B.2 A.2 hAB.le]

theorem exists_upper_bound_tendsto_volume (a : ℕ → N.L ι) (h : Monotone a)
    (hb : BddAbove (Set.range fun n => N.volume3 (a n).1)) :
    ∃ b : N.L ι, (∀ n, a n ≤ b) ∧ Tendsto (fun n => N.volume3 (a n).1) atTop (𝓝 (N.volume3 b.1)) := by
  obtain ⟨C, hC⟩ := hb
  have hsup : (⨆ n, N.rel (a n).1 (a 0).1) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C - N.volume3 (a 0).1)) (iSup_le fun n =>
      (rel_eq_ofReal_volume_sub_of_le (a n).2 (a 0).2 (h n.zero_le)).trans_le
        (ENNReal.ofReal_le_ofReal (by linarith [hC ⟨n, rfl⟩])))
  obtain ⟨B, hB1, hBLower2⟩ := N.complete.up (fun n => (a n).1) h hsup
  have hBMem5 : B ∈ N.L ι := N.closed _ B (fun n => (a n).2) (by simpa [hB1] using hBLower2)
  refine ⟨⟨B, hBMem5⟩, fun n => N.strict (hB1 n), ?_⟩
  convert (tendsto_const_nhds (x := N.volume3 B)).sub
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hBLower2) using 2
  · simp [← volume_sub_of_le hBMem5 (a _).2 (N.strict (hB1 _))]
  · simp

theorem exists_lower_bound_tendsto_volume (a : ℕ → N.L ι) (h : Antitone a)
    (hb : BddBelow (Set.range fun n => N.volume3 (a n).1)) :
    ∃ b : N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n => N.volume3 (a n).1) atTop (𝓝 (N.volume3 b.1)) := by
  obtain ⟨C, hC⟩ := hb
  have hsup : (⨆ n, N.rel (a 0).1 (a n).1) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := N.volume3 (a 0).1 - C)) (iSup_le fun n =>
      (rel_eq_ofReal_volume_sub_of_le (a 0).2 (a n).2 (h n.zero_le)).trans_le
        (ENNReal.ofReal_le_ofReal (by linarith [hC ⟨n, rfl⟩])))
  obtain ⟨B, hB1, hBLower2⟩ := N.complete.down (fun n => (a n).1) h hsup
  have hBMem5 : B ∈ N.L ι := N.closed _ B (fun n => (a n).2) (by simpa [hB1] using hBLower2)
  refine ⟨⟨B, hBMem5⟩, fun n => N.strict (hB1 n), ?_⟩
  convert (tendsto_const_nhds (x := N.volume3 B)).add
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hBLower2) using 2
  · simp [← volume_sub_of_le (a _).2 hBMem5 (N.strict (hB1 _))]
  · simp

theorem volume_shift2 (s : ℝ) (A : N.L ι) :
    N.volume3 (N.shift s ι A).1 = N.volume3 A.1 + s * Fintype.card ι := by
  rcases le_or_gt 0 s with hs | hs
  · exact volume_shift_of_nonneg hs A
  · have h := volume_shift_of_nonneg (neg_nonneg.2 hs.le) (N.shift s ι A)
    rw [← N.shift_add, neg_add_cancel, shift_zero2] at h
    linarith

instance : ShiftValuedLattice (N.L ι) where
  val A := N.volume3 A.1
  val_sup_add_val_inf2 := volume_sup_add_inf
  strict := strictMono_volume N ι
  up := exists_upper_bound_tendsto_volume N ι
  down := exists_lower_bound_tendsto_volume N ι
  rank := Fintype.card ι
  shift s := N.shift s ι
  shift_add s t := N.shift_add s t ι
  volumeShift := volume_shift2 N ι
  base := ⟨_, N.base_mem_closed ι⟩
  heightOrigin := height_origin N ι
  baseLeShift s hs := (N.shift_closed s ι hs).1

abbrev X := ImportedChain (N.L Unit)
section Laws
variable {N ι} {κ : Type} [Fintype κ]

theorem rel_ne_top (A B : N.L ι) : N.rel A.1 B.1 ≠ ∞ := rel_ne_top_of_mem A.2 B.2

theorem rel_eq_ofReal (A B : N.L ι) : N.rel A.1 B.1 = ENNReal.ofReal (ValuedLattice.rel A B) :=
  (N.rel_refl A.1 B.1).symm.trans (rel_eq_ofReal_volume_sub_of_le A.2 (A ⊓ B).2 inf_le_left)

theorem volume_sub_volume (A B : N.L ι) :
    N.volume3 A.1 - N.volume3 B.1 = (N.rel A.1 B.1).toReal - (N.rel B.1 A.1).toReal := volume_sub_volume_of_mem A.2 B.2

private theorem map_comap_eq_inf_ker {μ : Type} [Fintype μ] [DecidableEq ι] {j : Matrix ι μ R}
    {p : Matrix κ ι R} {r : Matrix μ ι R} {s : Matrix ι κ R} (h₃ : j * r + s * p = 1)
    (h₄ : p * j = 0) (X : N.toSubmoduleModel.Sub ι) : (X.comap2 j).map j = X ⊓ SubmoduleModel.Sub.comap2 p ⊥ := by
  rw [SubmoduleModel.Sub.map_comap_eq2, inf_comm]
  congr 1
  refine le_antisymm ?_ (SubmoduleModel.Sub.le_iff_pointwise.2 fun x hx => ?_)
  · rw [SubmoduleModel.Sub.map_le_iff_le_comap2, SubmoduleModel.Sub.comap_comap2, h₄, SubmoduleModel.Sub.comap_zero2]
  · have hp : act2 N.W p x = 0 := by simpa using SubmoduleModel.Sub.mem_comap2.1 hx
    refine SubmoduleModel.Sub.mem_map2.2 ⟨act2 N.W r x, by simp, ?_⟩
    simpa [arithmeticAction_add_apply, arithmeticAction_mul_apply, hp] using   congrArg (fun t => act2 N.W t x) h₃

private theorem pow_map_of_right_inverse [DecidableEq κ] {p : Matrix κ ι R} {s : Matrix ι κ R}
    (h : p * s = 1) (U : N.toSubmoduleModel.Sub Unit) : (U.pow ι).map p = U.pow κ := by
  refine le_antisymm (SubmoduleModel.Sub.le_iff_pointwise.2 fun y hy => ?_) ?_
  · obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hy
    rw [SubmoduleModel.Sub.mem_step_iff_fixed] at hx ⊢
    refine fun k => ?_
    convert Submodule.sum_mem (t := Finset.univ) _ fun i _ => Submodule.smul_mem _ (p k i) (hx i)
      using 1
    funext u
    simp [arithmeticAction_apply, Finset.sum_apply]
  · calc U.pow κ = ((U.pow κ).map s).map p := by rw [SubmoduleModel.Sub.map_map2, h, SubmoduleModel.Sub.map_one2]
      _ ≤ (U.pow ι).map p :=
        SubmoduleModel.Sub.map_mono2 p (SubmoduleModel.Sub.map_le_iff_le_comap2.2 (SubmoduleModel.Sub.comap_pow_of_left_inverse h U).ge)

theorem volume_eq_add_of_split {μ : Type} [Fintype μ] [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
    (j : Matrix ι μ R) (p : Matrix κ ι R) (r : Matrix μ ι R) (s : Matrix ι κ R) (h₁ : r * j = 1)
    (h₂ : p * s = 1) (h₃ : j * r + s * p = 1) (h₄ : p * j = 0) {A : N.toSubmoduleModel.Sub ι}
    (hA : A ∈ N.L ι) : N.volume3 A = N.volume3 (A.comap2 j) + N.volume3 (A.map p) := by
  have hO := N.base_mem_closed ι
  have hD : A ⊓ N.o.pow ι ∈ N.L ι := (N.L ι).infClosed hA hO
  have hj : ∀ {X}, X ∈ N.L ι → X.comap2 j ∈ N.L μ := fun hX => (N.map_mem' r j h₁).2 _ hX
  have hp : ∀ {X}, X ∈ N.L ι → X.map p ∈ N.L κ := fun hX => (N.map_mem' p s h₂).1 _ hX
  have key : ∀ {X}, X ∈ N.L ι → A ⊓ N.o.pow ι ≤ X → (N.rel X (A ⊓ N.o.pow ι)).toReal =
      (N.volume3 (X.map p) - N.volume3 ((A ⊓ N.o.pow ι).map p)) +
        (N.volume3 (X.comap2 j) - N.volume3 ((A ⊓ N.o.pow ι).comap2 j)) := by
    intro X hX hle
    rw [volume_sub_of_le (hp hX) (hp hD) (SubmoduleModel.Sub.map_mono2 p hle),
      volume_sub_of_le (hj hX) (hj hD) (SubmoduleModel.Sub.comap_mono2 j hle),
      ← ENNReal.toReal_add (rel_ne_top_of_mem (hp hX) (hp hD)) (rel_ne_top_of_mem (hj hX) (hj hD)),
      N.rel_eq_rel_map_add_rel_kernel p hle, ← map_comap_eq_inf_ker h₃ h₄, N.rel_map_eq_rel_comap j]
  have hKey := key hO inf_le_right
  rw [pow_map_of_right_inverse h₂, SubmoduleModel.Sub.comap_pow_of_left_inverse h₁, height_origin, height_origin] at hKey
  linarith [height_origin N ι, key hA inf_le_left,
    (volume_sub_volume_of_mem hA hO).trans (rel_sub_rel_of_common_lower_bound hA hO hD inf_le_left inf_le_right)]

private theorem comap_reindex_mem (e : κ ≃ ι) {X : N.toSubmoduleModel.Sub κ} (hX : X ∈ N.L κ) :
    X.comap2 (selectionMatrix R e) ∈ N.L ι := by
  classical
  exact (N.map_mem' (selectionMatrix R e.symm) (selectionMatrix R e)
    (by rw [selection_mul_selection, Equiv.self_comp_symm, selection_id])).2 X hX

private theorem stack_mem_of_equiv {J J' : Type} [Fintype J] [Fintype J'] (e : J ≃ J')
    (h : ∀ A : J → N.toSubmoduleModel.Sub ι, (∀ j, A j ∈ N.L ι) → SubmoduleModel.Sub.stack A ∈ N.L (ι × J))
    (A : J' → N.toSubmoduleModel.Sub ι) (hA : ∀ j, A j ∈ N.L ι) : SubmoduleModel.Sub.stack A ∈ N.L (ι × J') := by
  convert comap_reindex_mem ((Equiv.refl ι).prodCongr e) (h (A ∘ e) fun j => hA (e j)) using 1
  ext x
  simp [SubmoduleModel.Sub.mem_pi2, Function.comp_def, e.forall_congr_left]

private theorem stack_mem_option {J : Type} [Fintype J]
    (h : ∀ A : J → N.toSubmoduleModel.Sub ι, (∀ j, A j ∈ N.L ι) → SubmoduleModel.Sub.stack A ∈ N.L (ι × J))
    (A : Option J → N.toSubmoduleModel.Sub ι) (hA : ∀ j, A j ∈ N.L ι) :
    SubmoduleModel.Sub.stack A ∈ N.L (ι × Option J) := by
  convert comap_reindex_mem (((Equiv.refl ι).prodCongr (Equiv.optionEquivSumPUnit.{0} J)).trans
    ((Equiv.prodSumDistrib ι J PUnit).trans ((Equiv.refl _).sumCongr (Equiv.prodPUnit ι)))).symm
    (N.isClosed2 _ (h (A ∘ some) fun j => hA _) _ (hA none)) using 1
  ext x
  rw [SubmoduleModel.Sub.mem_pi2, SubmoduleModel.Sub.mem_comap_reindex, SubmoduleModel.Sub.mem_prod2, SubmoduleModel.Sub.mem_pi2]
  simp [Option.forall, and_comm]

theorem iInf_comap_mem {J : Type} [Fintype J] {A : J → N.toSubmoduleModel.Sub ι} (h : ∀ j, A j ∈ N.L ι) :
    SubmoduleModel.Sub.stack A ∈ N.L (ι × J) := by
  refine Fintype.induction_empty_option (P := fun J [Fintype J] => ∀ A : J → N.toSubmoduleModel.Sub ι,
    (∀ j, A j ∈ N.L ι) → SubmoduleModel.Sub.stack A ∈ N.L (ι × J)) ?_ ?_ (fun _ => stack_mem_option) J A h
  · intro α β _ e h
    let := Fintype.ofEquiv β e.symm
    exact stack_mem_of_equiv e h
  · intro A _
    convert N.base_mem_closed (ι × PEmpty) using 1
    ext x
    simp [Subsingleton.elim x 0, zero_mem]

theorem pow_mem_scaled_span {A : N.toSubmoduleModel.Sub Unit} (h : A ∈ N.L Unit) : A.pow ι ∈ N.L ι := by
  convert comap_reindex_mem (Equiv.punitProd ι) (iInf_comap_mem (J := ι) fun _ => h) using 1
  ext x
  rw [SubmoduleModel.Sub.mem_step_iff_fixed, SubmoduleModel.Sub.mem_comap_reindex, SubmoduleModel.Sub.mem_pi2]
  rfl
end Laws
end MeasuredLattice

end AuxiliaryTheory
