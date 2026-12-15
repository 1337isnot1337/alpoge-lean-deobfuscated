/- Reading edition
Defines finite matrix presentations of subobjects built from generators, kernel and
projection matrices, with evaluation, sum, block sum and meet operations, proving
evaluation compatibility, right-invertibility closure and dimension subtraction formulas.
-/

module
public import P.Analytic.L.LibraryRootAggregator
import P.Auxiliary.S.SubmoduleSystemMembershipBasics

@[expose] public section

open Matrix
noncomputable section
namespace AuxiliaryTheory.PresentationTheory
open SubmoduleModel SubmoduleModel.Sub
universe u

structure RankPresentation (R A ι : Type) : Type 1 where
  {ν μ : Type}
  [fintypeNu : Fintype ν]
  [fintypeMu : Fintype μ]
  a : ν → A
  k : Matrix μ ν R
  p : Matrix ι ν R
attribute [instance] RankPresentation.fintypeNu RankPresentation.fintypeMu

namespace RankPresentation
variable {R : Type} [CommRing R] {A ι κ : Type} [Fintype ι] [Fintype κ] {M : SubmoduleModel.{u} R}

def eval (d : RankPresentation R A ι) (U : A → M.Sub Unit) : M.Sub ι :=
  ((Sub.stack fun j => U (d.a j)).comap2 (selectionMatrix R Prod.snd) ⊓ comap2 d.k ⊥).map d.p

def IsRightInvertible (d : RankPresentation R A ι) : Prop := ∀ y z, ∃ x, act2 R d.k x = y ∧ act2 R d.p x = z

def gen (a : A) : RankPresentation R A Unit := ⟨fun _ : Unit => a, (0 : Matrix Empty Unit R), 1⟩
def map_const_bot (ι : Type) : RankPresentation R A ι := ⟨(Empty.elim : Empty → A), (0 : Matrix Empty Empty R), 0⟩
open Classical in
def pow (a : A) (ι : Type) [Fintype ι] : RankPresentation R A ι := ⟨fun _ : ι => a, (0 : Matrix Empty ι R), 1⟩
def map (t : Matrix κ ι R) (d : RankPresentation R A ι) : RankPresentation R A κ := ⟨d.a, d.k, t * d.p⟩
def sup2 (d d' : RankPresentation R A ι) : RankPresentation R A ι := ⟨Sum.elim d.a d'.a, fromBlocks d.k 0 0 d'.k, fromCols d.p d'.p⟩
def blockSum (d : RankPresentation R A ι) (d' : RankPresentation R A κ) : RankPresentation R A (ι ⊕ κ) :=
  ⟨Sum.elim d.a d'.a, fromBlocks d.k 0 0 d'.k, fromBlocks d.p 0 0 d'.p⟩
def infComap (t : Matrix κ ι R) (d : RankPresentation R A ι) (d' : RankPresentation R A κ) : RankPresentation R A ι :=
  ⟨Sum.elim d.a d'.a, fromRows (fromBlocks d.k 0 0 d'.k) (fromCols (t * d.p) (-d'.p)), fromCols d.p 0⟩

section Eval
private theorem sum_elim_eq_zero_iff {α β : Type} {f : α → M.W} {g : β → M.W} : Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 :=
  ⟨fun h => ⟨funext fun i => congrFun h (.inl i), funext fun i => congrFun h (.inr i)⟩,
    fun ⟨hf, hg⟩ => funext fun i => by cases i <;> simp [hf, hg]⟩

variable (U : A → M.Sub Unit)

theorem mem_eval_iff {d : RankPresentation R A ι} {y} : y ∈ (d.eval U).1 ↔
    ∃ x, (∀ j, (fun _ => x j) ∈ (U (d.a j)).1) ∧ act2 M.W d.k x = 0 ∧ act2 M.W d.p x = y := by
  constructor
  · rintro ⟨x, ⟨hU, hk⟩, rfl⟩
    exact ⟨x, Sub.mem_pi2.1 (Sub.mem_comap_reindex.1 hU), Sub.mem_bot2.1 hk, rfl⟩
  · rintro ⟨x, hU, hk, rfl⟩
    exact ⟨x, ⟨Sub.mem_comap_reindex.2 (Sub.mem_pi2.2 hU), Sub.mem_bot2.2 hk⟩, rfl⟩

theorem eval_gen (a : A) : (gen a).eval U = U a := Sub.ext fun y => by
  rw [mem_eval_iff]
  refine ⟨fun ⟨x, hx, _, e⟩ => ?_, fun hy => ⟨y, fun _ => hy, arithmeticAction_zero_apply y, arithmeticAction_one_apply y⟩⟩
  have one : act2 M.W (gen a).p x = x := arithmeticAction_one_apply (ι := Unit) x
  rw [← e, one]
  exact hx ()

theorem eval_bot2 : (map_const_bot ι).eval U = ⊥ := Sub.ext fun y => by
  rw [mem_eval_iff, Sub.mem_bot2]
  exact ⟨fun ⟨x, _, _, e⟩ => e ▸ arithmeticAction_zero_apply x, fun e => ⟨0, nofun, arithmeticAction_zero_apply _, e ▸ arithmeticAction_zero_apply _⟩⟩

theorem eval_pow2 (a : A) : (pow a ι).eval U = (U a).pow ι := Sub.ext fun y => by
  classical
  rw [mem_eval_iff, Sub.mem_step_iff_fixed]
  refine ⟨fun ⟨x, hx, _, e⟩ => ?_, fun hy => ⟨y, hy, arithmeticAction_zero_apply y, arithmeticAction_one_apply y⟩⟩
  rw [← e, show act2 M.W (pow a ι).p x = x from arithmeticAction_one_apply x]; exact hx

theorem eval_map2 (t : Matrix κ ι R) (d : RankPresentation R A ι) : (d.map t).eval U = (d.eval U).map t := (Sub.map_map2 t d.p _).symm

theorem eval_sup (d d' : RankPresentation R A ι) : (d.sup2 d').eval U = d.eval U ⊔ d'.eval U := Sub.ext fun y => by
  simp only [mem_eval_iff, Sub.mem_sup2, RankPresentation.sup2, arithmeticAction_fromBlocks, arithmeticAction_fromCols, arithmeticAction_zero_apply, add_zero, zero_add,
    sum_elim_eq_zero_iff]
  constructor
  · rintro ⟨x, hx, hk, rfl⟩
    exact ⟨_, ⟨_, fun j => hx (.inl j), hk.1, rfl⟩, _, ⟨_, fun j => hx (.inr j), hk.2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, hk, rfl⟩, _, ⟨x', hx', hk', rfl⟩, rfl⟩
    exact ⟨Sum.elim x x', Sum.rec hx hx', ⟨hk, hk'⟩, rfl⟩

theorem eval_blockSum (d : RankPresentation R A ι) (d' : RankPresentation R A κ) : (d.blockSum d').eval U = (d.eval U).blockSum (d'.eval U) := Sub.ext fun y => by
  simp only [mem_eval_iff, Sub.mem_prod2, RankPresentation.blockSum, arithmeticAction_fromBlocks, arithmeticAction_zero_apply, add_zero, zero_add, sum_elim_eq_zero_iff]
  constructor
  · rintro ⟨x, hx, hk, rfl⟩
    exact ⟨⟨_, fun j => hx (.inl j), hk.1, rfl⟩, ⟨_, fun j => hx (.inr j), hk.2, rfl⟩⟩
  · rintro ⟨⟨x, hx, hk, e⟩, ⟨x', hx', hk', e'⟩⟩
    refine ⟨Sum.elim x x', Sum.rec hx hx', ⟨hk, hk'⟩, funext fun i => ?_⟩
    cases i
    exacts [congrFun e _, congrFun e' _]

theorem eval_interComap (t : Matrix κ ι R) (d : RankPresentation R A ι) (d' : RankPresentation R A κ) :
    (d.infComap t d').eval U = d.eval U ⊓ (d'.eval U).comap2 t := Sub.ext fun y => by
  simp only [Sub.mem_inf2, Sub.mem_comap2, mem_eval_iff, RankPresentation.infComap, arithmeticAction_fromRows, arithmeticAction_fromBlocks, arithmeticAction_fromCols,
    arithmeticAction_zero_apply, add_zero, zero_add, sum_elim_eq_zero_iff, arithmeticAction_neg_apply, arithmeticAction_mul_apply, ← sub_eq_add_neg, sub_eq_zero]
  constructor
  · rintro ⟨x, hx, ⟨⟨hk, hk'⟩, e⟩, rfl⟩
    exact ⟨⟨_, fun j => hx (.inl j), hk, rfl⟩, ⟨_, fun j => hx (.inr j), hk', e.symm⟩⟩
  · rintro ⟨⟨x, hx, hk, rfl⟩, ⟨x', hx', hk', e⟩⟩
    exact ⟨Sum.elim x x', Sum.rec hx hx', ⟨⟨hk, hk'⟩, e.symm⟩, rfl⟩
end Eval

section IsRightInvertible
theorem gen_rightInvertible (a : A) : (gen a : RankPresentation R A Unit).IsRightInvertible := fun _ z => ⟨z, funext nofun, arithmeticAction_one_apply z⟩

omit [Fintype κ] in
theorem IsRightInvertible.map {t : Matrix κ ι R} (ht : Function.Surjective (act2 R t)) {d : RankPresentation R A ι} (h : d.IsRightInvertible) :
    (d.map t).IsRightInvertible := fun y z => by
  obtain ⟨w, rfl⟩ := ht z
  obtain ⟨x, hx, e⟩ := h y w
  exact ⟨x, hx, (arithmeticAction_mul_apply t d.p x).trans (congrArg _ e)⟩

omit [Fintype ι] [Fintype κ] in
theorem IsRightInvertible.blockSum {d : RankPresentation R A ι} {d' : RankPresentation R A κ} (h : d.IsRightInvertible) (h' : d'.IsRightInvertible) : (d.blockSum d').IsRightInvertible := by
  unfold RankPresentation.IsRightInvertible RankPresentation.blockSum
  intro y z
  obtain ⟨x, hx, e⟩ := h (fun i => y (.inl i)) (fun i => z (.inl i))
  obtain ⟨x', hx', e'⟩ := h' (fun i => y (.inr i)) (fun i => z (.inr i))
  refine ⟨Sum.elim x x', ?_, ?_⟩ <;> funext i <;> cases i <;> simp [arithmeticAction_fromBlocks, hx, hx', e, e']

theorem IsRightInvertible.infComap (t : Matrix κ ι R) {d : RankPresentation R A ι} {d' : RankPresentation R A κ} (h : d.IsRightInvertible) (h' : d'.IsRightInvertible) :
    (d.infComap t d').IsRightInvertible := by
  unfold RankPresentation.IsRightInvertible RankPresentation.infComap
  intro y z
  obtain ⟨x, hx, e⟩ := h (fun i => y (.inl (.inl i))) z
  obtain ⟨x', hx', e'⟩ := h' (fun i => y (.inl (.inr i))) (act2 R t z - fun i => y (.inr i))
  refine ⟨Sum.elim x x', funext fun i => ?_, ?_⟩
  · rcases i with (i | i) | i <;> simp [arithmeticAction_fromRows, arithmeticAction_fromBlocks, arithmeticAction_fromCols, arithmeticAction_neg_apply, arithmeticAction_mul_apply, hx, hx', e, e']
  · simp [arithmeticAction_fromCols, e]
end IsRightInvertible

theorem exists_normal_form (d : RankPresentation R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      (d.IsRightInvertible → Function.Surjective (act2 R (fromRows k p))) ∧ ∀ (M : SubmoduleModel.{u} R) (U : A → M.Sub Unit),
        d.eval U = (Sub.stack (fun j => U (a j)) ⊓ comap2 k ⊥).map p := by
  let e := Fintype.equivFin d.ν
  let f := Fintype.equivFin d.μ
  let E : Unit × Fin _ ≃ d.ν := (Equiv.punitProd _).trans e.symm
  refine ⟨_, _, d.a ∘ e.symm, d.k.submatrix f.symm E, d.p.submatrix id E, fun h w => ?_, fun M U => ?_⟩
  · obtain ⟨x, hx, hx'⟩ := h (fun i => w (.inl (f i))) (fun i => w (.inr i))
    refine ⟨x ∘ E, funext fun i => ?_⟩
    rcases i with i | i <;> simp [arithmeticAction_fromRows, arithmeticAction_submatrix, Function.comp_def, hx, hx']
  · refine Sub.ext fun y => ?_
    rw [mem_eval_iff, Sub.mem_map2]
    constructor
    · rintro ⟨x, hx, hk, rfl⟩
      refine ⟨x ∘ E, ⟨Sub.mem_pi2.2 fun j => hx _, Sub.mem_bot2.2 ?_⟩, ?_⟩
      · ext i
        simp [arithmeticAction_submatrix, Function.comp_def, hk]
      · simp [arithmeticAction_submatrix, Function.comp_def]
    · rintro ⟨x, ⟨hx, hk⟩, rfl⟩
      refine ⟨x ∘ E.symm, fun j => ?_, funext fun i => ?_, (arithmeticAction_submatrix d.p id E x).symm⟩
      · have := Sub.mem_pi2.1 hx (e j)
        rw [Function.comp_apply, e.symm_apply_apply] at this
        exact this
      · simpa [arithmeticAction_submatrix] using congrFun (Sub.mem_bot2.1 (Sub.mem_comap2.1 hk)) (f i)
end RankPresentation

theorem volume_ker_map_eq_sub {R : Type} [CommRing R] (N : MeasuredLattice.{u} R) {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : N.toSubmoduleModel.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) (h : S.map (fromRows k p) ∈ N.L (κ ⊕ ι)) :
    N.volume3 ((S ⊓ comap2 k ⊥).map p) = N.volume3 (S.map (fromRows k p)) - N.volume3 (S.map k) := by
  classical
  have e : (S.map (fromRows k p)).comap2 (fromRows (0 : Matrix κ ι R) 1) = (S ⊓ comap2 k ⊥).map p := by
    refine Sub.ext fun y => ⟨fun ⟨x, hx, e⟩ => ?_, fun ⟨x, ⟨hx, hk⟩, e⟩ => ⟨x, hx, ?_⟩⟩
    · rw [arithmeticAction_fromRows, arithmeticAction_fromRows, arithmeticAction_zero_apply, arithmeticAction_one_apply] at e
      exact ⟨x, ⟨hx, Sub.mem_bot2.2 (funext fun i => congrFun e (.inl i))⟩, funext fun i => congrFun e (.inr i)⟩
    · rw [arithmeticAction_fromRows, arithmeticAction_fromRows, arithmeticAction_zero_apply, arithmeticAction_one_apply, ← e, Sub.mem_bot2.1 (Sub.mem_comap2.1 hk)]
  have key := N.volume_eq_add_of_split (fromRows (0 : Matrix κ ι R) 1) (fromCols (1 : Matrix κ κ R) 0) (fromCols (0 : Matrix ι κ R) 1)
    (fromRows (1 : Matrix κ κ R) 0) (by simp [fromCols_mul_fromRows]) (by simp [fromCols_mul_fromRows])
    (by rw [fromRows_mul_fromCols, fromRows_mul_fromCols, fromBlocks_add]; simp [fromBlocks_one])
    (by simp [fromCols_mul_fromRows]) h
  rw [e, Sub.map_map2, fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero] at key
  linarith

theorem dim_map_inf_ker_eq_dim_sub {R : Type} [CommRing R] {M : FiniteRankModel.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : M.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) :
    FiniteRankModel.size2 ((S ⊓ comap2 k ⊥).map p : M.Sub ι) =
      FiniteRankModel.size2 (S.map (fromRows k p) : M.Sub _) - FiniteRankModel.size2 (S.map k : M.Sub κ) := by
  have e₁ := FiniteRankModel.dim_eq_map_add_ker k S
  have e₂ := FiniteRankModel.dim_eq_map_add_ker (fromRows k p) S
  have e₃ := FiniteRankModel.dim_eq_map_add_ker p (S ⊓ comap2 k ⊥)
  have : S ⊓ comap2 k ⊥ ⊓ comap2 p ⊥ = S ⊓ comap2 (fromRows k p) ⊥ := Sub.ext fun x => by
    simp only [Sub.mem_inf2, Sub.mem_comap2, Sub.mem_bot2, arithmeticAction_fromRows, RankPresentation.sum_elim_eq_zero_iff, and_assoc]
  rw [this] at e₃
  linarith

end AuxiliaryTheory.PresentationTheory
