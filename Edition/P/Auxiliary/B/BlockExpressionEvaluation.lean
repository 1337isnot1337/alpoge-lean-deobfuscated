/- Reading edition
Proves BlockExpr (gen, blockSum, map, infComap) is monotone, gives V.pow on constants,
and bounds M.rel and AsymptoticallyLe additively. For right-invertible fromRows k p,
V.pow ι ≤ P, splits M.rel (P.map (fromRows k p)) (V.pow (μ ⊕ κ)) via k and ker k.
-/

module

public import P.Auxiliary.S.SubmoduleExpressionNormalForms
public import P.Auxiliary.M.MeasuredSubmodulePowersAndRelativeBounds
public import P.Auxiliary.A.AsymptoticOrderFromRelativeBounds

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory
universe u
variable {R : Type} [CommRing R] {A B : Type} {ι κ : Type} [Fintype ι] [Fintype κ]
open SubmoduleModel SubmoduleModel.Sub

omit [Fintype κ] in
theorem isRightInvertible_iff_exists_mul [DecidableEq κ] {t : Matrix κ ι R} : IsRightInvertible t ↔ ∃ s : Matrix ι κ R, t * s = 1 := by
  refine exists_congr fun s => ?_
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun j j' => ?_
  rw [Matrix.one_apply]
  congr!

omit [Fintype κ] in
theorem isRightInvertible_of_injective {f : κ → ι} (hf : Function.Injective f) : IsRightInvertible (coordinateMatrix R f) := by
  classical
  exact ⟨(coordinateMatrix R f).transpose, fun j j' => by rw [coordinateMatrix_mul_transpose hf, Matrix.one_apply]⟩

theorem isRightInvertible_fromCols_one [DecidableEq κ] (t : Matrix κ ι R) : IsRightInvertible (Matrix.fromCols t (1 : Matrix κ κ R)) :=
  isRightInvertible_iff_exists_mul.2 ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩

theorem SubmoduleModel.Sub.map_pow_of_isRightInvertible {M : SubmoduleModel.{u} R} {t : Matrix κ ι R} (h : IsRightInvertible t) (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U := by
  classical
  obtain ⟨s, hs⟩ := isRightInvertible_iff_exists_mul.1 h
  exact map_pow2 hs U

namespace BlockExpr

def mapGenerators (f : A → B) : ∀ {ι : Type} [Fintype ι], BlockExpr R A ι → BlockExpr R B ι
  | _, _, .gen a => .gen (f a)
  | _, _, @BlockExpr.blockSum _ _ _ _ _ _ _ e e' => .blockSum (e.mapGenerators f) (e'.mapGenerators f)
  | _, _, @BlockExpr.map _ _ _ _ _ _ _ t h e => .map t h (e.mapGenerators f)
  | _, _, @BlockExpr.infComap _ _ _ _ _ _ _ t e e' => .infComap t (e.mapGenerators f) (e'.mapGenerators f)

variable {M : SubmoduleModel.{u} R}

theorem eval_mapGenerators (f : A → B) (U : B → M.Sub Unit) (e : BlockExpr R A ι) : (e.mapGenerators f).eval U = e.eval (U ∘ f) := by
  induction e with
  | gen a => rfl
  | blockSum e e' ih ih' => simp only [mapGenerators, eval, ih, ih']
  | map t h e ih => simp only [mapGenerators, eval, ih]
  | infComap t e e' ih ih' => simp only [mapGenerators, eval, ih, ih']

theorem eval_mono2 {U V : A → M.Sub Unit} (h : ∀ a, U a ≤ V a) (e : BlockExpr R A ι) : e.eval U ≤ e.eval V := by
  induction e with
  | gen a => exact h a
  | blockSum e e' ih ih' => exact prod_mono2 ih ih'
  | map t _ e ih => exact map_mono2 t ih
  | infComap t e e' ih ih' => exact inf_le_inf ih (comap_mono2 t ih')

theorem eval_const_eq_pow (V : M.Sub Unit) (e : BlockExpr R A ι) : e.eval (fun _ => V) = V.pow ι := by
  induction e with
  | gen a => exact (pow_unit V).symm
  | blockSum e e' ih ih' => rw [eval, ih, ih', pow_sum_eq_block_sum]
  | map t h e ih => rw [eval, ih, map_pow_of_isRightInvertible h]
  | infComap t e e' ih ih' => rw [eval, ih, ih', inf_eq_left.2 (map_le_iff_le_comap2.1 (map_pow_le t V))]

theorem nonempty_of_generator (a : A) (ι : Type) [Fintype ι] : Nonempty (BlockExpr R A ι) := by
  refine Fintype.induction_empty_option (P := fun ι _ => Nonempty (BlockExpr R A ι)) ?_ ?_ ?_ ι
  · intro α β _ e ⟨x⟩
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact ⟨x.map _ (isRightInvertible_of_injective e.symm.injective)⟩
  · exact ⟨(BlockExpr.gen a).map _ (isRightInvertible_of_injective (f := PEmpty.elim) fun x => x.elim)⟩
  · intro α _ ⟨x⟩
    exact ⟨(x.blockSum (.gen a)).map _ (isRightInvertible_of_injective (Equiv.optionEquivSumPUnit.{0} α).injective)⟩

theorem exists_eval_eq_pow (a : A) (ι : Type) [Fintype ι] :
    ∃ e : BlockExpr R A ι, ∀ (M : SubmoduleModel.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι := by
  obtain ⟨e⟩ := nonempty_of_generator (R := R) a ι
  exact ⟨e.mapGenerators fun _ => a, fun M U => by rw [eval_mapGenerators]; exact eval_const_eq_pow (U a) e⟩

theorem exists_rel_eval_le_sum (e : BlockExpr R A ι) : ∃ l : List A, ∀ (M : MeasuredSystem.{u} R) (U V : A → M.toSubmoduleModel.Sub Unit),
    M.rel (e.eval U) (e.eval V) ≤ (l.map fun a => M.rel (U a) (V a)).sum := by
  induction e with
  | gen a => exact ⟨[a], fun M U V => by simp [eval]⟩
  | blockSum e e' ih ih' =>
    obtain ⟨l, h⟩ := ih
    obtain ⟨l', h'⟩ := ih'
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append, eval, eval, M.rel_blockSum]
    exact add_le_add (h M U V) (h' M U V)
  | map t _ e ih =>
    obtain ⟨l, h⟩ := ih
    exact ⟨l, fun M U V => (M.rel_map_le t _ _).trans (h M U V)⟩
  | infComap t e e' ih ih' =>
    obtain ⟨l, h⟩ := ih
    obtain ⟨l', h'⟩ := ih'
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append]
    exact (M.rel_inf_le_add _ _ _ _).trans (add_le_add (h M U V) ((M.rel_comap_le t _ _).trans (h' M U V)))

variable {M : MeasuredSystem.{u} R}

theorem rel_eval_ne_top {U V : A → M.toSubmoduleModel.Sub Unit} (h : ∀ a, M.rel (U a) (V a) ≠ ∞) (e : BlockExpr R A ι) :
    M.rel (e.eval U) (e.eval V) ≠ ∞ := by
  obtain ⟨l, hl⟩ := e.exists_rel_eval_le_sum
  refine ne_top_of_le_ne_top ?_ (hl M U V)
  clear hl
  induction l with
  | nil => simp
  | cons a l ih => simpa using ⟨h a, ih⟩

theorem asymptoticallyLe_eval {α : Type} {l : Filter α} {U V : α → A → M.toSubmoduleModel.Sub Unit}
    (h : ∀ a, M.AsymptoticallyLe l (fun x => U x a) fun x => V x a) (e : BlockExpr R A ι) :
    M.AsymptoticallyLe l (fun x => e.eval (U x)) fun x => e.eval (V x) := by
  obtain ⟨s, hs⟩ := e.exists_rel_eval_le_sum
  refine .of_eventually_le_tendsto_zero ?_ (.of_forall fun x => hs M (U x) (V x))
  simpa using tendsto_list_sum s fun a _ => h a

theorem eventually_pow_le_eval {M : SubmoduleModel.{u} R} {α : Type} {l : Filter α} {V : α → M.Sub Unit}
    {U : α → A → M.Sub Unit} (h : ∀ a, ∀ᶠ x in l, V x ≤ U x a) (e : BlockExpr R A ι) :
    ∀ᶠ x in l, (V x).pow ι ≤ e.eval (U x) := by
  induction e with
  | gen a => exact (h a).mono fun x hx => (pow_unit _).trans_le hx
  | blockSum e e' ih ih' => exact (ih.and ih').mono fun x hx => (pow_sum_eq_block_sum _).trans_le (prod_mono2 hx.1 hx.2)
  | map t ht e ih => exact ih.mono fun x hx => (map_pow_of_isRightInvertible ht _).symm.trans_le (map_mono2 t hx)
  | infComap t e e' ih ih' =>
    exact (ih.and ih').mono fun x hx => le_inf hx.1 ((map_le_iff_le_comap2.1 (map_pow_le t _)).trans (comap_mono2 t hx.2))
end BlockExpr

theorem MeasuredSystem.rel_map_fromRows_eq_add (M : MeasuredSystem.{u} R) {μ : Type} [Fintype μ] {k : Matrix μ ι R} {p : Matrix κ ι R}
    (h : IsRightInvertible (Matrix.fromRows k p)) {P : M.toSubmoduleModel.Sub ι} {V : M.toSubmoduleModel.Sub Unit} (hV : V.pow ι ≤ P) :
    M.rel (P.map (Matrix.fromRows k p)) (V.pow _) =
      M.rel (P.map k) (V.pow μ) + M.rel ((P ⊓ comap2 k ⊥).map p) (V.pow κ) := by
  classical
  have hle : V.pow (μ ⊕ κ) ≤ P.map (Matrix.fromRows k p) := (map_pow_of_isRightInvertible h V).symm.trans_le (map_mono2 _ hV)
  have hfst : (P.map (Matrix.fromRows k p)).map (coordinateMatrix R Sum.inl) = P.map k := by
    rw [Sub.map_map2, coordinateMatrix_mul]; rfl
  have hMapInfEq : P.map (Matrix.fromRows k p) ⊓ comap2 (coordinateMatrix R Sum.inl) ⊥ =
      ((P ⊓ comap2 k ⊥).map p).map (Matrix.fromRows 0 1) := by
    rw [← map_inf_comap, Sub.comap_comap2, coordinateMatrix_mul, Sub.map_map2, Matrix.fromRows_mul, Matrix.zero_mul,
      Matrix.one_mul]
    refine ext2 fun y => exists_congr fun x => and_congr_right fun hx => ?_
    rw [matrixAction_fromRows, matrixAction_fromRows, matrixAction_zero_apply, show matrixAction M.W k x = 0 from hx.2]
  have hsplit : Matrix.fromCols (0 : Matrix κ μ R) (1 : Matrix κ κ R) *
      Matrix.fromRows (0 : Matrix μ κ R) (1 : Matrix κ κ R) = 1 := by
    simp [Matrix.fromCols_mul_fromRows]
  rw [M.rel_eq_rel_map_add_rel_kernel (coordinateMatrix R Sum.inl) hle, hfst, map_pow_of_isRightInvertible (isRightInvertible_of_injective Sum.inl_injective), hMapInfEq,
    M.rel_map_eq_rel_comap (Matrix.fromRows 0 1), comap_pow_of_left_inverse hsplit]

end AuxiliaryTheory
