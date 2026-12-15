/- Reading edition
Develops formal block expressions built from generators, block sums, maps and comaps,
showing right invertibility criteria, monotone evaluation, realizability of tensor powers
and controlled relative-rank and approximation bounds.
-/

module
public import P.Auxiliary.L.LatticeExpressionNormalForms
public import P.Auxiliary.P.PowersOfSubspacesRelativeDimension
public import P.Auxiliary.A.AsymptoticRelationalDefect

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
  refine exists_congr fun s => ⟨fun h => Matrix.ext fun j j' => ?_, fun h j j' => ?_⟩ <;>
    by_cases hj : j = j' <;> simp_all [Matrix.one_apply]

omit [Fintype κ] in
theorem isRightInvertible_of_injective {f : κ → ι} (hf : Function.Injective f) : IsRightInvertible (coordinateMatrix R f) := by
  classical exact isRightInvertible_iff_exists_mul.2 ⟨_, coordinateMatrix_mul_transpose hf⟩

theorem isRightInvertible_fromCols_one [DecidableEq κ] (t : Matrix κ ι R) : IsRightInvertible (Matrix.fromCols t (1 : Matrix κ κ R)) :=
  isRightInvertible_iff_exists_mul.2 ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩

theorem SubmoduleModel.Sub.map_pow_of_isRightInvertible {M : SubmoduleModel.{u} R} {t : Matrix κ ι R} (h : IsRightInvertible t) (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U := by
  classical
  obtain ⟨s, hs⟩ := isRightInvertible_iff_exists_mul.1 h
  exact map_pow_of_mul_eq_one hs U

private theorem rel_comap_le (M : MeasuredSystem.{u} R) (t : Matrix κ ι R) (B B' : M.toSubmoduleModel.Sub κ) :
    M.rel (B.comap2 t) (B'.comap2 t) ≤ M.rel B B' := by
  rw [← M.rel_map t (B.comap2 t) B', ← M.rel_sup_left B B']
  exact M.rel_mono_left (sup_le_sup_right (map_comap_le2 t B) _) _

namespace BlockExpr
def mapGenerators (f : A → B) : ∀ {ι : Type} [Fintype ι], BlockExpr R A ι → BlockExpr R B ι
  | _, _, .gen a => .gen (f a)
  | _, _, @BlockExpr.blockSum _ _ _ _ _ _ _ e e' => .blockSum (e.mapGenerators f) (e'.mapGenerators f)
  | _, _, @BlockExpr.map _ _ _ _ _ _ _ t h e => .map t h (e.mapGenerators f)
  | _, _, @BlockExpr.infComap _ _ _ _ _ _ _ t e e' => .infComap t (e.mapGenerators f) (e'.mapGenerators f)

variable {M : SubmoduleModel.{u} R}
theorem eval_mapGenerators (f : A → B) (U : B → M.Sub Unit) (e : BlockExpr R A ι) : (e.mapGenerators f).eval U = e.eval (U ∘ f) := by
  induction e <;> simp only [mapGenerators, eval, Function.comp_apply, *]

theorem eval_mono2 {U V : A → M.Sub Unit} (h : ∀ a, U a ≤ V a) (e : BlockExpr R A ι) : e.eval U ≤ e.eval V := by
  induction e with
  | gen a => exact h a
  | blockSum _ _ ih ih' => exact Sub.prod_mono2 ih ih'
  | map t _ _ ih => exact Sub.map_mono2 t ih
  | infComap t _ _ ih ih' => exact inf_le_inf ih (Sub.comap_mono2 t ih')

theorem eval_const_eq_pow (V : M.Sub Unit) (e : BlockExpr R A ι) : e.eval (fun _ => V) = V.pow ι := by
  induction e with
  | gen a => exact (pow_unit V).symm
  | blockSum _ _ ih ih' => simp only [eval, ih, ih', pow_sum_eq_block_sum]
  | map t h _ ih =>
    simp only [eval, ih]
    exact SubmoduleModel.Sub.map_pow_of_isRightInvertible h V
  | infComap t _ _ ih ih' =>
    simp only [eval, ih, ih']
    exact inf_eq_left.2 (Sub.map_le_iff_le_comap2.1 (map_pow_le t V))

private theorem exists_pow_expr_of_injective (a : A) {ι κ : Type} [Fintype ι] [Fintype κ] {f : κ → ι}
    (hf : Function.Injective f) (he : ∃ e : BlockExpr R A ι, ∀ (M : SubmoduleModel.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι) :
    ∃ e : BlockExpr R A κ, ∀ (M : SubmoduleModel.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow κ :=
  let ⟨e, he⟩ := he
  ⟨.map _ (isRightInvertible_of_injective hf) e, fun M U => by
    simp only [eval, he]
    exact SubmoduleModel.Sub.map_pow_of_isRightInvertible (isRightInvertible_of_injective hf) _⟩

theorem exists_eval_eq_pow (a : A) (ι : Type) [Fintype ι] :
    ∃ e : BlockExpr R A ι, ∀ (M : SubmoduleModel.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι := by
  refine Fintype.induction_empty_option
    (P := fun ι _ => ∃ e : BlockExpr R A ι, ∀ (M : SubmoduleModel.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι)
    (fun α β _ e h => ?_) (exists_pow_expr_of_injective a (f := PEmpty.elim) (fun x => x.elim)
      ⟨.gen a, fun M U => (pow_unit _).symm⟩) (fun α _ ⟨e, he⟩ => ?_) ι
  · let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact exists_pow_expr_of_injective a e.symm.injective h
  · refine exists_pow_expr_of_injective a (Equiv.optionEquivSumPUnit.{0} α).injective
      ⟨e.blockSum (.gen a), fun M U => ?_⟩
    simp only [eval, he, pow_sum_eq_block_sum, pow_unit]

theorem nonempty_of_generator (a : A) (ι : Type) [Fintype ι] : Nonempty (BlockExpr R A ι) :=
  (exists_eval_eq_pow.{0} (R := R) a ι).elim fun e _ => ⟨e⟩

theorem exists_rel_eval_le_sum (e : BlockExpr R A ι) : ∃ l : List A, ∀ (M : MeasuredSystem.{u} R) (U V : A → M.toSubmoduleModel.Sub Unit),
    M.rel (e.eval U) (e.eval V) ≤ (l.map fun a => M.rel (U a) (V a)).sum := by
  induction e with
  | gen a => exact ⟨[a], fun M U V => by simp [eval]⟩
  | blockSum _ _ ih ih' =>
    obtain ⟨⟨l, hl⟩, ⟨l', hl'⟩⟩ := And.intro ih ih'
    refine ⟨l ++ l', fun M U V => ?_⟩
    simp only [eval, M.rel_blockSum, List.map_append, List.sum_append]
    exact add_le_add (hl M U V) (hl' M U V)
  | map t _ _ ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨l, fun M U V => le_trans ?_ (hl M U V)⟩
    simp only [eval, M.rel_map_map]
    exact M.rel_anti_right _ le_sup_left
  | infComap t _ _ ih ih' =>
    obtain ⟨⟨l, hl⟩, ⟨l', hl'⟩⟩ := And.intro ih ih'
    refine ⟨l ++ l', fun M U V => (M.rel_inf_le_add _ _ _ _).trans ?_⟩
    simp only [List.map_append, List.sum_append]
    exact add_le_add (hl M U V) ((rel_comap_le M t _ _).trans (hl' M U V))

variable {M : MeasuredSystem.{u} R}
theorem rel_eval_ne_top {U V : A → M.toSubmoduleModel.Sub Unit} (h : ∀ a, M.rel (U a) (V a) ≠ ∞) (e : BlockExpr R A ι) :
    M.rel (e.eval U) (e.eval V) ≠ ∞ := by
  obtain ⟨s, hs⟩ := exists_rel_eval_le_sum e
  refine ne_top_of_le_ne_top ?_ (hs M U V)
  clear hs
  induction s with
  | nil => simp
  | cons a s ih => simpa only [List.map_cons, List.sum_cons] using ENNReal.add_ne_top.2 ⟨h a, ih⟩

theorem controlledApprox_eval {α : Type} {l : Filter α} {U V : α → A → M.toSubmoduleModel.Sub Unit}
    (h : ∀ a, M.ControlledApprox l (fun x => U x a) fun x => V x a) (e : BlockExpr R A ι) :
    M.ControlledApprox l (fun x => e.eval (U x)) fun x => e.eval (V x) := by
  obtain ⟨s, hs⟩ := exists_rel_eval_le_sum e
  refine MeasuredSystem.ControlledApprox.of_eventually_le_tendsto_zero ?_ (.of_forall fun x => hs M (U x) (V x))
  clear hs
  induction s with
  | nil => simpa using (tendsto_const_nhds : Tendsto (fun _ : α => (0 : ℝ≥0∞)) l (𝓝 0))
  | cons a s ih => simpa only [List.map_cons, List.sum_cons, add_zero] using (h a).add ih

theorem eventually_pow_le_eval {M : SubmoduleModel.{u} R} {α : Type} {l : Filter α} {V : α → M.Sub Unit}
    {U : α → A → M.Sub Unit} (h : ∀ a, ∀ᶠ x in l, V x ≤ U x a) (e : BlockExpr R A ι) :
    ∀ᶠ x in l, (V x).pow ι ≤ e.eval (U x) := by
  induction e with
  | gen a => simpa only [eval, pow_unit] using h a
  | blockSum _ _ ih ih' =>
    exact (ih.and ih').mono fun x hx => (pow_sum_eq_block_sum _).trans_le (Sub.prod_mono2 hx.1 hx.2)
  | map t ht _ ih =>
    exact ih.mono fun x hx => (SubmoduleModel.Sub.map_pow_of_isRightInvertible ht _).symm.trans_le (Sub.map_mono2 t hx)
  | infComap t _ _ ih ih' =>
    exact (ih.and ih').mono fun x hx =>
      le_inf hx.1 ((Sub.map_le_iff_le_comap2.1 (map_pow_le t _)).trans (Sub.comap_mono2 t hx.2))
end BlockExpr

theorem MeasuredSystem.rel_map_fromRows_eq_add (M : MeasuredSystem.{u} R) {μ : Type} [Fintype μ] {k : Matrix μ ι R} {p : Matrix κ ι R}
    (h : IsRightInvertible (Matrix.fromRows k p)) {P : M.toSubmoduleModel.Sub ι} {V : M.toSubmoduleModel.Sub Unit} (hV : V.pow ι ≤ P) :
    M.rel (P.map (Matrix.fromRows k p)) (V.pow _) =
      M.rel (P.map k) (V.pow μ) + M.rel ((P ⊓ comap2 k ⊥).map p) (V.pow κ) := by
  classical
  have hk : coordinateMatrix R (Sum.inl : μ → μ ⊕ κ) * Matrix.fromRows k p = k := by ext; simp [coordinateMatrix_mul]
  have hp : coordinateMatrix R (Sum.inr : κ → μ ⊕ κ) * Matrix.fromRows k p = p := by ext; simp [coordinateMatrix_mul]
  have hB : V.pow (μ ⊕ κ) ≤ P.map (Matrix.fromRows k p) :=
    (SubmoduleModel.Sub.map_pow_of_isRightInvertible h V).symm.trans_le (Sub.map_mono2 _ hV)
  set K := comap2 (coordinateMatrix R (Sum.inl : μ → μ ⊕ κ)) (⊥ : M.toSubmoduleModel.Sub μ)
  have hInfEqBot : K ⊓ comap2 (coordinateMatrix R Sum.inr) ⊥ = ⊥ :=
    le_bot_iff.1 fun x hx => Sub.mem_bot2.2 <| funext fun j => by
      rw [mem_inf2, mem_comap_coordinateMatrix, mem_comap_coordinateMatrix, Sub.mem_bot2, Sub.mem_bot2] at hx
      rcases j with i | i
      exacts [congrFun hx.1 i, congrFun hx.2 i]
  have hV' : (V.pow (μ ⊕ κ) ⊓ K).map (coordinateMatrix R Sum.inr) = V.pow κ := by
    refine le_antisymm ((Sub.map_mono2 _ inf_le_left).trans (map_pow_le _ _)) fun y hy => ?_
    refine ⟨Sum.elim 0 y, ⟨mem_step_iff_fixed.2 fun j => ?_, mem_comap_coordinateMatrix.2 (Sub.mem_bot2.2 rfl)⟩,
      by rw [coordinateMatrix_action]; rfl⟩
    rcases j with i | i
    exacts [V.1.zero_mem, mem_step_iff_fixed.1 hy i]
  rw [M.rel_eq_rel_map_add_rel_kernel (coordinateMatrix R (Sum.inl : μ → μ ⊕ κ)) hB, Sub.map_map2, hk,
    SubmoduleModel.Sub.map_pow_of_isRightInvertible (isRightInvertible_of_injective Sum.inl_injective)]
  congr 1
  rw [M.rel_eq_of_inf_eq (B' := V.pow _ ⊓ K) (le_antisymm (le_inf inf_le_left (le_inf inf_le_right
      (inf_le_left.trans inf_le_right))) (inf_le_inf_left _ inf_le_left)),
    ← M.rel_map_map_of_inf_kernel_eq_bot (coordinateMatrix R (Sum.inr : κ → μ ⊕ κ))
      (le_bot_iff.1 ((inf_le_inf_right _ (sup_le inf_le_right inf_le_right)).trans hInfEqBot.le)),
    ← Sub.map_inf_comap, Sub.comap_comap2, hk, Sub.map_map2, hp, hV']

end AuxiliaryTheory
