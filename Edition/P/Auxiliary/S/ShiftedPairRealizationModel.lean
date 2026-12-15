/- Reading edition
Builds a shifted model on pairs in T × ℝ from a realization, computing relative sizes of
matrix spans and level subspaces and verifying shift invariance, monotonicity, finiteness
and normalization.
-/

module

public import P.Auxiliary.S.ShiftDataRealizationExistence
public import P.Auxiliary.S.ShiftGeneratedMeasuredModel

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory
universe u
open SubmoduleModel SubmoduleModel.Sub BlockExpr

namespace SubmoduleModel.Sub
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem span_fromCols_eq_sup (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    span_bounded_elements_eq_top (Matrix.fromCols v v') (Sum.elim U U') = span_bounded_elements_eq_top v U ⊔ span_bounded_elements_eq_top v' U' := by
  rw [span_bounded_elements_eq_top, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem span_pointwise_sup (v : Matrix ρ κ R) (U U' : κ → M.Sub Unit) :
    span_bounded_elements_eq_top v (fun i => U i ⊔ U' i) = span_bounded_elements_eq_top v U ⊔ span_bounded_elements_eq_top v U' := by
  rw [combine_eq_stack_map, combine_eq_stack_map, combine_eq_stack_map, pi_sup]
  exact Sub.map_sup2 _ _ _

theorem span_const_eq_pow {v : Matrix ρ κ R} (h : IsRightInvertible v) (V : M.Sub Unit) : span_bounded_elements_eq_top v (fun _ => V) = V.pow ρ := by
  have hpi : stack (fun _ : κ => V) = V.pow (Unit × κ) :=
    ext2 fun x => by simp only [mem_pi2, mem_step_iff_fixed, Prod.forall, Unique.forall_iff]
  obtain ⟨s, hs⟩ := h
  rw [combine_eq_stack_map, hpi]
  refine map_pow_of_isRightInvertible ⟨fun p j => s p.2 j, fun j j' => Eq.trans ?_ (hs j j')⟩ V
  exact (Fintype.sum_prod_type _).trans (Fintype.sum_unique _)
end SubmoduleModel.Sub

namespace ShiftData
variable {T : Type} [Preorder T] {τ : ShiftData T}

def shiftPair (τ : ShiftData T) (ϑ : ℝ) (p : T × ℝ) : T × ℝ := (τ.sh ϑ p.1, p.2 - ϑ)

namespace Realization2
variable (R : τ.Realization2) {ρ κ : Type} [Fintype ρ] [Fintype κ]

def CoordPolynomial (φ : ℝ) : R.N.toSubmoduleModel.Sub Unit := R.U (τ.sh (-φ) τ.o)
def pairSub (p : T × ℝ) : R.N.toSubmoduleModel.Sub Unit := R.U p.1 ⊔ R.CoordPolynomial p.2

theorem U_shift_shift (ϑ outerShift : ℝ) (l : T) : R.U (τ.sh outerShift (τ.sh ϑ l)) = R.U (τ.sh (ϑ + outerShift) l) :=
  le_antisymm (R.mono (τ.shift_shift_equiv_shift_add ϑ outerShift l).1) (R.mono (τ.shift_shift_equiv_shift_add ϑ outerShift l).2)

theorem U_shift_zero (l : T) : R.U (τ.sh 0 l) = R.U l :=
  le_antisymm (R.mono (τ.shift_zero_le l)) (R.mono (τ.le_shift_of_nonneg 0 le_rfl l))

theorem level_sub_eq_U_shift (φ ϑ : ℝ) : R.CoordPolynomial (φ - ϑ) = R.U (τ.sh ϑ (τ.sh (-φ) τ.o)) := by
  rw [U_shift_shift, CoordPolynomial, neg_sub, sub_eq_neg_add]

theorem level_antitone : Antitone R.CoordPolynomial := fun φ φ' h => by
  have := R.mono (τ.le_shift_of_nonneg (φ' - φ) (sub_nonneg.2 h) (τ.sh (-φ') τ.o))
  rwa [← level_sub_eq_U_shift, sub_sub_cancel] at this

theorem pairSub_shiftPair (ϑ : ℝ) (p : T × ℝ) : R.pairSub (τ.shiftPair ϑ p) = R.U (τ.sh ϑ p.1) ⊔ R.CoordPolynomial (p.2 - ϑ) := rfl

theorem pairSub_shiftPair_origin (ϑ : ℝ) : R.pairSub (τ.shiftPair ϑ (τ.o, 0)) = R.CoordPolynomial (-ϑ) := by
  rw [pairSub_shiftPair, zero_sub, CoordPolynomial, neg_neg, sup_idem]

theorem pairSub_origin_zero : R.pairSub (τ.o, 0) = R.CoordPolynomial 0 := by
  rw [pairSub, CoordPolynomial, neg_zero, U_shift_zero, sup_idem]

theorem rel_span_sup_level_pow {φ φ' : ℝ} (h : φ ≤ φ') (v : Matrix ρ κ ℤ) (l : κ → T) :
    R.N.rel (span_bounded_elements_eq_top v (fun i => R.U (l i)) ⊔ (R.CoordPolynomial φ).pow ρ) ((R.CoordPolynomial φ').pow ρ) =
      ENNReal.ofReal (τ.r φ v l + Fintype.card ρ * (φ' - φ)) := by
  classical
  rw [← τ.rank_append_shifted_identity φ φ' h, ← R.value, ← span_const_eq_pow (v := 1) (isRightInvertible_iff_exists_mul.2 ⟨1, one_mul _⟩),
    ← span_fromCols_eq_sup]
  congr 2
  funext i
  cases i <;> rfl

theorem rel_level_pow {φ φ' : ℝ} (h : φ ≤ φ') :
    R.N.rel ((R.CoordPolynomial φ).pow ρ) ((R.CoordPolynomial φ').pow ρ) = ENNReal.ofReal (Fintype.card ρ * (φ' - φ)) := by
  simpa [span_bounded_elements_eq_top, τ.rank_empty_columns] using R.rel_span_sup_level_pow h (0 : Matrix ρ Empty ℤ) Empty.elim

theorem rel_level {φ φ' : ℝ} (h : φ ≤ φ') : R.N.rel (R.CoordPolynomial φ) (R.CoordPolynomial φ') = ENNReal.ofReal (φ' - φ) := by
  simpa [pow_unit] using R.rel_level_pow (ρ := Unit) h

theorem rel_level_ne_top (φ φ' : ℝ) : R.N.rel (R.CoordPolynomial φ) (R.CoordPolynomial φ') ≠ ∞ := by
  rcases le_total φ φ' with h | h
  · rw [R.rel_level h]; exact ENNReal.ofReal_ne_top
  · rw [R.N.rel_eq_zero_of_le (R.level_antitone h)]; exact ENNReal.zero_ne_top

theorem rel_U_level (φ : ℝ) (l : T) :
    R.N.rel (R.U l) (R.CoordPolynomial φ) = ENNReal.ofReal (τ.r φ (fun _ _ : Unit => 1) fun _ => l) := by
  have h : IsRightInvertible (Matrix.of fun _ _ : Unit => (1 : ℤ)) := ⟨Matrix.of fun _ _ => 1, by simp [Matrix.mul_apply]⟩
  have unitMatrixValue := R.value φ (Matrix.of fun _ _ : Unit => (1 : ℤ)) fun _ => l
  rwa [span_const_eq_pow h, pow_unit, pow_unit] at unitMatrixValue

theorem rel_span_pairSub_shift (ϑ φ : ℝ) (v : Matrix ρ κ ℤ) (a : κ → T × ℝ) :
    R.N.rel (span_bounded_elements_eq_top v fun i => R.pairSub (τ.shiftPair ϑ (a i))) ((R.CoordPolynomial (φ - ϑ)).pow ρ) =
      ENNReal.ofReal (τ.r φ (Matrix.fromCols v v) (Sum.elim (fun i => (a i).1) fun i => τ.sh (-(a i).2) τ.o)) := by
  rw [← τ.rank_sub_shift φ ϑ, ← R.value]
  simp only [pairSub_shiftPair, span_pointwise_sup, ← span_fromCols_eq_sup]
  congr 2
  funext i
  cases i
  exacts [rfl, R.level_sub_eq_U_shift _ _]

theorem eventually_level_le_pairSub (ϑ : ℝ) (p : T × ℝ) : ∀ᶠ φ in atTop, R.CoordPolynomial (φ - ϑ) ≤ R.pairSub (τ.shiftPair ϑ p) :=
  (eventually_ge_atTop p.2).mono fun _ h => (R.level_antitone (sub_le_sub_right h ϑ)).trans le_sup_right

theorem exists_eventual_rel_eval (e : BlockExpr ℤ (T × ℝ) ρ) : ∃ c : ℝ → ℝ≥0∞, ∀ ϑ, ∀ᶠ φ in atTop, c φ ≠ ∞ ∧
    R.N.rel (e.eval (R.pairSub ∘ τ.shiftPair ϑ)) ((R.CoordPolynomial (φ - ϑ)).pow ρ) = c φ := by
  obtain ⟨n, m, a, k, p, hMatrixSpec, he⟩ := e.exists_gaussian_dim.{0}
  have hSpan : ∀ {μ : Type} [Fintype μ] (v : Matrix μ (Unit × Fin n) ℤ), ∃ c : ℝ → ℝ, ∀ ϑ φ,
      R.N.rel ((stack fun j => R.pairSub (τ.shiftPair ϑ (a j))).map v) ((R.CoordPolynomial (φ - ϑ)).pow μ) = ENNReal.ofReal (c φ) :=
    fun v => ⟨_, fun ϑ φ => (congrArg (R.N.rel · _) (combine_eq_stack_map (fun j i => v j ((), i)) _).symm).trans
      (R.rel_span_pairSub_shift ϑ φ _ a)⟩
  obtain ⟨c, hc⟩ := hSpan (Matrix.fromRows k p)
  obtain ⟨c', hc'⟩ := hSpan k
  refine ⟨fun φ => ENNReal.ofReal (c φ) - ENNReal.ofReal (c' φ), fun ϑ => ?_⟩
  refine (eventually_all.2 fun j => R.eventually_level_le_pairSub ϑ (a j)).mono fun φ hφ =>
    ⟨ENNReal.sub_ne_top ENNReal.ofReal_ne_top, ?_⟩
  have hle : (R.CoordPolynomial (φ - ϑ)).pow (Unit × Fin n) ≤ stack fun j => R.pairSub (τ.shiftPair ϑ (a j)) :=
    fun x hx => mem_pi2.2 fun j => hφ j (mem_step_iff_fixed.1 hx ((), j))
  have h := R.N.rel_map_fromRows_eq_add hMatrixSpec hle
  rw [hc, hc'] at h
  rw [he]
  exact ENNReal.eq_sub_of_add_eq' ENNReal.ofReal_ne_top ((add_comm _ _).trans h.symm)

theorem rel_eval_shift_invariant (ϑ outerShift : ℝ) (e e' : BlockExpr ℤ (T × ℝ) ρ) :
    R.N.rel (e.eval (R.pairSub ∘ τ.shiftPair ϑ)) (e'.eval (R.pairSub ∘ τ.shiftPair ϑ)) =
      R.N.rel (e.eval (R.pairSub ∘ τ.shiftPair outerShift)) (e'.eval (R.pairSub ∘ τ.shiftPair outerShift)) := by
  classical
  obtain ⟨c, hc⟩ := R.exists_eventual_rel_eval e
  obtain ⟨c', hc'⟩ := R.exists_eventual_rel_eval (.infComap 1 e e')
  have key : ∀ ϑ, ∀ᶠ φ in atTop,
      R.N.rel (e.eval (R.pairSub ∘ τ.shiftPair ϑ)) (e'.eval (R.pairSub ∘ τ.shiftPair ϑ)) = c φ - c' φ := fun ϑ => by
    filter_upwards [hc ϑ, hc' ϑ, (BlockExpr.infComap 1 e e').eventually_pow_le_eval (U := fun _ => R.pairSub ∘ τ.shiftPair ϑ)
      (R.eventually_level_le_pairSub ϑ)] with φ h h' hle
    rw [eval, Sub.comap_one] at h' hle
    rw [← h.2, R.N.rel_add hle inf_le_left, h'.2, ENNReal.add_sub_cancel_right h'.1, R.N.rel_refl]
  obtain ⟨φ, h, h'⟩ := ((key ϑ).and (key outerShift)).exists
  rw [h, h']

theorem pairSub_shiftPair_zero (p : T × ℝ) : R.pairSub (τ.shiftPair 0 p) = R.pairSub p := by
  rw [pairSub_shiftPair, U_shift_zero, sub_zero, pairSub]

def pairModel : ShiftGeneratorData R.N (T × ℝ) where
  U := R.pairSub
  o := (τ.o, 0)
  σ := τ.shiftPair
  isom s _ _ e e' := by
    rw [R.rel_eval_shift_invariant s 0, show R.pairSub ∘ τ.shiftPair 0 = R.pairSub from funext R.pairSub_shiftPair_zero]
  shift_add3 s t p := by
    simp only [pairSub, shiftPair, U_shift_shift, sub_sub, add_comm s t]
  shift_zero5 := R.pairSub_shiftPair_zero
  fin p := by
    rw [pairSub_origin_zero]
    refine ⟨ne_top_of_le_ne_top ?_ (by simpa [pairSub] using R.N.rel_sup_le_add (R.U p.1) (R.CoordPolynomial 0) (R.CoordPolynomial p.2) (R.CoordPolynomial 0)),
      ne_top_of_le_ne_top (R.rel_level_ne_top 0 p.2) (R.N.rel_anti_right _ le_sup_right)⟩
    exact ENNReal.add_ne_top.2 ⟨R.rel_U_level 0 p.1 ▸ ENNReal.ofReal_ne_top, R.rel_level_ne_top _ _⟩
  chain s hs p := sup_le_sup (R.mono (τ.le_shift_of_nonneg s hs _)) (R.level_antitone (sub_le_self _ hs))
  rel_shift_origin s hs := by rw [pairSub_shiftPair_origin, pairSub_origin_zero, R.rel_level (neg_nonpos.2 hs), zero_sub, neg_neg]

theorem pairSub_tendsto_level (p : T × ℝ) : R.N.ControlledApprox atTop (fun _ => R.pairSub p) fun φ : ℝ => R.CoordPolynomial (-φ) := by
  refine MeasuredSystem.ControlledApprox.sup_left ?_ (.of_le2 ((eventually_ge_atTop (-p.2)).mono fun φ h => R.level_antitone (neg_le.1 h)))
  simpa only [MeasuredSystem.ControlledApprox, rel_U_level, ENNReal.ofReal_zero, Function.comp_def] using
    ENNReal.tendsto_ofReal ((τ.tendsto_unit_rank_atBot p.1).comp tendsto_neg_atTop_atBot)

theorem pairModel_property : R.pairModel.pairModel2.ShiftChainCondition := by
  refine R.pairModel.pairModel_property (fun p => ?_) fun p => .of_le2 ((eventually_ge_atTop p.2).mono fun φ h => ?_)
  · simpa only [pairModel, pairSub_shiftPair_origin] using R.pairSub_tendsto_level p
  · simp only [pairModel, pairSub_shiftPair_origin, neg_neg]
    exact (R.level_antitone h).trans le_sup_right

theorem pairModel_level_pow (φ : ℝ) (ρ : Type) [Fintype ρ] : R.pairModel.pairModel2.shiftedBase φ ρ = (R.CoordPolynomial φ).pow ρ := by
  refine (R.pairModel.pairModel_level_pow φ ρ).trans (congrArg (pow ρ) ?_)
  simp only [pairModel, pairSub_shiftPair_origin, neg_neg]

theorem volume_span_sup_level (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) :
    R.pairModel.pairModel2.volume3 (span_bounded_elements_eq_top v (fun i => R.U (l i)) ⊔ (R.CoordPolynomial φ).pow ρ) = τ.r φ v l - Fintype.card ρ * φ := by
  set S := span_bounded_elements_eq_top v (fun i => R.U (l i)) ⊔ (R.CoordPolynomial φ).pow ρ
  set ψ := max φ 0
  have hφ : φ ≤ ψ := le_max_left _ _
  have h₀ : 0 ≤ ψ := le_max_right _ _
  have hle : (R.CoordPolynomial ψ).pow ρ ≤ S ⊓ (R.CoordPolynomial 0).pow ρ :=
    le_inf ((pow_mono (R.level_antitone hφ)).trans le_sup_right) (pow_mono (R.level_antitone h₀))
  have h₁ := (R.rel_span_sup_level_pow hφ v l).symm.trans (R.N.rel_add hle inf_le_left)
  have h₂ := (R.rel_level_pow h₀).symm.trans (R.N.rel_add hle inf_le_right)
  rw [R.N.rel_refl] at h₁
  rw [inf_comm S, R.N.rel_refl, inf_comm] at h₂
  obtain ⟨f₁, f⟩ := ENNReal.add_ne_top.1 (h₁ ▸ ENNReal.ofReal_ne_top)
  obtain ⟨f₂, -⟩ := ENNReal.add_ne_top.1 (h₂ ▸ ENNReal.ofReal_ne_top)
  have e₁ := congrArg ENNReal.toReal h₁
  have e₂ := congrArg ENNReal.toReal h₂
  rw [ENNReal.toReal_add f₁ f, ENNReal.toReal_ofReal
    (add_nonneg (τ.r_nonneg φ v l) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hφ)))] at e₁
  rw [ENNReal.toReal_add f₂ f, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 h₀))] at e₂
  change (R.N.rel S ((R.pairSub (τ.o, 0)).pow ρ)).toReal - (R.N.rel ((R.pairSub (τ.o, 0)).pow ρ) S).toReal = _
  rw [pairSub_origin_zero]
  linarith
end Realization2
end ShiftData

end AuxiliaryTheory
