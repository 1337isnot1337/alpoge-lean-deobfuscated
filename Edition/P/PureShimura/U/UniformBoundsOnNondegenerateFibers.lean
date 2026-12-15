/- Reading edition
Establishes uniform bounds on separated points in loci cut out by homogeneous determinants
after removing points lying on positive-dimensional weakly special subsets.
-/

import P.PureShimura.F.FewOptimalPointsAndClosedPullbacks
import P.PureShimura.A.AtypicalIntersectionMainConclusions

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteCoords
open Matrix Set PureShimura2.HasLocalProductExpansion PureShimura2.LinearGroup PureShimura2.LinearGroup.isChartPlace MvPolynomial
open Siegel4.FiniteIndexZilberPink (closed_iff2 subset_of_closed3)
open Siegel2.F (coordForm IsOptimalAt)
open PureShimura2.EntrywiseAnalyticAt (domainActionMatrix Control)
variable {D' : Datum2} {κ : Type} [Fintype κ] {θ : Vec2 D'.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {δ r : ℕ}

variable (θ δ) in
def nonLiftedCutFibre (y : Fin r → Vec2 D'.n ℝ) : Set (Vec2 D'.n ℝ) := {p ∈ {p ∈ D'.X | DegreeDependent θ δ (Fin.cons p y : Fin (r + 1) → _)} |
  ¬ IsOptimalAt D'.X θ D'.pointSpecialClosure {p ∈ D'.X | DegreeDependent θ δ (Fin.cons p y : Fin (r + 1) → _)} p}
variable (v : Environment) (zp : ZilberPink2) (fb : RelativeScaledBasisBound) (B : D'.Base 3 θ 𝒯)
include v zp fb B
theorem exists_closed_avoiding_bounded_fibres (t : ℕ) : ∀ (D : Datum2) (π : Fin r → Vec2 D.n ℝ → Vec2 D'.n ℝ) 𝓕, (∀ l, CompatibleMorphism D D' (π l)) → ArithmeticFamilyModel D (D.level2 3) 𝓕 →
    ∀ Z, Siegel2.F.Subvariety2 D.X 𝓕 Z → ∃ Y c, Siegel2.F.Closed2 D.X 𝓕 Y ∧ ¬ Z ⊆ Y ∧ ∀ x ∈ Z, x ∉ Y →
      (D.sd x : ℤ) < Siegel2.F.sectionMassDefect D.X 𝓕 D.SpecialSet2 Z + t → SeparatedCountBound θ c (nonLiftedCutFibre θ δ fun l => π l x) := by
  induction t with
  | zero => exact fun D π 𝓕 _ a Z z => (a.exists_closed_defect_bound v zp z).imp fun Y y => ⟨0, y.1, y.2.1, fun x u w k =>
      absurd (y.2.2 x u w) (by simpa using k)⟩
  | succ t ih =>
    intro D π 𝓕 p a Z z
    obtain ⟨E, e, h⟩ := posDef_succ_smul_sub_of_form_le D D'
    have b := grading_rep v (isArithmeticSubgroup_of_bounds v.lv ((v.finiteIndex E).1 3 three_pos))
    have a' := arithmeticFamilyModel_of_base v B
    have n0 : ¬ Z ⊆ ∅ := fun l => z.2.1.ne_empty (subset_empty_iff.1 l)
    have c0 := (v.n1 _ _ _ b.n).1 _ _ (closed_product_set h v (level_three_isProduct h v) a a' b z.1 (V := D'.X) ⟨∅, empty_subset _, by simp⟩)
      (closed_preimage_degenerate v B b (δ := δ) (π := Fin.cons (fun z i => z (e (.inr i))) fun l z => π l fun i => z (e (.inl i)))
        (Fin.cases (projections_compatible v h).2 fun l => (p l).comp (projections_compatible v h).1))
    have q : ∀ x y, (fun l => (Fin.cons (fun z i => z (e (.inr i))) fun l z => π l fun i => z (e (.inl i)) :
        Fin (r + 1) → Vec2 E.n ℝ → Vec2 D'.n ℝ) l (hJT e x y)) = Fin.cons y fun l => π l x := fun x y =>
      funext (Fin.cases (concat_right_part _ _) fun l => congrArg (π l) (concat_left_part _ _))
    by_contra H
    obtain ⟨W, l, w, k⟩ := exists_subvariety_minimal_failure v.n1 b.n (T := fun W => ∃ Y c, Siegel2.F.Closed2 D.X 𝓕 Y ∧ ¬ Z ⊆ Y ∧ ∀ x ∈ Z, x ∉ Y →
      (D.sd x : ℤ) < Siegel2.F.sectionMassDefect D.X 𝓕 D.SpecialSet2 Z + (t + 1 : ℕ) → SeparatedCountBound θ c (nonLiftedCutFibre θ δ (fun l => π l x) ∩ certificateBoxes e x W))
      ⟨∅, 0, a.n.empty, n0, fun _ _ _ _ => fewOptimal_of_local fun _ u => u.2.elim⟩
      (fun _ _ _ ⟨Y, c, hSdLe, y2, hSpec41⟩ ⟨Y', c', hOtherYMem, hOtherYSpec, hOtherBound⟩ l => ⟨_, _, a.n.union _ _ hSdLe hOtherYMem,
        fun m => (z.2.2 _ _ hSdLe hOtherYMem m).elim y2 hOtherYSpec, fun x u w k => ((hSpec41 x u (not_or.1 w).1 k).union2 (hOtherBound x u (not_or.1 w).2 k)).mono
          fun _ s => (l s.2).imp (And.intro s.1) (And.intro s.1)⟩) c0
      fun ⟨Y, c, hSdLe, y2, hSpec41⟩ => H ⟨Y, c, hSdLe, y2, fun x u w k => (hSpec41 x u w k).mono fun y s => ⟨s, append_mem_productSet_iff.2 ⟨u, s.1.1⟩,
        (concat_mem_domain_iff h x y).2 ⟨subset_of_closed3 z.1 u, s.1.1⟩, (congrArg (DegreeDependent θ δ) (q x y)).mpr s.1.2⟩⟩
    have hWNotSubsetEmpty : ¬ W ⊆ ∅ := fun l => w.2.1.ne_empty (subset_empty_iff.1 l)
    obtain ⟨m, c, W', f1, f2, hOtherWSpec, hConstraint, hOtherWBound⟩ := exists_closed_product_descent v B a h b w fb z fun x y u => (append_mem_productSet_iff.1 (l u).1).1
    have m0 : m ≠ 0 := fun o => k W' f1 f2 ⟨∅, c, a.n.empty, n0, fun x _ _ _ => (hOtherWBound o x).mono inter_subset_right⟩
    obtain ⟨Y, c', hSdLe, y2, hSpec41⟩ := ih E (fun l z => π l fun i => z (e (.inl i))) _ (fun l => (p l).comp (projections_compatible v h).1) b W w
    refine k _ (b.n.union _ _ f1 hSdLe) (fun m => (w.2.2 _ _ f1 hSdLe m).elim f2 y2) ⟨∅, c', a.n.empty, n0, fun x _ _ d =>
      fewOptimal_of_local fun y u => ?_⟩
    obtain ⟨F, g1, g2, hFConstraint, hFBound⟩ := hConstraint x y ⟨u.2.1, (not_or.1 u.2.2).1⟩
    have s := height_add_defect_lt v B a h b w (Z := Z) (V := {p ∈ D'.X | DegreeDependent θ δ (Fin.cons p fun l => π l x : Fin (r + 1) → _)})
      (fun Y hSdLe y2 => by_contra fun hSpec41 => k ∅ b.n.empty hWNotSubsetEmpty ⟨Y, 0, hSdLe, hSpec41, fun x _ o _ =>
      fewOptimal_of_local fun y u => (o (y2 x y u.2.1)).elim⟩) g1 g2 hFConstraint (fun s i => ⟨subset_of_closed3 g1.1 i,
        (congrArg (DegreeDependent θ δ) (q x s)).mp (l (hFConstraint s i)).2.2⟩) (by omega) (by omega) u.1.2
    have := hSpec41 _ u.2.1 (not_or.1 u.2.2).2 (by omega)
    simp only [concat_left_part] at this
    exact this.mono inter_subset_left
theorem exists_count_bound_fibreSet (δ r : ℕ) : ∃ c, ∀ y : Fin r → Vec2 D'.n ℝ, (∀ l, y l ∈ D'.X) → SeparatedCountBound θ c (nonLiftedCutFibre θ δ y) := by
  obtain ⟨D, π, p, o⟩ := scale2 v D' r
  have a := grading_rep v (isArithmeticSubgroup_of_bounds v.lv ((v.finiteIndex D).1 3 three_pos))
  by_contra H
  obtain ⟨Z, -, z, k⟩ := exists_subvariety_minimal_failure v.n1 a.n (T := fun W => ∃ c, ∀ x ∈ W, SeparatedCountBound θ c (nonLiftedCutFibre θ δ fun l => π l x)) (V := D.X) ⟨0, nofun⟩
    (fun _ _ _ ⟨c, y⟩ ⟨c', z⟩ l => ⟨c + c', fun x u => (l u).elim (fun s => (y x s).le le_self_add) fun s => (z x s).le le_add_self⟩)
    ⟨∅, empty_subset _, by simp⟩ fun ⟨c, y⟩ => H ⟨c, fun s u => let ⟨x, i, j⟩ := o s u; j ▸ y x i⟩
  obtain ⟨Y, c, hSdLe, y2, hSpec41⟩ := exists_closed_avoiding_bounded_fibres v zp fb B (δ := δ) (D.n + 1) D π _ p a Z z
  refine k Y hSdLe y2 ⟨c, fun x u => hSpec41 x u.1 u.2 ?_⟩
  obtain ⟨T, t⟩ := (a.snd v).2 Z z
  have := dim_mono9 v.n1 a.n t.1.2
  have : D.sd x ≤ D.n := (Nat.div_le_self _ _).trans ((Submodule.finrank_le _).trans (Module.finrank_fin_fun ℝ).le)
  rw [defect_eq_of_isLeast v.n1 a.n t]
  omega
theorem exists_count_bound_nonLifted (δ : ℕ) : ∃ c, ∀ V, CutOutInWeight2 D'.X θ δ V → SeparatedCountBound θ c {p ∈ V | ¬ IsOptimalAt D'.X θ D'.pointSpecialClosure V p} := by
  obtain ⟨μ, h⟩ := hull2 (X := D'.X) (θ := θ) δ
  choose c k using exists_count_bound_fibreSet v zp fb B δ
  refine ⟨(Finset.range (μ + 1)).sup c, fun V u => ?_⟩
  obtain ⟨r, l, y, a, rfl⟩ := h V u
  exact (k r y a).le (Finset.le_sup (Finset.mem_range_succ_iff.2 l))

end PureShimura2.FiniteCoords
