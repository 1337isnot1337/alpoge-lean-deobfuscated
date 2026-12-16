/- Reading edition
Defines a complexity condition for polynomial images restricted by nonvanishing and
iterates auxiliary bounds over exceptional coordinate subsets.
-/

import P.UniformPoints.A.AutomorphicZilberPinkAssembly
import P.UniformPoints.I.IteratedRowScheduleComputability
import P.AdditionalResults.U.UniformIrreducibleDecomposition

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.CoordinateBoundAssembly.ExceptionalSet
open MvPolynomial hiding funext
open Diophantine3.SpecializationStatements (polynomialZeroLocus Control IsBoundedIrreducible)
open UniformBounds2.BoundedDecomposition hiding polynomial_image_bound bounded_decomposition_of_hypersurface bounded_decomposition_of_few_degenerate
variable {k ι : Type} [Field k] [Fintype ι]
def PolynomialImageBound (k ι σ κ : Type) [Field k] (D c : ℕ) : Prop := ∀ (Z : Set (ι → k)) (w : MvPolynomial (ι ⊕ σ) k) (f : κ → MvPolynomial (ι ⊕ σ) k),
  IsCutOutInDegree2 D Z → w.totalDegree ≤ D → (∀ j, (f j).totalDegree ≤ D) → Control c {z | ∃ x ∈ Z, ∃ s, eval (Sum.elim x s) w ≠ 0 ∧ z = fun j => eval (Sum.elim x s) (f j)}
theorem polynomial_image_bound {σ κ : Type} [Fintype σ] [Fintype κ] {D c : ℕ} (hCount9 : DegreeBound2 k (D + 1) c) (l : Fintype.card ι + Fintype.card σ + Fintype.card κ + Fintype.card κ ≤ D + 1) : PolynomialImageBound k ι σ κ D c := by
  intro Z w f hDataZ hw hf
  have := hCount9 ((ι ⊕ σ) ⊕ κ) κ ({A : MvPolynomial ι k // A.totalDegree ≤ D ∧ ∀ y ∈ Z, eval y A = 0} ⊕ κ) .inr
    (Sum.elim (fun A => rename (.inl ∘ .inl) A.1) fun j => X (.inr j) - rename .inl (f j)) (rename .inl w) (by simpa only [Fintype.card_sum] using l) (by
      rintro (A | j)
      · exact (totalDegree_rename_le _ _).trans (A.2.1.trans D.le_succ)
      · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_X _).le.trans (Nat.le_add_left _ _))
          ((totalDegree_rename_le _ _).trans ((hf j).trans D.le_succ)))) ((totalDegree_rename_le _ _).trans (hw.trans D.le_succ))
  convert this using 1
  ext z
  constructor
  · rintro ⟨x, hx, s, h0, rfl⟩
    refine ⟨Sum.elim (Sum.elim x s) _, ⟨?_, (eval_rename _ _ _).trans_ne h0⟩, rfl⟩
    rintro (A | j)
    · exact (eval_rename _ _ _).trans (A.2.2 x hx)
    · simp [eval_rename]
  · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
    refine ⟨(v ∘ .inl) ∘ .inl, hDataZ _ fun A a b => by simpa only [Sum.elim_inl, eval_rename, Function.comp_assoc] using h1 (.inl ⟨A, a, b⟩), (v ∘ .inl) ∘ .inr, ?_⟩
    rw [Sum.elim_comp_inl_inr]
    exact ⟨(eval_rename _ _ _).symm.trans_ne h2, funext fun j => by simpa [eval_rename, sub_eq_zero] using h1 (.inr j)⟩

variable [DecidableEq ι] [IsAlgClosed k] [CharZero k]
theorem bounded_decomposition_of_hypersurface (u : Finset ι) (p : Set (ι → k) → Prop) (hp : ∀ Z W, W ⊆ Z → p Z → p W) {M e B : ℕ} (he : PolynomialImageBound k ι (ι ⊕ ι) ι M e) (l : M ≤ e) (H : ∀ Z, IsCutOutInDegree2 e Z → p Z → IsDegenerate u Z → TaggedIndex B Z) (c : ℕ) :
    c * 2 ≤ M → ∀ Z R, IsCutOutInDegree2 M Z → p Z → R ≠ 0 → R.totalDegree < c → (∀ x ∈ Z, specializeGeneric u x R = 0) → TaggedIndex (2 ^ c * (B + e + 1)) Z := by
  induction c with
  | zero => exact fun _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ c ih =>
    intro hM Z R hDataZ hNonzero hRNe8 hc hR
    have lb : B + e + 1 ≤ 2 ^ c * (B + e + 1) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    rw [pow_succ', mul_assoc, two_mul]
    generalize 2 ^ c * (B + e + 1) = budget6 at ih lb ⊢
    have sub : ∀ S, S ≠ 0 → S.totalDegree < c → TaggedIndex budget6 {x ∈ Z | specializeGeneric u x S = 0} := fun S s0 hS => ih (by omega) _ S
      (fun x hx => ⟨hDataZ x fun A a b => hx A (by omega) fun y hy => b y hy.1, expansion_vanishes_of_low_degree_closure u (fun y hy => hy.2) fun A a => hx A (by omega)⟩)
      (hp _ _ (fun _ => And.left) hNonzero) s0 hS fun _ => And.right
    by_cases un : IsUnit R
    · exact .of_empty2 fun x hx => (un.map (specializeGeneric u x)).ne_zero (hR x hx)
    rcases irreducible_or_factor un with ir | ⟨a, b, ha, hb, rfl⟩
    · by_cases d0 : pderiv none R = 0
      · obtain ⟨q, rfl⟩ := exists_rename_of_pderiv_none_eq_zero d0
        exact (H Z (hDataZ.mono l) hNonzero ⟨q, fun z => hRNe8 (by rw [z, map_zero]), hR⟩).mono (by omega)
      have d1 := totalDegree_pderiv_le none R
      have d2 := totalDegree_pos_of_not_isUnit hRNe8 un
      have hCardBound : IsCutOutInDegree2 e (polynomialZeroLocus {x ∈ Z | specializeGeneric u x (pderiv none R) ≠ 0}) := by
        have := he Z _ (fun i => X (.inl i)) (hDataZ.mono (by omega)) ((indexWeight _ (totalDegree_gen_le_two u (fun i => X (.inl i)) (fun j => X (.inr j))
          (fun _ => (totalDegree_X _).le) fun _ => (totalDegree_X _).le) (pderiv none R)).trans (by omega)) fun _ => (totalDegree_X _).le.trans (by omega)
        simp only [ev, map_gen, eval_X, Sum.elim_inl, Sum.elim_inr, exists_and_right, ← and_assoc, exists_eq_right', Ne, ← not_forall, ← expansion_eq_zero_iff_eval_all] at this
        exact fun x hx => this x fun A a b => hx A a fun y hy => hy A b
      have le : polynomialZeroLocus {x ∈ Z | specializeGeneric u x (pderiv none R) ≠ 0} ⊆ Z := fun x hx => hDataZ x fun A _ b => hx A fun y hy => b y hy.1
      have g : TaggedIndex budget6 (polynomialZeroLocus {x ∈ Z | specializeGeneric u x (pderiv none R) ≠ 0}) := by
        by_cases d : IsDegenerate u {x ∈ Z | specializeGeneric u x (pderiv none R) ≠ 0}
        · exact (H _ hCardBound (hp _ _ le hNonzero) (d.imp fun q hq => ⟨hq.1, fun x hx => expansion_vanishes_of_low_degree_closure u hq.2 fun A _ => hx A⟩)).mono (by omega)
        · obtain ⟨⟨x, hx⟩, hxSpec⟩ := analyticallyIrreducible_of_prime u ir.prime (fun x hx => ⟨hR x hx.1, hx.2⟩) d
          refine ⟨{_}, by rw [Set.encard_singleton]; exact Nat.one_le_cast.2 (by omega), Set.sUnion_singleton _, ?_⟩
          rintro _ rfl
          exact ⟨⟨⟨x, fun A a => a x hx⟩, fun A B h => (hxSpec A B fun y hy => h y fun A a => a y hy).imp (fun a y hy => hy A a) fun a y hy => hy B a⟩,
            hCardBound.mono (by omega)⟩
      convert g.union2 (sub _ d0 (by omega)) using 1
      exact Set.Subset.antisymm (fun x hx => (em' _).imp (fun h A a => a x ⟨hx, h⟩) fun h => ⟨hx, h⟩) (Set.union_subset le fun _ => And.left)
    · have a0 := left_ne_zero_of_mul hRNe8
      have hRightNe := right_ne_zero_of_mul hRNe8
      have d1 := totalDegree_pos_of_not_isUnit a0 ha
      have d2 := totalDegree_pos_of_not_isUnit hRightNe hb
      rw [totalDegree_mul_of_isDomain a0 hRightNe] at hc
      convert (sub a a0 (by omega)).union2 (sub b hRightNe (by omega)) using 1
      exact Set.Subset.antisymm (fun x hx => (mul_eq_zero.1 ((map_mul _ a b).symm.trans (hR x hx))).imp (And.intro hx) (And.intro hx))
        (Set.union_subset (fun _ => And.left) fun _ => And.left)

theorem bounded_decomposition_of_few_degenerate {g₀ : ℕ → ℕ} (hCount9 : ∀ σ, DegreeBound2 k σ (g₀ σ)) (T n : ℕ) : ∀ δ, 7 * Fintype.card ι + 2 ≤ δ → (coordinateBoundStep g₀)^[n] δ ≤ T → ∀ Z : Set (ι → k), IsCutOutInDegree2 δ Z → {u | ¬ IsDegenerate u Z}.ncard < n → TaggedIndex (rowSchedule T n) Z := by
  induction n with
  | zero => exact fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro δ hδ hT Z hDataZ hn
    have he : PolynomialImageBound k ι (ι ⊕ ι) (Option (ι ⊕ ι)) δ (g₀ (δ + 1)) := polynomial_image_bound (hCount9 _) (by simp only [Fintype.card_sum, Fintype.card_option]; omega)
    have hBoundLeT : coordinateBoundStep g₀ δ ≤ T := (le_iterate_coordinate_bound g₀ n _).trans hT
    have hLeBound : δ + (g₀ (δ + 1) + 1) * 2 ≤ coordinateBoundStep g₀ δ := Nat.le_add_left _ _
    have h2 : PolynomialImageBound k ι (ι ⊕ ι) ι (δ + (g₀ (δ + 1) + 1) * 2) (coordinateBoundStep g₀ δ) := fun Z w f a b d x hx =>
      polynomial_image_bound (hCount9 _) (by simp only [Fintype.card_sum]; omega) Z w f a b d x fun A q => hx A (q.trans (Nat.le_add_right _ _))
    have hB := fun u : Finset ι => bounded_decomposition_of_hypersurface u (fun Z : Set (ι → k) => ({v | ¬ IsDegenerate v Z} \ {u}).ncard < n)
      (fun Z W l h => lt_of_le_of_lt (Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left fun v (hWitness : ¬ IsDegenerate v W) (d : IsDegenerate v Z) =>
        hWitness (d.imp fun _ a => ⟨a.1, fun x hx => a.2 x (l hx)⟩))) h) h2 hLeBound
      (fun Z a b d => ih _ (by omega) hT Z a (lt_of_le_of_lt (Set.ncard_le_ncard (Set.subset_sdiff_singleton Set.Subset.rfl fun z => z d)) b)) (g₀ (δ + 1) + 1) (Nat.le_add_left _ _)
    by_cases d : IsDegenerate ∅ Z
    · obtain ⟨c, c0, hc⟩ := d
      refine .of_empty2 fun x hx => c0 (Eq.trans ?_ (hc x hx))
      rw [specializeGeneric, aeval_rename]
      refine (aeval_X_left_apply c).symm.trans (congrArg (aeval · c) (funext ?_))
      rintro (j | j) <;> simp [gen]
    obtain ⟨u, hu, huMax⟩ := Set.exists_max_image {u | ¬ IsDegenerate u Z} Finset.card (Set.toFinite _) ⟨∅, d⟩
    obtain ⟨R, hRNe8, hR⟩ := rel u fun i hi => by_contra fun a => Nat.not_succ_le_self _ ((Finset.card_insert_of_notMem hi).ge.trans (huMax _ a))
    obtain ⟨z, hz⟩ : ∃ z, eval z R ≠ 0 := by_contra fun a => hRNe8 (MvPolynomial.funext fun z => (not_not.1 (not_exists.1 a z)).trans (map_zero _).symm)
    have := he Z 1 (gen u (fun i => X (.inl i)) fun j => X (.inr j)) hDataZ (by simp) (fun o => (totalDegree_gen_le_two u _ _
      (fun _ => (totalDegree_X _).le) (fun _ => (totalDegree_X _).le) o).trans (by omega)) z
    simp only [map_gen, eval_X, Sum.elim_inl, Sum.elim_inr] at this
    by_contra g
    refine hz (this (fun A a b => by_contra fun a0 => g ((hB u Z A (hDataZ.mono (by omega)) ?_ (fun z => a0 (by rw [z, map_zero])) (Nat.lt_succ_of_le a) fun x hx =>
      (expansion_eq_zero_iff_eval_all u x A).2 fun s => b _ ⟨x, hx, s, by simp, rfl⟩).mono (pow_mul_row_schedule_le_succ (by omega) hBoundLeT n))) R ?_)
    · exact (Set.ncard_sdiff_singleton_lt_of_mem hu).trans_le (Nat.le_of_lt_succ hn)
    · rintro _ ⟨x, hx, s, -, rfl⟩
      exact (expansion_eq_zero_iff_eval_all u x R).1 (hR x hx) s

end UniformPoints2.CoordinateBoundAssembly.ExceptionalSet
namespace UniformPoints2.CoordinateBoundAssembly
open MvPolynomial
theorem irreducible_cover_from_framework : UniformPoints2.IrreducibleCoverFromFramework := by
  rintro ⟨c, hc, hCount9⟩
  refine ⟨_, computable_iterated_row_schedule hc, ?_⟩
  rintro σ k _ _ _ N l Z ⟨T, hT, e⟩
  obtain ⟨𝒵, h1, h2, h3⟩ := ExceptionalSet.bounded_decomposition_of_few_degenerate (fun s => hCount9 s k) _ (2 ^ σ + 1) (7 * σ + 2) (by rw [Fintype.card_fin]; omega) le_rfl Z
    (fun x hx => e.ge fun A hA => hx A ((hT A hA).trans (by omega)) fun y hy => e.le hy A hA) (Nat.lt_succ_of_le ((Set.ncard_le_card _).trans (by
      rw [Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_fin]
      exact Nat.pow_le_pow_right two_pos l)))
  generalize rowSchedule _ _ = B at h1 h3 ⊢
  refine ⟨𝒵, h1, h2, fun W hW => ⟨⟨⟨{A | ∀ y ∈ W, eval y A = 0}, Set.Subset.antisymm (fun x hx => ⟨h2.le ⟨W, hW, hx⟩, fun A hA => hA x hx⟩)
    fun x hx => (h3 W hW).2 x fun A _ hA => hx.2 A hA⟩, (h3 W hW).1⟩, {A | A.totalDegree ≤ B ∧ ∀ y ∈ W, eval y A = 0}, fun A hA => hA.1,
    Set.Subset.antisymm (fun x hx A hA => hA.2 x hx) fun x hx => (h3 W hW).2 x fun A a b => hx A ⟨a, b⟩⟩⟩
end UniformPoints2.CoordinateBoundAssembly
