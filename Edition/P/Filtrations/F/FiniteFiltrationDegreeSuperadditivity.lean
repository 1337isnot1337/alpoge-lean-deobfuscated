/- Reading edition
Uses gradedFamily on a product grid to prove integratedDegree superadditivity for
finite-range filtrations in a sublattice S if deg is supermodular on S and deg ⊥ = 0.
-/

module

public import P.Auxiliary.F.FiltrationJointMeasureAndDegree
public import P.Filtrations.F.FiniteFiltrationSumSteps
public import P.Filtrations.S.SupermodularThresholdIntegrals

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.Filtration2.Pairing2
variable {L : Type*} [CompleteValuedLattice L]

theorem integrated_degree_eq_threshold_integral {ι : Type*} [DecidableEq ι] [Fintype ι] {deg : L → ℝ} {F : Finset ι → L} (h0 : deg (F ∅) = 0)
    (top : F Finset.univ = ⊤) {z : Filtration2 L} {f : ι → ℝ} (step : ∀ a, z.step a = F (Finset.univ.filter (a ≤ f ·))) :
    integratedDegree deg z = ∫ a, centeredThreshold (fun D => deg (F D)) f a := by
  have e : centeredThreshold (fun D => deg (F D)) f = fun a => deg (z.step a) - if a ≤ 0 then deg ⊤ else 0 := by
    funext a
    rw [centeredThreshold, step, top]
  have int := integrable_centered_threshold (g := fun D => deg (F D)) h0 f
  rw [e] at int ⊢
  exact integral_split_centered_at_zero int

section GradedProductGrid
variable {x y : Filtration2 L} {n m : ℕ} {β : Fin (n + 1) → ℝ} {γ : Fin (m + 1) → ℝ}

def gradedFamily (x y : Filtration2 L) (β : Fin (n + 1) → ℝ) (γ : Fin (m + 1) → ℝ) (D : Finset (Fin (n + 1) × Fin (m + 1))) : L :=
  D.sup fun p => x.step (β p.1) ⊓ y.step (γ p.2)

theorem step_inf_step_le_graded_family {D : Finset (Fin (n + 1) × Fin (m + 1))} {p : Fin (n + 1) × Fin (m + 1)} (hp : p ∈ D) :
    x.step (β p.1) ⊓ y.step (γ p.2) ≤ gradedFamily x y β γ D :=
  Finset.le_sup (f := fun p : Fin (n + 1) × Fin (m + 1) => x.step (β p.1) ⊓ y.step (γ p.2)) hp

theorem graded_family_union (D E : Finset (Fin (n + 1) × Fin (m + 1))) :
    gradedFamily x y β γ (D ∪ E) = gradedFamily x y β γ D ⊔ gradedFamily x y β γ E := Finset.sup_union

theorem graded_family_inter_of_upper (hx : OrderedLevels x β) (hy : OrderedLevels y γ) {D E : Finset (Fin (n + 1) × Fin (m + 1))}
    (hD : IsUpperSet (D : Set (Fin (n + 1) × Fin (m + 1)))) (hE : IsUpperSet (E : Set (Fin (n + 1) × Fin (m + 1)))) :
    gradedFamily x y β γ (D ∩ E) = gradedFamily x y β γ D ⊓ gradedFamily x y β γ E := by
  refine le_antisymm (le_inf (Finset.sup_mono Finset.inter_subset_left) (Finset.sup_mono Finset.inter_subset_right))
    ((sup_inf_sup_antitone_prod (x.anti.comp_monotone hx.strict.monotone) (y.anti.comp_monotone hy.strict.monotone) D E).trans_le
      (Finset.sup_le fun q hq => step_inf_step_le_graded_family (p := q.1 ⊔ q.2) ?_))
  exact Finset.mem_inter.2 ⟨hD le_sup_left (Finset.mem_product.1 hq).1, hE le_sup_right (Finset.mem_product.1 hq).2⟩

theorem graded_family_univ (hx : OrderedLevels x β) (hy : OrderedLevels y γ) : gradedFamily x y β γ Finset.univ = ⊤ :=
  top_le_iff.1 (by simpa [hx.top, hy.top] using step_inf_step_le_graded_family (x := x) (y := y) (β := β) (γ := γ) (Finset.mem_univ (0, 0)))

theorem left_step_eq_graded_family (hx : OrderedLevels x β) (hy : OrderedLevels y γ) (a : ℝ) :
    x.step a = gradedFamily x y β γ (Finset.univ.filter fun p => a ≤ β p.1) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp => inf_le_left.trans (x.anti (Finset.mem_filter.1 hp).2))
  rcases hx.next a with e | ⟨i, hi, e⟩
  · simp [e]
  · exact le_trans (by simp [e, hy.top]) (step_inf_step_le_graded_family (p := (i, 0)) (by simpa using hi))

theorem right_step_eq_graded_family (hx : OrderedLevels x β) (hy : OrderedLevels y γ) (a : ℝ) :
    y.step a = gradedFamily x y β γ (Finset.univ.filter fun p => a ≤ γ p.2) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp => inf_le_right.trans (y.anti (Finset.mem_filter.1 hp).2))
  rcases hy.next a with e | ⟨j, hj, e⟩
  · simp [e]
  · exact le_trans (by simp [e, hx.top]) (step_inf_step_le_graded_family (p := (0, j)) (by simpa using hj))

theorem sum_step_eq_graded_family (fin : (range x.step).Finite) (hx : OrderedLevels x β) (hy : OrderedLevels y γ) (c : ℝ) :
    (sum2 x y).step c = gradedFamily x y β γ (Finset.univ.filter fun p => c ≤ β p.1 + γ p.2) := by
  rw [sum_step_of_finite_range fin, hx.iSup_inf_step_eq_finset_sup]
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun p hp => ?_)
  · rcases hy.next (c - β i) with e | ⟨j, hj, e⟩
    · simp [e]
    · exact e ▸ step_inf_step_le_graded_family (p := (i, j)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, sub_le_iff_le_add'.1 hj⟩)
  · exact (inf_le_inf_left _ (y.anti (sub_le_iff_le_add'.2 (Finset.mem_filter.1 hp).2))).trans
      (Finset.le_sup (f := fun i => x.step (β i) ⊓ y.step (c - β i)) (Finset.mem_univ p.1))

theorem graded_family_mem_sublattice {S : Sublattice L} (hx : OrderedLevels x β) (hxS : ∀ a, x.step a ∈ S) (hyS : ∀ a, y.step a ∈ S)
    (D : Finset (Fin (n + 1) × Fin (m + 1))) : gradedFamily x y β γ D ∈ S := by
  obtain ⟨a, ha⟩ := hx.exists_step_eq_bot
  exact Finset.sup_induction (ha ▸ hxS a) (fun _ h₁ _ h₂ => S.supClosed h₁ h₂)
    fun i _ => S.infClosed (hxS _) (hyS _)
end GradedProductGrid

theorem integratedDegree_add_le_sum (deg : L → ℝ) (S : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ S, ∀ b ∈ S, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : Filtration2 L}
    (hx : (range x.step).Finite) (hy : (range y.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) : integratedDegree deg x + integratedDegree deg y ≤ integratedDegree deg (sum2 x y) := by
  obtain ⟨n, β, hβ⟩ := exists_orderedLevels_of_finite_step_range hx
  obtain ⟨m, γ, hγ⟩ := exists_orderedLevels_of_finite_step_range hy
  have bot : deg (gradedFamily x y β γ ∅) = 0 := h0
  rw [integrated_degree_eq_threshold_integral bot (graded_family_univ hβ hγ) (left_step_eq_graded_family hβ hγ), integrated_degree_eq_threshold_integral bot (graded_family_univ hβ hγ) (right_step_eq_graded_family hβ hγ),
    integrated_degree_eq_threshold_integral bot (graded_family_univ hβ hγ) (sum_step_eq_graded_family hx hβ hγ)]
  refine integral_centered_threshold_add_le bot (fun D E hD hE => ?_) (hβ.strict.monotone.comp monotone_fst)
    (hγ.strict.monotone.comp monotone_snd) fun p q h => ?_
  · rw [graded_family_union, graded_family_inter_of_upper hβ hγ hD hE]
    exact sup _ (graded_family_mem_sublattice hβ hxS hyS D) _ (graded_family_mem_sublattice hβ hxS hyS E)
  · rcases Prod.lt_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact add_lt_add_of_lt_of_le (hβ.strict h₁) (hγ.strict.monotone h₂)
    · exact add_lt_add_of_le_of_lt (hβ.strict.monotone h₁) (hγ.strict h₂)

end AuxiliaryTheory.Filtration2.Pairing2
