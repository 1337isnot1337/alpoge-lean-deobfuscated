/- Reading edition
Defines finite decompositions into orthogonal idempotents, derives set operations on their
ranges, and constructs compatible graded cells from integer weights.
-/

module

public import P.Auxiliary.G.GradedJetSpaceOfSaturatedFamilies
public import P.Auxiliary.I.InvariantSubspacesAndIdempotents
public import P.Auxiliary.S.SubmoduleSystemMembershipBasics

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FrobeniusEstimates
open MetricCone LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {I : Type} [Fintype I]

def toSubmodule2 (S : M.Sub Unit) : Submodule K M.W := S.1.comap (LinearMap.pi fun _ => LinearMap.id)
theorem mem_unit_submodule_iff {S : M.Sub Unit} {w : M.W} : w ∈ toSubmodule2 S ↔ (fun _ : Unit => w) ∈ S.1 := Iff.rfl
theorem le_of_toSubmodule_le {S T : M.Sub Unit} (h : ∀ w ∈ toSubmodule2 S, w ∈ toSubmodule2 T) : S ≤ T := fun x hx => h (x ()) hx
theorem toSubmodule_mono {S T : M.Sub Unit} (h : S ≤ T) {w : M.W} (hw : w ∈ toSubmodule2 S) : w ∈ toSubmodule2 T := h hw
theorem mem_top_toSubmodule (w : M.W) : w ∈ toSubmodule2 (⊤ : M.Sub Unit) := Submodule.mem_top
theorem mem_bot_toSubmodule_iff {w : M.W} : w ∈ toSubmodule2 (⊥ : M.Sub Unit) ↔ w = 0 :=
  (Submodule.mem_bot K).trans ⟨fun h => congrFun h (), fun h => h ▸ rfl⟩
theorem mem_inf_toSubmodule {S T : M.Sub Unit} {w : M.W} : w ∈ toSubmodule2 (S ⊓ T) ↔ w ∈ toSubmodule2 S ∧ w ∈ toSubmodule2 T := Iff.rfl
theorem mem_sup_toSubmodule {S T : M.Sub Unit} {w : M.W} :
    w ∈ toSubmodule2 (S ⊔ T) ↔ ∃ u ∈ toSubmodule2 S, ∃ v ∈ toSubmodule2 T, u + v = w := by
  refine ⟨fun hw => ?_, fun ⟨u, hu, v, hWitness, e⟩ => Submodule.mem_sup.2 ⟨_, hu, _, hWitness, e ▸ rfl⟩⟩
  obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 hw
  exact ⟨y (), hy, z (), hz, congrFun e ()⟩
theorem unit_submodule_finset_sup_le {J : Type} {s : Finset J} {A : J → M.Sub Unit} {T : Submodule K M.W}
    (h : ∀ j ∈ s, toSubmodule2 (A j) ≤ T) : toSubmodule2 (s.sup A) ≤ T := by
  refine Finset.sup_induction (p := fun S : M.Sub Unit => toSubmodule2 S ≤ T) ?_ ?_ h
  · intro w hw; rw [mem_bot_toSubmodule_iff.1 hw]; exact T.zero_mem
  · intro S hS S' hS' w hw
    obtain ⟨u, hu, v, hWitness, rfl⟩ := mem_sup_toSubmodule.1 hw; exact T.add_mem (hS hu) (hS' hWitness)
theorem constPow_unit_eq (S : M.Sub Unit) : productSub (fun _ : Unit => S) = S :=
  SubmoduleModel.Sub.ext fun x => (mem_sigmaTensor_iff _ x).trans ⟨fun h => h (), fun h _ => h⟩
theorem mem_idempotent_range_iff {u : M.toSubmoduleModel.endomorphismAlgebra} (hu : u * u = u) {w : M.W} :
    w ∈ toSubmodule2 (SubmoduleModel.Sub.mapEnd u ⊤) ↔ u.1 w = w := by
  refine ⟨fun ⟨x, _, e⟩ => ?_, fun h => ⟨fun _ => w, Submodule.mem_top, funext fun _ => h⟩⟩
  obtain rfl : u.1 (x ()) = w := congrFun e ()
  exact LinearMap.congr_fun (congrArg Subtype.val hu) _
macro "tiles" : tactic => `(tactic| (intros; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff,
  Set.mem_compl_iff, Set.mem_univ, Pi.neg_apply, true_and] at *; omega))
structure ProjectionDecomposition (M : FiniteRankModel.{0} K) (I : Type) [Fintype I] where
  pr : I → M.toSubmoduleModel.endomorphismAlgebra
  idem : ∀ k, pr k * pr k = pr k
  trace_zero_on_real_span : ∀ k l, k ≠ l → pr k * pr l = 0
  sum : ∑ k, pr k = 1

namespace ProjectionDecomposition
variable (F : ProjectionDecomposition M I) {A B : Set I} {w : M.W}
open Classical in
def P (A : Set I) : M.toSubmoduleModel.endomorphismAlgebra := ∑ k, if k ∈ A then F.pr k else 0
def p (A : Set I) : M.W →ₗ[K] M.W := (F.P A).1
def E (A : Set I) : M.Sub Unit := SubmoduleModel.Sub.mapEnd (F.P A) ⊤
theorem P_mul_P (A B : Set I) : F.P A * F.P B = F.P (A ∩ B) := by
  classical
  simp only [P, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun l _ hl => by split_ifs <;> simp [F.trace_zero_on_real_span, hl]) (by simp)]
  split_ifs <;> simp_all [F.idem]
theorem P_univ : F.P Set.univ = 1 := by simp [P, F.sum]
theorem P_empty : F.P ∅ = 0 := by simp [P]
theorem P_inter_add_compl (A B : Set I) : F.P (A ∩ B) + F.P (A ∩ Bᶜ) = F.P A := by
  classical
  simp only [P, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp_all
theorem sum_P_inter_fibers {J : Type} (h : I → J) (s : Finset J) (A : Set I) :
    ∑ m ∈ s, F.P (A ∩ {k | h k = m}) = F.P (A ∩ {k | h k ∈ s}) := by
  classical
  simp only [P]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ A <;> simp [hk, Finset.sum_ite_eq]
theorem p_apply_p (A B : Set I) (w : M.W) : F.p A (F.p B w) = F.p (A ∩ B) w := by
  rw [p, p, p, ← P_mul_P]; rfl
theorem p_univ_apply (w : M.W) : F.p Set.univ w = w := by rw [p, P_univ]; rfl
theorem p_empty_apply (w : M.W) : F.p ∅ w = 0 := by rw [p, P_empty]; rfl
theorem p_inter_add_compl_apply (A B : Set I) (w : M.W) : F.p (A ∩ B) w + F.p (A ∩ Bᶜ) w = F.p A w := by
  rw [p, p, p, ← F.P_inter_add_compl A B]; rfl
theorem sum_p_inter_fibers_apply {J : Type} [DecidableEq J] (h : I → J) (A : Set I) (w : M.W) :
    ∑ m ∈ Finset.univ.image h, F.p (A ∩ {k | h k = m}) w = F.p A w := by
  have e := F.sum_P_inter_fibers h (Finset.univ.image h) A
  rw [show A ∩ {k | h k ∈ Finset.univ.image h} = A by ext; simp] at e
  simp only [p, ← e, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
theorem mem_to_submodule_iff_proj_eq_self : w ∈ toSubmodule2 (F.E A) ↔ F.p A w = w :=
  mem_idempotent_range_iff (by rw [P_mul_P, Set.inter_self])
theorem p_mem_E (A : Set I) (w : M.W) : F.p A w ∈ toSubmodule2 (F.E A) :=
  F.mem_to_submodule_iff_proj_eq_self.2 (by rw [p_apply_p, Set.inter_self])
variable {F}
private theorem p_eq_inter_of_mem_E (hw : w ∈ toSubmodule2 (F.E A)) : F.p B w = F.p (B ∩ A) w := by
  rw [← F.p_apply_p, F.mem_to_submodule_iff_proj_eq_self.1 hw]
theorem p_eq_of_agree_on_support (hw : w ∈ toSubmodule2 (F.E A)) {B B' : Set I} (h : ∀ k ∈ A, k ∈ B ↔ k ∈ B') :
    F.p B w = F.p B' w := by
  rw [p_eq_inter_of_mem_E hw, p_eq_inter_of_mem_E (B := B') hw, show B ∩ A = B' ∩ A from Set.ext fun k =>
    ⟨fun ⟨h1, h2⟩ => ⟨(h k h2).1 h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(h k h2).2 h1, h2⟩⟩]
theorem p_eq_zero_of_disjoint_support (hw : w ∈ toSubmodule2 (F.E A)) (h : ∀ k ∈ A, k ∉ B) : F.p B w = 0 := by
  rw [p_eq_of_agree_on_support hw (B' := ∅) fun k hk => iff_false_intro (h k hk), F.p_empty_apply]
theorem p_eq_self_of_support_subset (hw : w ∈ toSubmodule2 (F.E A)) (h : ∀ k ∈ A, k ∈ B) : F.p B w = w := by
  rw [p_eq_of_agree_on_support hw (B' := Set.univ) fun k hk => iff_true_intro (h k hk), F.p_univ_apply]
theorem E_mono (h : A ⊆ B) : F.E A ≤ F.E B :=
  le_of_toSubmodule_le fun _ hw => F.mem_to_submodule_iff_proj_eq_self.2 (p_eq_self_of_support_subset hw fun _ hk => h hk)
theorem p_mem_E_of_inter_subset (hw : w ∈ toSubmodule2 (F.E A)) {B C : Set I} (h : ∀ k ∈ A, k ∈ B → k ∈ C) :
    F.p B w ∈ toSubmodule2 (F.E C) := by
  rw [F.mem_to_submodule_iff_proj_eq_self, F.p_apply_p, p_eq_inter_of_mem_E hw, p_eq_inter_of_mem_E (B := B) hw, show C ∩ B ∩ A = B ∩ A from Set.ext fun k =>
    ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h k h2 h1, h1⟩, h2⟩⟩]
theorem mem_E_of_p_eq_zero (hw : w ∈ toSubmodule2 (F.E A)) (h0 : F.p B w = 0) {C : Set I}
    (h : ∀ k ∈ A, k ∉ B → k ∈ C) : w ∈ toSubmodule2 (F.E C) := by
  have e : F.p Bᶜ w = w := by
    have := F.p_inter_add_compl_apply Set.univ B w
    rwa [Set.univ_inter, Set.univ_inter, h0, zero_add, F.p_univ_apply] at this
  rw [F.mem_to_submodule_iff_proj_eq_self, ← e, F.p_apply_p]
  exact p_eq_of_agree_on_support hw fun k hk => ⟨fun h' => h'.2, fun h' => ⟨h k hk h', h'⟩⟩
variable (F)
theorem E_univ : F.E Set.univ = ⊤ := by rw [E, P_univ, SubmoduleModel.Sub.mapEnd_one]
theorem E_empty : F.E ∅ = ⊥ := by rw [E, P_empty, SubmoduleModel.Sub.mapEnd_zero]
theorem E_inter (A B : Set I) : F.E (A ∩ B) = F.E A ⊓ F.E B := by
  refine le_antisymm (le_inf (E_mono Set.inter_subset_left) (E_mono Set.inter_subset_right)) ?_
  refine le_of_toSubmodule_le fun w hw => F.mem_to_submodule_iff_proj_eq_self.2 ?_
  rw [← F.p_apply_p, F.mem_to_submodule_iff_proj_eq_self.1 (mem_inf_toSubmodule.1 hw).2, F.mem_to_submodule_iff_proj_eq_self.1 (mem_inf_toSubmodule.1 hw).1]
theorem E_union (A B : Set I) : F.E (A ∪ B) = F.E A ⊔ F.E B := by
  refine le_antisymm (le_of_toSubmodule_le fun w hw => mem_sup_toSubmodule.2 ⟨_, p_mem_E_of_inter_subset hw fun k _ h => h.2, _,
    p_mem_E_of_inter_subset hw fun k hk h => hk.resolve_left h.2, (F.p_inter_add_compl_apply _ A w).trans (F.mem_to_submodule_iff_proj_eq_self.1 hw)⟩)
    (sup_le (E_mono Set.subset_union_left) (E_mono Set.subset_union_right))
theorem E_eq_top_of_forall_mem (h : ∀ k, k ∈ A) : F.E A = ⊤ := by rw [Set.eq_univ_of_forall h, E_univ]
theorem E_eq_bot_of_forall_not_mem (h : ∀ k, k ∉ A) : F.E A = ⊥ := by rw [Set.eq_empty_of_forall_notMem h, E_empty]
theorem is_compl_E (A : Set I) : IsCompl (F.E A) (F.E Aᶜ) :=
  ⟨disjoint_iff.2 (by rw [← E_inter, Set.inter_compl_self, E_empty]),
    codisjoint_iff.2 (by rw [← E_union, Set.union_compl_self, E_univ])⟩
theorem E_split_by_complement (A B : Set I) : IsSplitAlong (F.E A) (F.E Aᶜ) (F.E B) := by
  rw [IsSplitAlong, ← E_inter, ← E_inter, ← E_union, Set.inter_union_compl]
theorem val_E_union_le (A B : Set I) : val (F.E (A ∪ B)) ≤ val (F.E A) + val (F.E B) := by
  rw [E_union, ← ValuedLattice.val_sup_add_val_inf2]; linarith [CompleteValuedLattice.val_nonneg (F.E A ⊓ F.E B)]
theorem val_E_inter_compl_of_subset (h : B ⊆ A) : val (F.E (A ∩ Bᶜ)) = val (F.E A) - val (F.E B) := by
  have e := ValuedLattice.val_sup_add_val_inf2 (F.E B) (F.E (A ∩ Bᶜ))
  have u : B ∪ A ∩ Bᶜ = A := Set.union_diff_cancel h
  rw [← E_union, ← E_inter, F.E_eq_bot_of_forall_not_mem (A := B ∩ (A ∩ Bᶜ)) fun k hk => hk.2.2 hk.1,
    CompleteValuedLattice.val_bot, u] at e
  linarith
theorem E_le_of_singletons {S : M.Sub Unit} (h : ∀ k ∈ A, F.E {k} ≤ S) : F.E A ≤ S := by
  classical
  refine le_of_toSubmodule_le fun w hw => ?_
  rw [← F.mem_to_submodule_iff_proj_eq_self.1 hw, ← F.sum_p_inter_fibers_apply id A w]
  refine Submodule.sum_mem _ fun m _ => toSubmodule_mono ?_ (F.p_mem_E _ w)
  by_cases hm : m ∈ A
  · exact (E_mono fun k hk => hk.2).trans (h m hm)
  · exact (F.E_eq_bot_of_forall_not_mem (A := A ∩ {k | id k = m}) fun k ⟨h1, h2⟩ => hm (h2 ▸ h1)).trans_le bot_le
private theorem E_eq_iSup_singletons (A : Set I) : F.E A = ⨆ k ∈ Finset.univ, ⨆ _ : k ∈ A, F.E {k} :=
  le_antisymm (F.E_le_of_singletons fun k hk => le_iSup₂_of_le k (Finset.mem_univ k) (le_iSup_of_le hk le_rfl))
    (iSup₂_le fun _ _ => iSup_le fun hk => E_mono (Set.singleton_subset_iff.2 hk))

def DegreeCompatible (c : LocalModels.CellDecomposition M) (f : I → ℤ) : Prop :=
  ∀ a : ℝ, c.z.step a = F.E {k | a ≤ f k} ∧ c.z'.step a = F.E {k | a ≤ -f k}
theorem is_filtration_of_bounded_integer_weights {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) :
    IsFiltration fun a : ℝ => F.E {k | a ≤ f k} := by
  rw [show (fun a : ℝ => F.E {k | a ≤ f k}) = _ from funext fun a => F.E_eq_iSup_singletons _]
  exact Filtration2.valid_finite_sup _ _ _ (by simpa [E_univ] using (F.E_eq_iSup_singletons Set.univ).symm)
theorem is_integer_step_weight_filtration {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) :
    IsIntegerStep (F.is_filtration_of_bounded_integer_weights hf).toFiltration3 R := by
  refine ⟨fun a => ?_, F.E_eq_top_of_forall_mem fun k => ?_, F.E_eq_bot_of_forall_not_mem fun k => ?_⟩
  · simp only [IsFiltration.toFiltration_step, Int.cast_le, Int.ceil_le]
  · simp only [Set.mem_ofPred_eq]; exact_mod_cast (abs_le.1 (hf k)).1
  · simp only [Set.mem_ofPred_eq, not_le]
    exact_mod_cast Int.lt_add_one_of_le (abs_le.1 (hf k)).2
theorem exists_measurable_rep {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) :
    ∃ c : LocalModels.CellDecomposition M, c.R = R ∧ F.DegreeCompatible c f := by
  have hf' : ∀ k, |(-f) k| ≤ R := fun k => (abs_neg (f k)).trans_le (hf k)
  refine ⟨⟨(F.is_filtration_of_bounded_integer_weights hf).toFiltration3, (F.is_filtration_of_bounded_integer_weights hf').toFiltration3, R, ?_, F.is_integer_step_weight_filtration hf⟩, rfl,
    fun a => ⟨rfl, by simp⟩⟩
  refine Filtration2.opposite_of_dense_isCompl ((Set.countable_range (Int.cast : ℤ → ℝ)).dense_compl ℝ) fun a ha => ?_
  have e : {k | -a ≤ ((-f) k : ℝ)} = {k | a ≤ (f k : ℝ)}ᶜ := Set.ext fun k => by
    simp only [Pi.neg_apply, Int.cast_neg, neg_le_neg_iff, Set.mem_ofPred_eq, Set.mem_compl_iff,
      not_le]
    exact (le_iff_lt_or_eq).trans (or_iff_left fun e => ha ⟨f k, e⟩)
  show IsCompl (F.E {k | a ≤ (f k : ℝ)}) (F.E {k | -a ≤ ((-f) k : ℝ)})
  rw [e]; exact F.is_compl_E _
theorem finite_bddAbove (f : I → ℤ) : ∃ R : ℕ, ∀ k, |f k| ≤ R := by
  refine ⟨∑ k, (f k).natAbs, fun k => ?_⟩
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Finset.single_le_sum (f := fun k => (f k).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ k)
theorem exists_represented_grading (f : I → ℤ) : ∃ c : LocalModels.CellDecomposition M, F.DegreeCompatible c f := by
  obtain ⟨R, hR⟩ := finite_bddAbove f
  exact (F.exists_measurable_rep hR).imp fun _ h => h.2
end ProjectionDecomposition
end AuxiliaryTheory.PrimeCoordinates.FrobeniusEstimates
