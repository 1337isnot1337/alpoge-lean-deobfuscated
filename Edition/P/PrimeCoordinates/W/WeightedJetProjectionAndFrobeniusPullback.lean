/- Reading edition
Defines a weighted projection of jets, bounds its valuation by the family growth rate, and
expresses graded jets after Frobenius pullback through successive splits.
-/

module

public import P.PrimeCoordinates.C.CoordinateSplittingAndCommutation

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiltrationSplitting
open MetricCone LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {I : Type} [Fintype I]

theorem mem_sigma_tensor_iff_coord_mem {J : Type} [Fintype J] {A : J → M.Sub Unit} {s : J → M.W} :
    s ∈ (productSub A).1 ↔ ∀ j, s j ∈ toSubmodule2 (A j) := mem_sigmaTensor_iff A s
theorem mem_coord_image_iff {n : ℕ} (j : Fin n) {S : M.Sub (Fin n)} {y : M.W} :
    y ∈ toSubmodule2 (S.map (coord2 K n j)) ↔ ∃ s ∈ S.1, s j = y := by
  have e : ∀ s : Fin n → M.W, act2 M.W (coord2 K n j) s = fun _ => s j := fun s =>
    AuxiliaryTheory.arithmeticAction_of_selection_entries (fun _ => j) (coord2 K n j) (fun _ => ite_eq_left rfl)
      (fun _ _ h => ite_eq_right fun e => h (Fin.ext e)) s
  simp only [mem_unit_submodule_iff, SubmoduleModel.Sub.mem_map2, e]
  exact exists_congr fun s => and_congr_right fun _ => ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩

theorem jets_invariant_of_idempotent (X : SaturatedFamily M) {u : M.toSubmoduleModel.endomorphismAlgebra} (hu : u * u = u) (hX : ∀ e, (X.b e).BoundedTensorSublattice u.1)
    (γ : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : (X.jets γ q).BoundedTensorSublattice u.1 := by
  refine (SubmoduleModel.Sub.split_iff_stable_of_idempotent hu _).1 (le_antisymm (iSup_le fun e => ?_) (sup_le inf_le_left inf_le_left))
  have st : (((X.b e).comap2 (symPowMatrix γ e)).map (trunc K q e)).BoundedTensorSublattice u.1 := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, SubmoduleModel.Sub.mem_comap2.2 (SubmoduleModel.arithmetic_action_map_end u.1 _ s ▸ hX e _ hs), SubmoduleModel.arithmetic_action_map_end u.1 _ s⟩
  have le : ((X.b e).comap2 (symPowMatrix γ e)).map (trunc K q e) ≤ X.jets γ q :=
    le_iSup (fun e => ((X.b e).comap2 (symPowMatrix γ e)).map (trunc K q e)) e
  exact ((SubmoduleModel.Sub.split_iff_stable_of_idempotent hu _).2 st).le.trans (sup_le_sup (inf_le_inf_right _ le) (inf_le_inf_right _ le))

theorem jets_mem_of_pull_residue_class (X : SaturatedFamily M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) {r ρ n m : ℕ} (hρ : ρ < r)
    (hm : r * m + ρ < n + r) {s : Fin n → M.W} (hs : s ∈ (StructuralData.pull r (X.jets γ) n).1) (finiteIndex : Fin m → Fin n)
    (hix : ∀ b, (finiteIndex b : ℕ) = r * b + ρ) : (fun b => s (finiteIndex b)) ∈ (X.jets γ m).1 := by
  have hr : 0 < r := by omega
  have hL : m ≤ (n + r - 1 - ρ) / r := (Nat.le_div_iff_mul_le hr).2 (by rw [mul_comm]; omega)
  have lt : ∀ b : Fin ((n + r - 1 - ρ) / r), r * b + ρ < n := fun b => by
    have := (Nat.le_div_iff_mul_le hr).1 (Nat.succ_le_of_lt b.2)
    rw [Nat.succ_mul, mul_comm] at this
    omega
  have h₁ := SubmoduleModel.Sub.mem_comap2.1 ((iInf_le (fun ρ : Fin r => (X.jets γ _).comap2 (representativeOrZero K r ρ n)) ⟨ρ, hρ⟩ :) hs)
  rw [AuxiliaryTheory.arithmeticAction_of_selection_entries (fun b => (⟨_, lt b⟩ : Fin n)) (representativeOrZero K r ρ n) (fun _ => ite_eq_left rfl)
    fun _ _ h => ite_eq_right fun e => h (Fin.ext e)] at h₁
  rw [← X.map_trunc_jets hγ hL]
  refine ⟨_, h₁, ?_⟩
  rw [AuxiliaryTheory.arithmeticAction_of_selection_entries (Fin.castLE hL) (trunc K _ _) (fun _ => ite_eq_left rfl)
    fun _ _ h => ite_eq_right fun e => h (Fin.ext e.symm)]
  exact funext fun b => congrArg s (Fin.ext (hix b).symm)

theorem mul_add_le_iff_lex {r a u x w : ℤ} (hu : 0 ≤ u) (hu' : u ≤ r) (hw : 0 ≤ w) (hw' : w < r) :
    r * a + u ≤ r * x + w ↔ a < x ∨ a = x ∧ u ≤ w := by
  rcases lt_trichotomy a x with h | rfl | h
  · exact iff_of_true (by nlinarith) (.inl h)
  · simp
  · exact iff_of_false (by nlinarith) (by omega)

namespace ProjectionDecomposition
variable {F : ProjectionDecomposition M I} {x : I → ℤ}
theorem DegreeCompatible.mem_leadingCoefficientSpace {c : LocalModels.CellDecomposition M} {f : I → ℤ} (hc : F.DegreeCompatible c f) (X : SaturatedFamily M) (γ : Matrix (Fin 2) (Fin 2) K)
    (j : Fin (2 * c.R + 1)) {y : M.W} : y ∈ toSubmodule2 (X.leadingCoefficientSpace γ c.z c.R j ⊓ c.z'.step (j - c.R)) ↔
      ∃ s ∈ (X.jets γ (2 * c.R + 1)).1, (∀ i : Fin (2 * c.R + 1),
        s i ∈ toSubmodule2 (F.E {k | (c.R : ℤ) - (i : ℕ) + (if (i : ℕ) < j then 1 else 0) ≤ f k})) ∧
        F.p {k | f k = c.R - (j : ℕ)} (s j) = y := by
  have e₁ : ∀ i : Fin (2 * c.R + 1), c.z.step (c.R - i + if (i : ℕ) < j then 1 else 0) =
      F.E {k | (c.R : ℤ) - (i : ℕ) + (if (i : ℕ) < j then 1 else 0) ≤ f k} := fun i => by
    rw [← hc.exists_power_series_correction]; congr 1; split_ifs <;> simp
  have e₂ : c.z.step (c.R - j + 1) = F.E {k | (c.R : ℤ) - (j : ℕ) + 1 ≤ f k} := by rw [← hc.exists_power_series_correction]; simp
  have e₃ : c.z'.step (j - c.R) = F.E {k | f k ≤ (c.R : ℤ) - (j : ℕ)} := by rw [← hc.opposite_step_neg_eq]; simp
  simp only [SaturatedFamily.leadingCoefficientSpace, e₁, e₂, e₃, mem_inf_toSubmodule, mem_sup_toSubmodule, mem_coord_image_iff]
  constructor
  · rintro ⟨⟨_, ⟨s, ⟨hs, hs'⟩, rfl⟩, v, hWitness, e⟩, hy⟩
    have hj := mem_sigma_tensor_iff_coord_mem.1 hs' j
    rw [ite_eq_right (lt_irrefl _)] at hj
    refine ⟨s, hs, mem_sigma_tensor_iff_coord_mem.1 hs', ?_⟩
    rw [← F.mem_to_submodule_iff_proj_eq_self.1 hy, ← e, map_add, p_eq_zero_of_disjoint_support hWitness (B := {k | f k ≤ c.R - (j : ℕ)}) (by tiles), add_zero]
    exact p_eq_of_agree_on_support hj (by tiles)
  · rintro ⟨s, hs, hs', rfl⟩
    have hj := hs' j
    rw [ite_eq_right (lt_irrefl _)] at hj
    refine ⟨⟨s j, ⟨s, ⟨hs, mem_sigma_tensor_iff_coord_mem.2 hs'⟩, rfl⟩, -F.p (Set.univ ∩ {k | f k = c.R - (j : ℕ)}ᶜ) (s j),
      Submodule.neg_mem _ (p_mem_E_of_inter_subset hj (by tiles)), ?_⟩, p_mem_E_of_inter_subset hj (by tiles)⟩
    have := F.p_inter_add_compl_apply Set.univ {k | f k = c.R - (j : ℕ)} (s j)
    rw [Set.univ_inter, p_univ_apply] at this
    exact add_neg_eq_iff_eq_add.2 this.symm

variable (F x) in
def weightedJetProjection (R : ℕ) (J : M.Sub (Fin (2 * R + 1))) : M.Sub Unit :=
  (((J ⊓ productSub fun i : Fin (2 * R + 1) => F.E {k | (R : ℤ) - (i : ℕ) ≤ x k}) ⊔
    productSub fun i : Fin (2 * R + 1) => F.E {k | (R : ℤ) - (i : ℕ) < x k}) ⊓
    productSub fun i : Fin (2 * R + 1) => F.E {k | x k ≤ (R : ℤ) - (i : ℕ)}).map fun _ _ => 1
theorem mem_weighted_jet_projection_iff {R : ℕ} {J : M.Sub (Fin (2 * R + 1))} {y : M.W} : y ∈ toSubmodule2 (F.weightedJetProjection x R J) ↔
    ∃ s ∈ J.1, (∀ i : Fin (2 * R + 1), s i ∈ toSubmodule2 (F.E {k | (R : ℤ) - (i : ℕ) ≤ x k})) ∧
      ∑ i : Fin (2 * R + 1), F.p {k | x k = R - (i : ℕ)} (s i) = y := by
  constructor
  · rintro ⟨t, ⟨ht, ht'⟩, e⟩
    obtain ⟨s, ⟨hs, hs'⟩, v, hWitness, rfl⟩ := SubmoduleModel.Sub.mem_sup2.1 ht
    refine ⟨s, hs, mem_sigma_tensor_iff_coord_mem.1 hs', Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (congrFun e ())⟩
    rw [one_smul, ← F.mem_to_submodule_iff_proj_eq_self.1 (mem_sigma_tensor_iff_coord_mem.1 ht' i), Pi.add_apply, map_add,
      p_eq_zero_of_disjoint_support (mem_sigma_tensor_iff_coord_mem.1 hWitness i) (B := {k | x k ≤ R - (i : ℕ)}) (by tiles), add_zero]
    exact p_eq_of_agree_on_support (mem_sigma_tensor_iff_coord_mem.1 hs' i) (by tiles)
  · rintro ⟨s, hs, hs', rfl⟩
    refine ⟨fun i => F.p {k | x k = R - (i : ℕ)} (s i), ⟨SubmoduleModel.Sub.mem_sup2.2 ⟨s, ⟨hs, mem_sigma_tensor_iff_coord_mem.2 hs'⟩,
      fun i => -F.p (Set.univ ∩ {k | x k = R - (i : ℕ)}ᶜ) (s i), mem_sigma_tensor_iff_coord_mem.2 fun i =>
        Submodule.neg_mem _ (p_mem_E_of_inter_subset (hs' i) (by tiles)), funext fun i => ?_⟩,
      mem_sigma_tensor_iff_coord_mem.2 fun i => p_mem_E_of_inter_subset (hs' i) (by tiles)⟩, funext fun _ => ?_⟩
    swap
    · exact (arithmeticAction_apply _ _ _).trans (Finset.sum_congr rfl fun _ _ => one_smul _ _)
    have := F.p_inter_add_compl_apply Set.univ {k | x k = R - (i : ℕ)} (s i)
    rw [Set.univ_inter, p_univ_apply] at this
    exact add_neg_eq_iff_eq_add.2 this.symm
theorem weighted_jet_projection_fiber_stable {R : ℕ} {J : M.Sub (Fin (2 * R + 1))} {h : I → ℤ} (hIndexJ : ∀ m, J.BoundedTensorSublattice (F.p {k | h k = m})) :
    F.IsFiberStable h (F.weightedJetProjection x R J) := by
  intro m _ hw
  obtain ⟨s, hs, hs', rfl⟩ := mem_weighted_jet_projection_iff.1 hw
  refine mem_weighted_jet_projection_iff.2 ⟨_, hIndexJ m s hs, fun i => p_mem_E_of_inter_subset (hs' i) fun _ hk _ => hk, ?_⟩
  simp only [map_sum, p_apply_p, Set.inter_comm]

theorem val_weighted_jet_projection_le_growth {R : ℕ} (hx : ∀ k, |x k| ≤ R) (X : SaturatedFamily M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) :
    val (F.weightedJetProjection x R (X.jets γ _)) ≤ X.growthRate := by
  obtain ⟨c, rfl, hc⟩ := F.exists_measurable_rep hx
  rw [← SaturatedFamily.dim_gradedJetSpace hγ X c, ← F.val_split (-x)]
  refine ValuedLattice.val_mono (split_le_of_proj_mem fun n _ hz hz' => ?_)
  obtain ⟨s, hs, hs', rfl⟩ := mem_weighted_jet_projection_iff.1 hz
  have comp : ∀ i : Fin (2 * c.R + 1), F.p {k | x k = c.R - (i : ℕ)}
      (∑ i : Fin (2 * c.R + 1), F.p {k | x k = c.R - (i : ℕ)} (s i)) = F.p {k | x k = c.R - (i : ℕ)} (s i) := by
    intro i
    rw [map_sum, Finset.sum_eq_single i (fun l _ hl => p_eq_zero_of_disjoint_support (F.p_mem_E _ _) ?_) (by simp), p_apply_p, Set.inter_self]
    have := Fin.val_ne_of_ne hl
    tiles
  by_cases hn : |n| ≤ c.R
  · have hn' := abs_le.1 hn
    let j : Fin (2 * c.R + 1) := ⟨(n + c.R).toNat, by omega⟩
    have hj : ((j : ℕ) : ℤ) = n + c.R := Int.toNat_of_nonneg (by omega)
    refine toSubmodule_mono (le_iSup _ j) ((hc.mem_leadingCoefficientSpace X γ j).2 ⟨s, hs, fun i => ?_, ?_⟩)
    · split_ifs with hi
      · exact mem_E_of_p_eq_zero (hs' i) ((comp i).symm.trans (p_eq_zero_of_disjoint_support hz' (by tiles))) (by tiles)
      · simpa using hs' i
    · exact (comp j).symm.trans (p_eq_of_agree_on_support hz' (by tiles))
  · rw [p_eq_zero_of_disjoint_support hz' (B := {k | (-x) k = n}) fun k _ hk => hn (by rw [← show -x k = n from hk, abs_neg]; exact hx k)]
    exact Submodule.zero_mem _

theorem gradedJetSpace_pull {R : ℕ} (hx : ∀ k, |x k| ≤ R) (X : SaturatedFamily M) (Λ : FrobeniusData K) (s₀ : OnePoint K) {w : I → ℤ}
    (hw : ∀ k, 0 ≤ w k ∧ w k < Λ.q) {c : LocalModels.CellDecomposition M} (hc : F.DegreeCompatible c fun k => Λ.q * x k + w k) :
    (X.pull Λ).gradedJetSpace (chartMatrix s₀) c = F.inducedMap (-x) (F.inducedMap w (F.weightedJetProjection x R (X.jets (chartMatrix (Λ.up 1 s₀)) _))) := by
  have det : ∀ s : OnePoint K, (chartMatrix s).det ≠ 0 := fun s => by rw [det_chartMatrix]; exact one_ne_zero
  obtain ⟨r, hr⟩ : ∃ r, Λ.q = r + 1 := Nat.exists_eq_succ_of_ne_zero Λ.q_pos.ne'
  obtain ⟨d, hR, hd⟩ := F.exists_measurable_rep (f := fun k => Λ.q * x k + w k) (R := Λ.q * R + r) fun k => by
    have h₁ := abs_le.1 (hx k)
    have h₂ := hw k
    rw [hr] at h₂ ⊢
    push_cast at h₂ ⊢
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  rw [SaturatedFamily.gradedJetSpace_translate (det s₀) _ d (det s₀) (one_smul K _).symm c 0 (by simpa using (hd.eq hc).1)
    (by simpa using (hd.eq hc).2)]
  refine ValuedLattice.eq_of_le_of_val_le (iSup_le fun j => le_of_toSubmodule_le fun y hy => ?_) ?_
  swap
  · rw [val_split, val_split, FiniteRankModel.val_eq_dim ((X.pull Λ).gradedJetSpace _ _), SaturatedFamily.dim_gradedJetSpace (det s₀), (X.pull_growth_and_degree Λ).1]
    exact val_weighted_jet_projection_le_growth hx X (det _)
  obtain ⟨s, hs, hs', rfl⟩ := (hd.mem_leadingCoefficientSpace _ _ j).1 hy
  obtain ⟨b₀, ρ, hρ, hj⟩ : ∃ b₀ ρ : ℕ, ρ < Λ.q ∧ (j : ℕ) = Λ.q * b₀ + ρ :=
    ⟨j / Λ.q, j % Λ.q, Nat.mod_lt _ Λ.q_pos, (Nat.div_add_mod _ _).symm⟩
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = r - ρ := ⟨_, rfl⟩
  have hSubOffsetEq : ∀ b : ℕ, (d.R : ℤ) - (Λ.q * b + ρ : ℕ) = Λ.q * (R - b) + u := fun b => by rw [hR, hu]; push_cast; ring
  have lex : ∀ (a v : ℤ) k, u ≤ v → v ≤ u + 1 → (Λ.q * a + v ≤ Λ.q * x k + w k ↔ a < x k ∨ a = x k ∧ v ≤ w k) :=
    fun a v k h h' => mul_add_le_iff_lex (by omega) (by omega) (hw k).1 (hw k).2
  have top : {k | Λ.q * x k + w k = d.R - (j : ℕ)} = {k | x k = R - b₀ ∧ w k = u} := Set.ext fun k => by
    have h₁ := lex (R - b₀) u k le_rfl (by omega)
    have h₂ := lex (R - b₀) (u + 1) k (by omega) le_rfl
    simp only [Set.mem_ofPred_eq, hj, hSubOffsetEq]
    omega
  rw [top]
  by_cases hb : b₀ < 2 * R + 1
  swap
  · rw [p_eq_zero_of_disjoint_support (F.mem_to_submodule_iff_proj_eq_self.2 (F.p_univ_apply _)) (B := {k | x k = R - b₀ ∧ w k = u}) fun k _ hk => by
      have := abs_le.1 (hx k)
      have := hk.1
      omega]
    exact Submodule.zero_mem _
  have lt : ∀ b : Fin (2 * R + 1), Λ.q * b + ρ < 2 * d.R + 1 := fun b => by
    have := Nat.mul_le_mul_left Λ.q (Nat.le_of_lt_succ b.2)
    rw [hR]; nlinarith
  let finiteIndex : Fin (2 * R + 1) → Fin (2 * d.R + 1) := fun b => ⟨_, lt b⟩
  have hf : ∀ b : Fin (2 * R + 1), s (finiteIndex b) ∈ toSubmodule2 (F.E {k | (R : ℤ) - (b : ℕ) < x k ∨
      (R : ℤ) - (b : ℕ) = x k ∧ u + (if (b : ℕ) < b₀ then 1 else 0) ≤ w k}) := fun b => by
    refine toSubmodule_mono (E_mono fun k hk => (lex _ _ k (by split_ifs <;> omega) (by split_ifs <;> omega)).1 ?_) (hs' (finiteIndex b))
    have e : (finiteIndex b : ℕ) < j ↔ (b : ℕ) < b₀ := by
      rw [hj, add_lt_add_iff_right]; exact Nat.mul_lt_mul_left Λ.q_pos
    simpa only [Set.mem_ofPred_eq, e, finiteIndex, hSubOffsetEq, add_assoc] using hk
  rw [SaturatedFamily.jets_pull_chart] at hs
  have hIndexJ := jets_mem_of_pull_residue_class X (det _) hρ (m := 2 * R + 1) (by rw [hR]; nlinarith) hs finiteIndex fun _ => rfl
  have h₁ := mem_split_iff (f := w) (n := u)
    ((mem_weighted_jet_projection_iff (x := x)).2 ⟨_, hIndexJ, fun b => toSubmodule_mono (E_mono (by intro; tiles)) (hf b), rfl⟩)
    (Submodule.sum_mem _ fun b _ => p_mem_E_of_inter_subset (hf b) (by split_ifs <;> tiles))
  have h₂ := mem_split_iff (f := -x) (n := -(R - b₀)) h₁ (by
    rw [map_sum]
    exact Submodule.sum_mem _ fun b _ => by rw [p_apply_p]; exact p_mem_E_of_inter_subset (hf b) (by split_ifs <;> tiles))
  rw [map_sum, map_sum, Finset.sum_eq_single ⟨b₀, hb⟩ (fun b _ hb' => ?_) (by simp), p_apply_p, p_apply_p] at h₂
  · rw [show j = finiteIndex ⟨b₀, hb⟩ from Fin.ext hj]
    rwa [p_eq_of_agree_on_support (F.mem_to_submodule_iff_proj_eq_self.2 (F.p_univ_apply _)) (B := _ ∩ _ ∩ _) (B' := {k | x k = R - b₀ ∧ w k = u})] at h₂
    tiles
  · have : (b : ℕ) ≠ b₀ := fun e => hb' (Fin.ext e)
    rw [p_apply_p, p_apply_p]
    exact p_eq_zero_of_disjoint_support (hf b) (by tiles)
end ProjectionDecomposition
end AuxiliaryTheory.PrimeCoordinates.FiltrationSplitting
