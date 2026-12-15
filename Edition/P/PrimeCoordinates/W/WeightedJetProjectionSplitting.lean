/- Reading edition
Defines weighted jet projection and expresses the graded jet space of a Frobenius pullback
through successive splittings by digit weights and negated coarse weights.
-/

module
public import P.PrimeCoordinates.F.FiltrationSplittingDistanceBounds
@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FrobeniusEstimates
open MetricCone LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {I : Type} [Fintype I]
theorem mem_sigma_tensor_iff_coord_mem {J : Type} [Fintype J] {A : J → M.Sub Unit} {s : J → M.W} :
    s ∈ (productSub A).1 ↔ ∀ j, s j ∈ toSubmodule2 (A j) :=
  mem_sigmaTensor_iff A s
theorem mem_coord_image_iff {n : ℕ} (j : Fin n) {S : M.Sub (Fin n)} {y : M.W} :
    y ∈ toSubmodule2 (S.map (coord2 K n j)) ↔ ∃ s ∈ S.1, s j = y := by
  refine exists_congr fun s => and_congr_right fun _ => ?_
  refine ⟨fun h => (by simpa [arithmeticAction_apply, coord2, Fin.val_inj] using congrFun h ()), fun h => ?_⟩
  funext u
  simpa [arithmeticAction_apply, coord2, Fin.val_inj] using h
theorem jets_invariant_of_idempotent (X : SaturatedFamily M) {u : M.toSubmoduleModel.endomorphismAlgebra} (hu : u * u = u) (hX : ∀ e, (X.b e).BoundedTensorSublattice u.1)
    (γ : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : (X.jets γ q).BoundedTensorSublattice u.1 := by
  have := hu
  have h : X.jets γ q ≤ SubmoduleModel.Sub.comapEnd u (X.jets γ q) := by
    refine iSup_le fun e => (SubmoduleModel.Sub.gc_mapEnd_comapEnd u).le_iff_le.1 ?_
    rw [SubmoduleModel.Sub.mapEnd_map]
    refine le_trans (SubmoduleModel.Sub.le_iff_pointwise.2 fun y hy => ?_)
      (le_iSup (fun e => ((X.b e).comap2 (symPowMatrix γ e)).map (trunc K q e)) e)
    obtain ⟨z, hz, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hy
    obtain ⟨w, hw, rfl⟩ := SubmoduleModel.Sub.mem_mapEnd.1 hz
    refine SubmoduleModel.Sub.mem_map2.2 ⟨fun i => u.1 (w i), ?_, rfl⟩
    show act2 M.W _ (fun i => u.1 (w i)) ∈ (X.b e).1
    rw [SubmoduleModel.arithmetic_action_map_end]
    exact hX e _ hw
  exact fun x hx => h hx
theorem jets_mem_of_pull_residue_class (X : SaturatedFamily M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) {r ρ n m : ℕ} (hρ : ρ
    < r)
    (hm : r * m + ρ < n + r) {s : Fin n → M.W} (hs : s ∈ (StructuralData.pull r (X.jets γ) n).1) (finiteIndex : Fin m →
        Fin n)
    (hix : ∀ b, (finiteIndex b : ℕ) = r * b + ρ) : (fun b => s (finiteIndex b)) ∈ (X.jets γ m).1 := by
  have hm' : m ≤ (n + r - 1 - ρ) / r := (Nat.le_div_iff_mul_le (by omega)).2
    (by rw [mul_comm]; omega)
  have hs' := (iInf_le (fun ρ' : Fin r => (X.jets γ _).comap2 (representativeOrZero K r ρ' n)) ⟨ρ, hρ⟩) hs
  rw [← X.map_trunc_jets hγ hm']
  refine ⟨_, hs', funext fun b => ?_⟩
  have hb : (b : ℕ) < (n + r - 1 - ρ) / r := lt_of_lt_of_le b.2 hm'
  rw [arithmeticAction_apply, Finset.sum_eq_single ⟨b, hb⟩ (fun j _ hj => by
      rw [show trunc K m _ b j = 0 from ite_eq_right fun h => hj (Fin.ext h.symm), zero_smul]) (by
          simp),
    show trunc K m _ b ⟨b, hb⟩ = 1 from ite_eq_left rfl, one_smul, arithmeticAction_apply,
    Finset.sum_eq_single (finiteIndex b) (fun i _ hi => by
      rw [show representativeOrZero K r ρ n ⟨b, hb⟩ i = 0 from ite_eq_right fun h => hi (Fin.ext (h.trans (hix
          b).symm)), zero_smul])
      (by simp),
    show representativeOrZero K r ρ n ⟨b, hb⟩ (finiteIndex b) = 1 from ite_eq_left (hix b), one_smul]
theorem mul_add_le_iff_lex {r a u x w : ℤ} (hu : 0 ≤ u) (hu' : u ≤ r) (hw : 0 ≤ w) (hw' : w < r) :
    r * a + u ≤ r * x + w ↔ a < x ∨ a = x ∧ u ≤ w := by
  constructor
  · intro h
    rcases lt_trichotomy a x with hax | rfl | hax
    · exact Or.inl hax
    · exact Or.inr ⟨rfl, by linarith⟩
    · nlinarith [mul_le_mul_of_nonneg_left (show x + 1 ≤ a by omega) (show 0 ≤ r by omega)]
  · rintro (hax | ⟨rfl, h⟩)
    · nlinarith [mul_le_mul_of_nonneg_left (show a + 1 ≤ x by omega) (show 0 ≤ r by omega)]
    · linarith
namespace ProjectionDecomposition
variable {F : ProjectionDecomposition M I} {x : I → ℤ}
theorem DegreeCompatible.mem_leadingCoefficientSpace {c : LocalModels.CellDecomposition M} {f : I → ℤ} (hc : F.DegreeCompatible c f) (X : SaturatedFamily M) (γ : Matrix (Fin 2)
    (Fin 2) K)
    (j : Fin (2 * c.R + 1)) {y : M.W} : y ∈ toSubmodule2 (X.leadingCoefficientSpace γ c.z c.R j ⊓ c.z'.step (j - c.R)) ↔
      ∃ s ∈ (X.jets γ (2 * c.R + 1)).1, (∀ i : Fin (2 * c.R + 1),
        s i ∈ toSubmodule2 (F.E {k | (c.R : ℤ) - (i : ℕ) + (if (i : ℕ) < j then 1 else 0) ≤ f k})) ∧
        F.p {k | f k = c.R - (j : ℕ)} (s j) = y := by
  have hA : ∀ i : Fin (2 * c.R + 1), c.z.step ((c.R : ℝ) - (i : ℕ) + if (i : ℕ) < (j : ℕ) then 1
      else 0) =
      F.E {k | (c.R : ℤ) - (i : ℕ) + (if (i : ℕ) < j then 1 else 0) ≤ f k} := fun i => by
    rw [← hc.exists_power_series_correction]; congr 1; split_ifs <;> push_cast <;> ring
  have hB : c.z.step ((c.R : ℝ) - (j : ℕ) + 1) = F.E {k | (c.R : ℤ) - (j : ℕ) + 1 ≤ f k} := by
    rw [← hc.exists_power_series_correction]; congr 1; push_cast; ring
  have hC : c.z'.step ((j : ℕ) - (c.R : ℝ)) = F.E {k | f k ≤ (c.R : ℤ) - (j : ℕ)} := by
    rw [← hc.opposite_step_neg_eq]; congr 1; push_cast; ring
  simp only [SaturatedFamily.leadingCoefficientSpace, hA, hB, hC, mem_inf_toSubmodule, mem_sup_toSubmodule]
  constructor
  · rintro ⟨⟨u, hu, v, hWitness, rfl⟩, hy⟩
    obtain ⟨s, ⟨hSMem7, hSCondition⟩, rfl⟩ := (mem_coord_image_iff j).1 hu
    have hs := mem_sigma_tensor_iff_coord_mem.1 hSCondition
    have hsj := hs j
    simp only [lt_self_iff_false, ite_false, add_zero] at hsj
    have h1 : s j + v ∈ toSubmodule2 (F.E ({k | (c.R : ℤ) - (j : ℕ) ≤ f k} ∩ {k | f k ≤ (c.R : ℤ) - (j : ℕ)}))
        := by
      rw [F.E_inter]
      exact ⟨Submodule.add_mem _ hsj (toSubmodule_mono (F.E_mono (by intro k hk; tiles)) hWitness), hy⟩
    refine ⟨s, hSMem7, hs, ?_⟩
    rw [← F.p_eq_self_of_support_subset h1 (B := {k | f k = c.R - (j : ℕ)}) (by tiles), map_add, F.p_eq_zero_of_disjoint_support hWitness (by
        tiles),
      add_zero]
  · rintro ⟨s, hSMem7, hs, rfl⟩
    have hsj := hs j
    simp only [lt_self_iff_false, ite_false, add_zero] at hsj
    refine ⟨⟨s j, (mem_coord_image_iff j).2 ⟨s, ⟨hSMem7, mem_sigma_tensor_iff_coord_mem.2 hs⟩, rfl⟩, _, ?_, add_sub_cancel _
        _⟩,
      toSubmodule_mono (F.E_mono (by intro k hk; tiles)) (F.p_mem_E _ _)⟩
    refine F.mem_E_of_p_eq_zero (Submodule.sub_mem _ (toSubmodule_mono (F.E_mono (by intro k hk; tiles))
        (F.p_mem_E _ _)) hsj)
      (B := {k | f k = c.R - (j : ℕ)}) ?_ (by tiles)
    simp only [map_sub, F.p_apply_p, Set.inter_self, sub_self]
variable (F x) in
def weightedJetProjection (R : ℕ) (J : M.Sub (Fin (2 * R + 1))) : M.Sub Unit :=
  (((J ⊓ productSub fun i : Fin (2 * R + 1) => F.E {k | (R : ℤ) - (i : ℕ) ≤ x k}) ⊔
    productSub fun i : Fin (2 * R + 1) => F.E {k | (R : ℤ) - (i : ℕ) < x k}) ⊓
    productSub fun i : Fin (2 * R + 1) => F.E {k | x k ≤ (R : ℤ) - (i : ℕ)}).map fun _ _ => 1
theorem mem_weighted_jet_projection_iff {R : ℕ} {J : M.Sub (Fin (2 * R + 1))} {y : M.W} : y ∈ toSubmodule2 (F.weightedJetProjection x R J) ↔
    ∃ s ∈ J.1, (∀ i : Fin (2 * R + 1), s i ∈ toSubmodule2 (F.E {k | (R : ℤ) - (i : ℕ) ≤ x k})) ∧
      ∑ i : Fin (2 * R + 1), F.p {k | x k = R - (i : ℕ)} (s i) = y := by
  have sum_inv_sq_nat_le : ∀ (t : Fin (2 * R + 1) → M.W) u,
      act2 M.W (fun _ _ => (1 : K) : Matrix Unit (Fin (2 * R + 1)) K) t u = ∑ i, t i :=
    fun t u => (arithmeticAction_apply _ t u).trans (by simp)
  constructor
  · intro hw
    obtain ⟨t, ⟨ht, hTCondition⟩, e⟩ := SubmoduleModel.Sub.mem_map2.1 hw
    obtain ⟨a, ⟨haJ, hACondition⟩, b, hb, rfl⟩ := SubmoduleModel.Sub.mem_sup2.1 ht
    have ha := mem_sigma_tensor_iff_coord_mem.1 hACondition
    have hb' := mem_sigma_tensor_iff_coord_mem.1 hb
    have h3 := mem_sigma_tensor_iff_coord_mem.1 hTCondition
    refine ⟨a, haJ, ha, (Finset.sum_congr rfl fun i _ => ?_).trans ((sum_inv_sq_nat_le _ ()).symm.trans (congrFun
        e ()))⟩
    have hLayerPZero : F.p {k | x k = R - (i : ℕ)} (b i) = 0 := F.p_eq_zero_of_disjoint_support (hb' i) (by tiles)
    have h1 : (a + b) i ∈ toSubmodule2 (F.E ({k | (R : ℤ) - (i : ℕ) ≤ x k} ∩ {k | x k ≤ (R : ℤ) - (i : ℕ)}))
        := by
      rw [F.E_inter]
      exact ⟨Submodule.add_mem _ (ha i) (toSubmodule_mono (F.E_mono (by intro k hk; tiles)) (hb' i)), h3 i⟩
    rw [← F.p_eq_self_of_support_subset h1 (B := {k | x k = R - (i : ℕ)}) (by tiles), Pi.add_apply, map_add, hLayerPZero,
        add_zero]
  · rintro ⟨s, hSMem7, hs, rfl⟩
    have hq : ∀ i : Fin (2 * R + 1), F.p {k | x k = R - (i : ℕ)} (s i) ∈ toSubmodule2 (F.E {k | (R : ℤ) - (i :
        ℕ) ≤ x k}) :=
      fun i => toSubmodule_mono (F.E_mono (by intro k hk; tiles)) (F.p_mem_E _ _)
    refine SubmoduleModel.Sub.mem_map2.2 ⟨fun i => F.p {k | x k = R - (i : ℕ)} (s i), ⟨SubmoduleModel.Sub.mem_sup2.2 ⟨s, ⟨hSMem7,
      mem_sigma_tensor_iff_coord_mem.2 hs⟩, _, mem_sigma_tensor_iff_coord_mem.2 fun i => ?_, add_sub_cancel s _⟩, mem_sigma_tensor_iff_coord_mem.2 fun i =>
        toSubmodule_mono (F.E_mono (by intro k hk; tiles)) (F.p_mem_E _ _)⟩, funext fun u => sum_inv_sq_nat_le _ u⟩
    refine F.mem_E_of_p_eq_zero (Submodule.sub_mem _ (hq i) (hs i)) (B := {k | x k = R - (i : ℕ)})
        ?_ (by tiles)
    simp only [map_sub, F.p_apply_p, Set.inter_self, sub_self]
theorem weighted_jet_projection_fiber_stable {R : ℕ} {J : M.Sub (Fin (2 * R + 1))} {h : I → ℤ} (hIndexJ : ∀ m, J.BoundedTensorSublattice (F.p {k | h
    k = m})) :
    F.IsFiberStable h (F.weightedJetProjection x R J) := by
  intro m w hw
  obtain ⟨s, hSMem7, hs, rfl⟩ := mem_weighted_jet_projection_iff.1 hw
  refine mem_weighted_jet_projection_iff.2 ⟨fun i => F.p {k | h k = m} (s i), hIndexJ m s hSMem7, fun i => F.p_mem_E_of_inter_subset (hs i) (by
      tiles), ?_⟩
  simp only [map_sum, F.p_apply_p, Set.inter_comm]
theorem val_weighted_jet_projection_le_growth {R : ℕ} (hx : ∀ k, |x k| ≤ R) (X : SaturatedFamily M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ :
    γ.det ≠ 0) :
    val (F.weightedJetProjection x R (X.jets γ _)) ≤ X.growthRate := by
  obtain ⟨c, hR, hc⟩ := F.exists_measurable_rep hx
  subst hR
  rw [← F.val_split (-x)]
  refine (ValuedLattice.val_mono (F.split_le_of_proj_mem fun n z hz hz' => ?_)).trans (SaturatedFamily.dim_gradedJetSpace hγ X c).le
  obtain ⟨s, hSMem7, hs, rfl⟩ := mem_weighted_jet_projection_iff.1 hz
  by_cases hn : -(c.R : ℤ) ≤ n ∧ n ≤ c.R
  swap
  · rw [Set.eq_empty_of_forall_notMem (s := {k | (-x) k = n}) fun k hk => hn ?_, F.p_empty_apply]
    · exact Submodule.zero_mem _
    · have := abs_le.1 (hx k); simp only [Set.mem_ofPred_eq, Pi.neg_apply] at hk; omega
  set j : Fin (2 * c.R + 1) := ⟨(c.R + n).toNat, by omega⟩ with hjDef2
  have hj : ((j : ℕ) : ℤ) = c.R + n := by simp only [hjDef2]; omega
  have comp : ∀ (i : Fin (2 * c.R + 1)) (A : Set I), (∀ k ∈ A, x k = c.R - (i : ℕ)) →
      F.p A (∑ i' : Fin (2 * c.R + 1), F.p {k | x k = c.R - (i' : ℕ)} (s i')) = F.p A (s i) := by
    intro i A hA
    rw [map_sum, Finset.sum_eq_single i (fun i' _ hi' => F.p_eq_zero_of_disjoint_support (F.p_mem_E _ _) fun k hk hk' =>
        hi' (Fin.ext (by have := hA k hk'; simp only [Set.mem_ofPred_eq] at hk; omega))) (by simp),
            F.p_apply_p]
    exact F.p_eq_of_agree_on_support (F.mem_to_submodule_iff_proj_eq_self.2 (F.p_univ_apply _)) fun k _ => ⟨fun h => h.1, fun h => ⟨h, hA k h⟩⟩
  rw [comp j _ fun k hk => by simp only [Set.mem_ofPred_eq, Pi.neg_apply] at hk; omega]
  rw [F.p_eq_of_agree_on_support (F.mem_to_submodule_iff_proj_eq_self.2 (F.p_univ_apply (s j))) (B' := {k | x k = c.R - (j : ℕ)}) fun k _ => by
    simp only [Set.mem_ofPred_eq, Pi.neg_apply]; omega]
  refine toSubmodule_mono (le_iSup (fun j : Fin (2 * c.R + 1) => X.leadingCoefficientSpace γ c.z c.R j ⊓ c.z'.step (j - c.R)) j)
    ((hc.mem_leadingCoefficientSpace X γ j).2 ⟨s, hSMem7, fun i => ?_, rfl⟩)
  split_ifs with hij
  · have h0 : F.p {k | x k = c.R - (i : ℕ)}
        (∑ i' : Fin (2 * c.R + 1), F.p {k | x k = c.R - (i' : ℕ)} (s i')) = 0 :=
      F.p_eq_zero_of_disjoint_support hz' fun k hk hk' => by
        simp only [Set.mem_ofPred_eq, Pi.neg_apply] at hk hk'; omega
    rw [comp i {k | x k = c.R - (i : ℕ)} fun k hk => hk] at h0
    exact F.mem_E_of_p_eq_zero (hs i) h0 (by tiles)
  · simpa using hs i
theorem gradedJetSpace_pull {R : ℕ} (hx : ∀ k, |x k| ≤ R) (X : SaturatedFamily M) (Λ : FrobeniusData K) (s₀ : OnePoint K)
    {w : I → ℤ} (hw : ∀ k, 0 ≤ w k ∧ w k < Λ.q) {c : LocalModels.CellDecomposition M}
    (hc : F.DegreeCompatible c fun k => Λ.q * x k + w k) :
    (X.pull Λ).gradedJetSpace (chartMatrix s₀) c =
      F.inducedMap (-x) (F.inducedMap w (F.weightedJetProjection x R (X.jets (chartMatrix (Λ.up 1 s₀)) _))) := by
  have hq := Λ.q_pos
  have hDetNeZero : ∀ t : OnePoint K, (chartMatrix t).det ≠ 0 := fun t => by
    rw [det_chartMatrix]; exact one_ne_zero
  have hy : ∀ k, |Λ.q * x k + w k| ≤ ((Λ.q * R + (Λ.q - 1) : ℕ) : ℤ) := fun k => by
    have h1 := abs_le.1 (hx k)
    have h2 := hw k
    have h3 : (Λ.q : ℤ) * -R ≤ Λ.q * x k := mul_le_mul_of_nonneg_left h1.1 (by positivity)
    have h4 : (Λ.q : ℤ) * x k ≤ Λ.q * R := mul_le_mul_of_nonneg_left h1.2 (by positivity)
    rw [abs_le]; push_cast [Nat.cast_sub (show 1 ≤ Λ.q from hq)]; constructor <;> nlinarith
  obtain ⟨c', hR', hc'⟩ := F.exists_measurable_rep hy
  obtain ⟨hz, hz'⟩ := hc.eq hc'
  rw [← SaturatedFamily.gradedJetSpace_translate (hDetNeZero s₀) (X.pull Λ) c (hDetNeZero s₀) (a := 1) (by simp) c' 0 (by rw [hz,
      Int.cast_zero, Filtration2.translate_zero])
    (by rw [hz', Int.cast_zero, neg_zero, Filtration2.translate_zero])]
  refine ValuedLattice.eq_of_le_of_val_le ?_ ?_
  swap
  · rw [F.val_split, F.val_split]
    refine (val_weighted_jet_projection_le_growth hx X (hDetNeZero _)).trans (le_of_eq ?_)
    rw [← (SaturatedFamily.pull_degree_eq X Λ).1]
    exact (SaturatedFamily.dim_gradedJetSpace (hDetNeZero s₀) (X.pull Λ) c').symm
  refine iSup_le fun j => le_of_toSubmodule_le fun v hWitness => ?_
  obtain ⟨s, hSMem7, hs, rfl⟩ := (hc'.mem_leadingCoefficientSpace (X.pull Λ) (chartMatrix s₀) j).1 hWitness
  rw [SaturatedFamily.jets_pull_chart] at hSMem7
  have hRadiusEq3 : ((c'.R : ℕ) : ℤ) = Λ.q * R + Λ.q - 1 := by
    rw [hR']; push_cast [Nat.cast_sub (show 1 ≤ Λ.q from hq)]; ring
  obtain ⟨quotient, ρ', hRemainderLt, hj⟩ : ∃ quotient ρ', ρ' < Λ.q ∧ (j : ℕ) = Λ.q * quotient + ρ' :=
    ⟨_, _, Nat.mod_lt _ hq, (Nat.div_add_mod _ _).symm⟩
  have hCoordEqIff : ∀ k, (Λ.q : ℤ) * x k + w k = (c'.R : ℤ) - (j : ℕ) ↔
      x k = R - quotient ∧ w k = Λ.q - 1 - ρ' := by
    intro k
    have e : (c'.R : ℤ) - (j : ℕ) = Λ.q * ((R : ℤ) - quotient) + (Λ.q - 1 - ρ') := by
      rw [hRadiusEq3, hj]; push_cast; ring
    rw [e]
    have h1 := mul_add_le_iff_lex (r := Λ.q) (a := (R : ℤ) - quotient) (u := Λ.q - 1 - ρ') (x := x k) (w := w k)
      (by omega) (by omega) (hw k).1 (hw k).2
    have h2 := mul_add_le_iff_lex (r := Λ.q) (a := x k) (u := w k) (x := (R : ℤ) - quotient) (w := Λ.q - 1 - ρ')
      (hw k).1 (hw k).2.le (by omega) (by omega)
    constructor
    · intro h; have := h1.1 h.symm.le; have := h2.1 h.le; omega
    · rintro ⟨h, h'⟩; rw [h, h']
  by_cases hb : quotient < 2 * R + 1
  swap
  · rw [F.p_eq_zero_of_disjoint_support (F.mem_to_submodule_iff_proj_eq_self.2 (F.p_univ_apply (s j))) fun k _ hk => ?_]
    · exact Submodule.zero_mem _
    · have := (hCoordEqIff k).1 hk; have := abs_le.1 (hx k); omega
  let finiteIndex : Fin (2 * R + 1) → Fin (2 * c'.R + 1) := fun b => ⟨Λ.q * b + ρ', by
    have hb' : ((b : ℕ) : ℤ) ≤ 2 * R := by omega
    have h1 : ((Λ.q * b + ρ' : ℕ) : ℤ) < 2 * (c'.R : ℤ) + 1 := by
      have h0 : (0 : ℤ) ≤ Λ.q := by positivity
      push_cast; rw [hRadiusEq3]; nlinarith [mul_le_mul_of_nonneg_left hb' h0]
    exact_mod_cast h1⟩
  have hix : ∀ b, ((finiteIndex b : Fin _) : ℕ) = Λ.q * b + ρ' := fun b => rfl
  have hlt : ∀ b : Fin (2 * R + 1), (finiteIndex b : ℕ) < (j : ℕ) ↔ (b : ℕ) < quotient := fun b => by
    rw [hix, hj]; constructor <;> intro h <;> nlinarith
  have ht := jets_mem_of_pull_residue_class X (hDetNeZero _) hRemainderLt (m := 2 * R + 1) (by
    have h1 : ((Λ.q * (2 * R + 1) + ρ' : ℕ) : ℤ) < (2 * c'.R + 1 : ℕ) + Λ.q := by
      push_cast; rw [hRadiusEq3]; nlinarith
    exact_mod_cast h1) hSMem7 finiteIndex hix
  have schemeTensor : ∀ (b : Fin (2 * R + 1)) k, k ∈ {k | (c'.R : ℤ) - ((finiteIndex b : ℕ) : ℤ) +
      (if (finiteIndex b : ℕ) < (j : ℕ) then 1 else 0) ≤ Λ.q * x k + w k} →
      (R : ℤ) - (b : ℕ) ≤ x k ∧
        (x k = R - (b : ℕ) → (Λ.q - 1 - ρ' : ℤ) + (if (b : ℕ) < quotient then 1 else 0) ≤ w k) := by
    intro b k hk
    simp only [Set.mem_ofPred_eq, hlt] at hk
    have e : (c'.R : ℤ) - ((finiteIndex b : ℕ) : ℤ) = Λ.q * ((R : ℤ) - (b : ℕ)) + (Λ.q - 1 - ρ') := by
      rw [hRadiusEq3, hix]; push_cast; ring
    rw [e, add_assoc] at hk
    have hwk := hw k
    split_ifs at hk ⊢
    · have := (mul_add_le_iff_lex (r := Λ.q) (a := (R : ℤ) - (b : ℕ)) (u := Λ.q - 1 - ρ' + 1)
        (x := x k) (w := w k) (by omega) (by omega) hwk.1 hwk.2).1 hk
      omega
    · have := (mul_add_le_iff_lex (r := Λ.q) (a := (R : ℤ) - (b : ℕ)) (u := Λ.q - 1 - ρ' + 0)
        (x := x k) (w := w k) (by omega) (by omega) hwk.1 hwk.2).1 hk
      omega
  set u := ∑ b : Fin (2 * R + 1), F.p {k | x k = R - (b : ℕ)} (s (finiteIndex b)) with huDef
  have hu : u ∈ toSubmodule2 (F.weightedJetProjection x R (X.jets (chartMatrix (Λ.up 1 s₀)) (2 * R + 1))) :=
    mem_weighted_jet_projection_iff.2 ⟨fun b => s (finiteIndex b), ht, fun b => toSubmodule_mono (F.E_mono fun k hk => (schemeTensor b k hk).1)
      (hs (finiteIndex b)), rfl⟩
  have hu1 : u ∈ toSubmodule2 (F.E {k | (Λ.q - 1 - ρ' : ℤ) ≤ w k}) :=
    Submodule.sum_mem _ fun b _ => F.p_mem_E_of_inter_subset (hs (finiteIndex b)) fun k hk hk' => by
      have := (schemeTensor b k hk).2 hk'
      simp only [Set.mem_ofPred_eq]
      split_ifs at this <;> omega
  have hu2 : F.p {k | w k = Λ.q - 1 - ρ'} u ∈ toSubmodule2 (F.E {k | -((R : ℤ) - quotient) ≤ (-x) k}) := by
    rw [huDef, map_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [F.p_apply_p]
    refine F.p_mem_E_of_inter_subset (hs (finiteIndex b)) fun k hk hk' => ?_
    obtain ⟨h1, h2⟩ := hk'
    have := (schemeTensor b k hk).2 h2
    simp only [Set.mem_ofPred_eq, Pi.neg_apply] at h1 h2 ⊢
    split_ifs at this <;> omega
  have hfin := mem_split_iff (f := -x) (n := -((R : ℤ) - quotient))
    (mem_split_iff (f := w) (n := Λ.q - 1 - ρ') hu hu1) hu2
  convert hfin using 1
  rw [huDef, map_sum, map_sum, Finset.sum_eq_single ⟨quotient, hb⟩ (fun b _ hb' => ?_) (by simp)]
  · rw [F.p_apply_p, F.p_apply_p, show finiteIndex ⟨quotient, hb⟩ = j from Fin.ext (by rw [hix]; exact hj.symm)]
    refine F.p_eq_of_agree_on_support (F.mem_to_submodule_iff_proj_eq_self.2 (F.p_univ_apply _)) fun k _ => ?_
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Pi.neg_apply]
    rw [hCoordEqIff k]
    constructor <;> intro h <;> omega
  · rw [F.p_apply_p, F.p_apply_p, F.p_eq_zero_of_disjoint_support (F.mem_to_submodule_iff_proj_eq_self.2 (F.p_univ_apply _)) fun k _ hk => ?_]
    obtain ⟨⟨h1, -⟩, h3⟩ := hk
    simp only [Set.mem_ofPred_eq, Pi.neg_apply] at h1 h3
    exact hb' (Fin.ext (by simp only; omega))
end ProjectionDecomposition
end AuxiliaryTheory.PrimeCoordinates.FrobeniusEstimates
