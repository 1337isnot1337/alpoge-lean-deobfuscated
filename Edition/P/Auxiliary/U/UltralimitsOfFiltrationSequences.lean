/- Reading edition
Studies asymptotically convergent sequences of filtrations and their ultralimits, proving
stability under equivalence and vanishing distance, compatibility with powers, and
existence of invariant limiting filtrations under group actions.
-/

module

public import P.Auxiliary.D.DescendingFlagFiltrationApprox
public import P.Auxiliary.U.UltraproductMapsActionsAndFiltrations

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u
open MetricCone

theorem Filtration2.IsOpposite.dist_truncate_eq {L : Type*} [CompleteValuedLattice L] {x x' : Filtration2 L} (h : Filtration2.IsOpposite x x') (A : ℝ≥0) :
    dist x' (x'.truncate2 A) = dist x (x.truncate2 A) := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [Filtration2.dist_truncate_sq, Filtration2.dist_truncate_sq, h.extendedGroupLaw, integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_neg]

section Lattice
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteValuedLattice (L i)] {N : Type u} [CompleteValuedLattice N]
  {x x' : ∀ i, Filtration2 (L i)}

theorem Filtration2.uniformlyApproximableAlong.of_equiv2 (hx : Filtration2.uniformlyApproximableAlong 𝒰 x) (h : ∀ i, Filtration2.IsOpposite (x i) (x' i)) : Filtration2.uniformlyApproximableAlong 𝒰 x' := fun ε hε =>
  (hx ε hε).imp fun A e => e.mono fun i hi => ((h i).dist_truncate_eq A).trans_le hi

theorem Filtration2.uniformlyApproximableAlong.of_tendsto_dist (hx : Filtration2.uniformlyApproximableAlong 𝒰 x) (h : Tendsto (fun i => dist (x i) (x' i)) 𝒰 (𝓝 0)) :
    Filtration2.uniformlyApproximableAlong 𝒰 x' := .of_uniform_approx fun _ hε =>
  ⟨x, hx, (h.eventually_le_const hε).mono fun _ hi => (dist_comm _ _).trans_le hi⟩

namespace CompleteValuedLattice.UltraLimit
variable (U : CompleteValuedLattice.UltraLimit 𝒰 L N)
theorem limit_eq_of_tendsto_dist (hx : Filtration2.uniformlyApproximableAlong 𝒰 x) (h : Tendsto (fun i => dist (x i) (x' i)) 𝒰 (𝓝 0)) :
    U.ultralimitFiltration x = U.ultralimitFiltration x' :=
  dist_eq_zero.1 (tendsto_nhds_unique (U.tendsto_dist_ultraproduct hx (hx.of_tendsto_dist h)) h)

theorem limit_equiv (hx : Filtration2.uniformlyApproximableAlong 𝒰 x) (h : ∀ i, Filtration2.IsOpposite (x i) (x' i)) : Filtration2.IsOpposite (U.ultralimitFiltration x) (U.ultralimitFiltration x') := by
  rw [Filtration2.IsOpposite, ← (U.ultraproduct_boxplus hx (hx.of_equiv2 h)).2, U.ultraproduct_congr (y := fun _ => Filtration2.const 0) (.of_forall h),
    (U.ultraproduct_const 0).2, Filtration2.zero_eq_mk2]

theorem limit_compatible (hx : Filtration2.uniformlyApproximableAlong 𝒰 x) (hx' : Filtration2.uniformlyApproximableAlong 𝒰 x') {S : ∀ i, L i}
    (h : ∀ i, Filtration2.IsCellSplit (x i) (x' i) (S i)) : Filtration2.IsCellSplit (U.ultralimitFiltration x) (U.ultralimitFiltration x') (U.cls S) := by
  rw [Filtration2.IsCellSplit, ← (U.ultraproduct_boolIndicator S).2]
  exact tendsto_nhds_unique ((U.tendsto_scaled_inner (U.ultraproduct_boolIndicator S).1 hx).add (U.tendsto_scaled_inner (U.ultraproduct_boolIndicator S).1 hx'))
    (tendsto_const_nhds.congr fun i => Eq.symm (h i))
end CompleteValuedLattice.UltraLimit
end Lattice

namespace FiniteRankModel
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]

theorem power_truncate {M : FiniteRankModel.{u} R} (x : M.F) (A : ℝ≥0) : (powFiltration ι x).truncate2 A = powFiltration ι (x.truncate2 A) := by
  refine Filtration2.ext (funext fun a => ?_)
  simp only [Filtration2.step_truncate, powFiltration_step, apply_ite (SubmoduleModel.Sub.pow ι), SubmoduleModel.Sub.pow_top, SubmoduleModel.Sub.pow_bot]

theorem iInf_pow {M : FiniteRankModel.{u} R} {J : Sort*} (U : J → M.Sub Unit) :
    ((⨅ j, U j).pow ι : M.Sub ι) = ⨅ j, ((U j).pow ι : M.Sub ι) := by
  refine le_antisymm (le_iInf fun j => SubmoduleModel.Sub.pow_mono (iInf_le U j)) ?_
  rw [SubmoduleModel.Sub.pow_eq_finset_inf_comap]
  refine Finset.le_inf fun i _ => ?_
  rw [comap_iInf2]
  exact iInf_mono fun j => by rw [SubmoduleModel.Sub.pow_eq_finset_inf_comap]; exact Finset.inf_le (Finset.mem_univ i)

section Pow
variable {I : Type} {𝒰 : Ultrafilter I} {P : I → FiniteRankModel.{u} R} {N : FiniteRankModel.{u} R} {x : ∀ i, (P i).F}
theorem power_seq_convergent (hx : Filtration2.uniformlyApproximableAlong 𝒰 x) : Filtration2.uniformlyApproximableAlong 𝒰 fun i => powFiltration ι (x i) := fun ε hε => by
  have pos : 0 < √(Fintype.card ι : ℝ) + 1 := by positivity
  obtain ⟨A, hA⟩ := hx (ε / (√(Fintype.card ι : ℝ) + 1)) (by positivity)
  refine ⟨A, hA.mono fun i hi => ?_⟩
  rw [power_truncate]
  refine (Filtration2.dist_map_bounded_le _ _ _ _ _ _ _).trans ?_
  rw [le_div_iff₀ pos] at hi
  linarith [dist_nonneg (x := x i) (y := (x i).truncate2 A)]

theorem UltraLimit.power_limit (U : UltraLimit 𝒰 P N) (hx : Filtration2.uniformlyApproximableAlong 𝒰 x) :
    powFiltration ι (U.ultralimitFiltration x) = (U.latticeUltraproduct ι).ultralimitFiltration fun i => powFiltration ι (x i) := by
  refine Filtration2.ext (funext fun a => ?_)
  rw [powFiltration_step, CompleteValuedLattice.UltraLimit.ultraproduct_step _ hx, CompleteValuedLattice.UltraLimit.ultraproduct_step _ (power_seq_convergent hx)]
  simp only [iInf_pow, UltraLimit.lattice_ultraproduct_class, powFiltration_step, U.card_pow_le_card_scaled]
end Pow

theorem DimensionPreservingMap.dist_transfer_le_shifted {M N : FiniteRankModel.{u} R} {d : DimensionPreservingMap M N} {V : M.F} {V' : N.F} (of_equiv2 : Filtration2.IsOpposite (d.toFiltration3 V) V')
    (eval_pairing_cancels : ∀ x, Filtration2.CancelsOnSteps (d.toFiltration3 V) V' (d.toFiltration3 x)) (inner_eq_integral_mul : ∀ x, pairing2 (d.toFiltration3 x) (d.toFiltration3 V) = pairing2 x V) (x y : M.F)
    (t : ℝ≥0) : dist (d.toFiltration3 x) (d.toFiltration3 y) ≤ dist (x ⊞₂ t • V) (y ⊞₂ t • V) := by
  have box : ∀ z, d.toFiltration3 (z ⊞₂ t • V) = d.toFiltration3 z ⊞₂ t • d.toFiltration3 V := fun z => by
    rw [d.transfer_add_of_inner_eq, d.transfer_smul]
    rw [d.transfer_smul, inner_smul_right2, inner_smul_right2, inner_eq_integral_mul]
  rw [← (of_equiv2.smul t).dist_box_eq_of_compatible (of_equiv2.compatible_smul_pair (eval_pairing_cancels x) t) (of_equiv2.compatible_smul_pair (eval_pairing_cancels y) t), ← box, ← box]
  simpa using d.lipschitz_one_transfer.dist_le_mul _ _

theorem tendsto_dist_shift {M : FiniteRankModel.{u} R} (V x y : M.F) : Tendsto (fun r : ℝ≥0 => dist (r • V ⊞₂ x) (r • V ⊞₂ y))
    atTop (𝓝 (⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V))) := by
  simp only [box_comm _ x, box_comm _ y]
  exact tendsto_atTop_ciInf (antitone_dist_box_smul V x y) ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩

section Limit
variable {M N : FiniteRankModel.{u} R} {I : Type} {𝒰 : Ultrafilter I} {C : I → M.DescendingFlag} (U : UltraLimit 𝒰 (fun i => (C i).inducedMap) N)
  {V : M.F} {v : ∀ i, Fin (C i).n → ℝ}
  (controlled_approx_of_same_point : Tendsto (fun i => dist ((C i).gradedFiltration V) ((C i).coordinateFiltration2 (v i))) 𝒰 (𝓝 0))
include controlled_approx_of_same_point

theorem chain_seq_convergent : Filtration2.uniformlyApproximableAlong 𝒰 fun i => (C i).coordinateFiltration2 (v i) :=
  (UltraLimit.uniformlyApproximable_mapFiltration (fun i => (C i).pushforward2) V).of_tendsto_dist controlled_approx_of_same_point

theorem neg_chain_seq_convergent : Filtration2.uniformlyApproximableAlong 𝒰 fun i => (C i).coordinateFiltration2 fun j => -v i j :=
  (chain_seq_convergent controlled_approx_of_same_point).of_equiv2 fun i => (C i).opposite_coordinate_filtrations (v i)

theorem UltraLimit.transfer_eq_limit : (U.pushforward2 fun i => (C i).pushforward2).toFiltration3 V = U.ultralimitFiltration fun i => (C i).coordinateFiltration2 (v i) :=
  (U.induced_eq_graded_filtration _ V).trans ((U.latticeUltraproduct Unit).limit_eq_of_tendsto_dist (UltraLimit.uniformlyApproximable_mapFiltration _ V) controlled_approx_of_same_point)

theorem UltraLimit.compatible_limit_neg (S : M.Sub ι) : Filtration2.IsCellSplit (powFiltration ι ((U.pushforward2 fun i => (C i).pushforward2).toFiltration3 V))
    (powFiltration ι (U.ultralimitFiltration fun i => (C i).coordinateFiltration2 fun j => -v i j)) ((U.pushforward2 fun i => (C i).pushforward2).inducedMap ι S) := by
  rw [U.transfer_eq_limit controlled_approx_of_same_point, U.power_limit (chain_seq_convergent controlled_approx_of_same_point), U.power_limit (neg_chain_seq_convergent controlled_approx_of_same_point)]
  exact (U.latticeUltraproduct ι).limit_compatible (power_seq_convergent (chain_seq_convergent controlled_approx_of_same_point)) (power_seq_convergent (neg_chain_seq_convergent controlled_approx_of_same_point))
    fun i => (C i).graded_compatible_pow_coordinates (v i) S

theorem UltraLimit.limit_has_property (hC : ∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) :
    AsymptoticCompatibility (U.pushforward2 fun i => (C i).pushforward2) V (U.ultralimitFiltration fun i => (C i).coordinateFiltration2 fun j => -v i j) := by
  have uniformly_approximable_translates := UltraLimit.uniformlyApproximable_mapFiltration (𝒰 := 𝒰) fun i => (C i).pushforward2
  have of_equiv2 : Filtration2.IsOpposite ((U.pushforward2 fun i => (C i).pushforward2).toFiltration3 V) (U.ultralimitFiltration fun i => (C i).coordinateFiltration2 fun j => -v i j) := by
    rw [U.transfer_eq_limit controlled_approx_of_same_point]
    exact (U.latticeUltraproduct Unit).limit_equiv (chain_seq_convergent controlled_approx_of_same_point) fun i => (C i).opposite_coordinate_filtrations (v i)
  have eval_pairing_cancels : ∀ x, Filtration2.CancelsOnSteps ((U.pushforward2 fun i => (C i).pushforward2).toFiltration3 V) (U.ultralimitFiltration fun i => (C i).coordinateFiltration2 fun j => -v i j)
      ((U.pushforward2 fun i => (C i).pushforward2).toFiltration3 x) := fun x a => by
    rw [U.transfer_eq_limit controlled_approx_of_same_point]
    exact (U.latticeUltraproduct Unit).limit_compatible (chain_seq_convergent controlled_approx_of_same_point) (neg_chain_seq_convergent controlled_approx_of_same_point)
      fun i => (C i).graded_compatible_coordinates (v i) (x.step a)
  have inner_eq_integral_mul : ∀ x, pairing2 ((U.pushforward2 fun i => (C i).pushforward2).toFiltration3 x) ((U.pushforward2 fun i => (C i).pushforward2).toFiltration3 V) = pairing2 x V :=
    fun x => by
      rw [U.induced_eq_graded_filtration, U.induced_eq_graded_filtration]
      exact tendsto_nhds_unique ((U.latticeUltraproduct Unit).tendsto_scaled_inner (uniformly_approximable_translates x) (uniformly_approximable_translates V))
        (tendsto_const_nhds.congr fun i => ((C i).gram_gradedFiltration (hC i) x).symm)
  refine ⟨of_equiv2, eval_pairing_cancels, inner_eq_integral_mul, fun x y => ?_⟩
  convert tendsto_dist_shift V x y using 2
  refine le_antisymm (le_ciInf (DimensionPreservingMap.dist_transfer_le_shifted of_equiv2 eval_pairing_cancels inner_eq_integral_mul x y)) ?_
  rw [U.induced_eq_graded_filtration, U.induced_eq_graded_filtration]
  exact ge_of_tendsto' ((U.latticeUltraproduct Unit).tendsto_dist_ultraproduct (uniformly_approximable_translates x) (uniformly_approximable_translates y)) fun i => (C i).iInf_dist_add_smul_le_dist_graded (hC i) x y
end Limit

theorem exists_invariant_ultralimit (M : FiniteRankModel.{u} R) (V : M.F) {G : Type} [Group G] (a : GroupAction2 G M)
    (hV : ∀ g, a.toFiltration3 g V = V) : ∃ (C : ℕ → M.DescendingFlag) (𝒰 : Ultrafilter ℕ) (N : FiniteRankModel.{u} R)
      (U : UltraLimit 𝒰 (fun i => (C i).inducedMap) N) (V' : N.F) (b : GroupAction2 G N),
      (∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) ∧ (𝒰 : Filter ℕ) ≤ atTop ∧
      AsymptoticCompatibility (U.pushforward2 fun i => (C i).pushforward2) V V' ∧ (U.pushforward2 fun i => (C i).pushforward2).IsEquivariant a b ∧
      (∀ g, b.toFiltration3 g V' = V') ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), Filtration2.IsCellSplit (powFiltration ι ((U.pushforward2 fun i => (C i).pushforward2).toFiltration3 V)) (powFiltration ι V')
        ((U.pushforward2 fun i => (C i).pushforward2).inducedMap ι S) := by
  choose C v hC lt using fun i : ℕ => exists_flag_dist_gradedFiltration_lt V (Nat.one_div_pos_of_nat (α := ℝ) (n := i))
  have le : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have controlled_approx_of_same_point : Tendsto (fun i => dist ((C i).gradedFiltration V) ((C i).coordinateFiltration2 (v i))) (hyperfilter ℕ) (𝓝 0) :=
    (squeeze_zero (fun _ => dist_nonneg) (fun i => (lt i).le) tendsto_one_div_add_atTop_nhds_zero_nat).mono_left le
  obtain ⟨N, ⟨U⟩⟩ := exists_ultraproduct_of_bdd (hyperfilter ℕ) (fun i => (C i).inducedMap) M.mass2 fun i => (C i).pushforward2.mass2.le
  have fix : ∀ i g j, (a.hom g).app Unit ((C i).c j) = (C i).c j := fun i g j => by
    rcases hC i j with e | e | ⟨t, e⟩ <;> rw [e]
    exacts [(a.hom g).app_top, (a.hom g).app_bot, congrArg (·.step t) (hV g)]
  choose b hEquivariant lift using fun i => (C i).exists_lifted_group_action a (fix i)
  obtain ⟨β, hβ⟩ := U.exists_diagonal_groupAction b
  refine ⟨C, hyperfilter ℕ, N, U, _, β, hC, le, U.limit_has_property controlled_approx_of_same_point hC, U.pushforward_isEquivariant _ hEquivariant hβ, fun g => ?_,
    fun ι _ => U.compatible_limit_neg controlled_approx_of_same_point⟩
  rw [U.action_ultralimitFiltration (fun i => (b i).hom_preserves_rank g) (hβ g Unit) (neg_chain_seq_convergent controlled_approx_of_same_point)]
  exact congrArg U.ultralimitFiltration (funext fun i => (C i).action_fixes_coordinate_filtration (fix i) (lift i) g _)
end FiniteRankModel

end AuxiliaryTheory
