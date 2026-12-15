/- Reading edition
Shows that ultralimits of uniformly approximable filtrations respect opposites, cell
splits and power filtrations, then combines descending-flag models into an ultralimit
giving a group-invariant asymptotically compatible filtration.
-/

module

public import P.Auxiliary.F.FlagGradedFiltrationApproximation
public import P.Auxiliary.U.UltralimitTransferOfMaps

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u
open MetricCone

theorem Filtration2.IsOpposite.dist_truncate_eq {L : Type*} [CompleteValuedLattice L] {x x' : Filtration2 L} (h : Filtration2.IsOpposite x x') (A : ℝ≥0) :
    dist x' (x'.truncate2 A) = dist x (x.truncate2 A) := by
  have e : ∀ z : Filtration2 L, dist z (z.truncate2 A) = √(∫ a, (max (|a| - A) 0) ^ 2 ∂z.extendedGroupLaw) := fun z => by
    rw [← Filtration2.dist_truncate_sq, Real.sqrt_sq dist_nonneg]
  rw [e, e, h.extendedGroupLaw, integral_map measurable_neg.aemeasurable (by fun_prop)]
  simp [abs_neg]

section Lattice
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteValuedLattice (L i)] {N : Type u} [CompleteValuedLattice N]
  {x x' : ∀ i, Filtration2 (L i)}

theorem Filtration2.uniformlyApproximableAlong.of_equiv2 (hx : Filtration2.uniformlyApproximableAlong 𝒰 x) (h : ∀ i, Filtration2.IsOpposite (x i) (x' i)) : Filtration2.uniformlyApproximableAlong 𝒰 x' :=
  fun ε hε => (hx ε hε).imp fun _ hA => hA.mono fun i hi => by rwa [(h i).dist_truncate_eq]

theorem Filtration2.uniformlyApproximableAlong.of_tendsto_dist (hx : Filtration2.uniformlyApproximableAlong 𝒰 x)
    (h : Tendsto (fun i => dist (x i) (x' i)) 𝒰 (𝓝 0)) : Filtration2.uniformlyApproximableAlong 𝒰 x' :=
  Filtration2.uniformlyApproximableAlong.of_uniform_approx fun _ hε =>
    ⟨x, hx, (h.eventually (ge_mem_nhds hε)).mono fun _ hi => by rwa [dist_comm]⟩

namespace CompleteValuedLattice.UltraLimit
variable (U : CompleteValuedLattice.UltraLimit 𝒰 L N)

theorem limit_eq_of_tendsto_dist (hx : Filtration2.uniformlyApproximableAlong 𝒰 x)
    (h : Tendsto (fun i => dist (x i) (x' i)) 𝒰 (𝓝 0)) : U.ultralimitFiltration x = U.ultralimitFiltration x' :=
  dist_eq_zero.1 (tendsto_nhds_unique (U.tendsto_dist_ultraproduct hx (hx.of_tendsto_dist h)) h)

theorem limit_equiv (hx : Filtration2.uniformlyApproximableAlong 𝒰 x) (h : ∀ i, Filtration2.IsOpposite (x i) (x' i)) :
    Filtration2.IsOpposite (U.ultralimitFiltration x) (U.ultralimitFiltration x') := by
  have e := (U.ultraproduct_boxplus hx (hx.of_equiv2 h)).2
  rw [show (fun i => x i ⊞₂ x' i) = fun i => (Filtration2.const 0 : Filtration2 (L i)) from
    funext fun i => (h i).trans Filtration2.zero_eq_mk2, (U.ultraproduct_const 0).2, ← Filtration2.zero_eq_mk2] at e
  exact e.symm

theorem limit_compatible (hx : Filtration2.uniformlyApproximableAlong 𝒰 x) (hx' : Filtration2.uniformlyApproximableAlong 𝒰 x') {S : ∀ i, L i}
    (h : ∀ i, Filtration2.IsCellSplit (x i) (x' i) (S i)) :
    Filtration2.IsCellSplit (U.ultralimitFiltration x) (U.ultralimitFiltration x') (U.cls S) := by
  obtain ⟨hS, hS'⟩ := U.ultraproduct_boolIndicator S
  have t := (U.tendsto_scaled_inner hS hx).add (U.tendsto_scaled_inner hS hx')
  rw [hS'] at t
  exact tendsto_nhds_unique t (tendsto_const_nhds.congr fun i => Eq.symm (h i))
end CompleteValuedLattice.UltraLimit
end Lattice

namespace FiniteRankModel
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]

theorem power_truncate {M : FiniteRankModel.{u} R} (x : M.F) (A : ℝ≥0) :
    (powFiltration ι x).truncate2 A = powFiltration ι (x.truncate2 A) :=
  Filtration2.ext_of_dense dense_univ fun a _ => by
    simp only [Filtration2.step_truncate, powFiltration_step]
    split_ifs <;> simp

theorem iInf_pow {M : FiniteRankModel.{u} R} {J : Sort*} (U : J → M.Sub Unit) :
    ((⨅ j, U j).pow ι : M.Sub ι) = ⨅ j, ((U j).pow ι : M.Sub ι) := by
  simp only [SubmoduleModel.Sub.pow_eq_finset_inf_comap, FiniteRankModel.comap_iInf2, Finset.inf_eq_iInf, Finset.mem_univ, iInf_true]
  exact iInf_comm

section Pow
variable {I : Type} {𝒰 : Ultrafilter I} {P : I → FiniteRankModel.{u} R} {N : FiniteRankModel.{u} R} {x : ∀ i, (P i).F}

theorem power_seq_convergent (hx : Filtration2.uniformlyApproximableAlong 𝒰 x) : Filtration2.uniformlyApproximableAlong 𝒰 fun i => powFiltration ι (x i) := by
  intro ε hε
  obtain ⟨A, hA⟩ := hx (ε / (√(Fintype.card ι) + 1)) (div_pos hε (by positivity))
  refine ⟨A, hA.mono fun i hi => ?_⟩
  rw [le_div_iff₀ (by positivity)] at hi
  rw [power_truncate]
  refine (Filtration2.dist_map_bounded_le _ _ _ _ _ _ _).trans ?_
  nlinarith [dist_nonneg (x := x i) (y := (x i).truncate2 A)]

theorem UltraLimit.power_limit (U : UltraLimit 𝒰 P N) (hx : Filtration2.uniformlyApproximableAlong 𝒰 x) :
    powFiltration ι (U.ultralimitFiltration x) = (U.ultraLimitSub ι).ultralimitFiltration fun i => powFiltration ι (x i) :=
  Filtration2.ext_of_dense dense_univ fun a _ => by
    simp only [FiniteRankModel.UltraLimit.ultralimitFiltration, powFiltration_step, (U.ultraLimitSub Unit).ultraproduct_step hx,
      (U.ultraLimitSub ι).ultraproduct_step (power_seq_convergent hx), iInf_pow, UltraLimit.lattice_ultraproduct_class, ← U.quotient_map_pow]
end Pow

theorem DimensionPreservingMap.dist_transfer_le_shifted {M N : FiniteRankModel.{u} R} {d : DimensionPreservingMap M N} {V : M.F} {V' : N.F}
    (of_equiv2 : Filtration2.IsOpposite (d.toFiltration3 V) V') (eval_pairing_cancels : ∀ x, Filtration2.CancelsOnSteps (d.toFiltration3 V) V' (d.toFiltration3 x))
    (inner_eq_integral_mul : ∀ x, pairing2 (d.toFiltration3 x) (d.toFiltration3 V) = pairing2 x V) (x y : M.F) (t : ℝ≥0) :
    dist (d.toFiltration3 x) (d.toFiltration3 y) ≤ dist (x ⊞₂ t • V) (y ⊞₂ t • V) := by
  have hb : ∀ z, d.toFiltration3 (z ⊞₂ t • V) = d.toFiltration3 z ⊞₂ t • d.toFiltration3 V := fun z => by
    rw [← d.transfer_smul]
    exact d.transfer_add_of_inner_eq (by rw [d.transfer_smul, inner_smul_right2, inner_smul_right2, inner_eq_integral_mul])
  rw [← (of_equiv2.smul t).dist_box_eq_of_compatible (of_equiv2.compatible_smul_pair (eval_pairing_cancels x) t) (of_equiv2.compatible_smul_pair (eval_pairing_cancels y) t), ← hb,
    ← hb]
  simpa using d.lipschitz_one_transfer.dist_le_mul (x ⊞₂ t • V) (y ⊞₂ t • V)

theorem tendsto_dist_shift {M : FiniteRankModel.{u} R} (V x y : M.F) :
    Tendsto (fun r : ℝ≥0 => dist (r • V ⊞₂ x) (r • V ⊞₂ y)) atTop
      (𝓝 (⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V))) := by
  exact (tendsto_atTop_ciInf (antitone_dist_box_smul V x y) ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩
    ).congr fun r => by rw [box_comm x, box_comm y]

private theorem flag_coords_uniformlyApproximable {I : Type} {𝒰 : Ultrafilter I} {M : FiniteRankModel.{u} R} (C : I → M.DescendingFlag)
    (x : M.F) : Filtration2.uniformlyApproximableAlong 𝒰 fun i => (C i).gradedFiltration x :=
  Filtration2.uniformlyApproximableAlong.of_eventually_const_measure (μ := x.extendedGroupLaw) (Eventually.of_forall fun i => by
    rw [← DescendingFlag.induced_eq_graded_filtration]; exact DimensionPreservingMap.transfer_preserves_total _ x)

section Limit
variable {M N : FiniteRankModel.{u} R} {I : Type} {𝒰 : Ultrafilter I} {C : I → M.DescendingFlag}
  (U : UltraLimit 𝒰 (fun i => (C i).inducedMap) N) {V : M.F} {v : ∀ i, Fin (C i).n → ℝ}
  (controlled_approx_of_same_point : Tendsto (fun i => dist ((C i).gradedFiltration V) ((C i).flagCombination (v i))) 𝒰 (𝓝 0))
include controlled_approx_of_same_point

theorem chain_seq_convergent : Filtration2.uniformlyApproximableAlong 𝒰 fun i => (C i).flagCombination (v i) :=
  (flag_coords_uniformlyApproximable C V).of_tendsto_dist controlled_approx_of_same_point

theorem neg_chain_seq_convergent : Filtration2.uniformlyApproximableAlong 𝒰 fun i => (C i).flagCombination fun j => -v i j :=
  (chain_seq_convergent controlled_approx_of_same_point).of_equiv2 fun i => (C i).opposite_coordinate_filtrations (v i)

theorem UltraLimit.transfer_eq_limit :
    (U.pushforward2 fun i => (C i).pushforward2).toFiltration3 V = U.ultralimitFiltration fun i => (C i).flagCombination (v i) := by
  simpa only [U.induced_eq_graded_filtration, DescendingFlag.induced_eq_graded_filtration] using
    (U.ultraLimitSub Unit).limit_eq_of_tendsto_dist (flag_coords_uniformlyApproximable C V) controlled_approx_of_same_point

theorem UltraLimit.compatible_limit_neg (S : M.Sub ι) :
    Filtration2.IsCellSplit (powFiltration ι ((U.pushforward2 fun i => (C i).pushforward2).toFiltration3 V))
      (powFiltration ι (U.ultralimitFiltration fun i => (C i).flagCombination fun j => -v i j))
      ((U.pushforward2 fun i => (C i).pushforward2).inducedMap ι S) := by
  have h1 := chain_seq_convergent controlled_approx_of_same_point
  have h2 := neg_chain_seq_convergent controlled_approx_of_same_point
  rw [U.transfer_eq_limit controlled_approx_of_same_point, U.power_limit h1, U.power_limit h2, U.pushforward_apply]
  exact (U.ultraLimitSub ι).limit_compatible (power_seq_convergent h1) (power_seq_convergent h2) fun i =>
    (C i).graded_compatible_pow_coordinates (v i) S

theorem UltraLimit.limit_has_property (hC : ∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) :
    AsymptoticCompatibility (U.pushforward2 fun i => (C i).pushforward2) V (U.ultralimitFiltration fun i => (C i).flagCombination fun j => -v i j) := by
  have h1 := chain_seq_convergent controlled_approx_of_same_point
  have h2 := neg_chain_seq_convergent controlled_approx_of_same_point
  have of_equiv2 : Filtration2.IsOpposite ((U.pushforward2 fun i => (C i).pushforward2).toFiltration3 V)
      (U.ultralimitFiltration fun i => (C i).flagCombination fun j => -v i j) := by
    rw [U.transfer_eq_limit controlled_approx_of_same_point]
    exact (U.ultraLimitSub Unit).limit_equiv h1 fun i => (C i).opposite_coordinate_filtrations (v i)
  have eval_pairing_cancels : ∀ x, Filtration2.CancelsOnSteps ((U.pushforward2 fun i => (C i).pushforward2).toFiltration3 V)
      (U.ultralimitFiltration fun i => (C i).flagCombination fun j => -v i j) ((U.pushforward2 fun i => (C i).pushforward2).toFiltration3 x) :=
    fun x a => by
      rw [U.transfer_eq_limit controlled_approx_of_same_point, DimensionPreservingMap.toFiltration_step, U.pushforward_apply]
      exact (U.ultraLimitSub Unit).limit_compatible h1 h2 fun i => (C i).graded_compatible_coordinates (v i) (x.step a)
  have inner_eq_integral_mul : ∀ x, pairing2 ((U.pushforward2 fun i => (C i).pushforward2).toFiltration3 x)
      ((U.pushforward2 fun i => (C i).pushforward2).toFiltration3 V) = pairing2 x V := fun x => by
    simp only [U.induced_eq_graded_filtration, DescendingFlag.induced_eq_graded_filtration]
    exact tendsto_nhds_unique ((U.ultraLimitSub Unit).tendsto_scaled_inner (flag_coords_uniformlyApproximable C x) (flag_coords_uniformlyApproximable C V))
      (tendsto_const_nhds.congr fun i => ((C i).gram_gradedFiltration (hC i) x).symm)
  refine ⟨of_equiv2, eval_pairing_cancels, inner_eq_integral_mul, fun x y => ?_⟩
  convert tendsto_dist_shift V x y using 2
  refine le_antisymm (le_ciInf fun t => DimensionPreservingMap.dist_transfer_le_shifted of_equiv2 eval_pairing_cancels inner_eq_integral_mul x y t) ?_
  simp only [U.induced_eq_graded_filtration, DescendingFlag.induced_eq_graded_filtration]
  exact ge_of_tendsto ((U.ultraLimitSub Unit).tendsto_dist_ultraproduct (flag_coords_uniformlyApproximable C x) (flag_coords_uniformlyApproximable C y))
    (Eventually.of_forall fun i => (C i).iInf_dist_add_smul_le_dist_graded (hC i) x y)
end Limit

theorem exists_invariant_ultralimit (M : FiniteRankModel.{u} R) (V : M.F) {G : Type} [Group G] (a : GroupAction2 G M)
    (hV : ∀ g, a.toFiltration3 g V = V) : ∃ (C : ℕ → M.DescendingFlag) (𝒰 : Ultrafilter ℕ) (N : FiniteRankModel.{u} R)
      (U : UltraLimit 𝒰 (fun i => (C i).inducedMap) N) (V' : N.F) (b : GroupAction2 G N),
      (∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) ∧ (𝒰 : Filter ℕ) ≤ atTop ∧
      AsymptoticCompatibility (U.pushforward2 fun i => (C i).pushforward2) V V' ∧ (U.pushforward2 fun i => (C i).pushforward2).IsEquivariant a b ∧
      (∀ g, b.toFiltration3 g V' = V') ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), Filtration2.IsCellSplit (powFiltration ι ((U.pushforward2 fun i => (C i).pushforward2).toFiltration3 V))
        (powFiltration ι V') ((U.pushforward2 fun i => (C i).pushforward2).inducedMap ι S) := by
  choose C v hC hControlledApprox using fun n : ℕ =>
    exists_flag_dist_gradedFiltration_lt V (Nat.one_div_pos_of_nat : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have hle : (𝒰 : Filter ℕ) ≤ atTop := hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop
  obtain ⟨N, ⟨U⟩⟩ := exists_ultraproduct_of_bdd 𝒰 (fun i => (C i).inducedMap) M.mass2 fun i => (DimensionPreservingMap.mass2 (C i).pushforward2).le
  have controlled_approx_of_same_point : Tendsto (fun i => dist ((C i).gradedFiltration V) ((C i).flagCombination (v i))) 𝒰 (𝓝 0) :=
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (hControlledApprox n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat).mono_left hle
  have hHomFixesC : ∀ i g j, (a.hom g).app Unit ((C i).c j) = (C i).c j := fun i g j => by
    rcases hC i j with h | h | ⟨t, h⟩ <;> rw [h]
    exacts [map_top _, map_bot _, by simpa using congrArg (fun z : M.F => z.step t) (hV g)]
  choose productPowerCoeffMatrix hbe hbl using fun i => (C i).exists_lifted_group_action a (hHomFixesC i)
  obtain ⟨B, hB⟩ := U.exists_diagonal_groupAction productPowerCoeffMatrix
  refine ⟨C, 𝒰, N, U, U.ultralimitFiltration fun i => (C i).flagCombination fun j => -v i j, B, hC, hle,
    U.limit_has_property controlled_approx_of_same_point hC, U.pushforward_isEquivariant _ hbe hB, fun g => ?_, fun ι _ S => U.compatible_limit_neg controlled_approx_of_same_point S⟩
  rw [U.action_ultralimitFiltration (fun i => (productPowerCoeffMatrix i).hom_preserves_rank g) (fun S => hB g Unit S) (neg_chain_seq_convergent controlled_approx_of_same_point)]
  exact congrArg U.ultralimitFiltration (funext fun i => (C i).action_fixes_coordinate_filtration (hHomFixesC i) (hbl i) g _)
end FiniteRankModel

end AuxiliaryTheory
