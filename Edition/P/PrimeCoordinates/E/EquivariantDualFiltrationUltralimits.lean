/- Reading edition
Constructs equivariant vector and dual filtration pairs by taking ultralimits of
finite-dimensional constructions and verifies opposition, Gram identities, and
cancellation properties.
-/

module

public import P.PrimeCoordinates.S.ShiftedUpperStackDuality

@[expose] public section

open Filter Topology Module Submodule
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.Top
open MetricCone
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

theorem exists_ultralimit_group_action {I : Type} {𝒰 : Ultrafilter I} {P : I → FiniteRankModel.{0} K} {N : FiniteRankModel.{0} K}
    (U : FiniteRankModel.UltraLimit 𝒰 P N)
    {Γ : Type} [Group Γ] (H : I → Subgroup Γ) (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i)
    (b : ∀ i, GroupAction2 (H i) (P i)) : ∃ (B : FiniteRankModel.GroupAction2 Γ N) (π : Γ → ∀ i, H i),
      (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S,
        (B.hom g).app ι (U.weightLevelSet S) = U.weightLevelSet fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  let π : Γ → ∀ i, H i := fun g i => if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g := fun g =>
    (hH g).mono fun i hi => by simp [π, hi]
  obtain ⟨b', hb'⟩ := U.exists_lifted_group_action fun i => (⟨(b i).toGroupAction2, (b i).size2⟩ : FiniteRankModel.GroupAction2 (H i) (P i))
  refine ⟨⟨⟨fun g => b'.hom (π g), fun ι _ A => ?_, fun g h ι _ A => ?_⟩, fun g => b'.size2 (π g)⟩,
    π, hπ, fun g ι _ S => hb' (π g) ι S⟩ <;> obtain ⟨S, rfl⟩ := U.quotient_map_surjective A <;>
    simp only [hb']
  · exact U.class_eq_of_eventually_eq ((hπ 1).mono fun i hi => by
      rw [show π 1 i = 1 from Subtype.ext hi]
      exact (b i).one ι (S i))
  · exact U.class_eq_of_eventually_eq (((hπ (g * h)).and ((hπ g).and (hπ h))).mono fun i hi => by
      rw [show π (g * h) i = π g i * π h i from
        Subtype.ext (by rw [Subgroup.coe_mul, hi.1, hi.2.1, hi.2.2])]
      exact (b i).mul _ _ ι (S i))

structure TowerConstants2 (O : AdmissibleData K (finitaryGL p)) (Q : VectorFiltrationSystem O.a) where
  N : ℕ → FiniteRankModel.{0} K
  c : ∀ n, FiniteRankModel.DimensionPreservingMap O.M (N n)
  V' : ∀ n, (N n).F
  segmentPoint : ∀ n, FiniteRankModel.AsymptoticCompatibility (c n) (UpperStack Q (A p n)) (V' n)
  Ω : AdmissibleData K (finitaryGL p)
  U : FiniteRankModel.UltraLimit (hyperfilter ℕ) N Ω.M
  hEquivariant : ∀ g ι [Fintype ι] (S : O.M.Sub ι),
    (U.pushforward2 c).inducedMap ι ((O.a.hom g).app ι S) = (Ω.a.hom g).app ι ((U.pushforward2 c).inducedMap ι S)
  limit_le : ∀ g (x : ℕ → O.M.F), (Filtration2.uniformlyApproximableAlong (hyperfilter ℕ) fun n => (c n).toFiltration3 (x n) ⊞₂ V' n) →
    Ω.a.toFiltration3 g (U.ultralimitFiltration fun n => (c n).toFiltration3 (x n) ⊞₂ V' n) =
      U.ultralimitFiltration fun n => (c n).toFiltration3 (O.a.toFiltration3 g (x n)) ⊞₂ V' n

variable {O : AdmissibleData K (finitaryGL p)} {Q : VectorFiltrationSystem O.a}
private theorem eventually_hyperfilter_of_atTop {s : ℕ → Prop} (h : ∀ᶠ n in atTop, s n) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), s n :=
  hyperfilter_le_cofinite (by rwa [Nat.cofinite_eq_atTop])

theorem exists_stage_representative_of_log (hQ : Q.AvoidsZeroDirection) : Nonempty (TowerConstants2 O Q) := by
  let a : ∀ n, GroupAction2 (diagonal_equalizer_stable (A p n)) O.M := fun n => O.a.comp (diagonal_equalizer_stable (A p n)).subtype
  have fix : ∀ n (g : diagonal_equalizer_stable (A p n)), (a n).toFiltration3 g (UpperStack Q (A p n)) = UpperStack Q (A p n) := fun n g => by
    rw [GroupAction2.induced_comp, upperStack_equivariant hQ]
    exact congrArg (UpperStack Q) (map_eq_of_stabilizer g.2)
  choose N c V' b hc using fun n =>
    FiniteRankModel.exists_equivariant_compatible_map O.M (UpperStack Q (A p n)) ⟨(a n).toGroupAction2, (a n).size2⟩ (fix n)
  have mass : ∀ n, (N n).mass2 = 1 := fun n => (mass_eq_of_dimensionMap (c n)).trans O.one
  obtain ⟨limitMeasure, ⟨U⟩⟩ := FiniteRankModel.exists_ultraproduct_of_bdd (hyperfilter ℕ) N 1 fun n => (mass n).le
  obtain ⟨B, π, hπ, hB⟩ := exists_ultralimit_group_action U (fun n => diagonal_equalizer_stable (A p n))
    (fun g => eventually_hyperfilter_of_atTop (eventually_stabilizes_initial_coord g)) fun n => ⟨(b n).toGroupAction2, (b n).size2⟩
  have one : limitMeasure.mass2 = 1 :=
    tendsto_nhds_unique U.tendsto_mass (tendsto_const_nhds.congr fun n => (mass n).symm)
  let groupActions : ∀ n, GroupAction2 (diagonal_equalizer_stable (A p n)) (N n) := fun n => ⟨(b n).toGroupAction2, (b n).size2⟩
  refine ⟨⟨N, c, V', fun n => (hc n).1, ⟨limitMeasure, ⟨B.toGroupAction2, B.size2⟩, one⟩, U, fun g ι _ S => ?_,
    fun g x hx => ?_⟩⟩
  · show U.weightLevelSet (fun n => (c n).inducedMap ι ((O.a.hom g).app ι S)) =
      (B.hom g).app ι (U.weightLevelSet fun n => (c n).inducedMap ι S)
    rw [hB]
    exact U.class_eq_of_eventually_eq ((hπ g).mono fun n hn =>
      (congrArg (fun g' => (c n).inducedMap ι ((O.a.hom g').app ι S)) hn.symm).trans
        ((hc n).2.1 (π g n) ι S))
  · refine (U.action_ultralimitFiltration (b := B) (φ := fun n => (b n).hom (π g n)) (fun n => (b n).hom_preserves_rank _)
      (hB g Unit) hx).trans ((U.ultraLimitSub Unit).ultraproduct_congr ((hπ g).mono fun n hn => ?_))
    have e2 := (congrArg (fun g' => (c n).toFiltration3 (O.a.toFiltration3 g' (x n))) hn.symm).trans
      (EquivariantDimensionMap.toFiltration_equivariant (a := a n) (b := groupActions n) ⟨c n, (hc n).2.1⟩ (π g n) (x n))
    show (b n).toFiltration3 (π g n) ((c n).toFiltration3 (x n) ⊞₂ V' n) = _
    rw [FiniteRankModel.GroupAction2.transfer_add_of_inner_eq, (hc n).2.2.1]
    exact congrArg (· ⊞₂ V' n) e2.symm

namespace TowerConstants2
variable (T : TowerConstants2 O Q)
def d : EquivariantDimensionMap O.a T.Ω.a := ⟨T.U.pushforward2 T.c, T.hEquivariant⟩
def low (φ : CoordDual p) (n : ℕ) : (T.N n).F := (T.c n).toFiltration3 (UpperStack Q (A p n ⊓ LinearMap.ker φ)) ⊞₂ T.V' n
def H (φ : CoordDual p) : T.Ω.M.F := T.U.ultralimitFiltration (T.low φ)
theorem toFiltration_eq_ultralimit (x : O.M.F) : T.d.toFiltration3 x = T.U.ultralimitFiltration fun n => (T.c n).toFiltration3 x := T.U.induced_eq_graded_filtration T.c x
private theorem uniformlyApproximable_map_const (x : O.M.F) : Filtration2.uniformlyApproximableAlong (hyperfilter ℕ) fun n => (T.c n).toFiltration3 x :=
  FiniteRankModel.UltraLimit.uniformlyApproximable_mapFiltration T.c x
private theorem gram_ultralimit_eq_zero {x y : ∀ n, (T.N n).F} (hx : Filtration2.uniformlyApproximableAlong (hyperfilter ℕ) x)
    (hy : Filtration2.uniformlyApproximableAlong (hyperfilter ℕ) y) (h : ∀ᶠ n in atTop, pairing2 (x n) (y n) = 0) :
    pairing2 (T.U.ultralimitFiltration x) (T.U.ultralimitFiltration y) = 0 :=
  tendsto_nhds_unique ((T.U.ultraLimitSub Unit).tendsto_scaled_inner hx hy)
    (tendsto_const_nhds.congr' ((eventually_hyperfilter_of_atTop h).mono fun _ e => e.symm))
variable (hQ : Q.AvoidsZeroDirection) {u v : CoordSpace p} {φ ψ : CoordDual p}
include hQ
theorem eventually_opposite_low (h : φ u ≠ 0) : ∀ᶠ n in atTop, Filtration2.IsOpposite ((T.c n).toFiltration3 (Q.F u)) (T.low φ n) :=
  (eventually_mem_initial_coord u).mono fun n hn => Top.eventually_opposite_low hQ (T.segmentPoint n) hn h
theorem uniformlyApproximable_low (h : φ ≠ 0) : Filtration2.uniformlyApproximableAlong (hyperfilter ℕ) (T.low φ) := by
  obtain ⟨u, hu⟩ : ∃ u, φ u ≠ 0 := by
    by_contra! e
    exact h (LinearMap.ext e)
  refine .of_eventually_const_measure (μ := (Q.F u).extendedGroupLaw.map Neg.neg) (eventually_hyperfilter_of_atTop ((T.eventually_opposite_low hQ hu).mono fun n hn => ?_))
  rw [hn.extendedGroupLaw, (T.c n).transfer_preserves_total]
theorem of_equiv2 (h : φ u ≠ 0) : Filtration2.IsOpposite (T.d.toFiltration3 (Q.F u)) (T.H φ) := by
  have hφ : φ ≠ 0 := by rintro rfl; exact h rfl
  rw [Filtration2.IsOpposite, T.toFiltration_eq_ultralimit, H, ← ((T.U.ultraLimitSub Unit).ultraproduct_boxplus (uniformlyApproximable_map_const T _) (T.uniformlyApproximable_low hQ hφ)).2,
    (T.U.ultraLimitSub Unit).ultraproduct_congr (y := fun _ => Filtration2.const 0) (eventually_hyperfilter_of_atTop (T.eventually_opposite_low hQ h)),
    ((T.U.ultraLimitSub Unit).ultraproduct_const 0).2, Filtration2.zero_eq_mk2]
theorem gram_vector_vector_and_dual_zero (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    pairing2 (T.d.toFiltration3 (Q.F u)) (T.d.toFiltration3 (Q.F v)) = 0 ∧ pairing2 (T.d.toFiltration3 (Q.F u)) (T.H ψ) = 0 := by
  have hψ : ψ ≠ 0 := by rintro rfl; exact h₁ rfl
  have ev := ((eventually_mem_initial_coord u).and (eventually_mem_initial_coord v)).mono fun n hn =>
    Top.gram_vector_vector_and_dual_zero hQ (T.segmentPoint n) hn.1 hn.2 u0 h₀ h₁
  simp only [toFiltration_eq_ultralimit]
  exact ⟨gram_ultralimit_eq_zero T (uniformlyApproximable_map_const T _) (uniformlyApproximable_map_const T _) (ev.mono fun _ h => h.1),
    gram_ultralimit_eq_zero T (uniformlyApproximable_map_const T _) (T.uniformlyApproximable_low hQ hψ) (ev.mono fun _ h => h.2)⟩
theorem dual_gram_zero_and_box_eq (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    pairing2 (T.H φ) (T.H ψ) = 0 ∧ T.H φ ⊞₂ T.H ψ =
      T.U.ultralimitFiltration fun n =>
        (T.c n).toFiltration3 (UpperStack Q (A p n ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ)) ⊞₂ T.V' n := by
  have hPhiNeZero3 : φ ≠ 0 := by rintro rfl; exact hφ rfl
  have hPsiNeZero : ψ ≠ 0 := by rintro rfl; exact h₁ rfl
  have ev := ((eventually_mem_initial_coord u).and (eventually_mem_initial_coord v)).mono fun n hn =>
    Top.dual_gram_zero_and_box_eq hQ (T.segmentPoint n) hn.1 hn.2 hφ h₀ h₁
  refine ⟨gram_ultralimit_eq_zero T (T.uniformlyApproximable_low hQ hPhiNeZero3) (T.uniformlyApproximable_low hQ hPsiNeZero) (ev.mono fun _ h => h.1), ?_⟩
  rw [H, H, ← ((T.U.ultraLimitSub Unit).ultraproduct_boxplus (T.uniformlyApproximable_low hQ hPhiNeZero3) (T.uniformlyApproximable_low hQ hPsiNeZero)).2]
  exact (T.U.ultraLimitSub Unit).ultraproduct_congr (eventually_hyperfilter_of_atTop (ev.mono fun _ h => h.2))
theorem dual_filtration_equivariant (g : finitaryGL p) (h : φ ≠ 0) : T.Ω.a.toFiltration3 g (T.H φ) = T.H (dualAction g φ) := by
  refine (T.limit_le g (fun n => UpperStack Q (A p n ⊓ LinearMap.ker φ)) (T.uniformlyApproximable_low hQ h)).trans ?_
  refine (T.U.ultraLimitSub Unit).ultraproduct_congr (eventually_hyperfilter_of_atTop ((eventually_stabilizes_initial_coord g).mono fun n hn => ?_))
  have := finiteDimensional_of_le (inf_le_left : A p n ⊓ LinearMap.ker φ ≤ A p n)
  simp only [low]
  rw [upperStack_equivariant hQ, map_inf_ker_of_stabilizer hn]
theorem map_box_of_separated_vectors (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    T.d.toFiltration3 (Q.F u ⊞₂ Q.F v) = T.d.toFiltration3 (Q.F u) ⊞₂ T.d.toFiltration3 (Q.F v) := by
  have v0 : v ≠ 0 := by rintro rfl; exact h₁ (map_zero ψ)
  have out : u ∉ joinedRays v := fun hu => by
    obtain ⟨r, rfl⟩ := mem_span_singleton.1 hu
    rw [map_smul, smul_eq_mul] at h₀
    rcases mul_eq_zero.1 h₀ with hScalarZero | e
    exacts [u0 (by rw [hScalarZero, zero_smul]), h₁ e]
  have step : ∀ n, u ∈ A p n ∧ v ∈ A p n →
      (T.c n).toFiltration3 (Q.F u ⊞₂ Q.F v) = (T.c n).toFiltration3 (Q.F u) ⊞₂ (T.c n).toFiltration3 (Q.F v) := fun n hn => by
    refine Filtration2.map_box_of_dist_eq2 _ _ _ ((T.segmentPoint n).preserves_pairing_of_additivity ?_)
    have hJoinedRaysULeA : joinedRays u ≤ A p n := (span_singleton_le_iff_mem _ _).2 hn.1
    have hJoinedRaysVLeA : joinedRays v ≤ A p n := (span_singleton_le_iff_mem _ _).2 hn.2
    rw [← upperStack_line hQ v0, ← upperStack_sup_line hQ out, ← upperStack_line hQ u0, inner_comm,
      gram_upperStack_of_le hQ (sup_le hJoinedRaysULeA hJoinedRaysVLeA), inner_comm, gram_upperStack_of_le hQ hJoinedRaysULeA, inner_comm, gram_upperStack_of_le hQ hJoinedRaysVLeA,
      finrank_sup_line_of_notMem out, finrank_span_singleton u0, finrank_span_singleton v0]
    push_cast
    ring
  simp only [toFiltration_eq_ultralimit]
  rw [← ((T.U.ultraLimitSub Unit).ultraproduct_boxplus (uniformlyApproximable_map_const T _) (uniformlyApproximable_map_const T _)).2]
  exact (T.U.ultraLimitSub Unit).ultraproduct_congr
    (eventually_hyperfilter_of_atTop (((eventually_mem_initial_coord u).and (eventually_mem_initial_coord v)).mono step))
theorem filtrationPairAxioms : FiltrationPairAxioms T.Ω.a (fun v => T.d.toFiltration3 (Q.F v)) T.H where
  F_equivariant2 g v hWitness := by simp only [← T.d.toFiltration_equivariant, Q.F_equivariant2 g v hWitness]
  H_equivariant g φ hφ := T.dual_filtration_equivariant hQ g hφ.1
  F_smul_weight c d hc := by simp only [Q.F_smul_weight c d hc]
  H_smul_weight c φ hc := by
    simp only [H]
    congr 1
    funext n
    simp only [low, LinearMap.ker_smul φ c hc]
  mean := (firstMoment_toFiltration (d := T.d.toDimensionPreservingMap) (Q.F (e p 0))).trans Q.mean
  of_equiv2 := T.of_equiv2 hQ (by simp)
  gram_F_F_eq_zero := (T.gram_vector_vector_and_dual_zero hQ (ψ := coordForm2 p 1) (e_ne_zero2 0) (by simp) (by simp)).1
  gram_F_H_eq_zero := (T.gram_vector_vector_and_dual_zero hQ (v := e p 1) (e_ne_zero2 0) (by simp) (by simp)).2
  gram_H_H_eq_zero := (T.dual_gram_zero_and_box_eq hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).1
  F_add_box_eq := by
    have ne : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (coordForm2 p 0) h
    beta_reduce
    rw [← T.map_box_of_separated_vectors hQ (ψ := coordForm2 p 1 - coordForm2 p 0) ne (by simp) (by simp),
      ← T.map_box_of_separated_vectors hQ (ψ := coordForm2 p 1) (e_ne_zero2 0) (by simp) (by simp), Q.F_add_box_eq]
  H_add_box_eq := by
    have k : LinearMap.ker (coordForm2 p 1) ⊓ LinearMap.ker (coordForm2 p 0 + coordForm2 p 1) =
        LinearMap.ker (coordForm2 p 1) ⊓ LinearMap.ker (coordForm2 p 0) := by
      ext w
      simp only [mem_inf, LinearMap.mem_ker, LinearMap.add_apply, coord_apply2]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by simpa [h1] using h2⟩
    rw [(T.dual_gram_zero_and_box_eq hQ (u := e p 0) (v := e p 1) (φ := coordForm2 p 0 + coordForm2 p 1) (by simp) (by simp)
      (by simp)).2, (T.dual_gram_zero_and_box_eq hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).2]
    simp only [inf_assoc, k]
theorem eval_pairing_cancels {n n' : O.M.F} (ho : Filtration2.IsOpposite n n') (hk : ∀ i, Filtration2.CancelsOnSteps n n' (Q.F (e p i))) :
    Filtration2.IsOpposite (T.d.toFiltration3 n) (T.d.toFiltration3 n') ∧
      ∀ i, Filtration2.CancelsOnSteps (T.d.toFiltration3 n) (T.d.toFiltration3 n') (T.H (coordForm2 p i)) := by
  have hOpposite4 : ∀ i m, Filtration2.IsOpposite ((T.c m).toFiltration3 n) ((T.c m).toFiltration3 n') ∧
      Filtration2.CancelsOnSteps ((T.c m).toFiltration3 n) ((T.c m).toFiltration3 n') (T.low (coordForm2 p i) m) := fun i m =>
    opposite_and_cancels_translated (T.segmentPoint m) ho (cancelsOnSteps_upperStack_coord hQ ho hk _)
      (by rw [coord_inf_ker_eq_erase]; exact cancelsOnSteps_upperStack_coord hQ ho hk _)
  have o : Filtration2.IsOpposite (T.d.toFiltration3 n) (T.d.toFiltration3 n') := T.U.isOpposite_of_eventually_isOpposite T.c (.of_forall fun m => (hOpposite4 0 m).1)
  refine ⟨o, fun i => (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero o _).2 ?_⟩
  have hi : coordForm2 p i ≠ 0 := fun z => by simpa using congrArg (· (e p i)) z
  have lim := ((T.U.ultraLimitSub Unit).tendsto_scaled_inner (T.uniformlyApproximable_low hQ hi) (uniformlyApproximable_map_const T n)).add
    ((T.U.ultraLimitSub Unit).tendsto_scaled_inner (T.uniformlyApproximable_low hQ hi) (uniformlyApproximable_map_const T n'))
  rw [toFiltration_eq_ultralimit, toFiltration_eq_ultralimit]
  exact tendsto_nhds_unique lim
    (tendsto_const_nhds.congr fun m => (((hOpposite4 i m).1.compatible_iff_inner_add_eq_zero _).1 (hOpposite4 i m).2).symm)

end TowerConstants2

theorem exists_extension_of_support_point (O : AdmissibleData K (finitaryGL p)) (Q : VectorFiltrationSystem O.a) (hQ : Q.AvoidsZeroDirection) :
    ∃ (O' : AdmissibleData K (finitaryGL p)) (d : EquivariantDimensionMap O.a O'.a) (P : EquivariantFiltrationPair O'.a),
      (∀ v ≠ 0, P.F v = d.toFiltration3 (Q.F v)) ∧
      ∀ G : EquivariantFiltrationPair O.a, Q.HasDefectBound G →
        ∃ G' : EquivariantFiltrationPair O'.a, d.AffineCompatible G G' ∧ EquivariantFiltrationPair.Compatible3 G' P := by
  obtain ⟨T⟩ := exists_stage_representative_of_log (O := O) hQ
  refine ⟨T.Ω, T.d, (T.filtrationPairAxioms hQ).final_consequence, fun v _ => rfl, fun G hG => ?_⟩
  obtain ⟨o, hk⟩ := T.eval_pairing_cancels hQ G.of_equiv2 (defect_bound_on_basis hG)
  exact ⟨G.map T.d o, ⟨rfl, rfl⟩, EquivariantFiltrationPair.Compatible3.symm
    ⟨(map_cancellation_and_gram (d := T.d.toDimensionPreservingMap) o (defect_bound_on_basis hG 0)).1, hk 0,
      (map_cancellation_and_gram (d := T.d.toDimensionPreservingMap) o (defect_bound_on_basis hG 1)).1, hk 1⟩⟩
