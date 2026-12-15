/- Reading edition
Defines sequences whose quadratic distance tails relative to V vanish uniformly, builds an
ultralimit space carrying an equivariant low map, and shows distance, gram, mass and
box-sum compatibilities pass to the limit.
-/

module

public import P.PrimeCoordinates.A.AsymptoticTransferOfFibreInterpolation
import P.PrimeCoordinates.S.ShiftedEmbeddingAsymptoticDistance
import P.PrimeCoordinates.F.FibreInterpolationPushforward

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {Γ : Type} [Group Γ]

def IsAdmissibleExtension (V x : ℕ → M.F) : Prop :=
  ∀ ε > 0, ∃ A : ℝ, ∀ᶠ d in atTop, ∫ t, (max (|t| - A) 0) ^ 2 ∂differenceMeasure (x d) (V d) ≤ ε

structure EquivariantAsymptoticLimit (a : GroupAction2 Γ M) (V : ℕ → M.F) where
  N : FiniteRankModel.{0} (PrimeFieldClosure p)
  mass : N.mass2 = 1
  U : Ultrafilter ℕ
  hU : (U : Filter ℕ) ≤ atTop
  inducedMap : FiniteRankModel.DimensionPreservingMap M N
  low : (ℕ → M.F) → N.F
  dist_low : ∀ x y, IsAdmissibleExtension V x → IsAdmissibleExtension V y →
    dist (low x) (low y) = exists_ultrafilter_limit U fun d => asymptoticDist (V d) (x d) (y d)
  filtration_eq_low : ∀ u, inducedMap.toFiltration3 u = low fun d => u ⊞₂ V d
  b : GroupAction2 Γ N
  toFiltration_low : ∀ g x, IsAdmissibleExtension V x → b.toFiltration3 g (low x) = low fun d => a.toFiltration3 g (x d)
  app_graphSubgroup : ∀ g (ι : Type) [Fintype ι] (S : M.Sub ι),
    (b.hom g).app ι (inducedMap.inducedMap ι S) = inducedMap.inducedMap ι ((a.hom g).app ι S)
  bot : ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
    (∀ᶠ d in atTop, pairing2 (V d) (fibreInterp p C z s) ≤ ∑ v ∈ C, pairing2 (V d) (z v)) →
    inducedMap.toFiltration3 (fibreInterp p C z s) = fibreInterp p C (fun v => inducedMap.toFiltration3 (z v)) s

theorem exists_equivariant_asymptotic_limit (hM : M.mass2 = 1) (a : GroupAction2 Γ M) (V : ℕ → M.F)
    (h : ∀ g, ∀ᶠ d in atTop, a.toFiltration3 g (V d) = V d) : Nonempty (EquivariantAsymptoticLimit a V) := by
  let H : ℕ → Subgroup Γ := fun d =>
    @MulAction.stabilizer Γ M.F _ (LimitRepresentation.toF a).toMulAction2 (V d)
  choose N inducedMap V' b segmentPoint fix hEquivariant bot using fun d =>
    exists_equivariant_fibre_transfer (a.comp (H d).subtype) (V d) fun g => g.2
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨Ω, ⟨U⟩⟩ := FiniteRankModel.exists_ultraproduct_of_bdd 𝒰 N M.mass2 fun d => (inducedMap d).mass2.le
  obtain ⟨B, π, hπ, hB⟩ :=
    LimitRepresentation.exists_ultralimit_group_action U H (fun g => h𝒰 (h g)) fun d => LimitRepresentation.toF (b d)
  have hBoxFamily : ∀ x, IsAdmissibleExtension V x → Filtration2.uniformlyApproximableAlong 𝒰 fun d => (inducedMap d).toFiltration3 (x d) ⊞₂ V' d := fun x hx ε hε => by
    obtain ⟨A, hA⟩ := hx (ε ^ 2) (by positivity)
    refine ⟨A.toNNReal,
      h𝒰 (hA.mono fun d hd => (pow_le_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ?_)⟩
    rw [Filtration2.dist_truncate_sq, LimitRepresentation.law_map_box_opposite (segmentPoint d)]
    exact (integral_mono (LimitRepresentation.integrable_sq_pos_part_abs_sub (LimitRepresentation.memLp_id_differenceMeasure _ _) _)
      (LimitRepresentation.integrable_sq_pos_part_abs_sub (LimitRepresentation.memLp_id_differenceMeasure _ _) A) fun t =>
        pow_le_pow_left₀ (le_max_right _ _)
          (max_le_max (by linarith [Real.le_coe_toNNReal A]) le_rfl) 2).trans hd
  refine ⟨{ N := Ω
            mass := tendsto_nhds_unique U.tendsto_mass
              (tendsto_const_nhds.congr fun d => ((inducedMap d).mass2.trans hM).symm)
            U := 𝒰, hU := h𝒰, inducedMap := U.pushforward2 inducedMap
            low := fun x => U.ultralimitFiltration fun d => (inducedMap d).toFiltration3 (x d) ⊞₂ V' d
            dist_low := fun x y hx hy => ((((U.ultraLimitSub Unit).tendsto_dist_ultraproduct (hBoxFamily x hx) (hBoxFamily y hy)).congr
              fun d => LimitRepresentation.dist_low_eq_of_additivity (segmentPoint d) (x d) (y d)).limUnder_eq).symm
            filtration_eq_low := fun u => (U.induced_eq_graded_filtration inducedMap u).trans
              (congrArg U.ultralimitFiltration (funext fun d => (LimitRepresentation.low_box_of_eventual_box_eq (segmentPoint d) u).symm))
            b := ⟨B.toGroupAction2, B.size2⟩
            toFiltration_low := fun g x hx => ?_
            app_graphSubgroup := fun g ι _ S => ?_
            bot := fun C z s hV => LimitRepresentation.fiberInterp_ultralimit_of_eventually C z s U inducedMap
              (h𝒰 (hV.mono fun d hd => bot d C z s hd)) }⟩
  · refine (U.action_ultralimitFiltration (b := B) (φ := fun d => (b d).hom (π g d)) (fun d => (b d).size2 _)
      (hB g Unit) (hBoxFamily x hx)).trans
        ((U.ultraLimitSub Unit).ultraproduct_congr ((hπ g).mono fun d hd => ?_))
    generalize π g d = k at hd ⊢; subst hd
    rw [FiniteRankModel.isoTransfer_add]
    exact congrArg₂ (· ⊞₂ ·) (Filtration2.ext (funext fun c => hEquivariant d k Unit _)) (fix d k)
  · rw [U.pushforward_apply, U.pushforward_apply]
    refine (hB g ι _).trans (U.class_eq_of_eventually_eq ((hπ g).mono fun d hd => ?_))
    generalize π g d = k at hd ⊢; subst hd
    exact hEquivariant d k ι S

theorem admissible_of_eventual_measure_eq {V x : ℕ → M.F} {y y' : M.F}
    (h : ∀ᶠ d in atTop, differenceMeasure (x d) (V d) = differenceMeasure y y') : IsAdmissibleExtension V x := fun ε hε => by
  obtain ⟨A, hA⟩ := ((LimitRepresentation.tendsto_dist_truncate2 (LimitRepresentation.memLp_id_differenceMeasure y y')).eventually
    (ge_mem_nhds hε)).exists
  exact ⟨A, h.mono fun d hd => hd ▸ hA⟩

theorem admissible_constant_translate (V : ℕ → M.F) (u : M.F) : IsAdmissibleExtension V fun d => u ⊞₂ V d :=
  admissible_of_eventual_measure_eq (Eventually.of_forall fun d => LimitRepresentation.differenceMeasure_box_self (V d) u)

theorem IsAdmissibleExtension.congr {V x y : ℕ → M.F} (h : IsAdmissibleExtension V x) (e : ∀ᶠ d in atTop, x d = y d) : IsAdmissibleExtension V y :=
  fun ε hε => (h ε hε).imp fun _ hA => (hA.and e).mono fun _ ⟨hd, hxy⟩ => hxy ▸ hd

namespace EquivariantAsymptoticLimit

variable {a : GroupAction2 Γ M} {V : ℕ → M.F} (T : EquivariantAsymptoticLimit a V)

private theorem eventually_dist_bounded_of_admissible {x : ℕ → M.F} (hx : IsAdmissibleExtension V x) :
    ∃ C : ℝ, ∀ᶠ d in atTop, dist (x d) (V d) ≤ C := by
  obtain ⟨A, hA⟩ := hx 1 one_pos
  refine ⟨3 + 2 * A ^ 2 * M.mass2, hA.mono fun d hd => ?_⟩
  nlinarith [LimitRepresentation.dist_sq_le_tail_integral_add_mass (x d) (V d) A, sq_nonneg (dist (x d) (V d) - 1)]

private theorem tendsto_asymptoticDist_low {x y : ℕ → M.F} (hx : IsAdmissibleExtension V x) (hy : IsAdmissibleExtension V y) :
    Tendsto (fun d => asymptoticDist (V d) (x d) (y d)) T.U (𝓝 (dist (T.low x) (T.low y))) := by
  obtain ⟨C, hC⟩ := eventually_dist_bounded_of_admissible hx
  obtain ⟨C', hC'⟩ := eventually_dist_bounded_of_admissible hy
  rw [T.dist_low x y hx hy]
  refine tendsto_ultrafilterLimit_of_bounded T.U (C := C + C') (T.hU ((hC.and hC').mono fun d hd => ?_))
  rw [abs_of_nonneg (asymptotic_dist_nonneg _ _ _)]
  exact (asymptotic_dist_triangle _ _ _ _).trans (add_le_add ((asymptotic_dist_le_dist _ _ _).trans hd.1)
    ((asymptotic_dist_le_dist _ _ _).trans (by rw [dist_comm]; exact hd.2)))

theorem low_base : T.low V = 0 := by
  simpa only [zero_box, FiniteRankModel.DimensionPreservingMap.transfer_zero] using (T.filtration_eq_low 0).symm

private theorem tendsto_dist_normFromZero_low {x : ℕ → M.F} (hx : IsAdmissibleExtension V x) :
    Tendsto (fun d => dist (x d) (V d)) T.U (𝓝 (norm2 (T.low x))) := by
  have e := tendsto_asymptoticDist_low T hx
    ((admissible_constant_translate V 0).congr (.of_forall fun d => zero_box (V d)))
  rw [T.low_base] at e
  simpa only [LimitRepresentation.asymptoticDist_eq_of_gram_add (LimitRepresentation.gram_box_self_right _ _), norm2] using e

private theorem tendsto_gram_low_graph {x : ℕ → M.F} (hx : IsAdmissibleExtension V x) (u : M.F) :
    Tendsto (fun d => (dist (x d) (V d) ^ 2 + norm2 u ^ 2 - asymptoticDist (V d) (x d) (u ⊞₂ V d) ^ 2) / 2)
      T.U (𝓝 (pairing2 (T.low x) (T.inducedMap.toFiltration3 u))) := by
  rw [pairing2, FiniteRankModel.DimensionPreservingMap.normOf_transfer, T.filtration_eq_low u]
  exact ((((tendsto_dist_normFromZero_low T hx).pow 2).add_const _).sub
    ((tendsto_asymptoticDist_low T hx (admissible_constant_translate V u)).pow 2)).div_const 2

theorem transfer_equivariant (g : Γ) (u : M.F) : T.b.toFiltration3 g (T.inducedMap.toFiltration3 u) = T.inducedMap.toFiltration3 (a.toFiltration3 g u) :=
  Filtration2.ext (funext fun t => T.app_graphSubgroup g Unit (u.step t))

theorem norm_low_of_eventual_dist_eq {x : ℕ → M.F} (h : IsAdmissibleExtension V x) {r : ℝ} (e : ∀ᶠ d in atTop, dist (x d) (V d) = r) :
    norm2 (T.low x) = r :=
  tendsto_nhds_unique (tendsto_dist_normFromZero_low T h)
    (tendsto_const_nhds.congr' ((e.filter_mono T.hU).mono fun _ hd => hd.symm))

theorem le_gram_low_transfer {x : ℕ → M.F} (hx : IsAdmissibleExtension V x) (u : M.F) {r : ℝ}
    (h : ∀ᶠ d in atTop, r ≤ pairing2 (x d) u - pairing2 (V d) u) : r ≤ pairing2 (T.low x) (T.inducedMap.toFiltration3 u) :=
  ge_of_tendsto (tendsto_gram_low_graph T hx u)
    ((h.filter_mono T.hU).mono fun d hd => hd.trans (LimitRepresentation.gram_sub_gram_le (V d) (x d) u))

theorem first_moment_low_of_eventual_sub_eq {x : ℕ → M.F} (h : IsAdmissibleExtension V x) {r : ℝ}
    (e : ∀ᶠ d in atTop, (x d).mean2 - (V d).mean2 = r) : (T.low x).mean2 = r := by
  have k : ∀ c : ℝ, T.inducedMap.toFiltration3 (Filtration2.const c) = Filtration2.const c := fun c => Filtration2.map_const2 _ _ _ c
  have gram_contDiffAt_of_analytic : ∀ (z : M.F) (c : ℝ), pairing2 z (Filtration2.const c) = c * z.mean2 := fun z c => by
    rw [inner_comm, Filtration2.inner_const_left]
  have a1 := T.le_gram_low_transfer h (Filtration2.const 1) (r := r) (e.mono fun d hd => by rw [gram_contDiffAt_of_analytic, gram_contDiffAt_of_analytic]; linarith)
  have a2 :=
    T.le_gram_low_transfer h (Filtration2.const (-1)) (r := -r) (e.mono fun d hd => by rw [gram_contDiffAt_of_analytic, gram_contDiffAt_of_analytic]; linarith)
  rw [k, inner_comm, Filtration2.inner_const_left] at a1 a2
  linarith

theorem transfer_dist_box_of_additivity {u u' : M.F} (h : ∀ᶠ d in atTop, pairing2 (V d) (u ⊞₂ u') = pairing2 (V d) u + pairing2 (V d) u') :
    dist (T.inducedMap.toFiltration3 u) (T.inducedMap.toFiltration3 u') = dist u u' ∧
      T.inducedMap.toFiltration3 (u ⊞₂ u') = T.inducedMap.toFiltration3 u ⊞₂ T.inducedMap.toFiltration3 u' := by
  have d1 : dist (T.inducedMap.toFiltration3 u) (T.inducedMap.toFiltration3 u') = dist u u' := by
    rw [T.filtration_eq_low u, T.filtration_eq_low u']
    exact tendsto_nhds_unique (tendsto_asymptoticDist_low T (admissible_constant_translate V u) (admissible_constant_translate V u'))
      (tendsto_const_nhds.congr'
        ((h.filter_mono T.hU).mono fun d hd => (LimitRepresentation.asymptoticDist_box_eq_of_gram_add hd).symm))
  exact ⟨d1, T.inducedMap.transfer_add_of_inner_eq (by simp only [pairing2, FiniteRankModel.DimensionPreservingMap.normOf_transfer, d1])⟩

theorem transfer_smul2 (c : ℝ≥0) (u : M.F) : T.inducedMap.toFiltration3 (c • u) = c • T.inducedMap.toFiltration3 u := T.inducedMap.transfer_smul c u

theorem dist_low_eq_of_additivity {x y : ℕ → M.F} (hx : IsAdmissibleExtension V x) (hy : IsAdmissibleExtension V y) {r : ℝ}
    (h : ∀ᶠ d in atTop,
      pairing2 (V d) (x d ⊞₂ y d) = pairing2 (V d) (x d) + pairing2 (V d) (y d) ∧ dist (x d) (y d) = r) :
    dist (T.low x) (T.low y) = r :=
  tendsto_nhds_unique (tendsto_asymptoticDist_low T hx hy) (tendsto_const_nhds.congr'
    ((h.filter_mono T.hU).mono fun _ hd => ((LimitRepresentation.asymptoticDist_eq_of_gram_add hd.1).trans hd.2).symm))

theorem dist_low_le_of_eventually_le {x y : ℕ → M.F} (hx : IsAdmissibleExtension V x) (hy : IsAdmissibleExtension V y) {r : ℝ}
    (h : ∀ᶠ d in atTop, dist (x d) (y d) ≤ r) : dist (T.low x) (T.low y) ≤ r :=
  le_of_tendsto (tendsto_asymptoticDist_low T hx hy)
    ((h.filter_mono T.hU).mono fun _ hd => (asymptotic_dist_le_dist _ _ _).trans hd)

theorem low_congr {x y : ℕ → M.F} (h : IsAdmissibleExtension V x) (e : ∀ᶠ d in atTop, x d = y d) :
    T.low x = T.low y :=
  dist_le_zero.1 (T.dist_low_le_of_eventually_le h (h.congr e) (e.mono fun d hd => by rw [hd, dist_self]))

theorem low_box_of_eventual_box_eq {x y z : ℕ → M.F} (hx : IsAdmissibleExtension V x) (hy : IsAdmissibleExtension V y) (hz : IsAdmissibleExtension V z)
    (h : ∀ᶠ d in atTop,
      pairing2 (V d) (x d ⊞₂ y d) = pairing2 (V d) (x d) + pairing2 (V d) (y d) ∧ x d ⊞₂ y d = z d ⊞₂ V d) :
    T.low x ⊞₂ T.low y = T.low z := by
  have ta := tendsto_dist_normFromZero_low T hx
  have tb := tendsto_dist_normFromZero_low T hy
  have ev := h.filter_mono T.hU
  have hz2 : norm2 (T.low z) ^ 2 =
      2 * norm2 (T.low x) ^ 2 + 2 * norm2 (T.low y) ^ 2 - dist (T.low x) (T.low y) ^ 2 :=
    tendsto_nhds_unique ((tendsto_dist_normFromZero_low T hz).pow 2)
      ((((ta.pow 2).const_mul 2).add ((tb.pow 2).const_mul 2)).sub
        ((tendsto_asymptoticDist_low T hx hy).pow 2) |>.congr' (ev.mono fun d hd => by
          dsimp only; rw [LimitRepresentation.asymptoticDist_eq_of_gram_add hd.1, LimitRepresentation.dist_sq_of_box_eq_and_gram_add hd.1 hd.2]))
  have hn : norm2 (T.low x ⊞₂ T.low y) ^ 2 = norm2 (T.low z) ^ 2 := by rw [normOf_box_sq, hz2, pairing2]; ring
  have d1 : dist (T.low z) (T.low x) ≤ norm2 (T.low y) :=
    le_of_tendsto_of_tendsto (tendsto_asymptoticDist_low T hz hx) tb
      (ev.mono fun d hd => LimitRepresentation.asymptoticDist_le_of_box_eq hd.2)
  have d2 : dist (T.low z) (T.low y) ≤ norm2 (T.low x) :=
    le_of_tendsto_of_tendsto (tendsto_asymptoticDist_low T hz hy) ta
      (ev.mono fun d hd => LimitRepresentation.asymptoticDist_le_of_box_eq ((box_comm _ _).trans hd.2))
  refine (eq_add_of_norm_le ((pow_left_inj₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).1 hn).ge ?_).symm
  rw [hn, pairing2, pairing2]
  nlinarith [hn, pow_le_pow_left₀ dist_nonneg d1 2, pow_le_pow_left₀ dist_nonneg d2 2]

theorem low_box_transfer {x : ℕ → M.F} {u : M.F} (hx : IsAdmissibleExtension V x) (hz : IsAdmissibleExtension V fun d => x d ⊞₂ u)
    (h : ∀ᶠ d in atTop, pairing2 (V d) (x d ⊞₂ u) = pairing2 (V d) (x d) + pairing2 (V d) u) :
    T.low x ⊞₂ T.inducedMap.toFiltration3 u = T.low fun d => x d ⊞₂ u := by
  rw [T.filtration_eq_low u]
  refine T.low_box_of_eventual_box_eq hx (admissible_constant_translate V u) hz (h.mono fun d hd => ?_)
  have r := box_translates_of_additivity (V d) (x d) u hd 0 1
  simp only [MetricCone.zero_smul2, one_smul, box_zero, zero_add] at r
  refine ⟨?_, r⟩
  rw [r, LimitRepresentation.gram_box_self_right, hd, LimitRepresentation.gram_box_self_right]
  ring

theorem transfer_opposite_and_cancellation {n n' : M.F} (h : Filtration2.IsOpposite n n') (hk : ∀ᶠ d in atTop, Filtration2.CancelsOnSteps n n' (V d)) :
    Filtration2.IsOpposite (T.inducedMap.toFiltration3 n) (T.inducedMap.toFiltration3 n') ∧
    (∀ u, Filtration2.CancelsOnSteps n n' u → Filtration2.CancelsOnSteps (T.inducedMap.toFiltration3 n) (T.inducedMap.toFiltration3 n') (T.inducedMap.toFiltration3 u)) ∧
    ∀ x, IsAdmissibleExtension V x → (∀ᶠ d in atTop, Filtration2.CancelsOnSteps n n' (x d)) →
      Filtration2.CancelsOnSteps (T.inducedMap.toFiltration3 n) (T.inducedMap.toFiltration3 n') (T.low x) := by
  have h0 : n ⊞₂ n' = 0 := h
  have hFiltrationRel : Filtration2.IsOpposite (T.inducedMap.toFiltration3 n) (T.inducedMap.toFiltration3 n') := by
    have g := (T.transfer_dist_box_of_additivity (u := n) (u' := n') (hk.mono fun d hd => ?_)).2
    · show T.inducedMap.toFiltration3 n ⊞₂ T.inducedMap.toFiltration3 n' = 0
      rw [← g, h0, FiniteRankModel.DimensionPreservingMap.transfer_zero]
    · rw [h0, (h.compatible_iff_inner_add_eq_zero (V d)).1 hd]; simp [pairing2, norm2]
  have low : ∀ x, IsAdmissibleExtension V x → (∀ᶠ d in atTop, Filtration2.CancelsOnSteps n n' (x d)) →
      Filtration2.CancelsOnSteps (T.inducedMap.toFiltration3 n) (T.inducedMap.toFiltration3 n') (T.low x) := fun x hx hxk => by
    rw [hFiltrationRel.compatible_iff_inner_add_eq_zero]
    refine le_antisymm (inner_add_nonpos_of_box_eq_zero hFiltrationRel _)
      (ge_of_tendsto ((tendsto_gram_low_graph T hx n).add (tendsto_gram_low_graph T hx n'))
        (((hxk.filter_mono T.hU).and (hk.filter_mono T.hU)).mono fun d hd => ?_))
    linarith [LimitRepresentation.gram_sub_gram_le (V d) (x d) n, LimitRepresentation.gram_sub_gram_le (V d) (x d) n',
      (h.compatible_iff_inner_add_eq_zero _).1 hd.1, (h.compatible_iff_inner_add_eq_zero _).1 hd.2]
  refine ⟨hFiltrationRel, fun u hu => ?_, low⟩
  rw [T.filtration_eq_low u]
  exact low _ (admissible_constant_translate V u) (hk.mono fun d hd => h.compatible_box hu hd)

end EquivariantAsymptoticLimit

end AuxiliaryTheory.PrimeCoordinates
