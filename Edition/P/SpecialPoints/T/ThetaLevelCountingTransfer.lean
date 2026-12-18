/- Reading edition
Combines congruence index bounds, orbit descent, and conversions between automorphic and
polynomial equations to transfer counting estimates from level three to another theta
basis.
-/

import P.SpecialPoints.C.CommensurableComponentTransfer
import P.SpecialPoints.C.CoordinateBoundsFromProjectiveRelations
import P.PureShimura.A.AnalyticCurvesInZariskiClosures
import P.PureShimura.F.FramedFormsAndHolomorphicFunctions
import P.MixedShimura.P.ProjectiveLociAndLieDomainTools

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.B.LayeredIndex.DescentData
open Set Pointwise
theorem point2 {G A : Type} [Group G] [MulAction G A] {Λ : Subgroup G} {T B : Finset G} {j δ : ℕ} {C C' S S' : Set A → Prop}
    {K K' : ℕ → Set A → Prop} {V Z : Set A} (q : DescentData Λ T j C C' S S' K K') (k : K δ V) {p : A} (l : p ∈ V)
    (h : ∀ t, t ∈ B ↔ t ∈ T ∧ p ∈ t • V) (z : Z = hbMem Λ (⋂₀ ((· • V) '' (B : Set G)))) :
    K' (j * δ) Z ∧ p ∈ Z ∧ ∀ Y, ShiftedBaseIndex C Y → p ∈ Y → Y ⊆ Z → Y ⊆ V := by
  subst z
  have a : ∀ γ ∈ Λ, p ∈ γ • V → γ • V ∈ (· • V) '' (B : Set G) := fun γ g l => (q.fin γ g).elim fun t m =>
    ⟨t, (h t).2 ⟨m.1, m.2 V (q.c.hcAux7 k) ▸ l⟩, (m.2 V (q.c.hcAux7 k)).symm⟩
  have o := a 1 (one_mem _) (by rwa [one_smul])
  have c := q.hFirstCoord2 (B := B) k (fun t u => ((h t).1 u).1) (o.imp fun _ => And.left)
  refine ⟨(q.haAux7 c).2, subset_gamma_orbit (by rintro _ ⟨t, m, rfl⟩; exact ((h t).1 m).2), fun Y s b d => ?_⟩
  obtain ⟨μ, m', e'⟩ := q.selectionMatrix s (q.c.hcAux7 c) d
  refine e'.trans ((q.preserves_pairing_of_additivity (q.t μ m') (q.c.hcAux7 c) (subset_smul_set_iff.2 (subset_sInter ?_))).trans
    ((sInter_subset_of_mem o).trans_eq (one_smul _ _)))
  rintro _ ⟨u, z, rfl⟩
  rw [← subset_smul_set_iff, ← mul_smul]
  exact sInter_subset_of_mem (a _ (mul_mem (q.t μ m') (q.t u ((h u).1 z).1))
    (((e'.trans (smul_set_mono (sInter_subset_of_mem ⟨u, z, rfl⟩))).trans_eq (mul_smul _ _ _).symm) b))
end PureShimuraBounds2.B.LayeredIndex.DescentData

namespace PureShimuraBounds2.F
open PureShimura2 PureShimura2.HasLocalProductExpansion Matrix MvPolynomial PureShimuraBounds2.B.LayeredIndex Pointwise
open GrowthBounds (IsCutOutByHomogeneousEquations CoordDual)
def CountingYieldsCurveTransfer : Prop := ForAllThetaBases fun D M κ' _ θ' => ∀ (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) 𝒯 k 𝔉 c, D.Base 3 θ 𝒯 → (∀ i, D.IsAutomorphicForm M k (θ' · i)) →
  countingYieldsCurve D θ 𝔉 c → countingYieldsCurve D θ' 𝔉 fun δ e => 2 ^ M ^ D.n ^ 2 * c ((M ^ D.n ^ 2) ^ 2 * (k * (δ + Fintype.card κ'))) e
variable (lv : PureShimura2.F.CanonicalHeights2) {D : Datum2} {M δ : ℕ} {κ : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {V : Set (Vec2 D.n ℝ)}
include lv
theorem index (M0 : 0 < M) : Index2 D.L D.y₀ (D.level2 M) (M ^ D.n ^ 2) := by
  classical
  have : NeZero M := ⟨M0.ne'⟩
  choose! t t1 t2 using fun (a : Fin D.n → Fin D.n → ZMod M) (h : ∃ γ, γ ∈ D.level2 1 ∧ ∀ i j, (γ.1 i j : ZMod M) = a i j) => h
  refine ⟨fun _ u => isAut_unipotent_real lv u, Finset.univ.image t, Finset.card_image_le.trans (by simp [sq, pow_mul]), fun γ u => ?_⟩
  obtain ⟨a, e⟩ : ∃ a : Fin D.n → Fin D.n → ZMod M, ∀ i j, (γ.1 i j : ZMod M) = a i j := ⟨_, fun _ _ => rfl⟩
  refine ⟨t a, Finset.mem_image_of_mem t (Finset.mem_univ _), ((lv D M).1 _).2
    ⟨isAut_unipotent_real lv (mul_mem (inv_mem (t1 a ⟨γ, mem_level_one_of_isAut lv u, e⟩)) (mem_level_one_of_isAut lv u)), fun i j => ?_⟩⟩
  rw [show ((t a)⁻¹ * γ).1 - 1 = (t a)⁻¹.1 * (γ.1 - (t a).1) by rw [mul_sub, Units.inv_mul]; rfl, mul_apply]
  exact Finset.dvd_sum fun l _ => Dvd.dvd.mul_left ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1
    ((t2 a ⟨γ, mem_level_one_of_isAut lv u, e⟩ l j).trans (e l j).symm)) _
variable (fr : LocalStructureStatement) (ho : HolomorphicFunctionAxioms)
include fr ho
theorem hDet5 (hOrderAux : AutomorphicClosedSetCriterion) (B : D.Base M θ 𝒯) (h : CutOutInWeight2 D.L D.y₀ (D.level2 M) δ V) : IsCutOutByHomogeneousEquations D.X θ Set.univ δ V := by
  have le : D.level2 M ≤ D.level2 1 := fun _ u => mem_level_one_of_isAut lv (isAut_unipotent_real lv u)
  obtain ⟨d, d0, hxBound3, up, -⟩ := termModel.hAuxHeight lv fr ho le
  obtain ⟨k, hTraceCongr, hKSpec⟩ := B.full
  obtain ⟨T, t, rfl⟩ := h
  have : ∀ f ∈ T, ∃ P, CoordDual Set.univ δ P ∧ ∀ y F, IsAdaptedFrame2 D.L D.y₀ y F → (f F = 0 ↔ eval (θ y) P = 0) := fun f u => by
    obtain ⟨j, l, a⟩ := t f u
    obtain ⟨φ, b, e⟩ := up f j a
    obtain ⟨P, p, c⟩ := (hKSpec j (φ ^ k)).1 ⟨(hFinMod D).pow_mem ((hOrderAux D _ le).1 ⟨j, b⟩) k, pow_automorphy b.2.1 k⟩
    refine ⟨P, ⟨⟨j, l, p⟩, fun _ => trivial⟩, fun y F w => ?_⟩
    rw [← c y w.1, Pi.pow_apply, pow_eq_zero_iff hTraceCongr.ne', ← e y F w, mul_eq_zero, or_iff_left (pow_ne_zero _ (d0 y F w))]
  choose! P p1 p2 using this
  refine ⟨P '' T, Set.forall_mem_image.2 p1, Set.ext fun y => and_congr_right fun u => ?_⟩
  rw [Set.forall_mem_image]
  exact ⟨fun h f v => (hxBound3 y u).elim fun F w => (p2 f v y F w).1 (h f v F w), fun h f v F w => (p2 f v y F w).2 (h v)⟩
theorem eq_of_comp_equiv_symm_eq (ch : PeriodCoordinateTopology) (nu : NumericalBounds) (M0 : 0 < M) (B : D.Base M θ 𝒯) {k : ℕ} (w : ∀ i, D.IsAutomorphicForm M k (θ · i))
    (h : IsCutOutByHomogeneousEquations D.X θ Set.univ δ V) : CutOutInWeight2 D.L D.y₀ (D.level2 M) (k * (δ + Fintype.card κ)) V := by
  obtain ⟨d, d0, hxBound3, -, hDegreeSpec⟩ := termModel.hAuxHeight lv fr ho (Γ := D.level2 M) fun _ u => mem_level_one_of_isAut lv (isAut_unipotent_real lv u)
  obtain ⟨𝒢, g, rfl⟩ := h
  have : ∀ p : 𝒢 × 𝒯, ∃ f, (∃ j ≤ k * (δ + Fintype.card κ), IsForm2 D.L D.y₀ (D.level2 M) j f) ∧ ∀ y F, IsAdaptedFrame2 D.L D.y₀ y F →
      (f F = 0 ↔ (∏ i ∈ p.2.1, θ y i) * eval (θ y) p.1.1 = 0) := fun ⟨⟨P, u⟩, T, v⟩ => by
    obtain ⟨⟨j, l, p⟩, -⟩ := g P u
    have la : AutomorphyHypothesis D (D.level2 M) (k * (j + T.card)) fun y => (∏ i ∈ T, θ y i) * eval (θ y) P := fun γ a y b => by
      have : θ (act2 γ y) = D.idx5 (EntrywiseAnalyticAt.domainActionMatrix D γ) y ^ k • θ y := funext fun i => (w i).2 γ a y b
      simp only [this, MixedShimura2.toFiltration_smul2 p, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const]; ring
    obtain ⟨f, a, b⟩ := hDegreeSpec _ _ ((hFinMod D).mul_mem (prod_mem_subring fun i _ => B.holomorphic i) (eval_poly_mem_holomorphic_growth B.holomorphic P)).1 la
      (termModel.cusp_of_orders_11223 lv ch nu M0 B v (eval_poly_mem_holomorphic_growth B.holomorphic P).2 la fun _ => rfl)
    exact ⟨f, ⟨_, Nat.mul_le_mul_left k (Nat.add_le_add l T.card_le_univ), a⟩, fun y F x => by
      rw [b y F x, div_eq_zero_iff, or_iff_left (pow_ne_zero _ (d0 y F x))]; rfl⟩
  choose f f1 f2 using this
  refine ⟨Set.range f, Set.forall_mem_range.2 f1, Set.ext fun y => and_congr_right fun u => ?_⟩
  rw [Set.forall_mem_range]
  obtain ⟨T, t, n⟩ := B.model.ratIndicator y u
  obtain ⟨F, x⟩ := hxBound3 y u
  exact ⟨fun h p F x => (f2 p y F x).2 (mul_eq_zero_of_right _ (h _ p.1.2)),
    fun h P v => (mul_eq_zero.1 ((f2 (⟨P, v⟩, ⟨T, t⟩) y F x).1 (h _ F x))).resolve_left n⟩
theorem counting_transfer_of_inputs (k2 : Siegel2.F.OperatorAnticommutators) (algRoot : CharacterizationStatement) (ch : PeriodCoordinateTopology) (nu : NumericalBounds) (hOrderAux : AutomorphicClosedSetCriterion) (coordForm : AnalyticFrameCoordinates) (exists_bezout_on_zero_locus : PureShimuraBounds2.B.HasBoundedEqualityExpansion) (hProd5 : PureShimuraBounds2.B.CutOutOrbitTransfer) : CountingYieldsCurveTransfer := by
  intro D M κ' _ θ' hTheta M0 hM0Spec B' κ _ θ 𝒯 k 𝔉 c B w h δ e V e0 v X S u hXSub hS lt
  classical
  have le : D.level2 M ≤ D.level2 1 := fun _ u => mem_level_one_of_isAut lv (isAut_unipotent_real lv u)
  obtain ⟨T, t, q⟩ := exists_descent_data_of_normal_subgroup lv coordForm exists_bezout_on_zero_locus hProd5 (index lv M0) (index lv three_pos) (fun γ g => ((lv D 3).1 γ).2 ⟨isAut_unipotent_real lv g, fun i j =>
    (Int.natCast_dvd_natCast.2 hM0Spec).trans ((((lv D M).1 γ).1 g).2 i j)⟩) (norm2 lv)
  rw [show Closed2 D.L D.y₀ (D.level2 M) = Siegel2.F.Closed2 D.X (Siegel2.F.coordForm θ') from funext fun W => propext
    ((coordForm D _ le W).trans (((hOrderAux D _ le).2.1 W).trans (algRoot D M _ _ _ M0 hM0Spec B' W).symm))] at q
  let := arithmeticMulAction D.n
  have hPartition := eq_of_comp_equiv_symm_eq lv fr ho ch nu M0 B' w v
  obtain ⟨A, -, a⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to (s := S) (t := T.powerset)
    (f := fun p => T.filter (p ∈ · • V)) (b := c ((M ^ D.n ^ 2) ^ 2 * (k * (δ + Fintype.card κ'))) e * X ^ (1 / (e : ℝ)))
    (fun _ _ => Finset.mem_powerset.2 (Finset.filter_subset _ _)) (lt_of_le_of_lt (by
      rw [Finset.card_powerset, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.pow_le_pow_right two_pos t)) (by positivity)) lt)
  have pt := fun p (m : p ∈ S.filter fun p => T.filter (p ∈ · • V) = A) => q.point2 (B := A) hPartition (hS p (Finset.mem_filter.1 m).1).1
    (fun t => (Finset.mem_filter.1 m).2 ▸ Finset.mem_filter) rfl
  obtain ⟨p₀, m₀⟩ := Finset.card_pos.1 (Nat.cast_pos.1 (lt_of_le_of_lt (by positivity) a))
  obtain ⟨p, m, p', m', y, z, hOneLeY, y2, rfl, hCubeAux, hDeltaFourthVal, hAuxiliary⟩ := h _ e _ e0 (hDet5 lv fr ho hOrderAux B (pt p₀ m₀).1) X _ u hXSub
    (fun p m => ⟨(pt p m).2.1, (hS p (Finset.mem_filter.1 m).1).2⟩) a
  obtain ⟨W, hWidthBound, hTwoMulDistLe, hTernaryWeights⟩ := PureShimura2.negStep.M.hull2 k2 B' hOneLeY
  exact ⟨_, (Finset.mem_filter.1 m).1, p', (Finset.mem_filter.1 m').1, y, z, hOneLeY, y2, rfl, hCubeAux, hDeltaFourthVal, fun s o =>
    ⟨(pt _ m).2.2 W hWidthBound (hTwoMulDistLe 0 (Metric.mem_ball_self one_pos)) (hTernaryWeights _ (q.permutationTags (q.c'.hcAux7 (pt _ m).1)) fun s o => (hAuxiliary s o).1) (hTwoMulDistLe s o), (hAuxiliary s o).2⟩⟩

end PureShimuraBounds2.F
