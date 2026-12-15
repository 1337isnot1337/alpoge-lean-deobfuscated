/- Reading edition
Refines global chart lifting so the resulting model keeps a bounded reindexing of
generators, then combines the listed inputs to derive the bounded chart statement.
-/

import P.PureShimura.R.ResidueFieldsAndGlobalChartLifting
import P.SpecialPoints.E.EffectiveChartAndFrameStatements
set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie.HeightBoundStatement3
open Matrix MvPolynomial NumberField PureShimura2.normProduct Subring CompatibleTransport Filter Topology IsLocalRing
open matrixSubring2 (EquivariantBasisChanges isChartPlace natSmulCancels UniformResiduesBelowDepth)
open PureShimuraBounds2.C (BoundedRepresentation BoundedGeneratingFamily SubmoduleReindexing RankPresentation boundedChartFamilyExistence)
variable {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} {W : CompatibleTransport D C s K} {j : Fin W.n} {l N : ℕ} {H : Transfer4.WeightedLieData s.N l} (A : W.FieldOfDefinition H N)
include A
theorem exists_global_chart_bounded_reindexing (shiftDerivation : existsWeightZeroQuotient) (etale_coordinate_ring_properties : EtaleCoordinateProperties) (imp : AnalyticEtaleLifting) (pt : MixedArithmeticStatement) (conn : matrixSubring2.FrameChartExistence) {R : Type} [CommRing R] [IsDomain R] {φ : W.S j →+* R} {g}
    (e : φ.Etale) (i : EquivariantBasisChanges (W.P j) W.𝒬 φ g) (q : Ideal R) (k : q.IsPrime) {R₀ n : ℕ} {υ : Fin n → R} {ζ : 𝓞 K} (hOneLeZ2 : BoundedRepresentation R₀ ζ)
    (dvd_of_hat_eq_zero : ∀ b, ((W.P j).t b).1 ∈ Set.range (W.f (W.i j))) {ρ : Option (Fin (C.r 3)) → W.S j}
    (hIndexEq19 : ∀ i, (ρ i).1 = i.elim (W.κ ζ) (W.f (W.i j))) (hIntPoly : BoundedGeneratingFamily R₀ υ) (hReindexMem : ∀ i, SubmoduleReindexing R₀ υ (φ (ρ i)))
    (hBasisDual2 : ∀ b d a, (∀ k, d (φ ((W.P j).t k)) = if b = k then 1 else 0) → natSmulCancels (W.P j) φ g d a →
      (∀ i, SubmoduleReindexing R₀ υ (d (υ i))) ∧ ∀ i, SubmoduleReindexing R₀ υ (a i)) :
    ∃ (a : GlobalChartModel C s K N) (φ' : _) (g' : _), (W.IsEtaleChartWitness a j φ' g' ∧ RankPresentation R₀ a) ∧ ∃ q' : Ideal a.R, q'.IsPrime ∧ q'.comap φ' = q.comap φ := by
  obtain ⟨e0, ok, un, -, e1⟩ := A.intervalProjection2 j
  have hImageCond := ((etale_coordinate_ring_properties _ _ _ e0).2.2.2.1 R φ).1.2 e
  obtain ⟨⟨d, du⟩, d1⟩ := shiftDerivation _ _ _ hImageCond
  obtain ⟨c1, c2, hConnSpec⟩ := conn s _ R _ φ ok (uniformResidues_map un φ) g i.1
  choose a ha using fun b => (c1 (d b) (((shiftDerivation _ _ _ e0).2 _ fun i j => (ok.dt i j).1).2 R φ
    ((d b).toLinearMap.toAddMonoidHom.comp φ.toAddMonoidHom) fun x y => (congrArg (d b) (map_mul φ x y)).trans
      (((d b).leibniz _ _).trans (congrArg _ (mul_comm _ _))))).exists
  have p1 := (pt D C s K W l H N A j).2.1
  have e2 := RingHom.Etale.stableUnderComposition _ _ (e1 (W.κ.codRestrict _ A.integer_mem_baseChart) fun _ => rfl) e
  rw [comp_eval₂Hom] at e2
  refine ⟨{
    R := R, dom := inferInstance, o := φ.comp (W.κ.codRestrict _ A.integer_mem_baseChart), t := φ ∘ (W.P j).t, d := d, dt := du, A := a
    un := map_natCast φ N ▸ (IsUnit.of_mul_eq_one (a := (N : W.S j)) ⟨_, (A.S_le_iff.1 le_rfl).2.1⟩
      (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')))).map φ
    intervalProjection2 := e2
    hgIntegrable := fun b b' => congrFun (c2 _ _ _ _ (ha b) (ha b') ((d1 d du).1 b b'))
    hsCompat := hConnSpec d a ha (by rw [show (of fun i k => d i (φ ((W.P j).t k))) = 1 from Matrix.ext du, det_one]; exact isUnit_one)
    i := W.i j, f := fun l => φ ⟨_, A.ratio_mem_baseChart l⟩, eta := etaOfScale A etale_coordinate_ring_properties e rfl
    On2 := fun x y E => W.CoordinateFamily y (x.comp φ) ∧ E = g.map x * W.E j y
    ratIndicator := (A.exists_monomial_divisor j).imp fun T u => ⟨u.1, fun l m => (u.2 l (.inr m)).elim fun P q => (IsUnit.of_mul_eq_one
      (⟨_, eval_mem_of_coeffs_mem A.integer_mem_baseChart A.ratio_mem_baseChart P⟩ * ⟨_, (A.S_le_iff.1 le_rfl).2.2⟩) (Subtype.ext ((mul_assoc _ _ _).symm.trans ((congrArg (· * (W.h (W.i j) j 1)⁻¹)
        (show W.f (W.i j) l * eval₂ W.κ (W.f (W.i j)) P = W.h (W.i j) j 1 by rw [CompatibleTransport.h, q, eval₂_mul, eval₂_X] <;> rfl)).trans
        (mul_inv_cancel₀ (A.gen j).2.1))))).map φ⟩
    all := fun x => ⟨fun ⟨y, _, u, _⟩ c => (p1 _).1.1 ⟨y, u⟩ ⟨_, A.integer_mem_baseChart c⟩ c rfl, fun u =>
      ((p1 (x.comp φ)).1.2 fun b c k => (Subtype.ext k : b = ⟨_, A.integer_mem_baseChart c⟩) ▸ u c).imp fun _ k => ⟨_, k, rfl⟩⟩
    fr := ?_
    analyticOnNhd_of_differentiableOn := ?_ }, φ, g, ⟨⟨⟨e, i⟩, fun b => ⟨rfl, ha b⟩, fun _ _ _ => Iff.rfl⟩, n, υ, ζ, hIntPoly, hOneLeZ2,
      (congrArg (fun r => SubmoduleReindexing R₀ υ (φ r)) (Subtype.ext (hIndexEq19 none))).mp (hReindexMem none),
      fun l => (congrArg (fun r => SubmoduleReindexing R₀ υ (φ r)) (Subtype.ext (hIndexEq19 (some l)))).mp (hReindexMem (some l)),
      fun b => ⟨(dvd_of_hat_eq_zero b).imp fun _ h => congrArg φ (Subtype.ext h), hBasisDual2 b _ _ (du b) (ha b)⟩⟩, q, k, rfl⟩
  · rintro x y _ ⟨u, rfl⟩
    obtain ⟨-, f1, f2⟩ := A.fr j y _ u
    have t := A.theta_zero_ne_zero u.mem_hom_iff_intertwines u.le
    refine ⟨u.mem_hom_iff_intertwines, (f1 _ (equivariantBasisChanges_map i x)).1, fun l => (eq_div_iff t).1 ((u ⟨_, A.ratio_mem_baseChart l⟩).model_hom_ext_of_projection (A.hasValue_ratio_theta u.mem_hom_iff_intertwines t l)), fun y' E' => ⟨?_, ?_⟩⟩
    · rintro ⟨u', rfl⟩
      obtain ⟨γ, m, rfl⟩ := ((p1 _).2 y y' u).1 u'
      exact ⟨γ, m, rfl, by rw [Matrix.mul_assoc, f2 γ m]⟩
    rintro ⟨γ, m, rfl, k⟩
    refine ⟨((p1 _).2 y _ u).2 ⟨γ, m, rfl⟩, ?_⟩
    have := congrArg (· * γ⁻¹.1.map (Int.cast : ℤ → ℂ)) k
    simpa only [← f2 γ m, Matrix.mul_assoc, show γ.1.map (Int.cast : ℤ → ℂ) * γ⁻¹.1.map Int.cast = 1 from (L.cast_integral_matrix_inv_products γ).1,
      Matrix.mul_one] using this
  rintro x _ _ w ⟨u, rfl⟩ r rfl
  obtain ⟨ξ, rfl, h⟩ := analyticOnNhd_of_differentiableOn A shiftDerivation imp e hImageCond du ha u r
  exact ⟨ξ, fun z => g.map (ξ z) * W.E j (w z), rfl, rfl, h.mono fun z h => ⟨⟨h.1, rfl⟩, h.2⟩⟩
omit A

theorem bounded_chart_statement_of_inputs (cast_val_of_dvd : PeriodRepresentationOfChartBounds) (shiftDerivation : existsWeightZeroQuotient) (etale_coordinate_ring_properties : EtaleCoordinateProperties) (imp : AnalyticEtaleLifting) (hElim2 : HenselianLifting) (pt : MixedArithmeticStatement) (reg : GramDeterminantAndGenerationBounds) (commute_conj_iff : galoisConjugationCompatibility)
    (conn : matrixSubring2.FrameChartExistence) : boundedChartFamilyExistence := fun D C s K W l H N A R₀ ⟨_, ζ, hOneLeZ2, z⟩ G => by
  have k : ∀ j (𝔪 : MaximalSpectrum (W.S j)), ∃ (a : GlobalChartModel C s K N) (φ : _) (g : _), (W.IsEtaleChartWitness a j φ g ∧ RankPresentation R₀ a) ∧
      ∃ q : Ideal a.R, q.IsPrime ∧ q.comap φ = 𝔪.asIdeal := fun j 𝔪 => by
    obtain ⟨dvd_of_hat_eq_zero, ρ, hIndexEq19, sl⟩ := z j
    obtain ⟨U, _, _, ι, g, n, υ, q, -, a, b, c, e, hIntPoly, hReindexMem, hBasisDual2⟩ := sl 𝔪.asIdeal 𝔪.isMaximal
      (by rw [Nat.cast_one]; exact (Ideal.ne_top_iff_one _).1 𝔪.isMaximal.ne_top)
    exact e ▸ exists_global_chart_bounded_reindexing A shiftDerivation etale_coordinate_ring_properties imp pt conn a b q c hOneLeZ2 dvd_of_hat_eq_zero hIndexEq19 hIntPoly hReindexMem hBasisDual2
  choose a φ g h1 h2 using k
  choose E hE using fun j => (cast_val_of_dvd _ _ (fun 𝔪 => (a j 𝔪).R) (φ j) fun 𝔪 => (h1 j 𝔪).1.intervalProjection2.1).2 ⊥ fun 𝔪 m _ => ⟨⟨𝔪, m⟩, h2 j _⟩
  obtain ⟨𝒢, pr, ok⟩ : ∃ 𝒢, (∀ g ∈ 𝒢, RankPresentation R₀ g) ∧ W.isFiniteChartCover N 𝒢 := ⟨⋃ j, a j '' E j, fun _ m =>
    (Set.mem_iUnion.1 m).elim fun j ⟨𝔪, _, e⟩ => e ▸ (h1 j 𝔪).2, Set.finite_iUnion fun j => (E j).finite_toSet.image _, fun _ m =>
    (Set.mem_iUnion.1 m).imp fun j ⟨𝔪, _, e⟩ => e ▸ ⟨_, _, (h1 j 𝔪).1⟩, fun j k _ _ x => by
      obtain ⟨𝔪, m, y, e⟩ := hE j k x fun _ z => (congrArg x z).trans x.map_zero
      exact ⟨_, Set.mem_iUnion.2 ⟨j, 𝔪, m, rfl⟩, _, _, y, (h1 j 𝔪).1, e⟩⟩
  clear hE E h1 h2 g φ a
  refine ⟨𝒢, ok, ⟨⟨ok.1, A.fin.1, A.fin.2.1⟩, fun y m => ?_, fun p p1 n v y ⟨i, m, t, r, T, hT, u⟩ => ?_,
    fun a ha a' ha' σ d α β x x' y y' E E' F F' u u' c f h m m' hPairCond weight_one hCompat46 hOnLeft hOnRight e => ?_,
    fun p p1 n v d al a ha a' ha' α x x' y E E' c h weight_one hCompat46 r r' e => ?_⟩, pr⟩
  · obtain ⟨i, t⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y m)
    obtain ⟨T, hT, u⟩ := (C.base 3 three_pos dvd_rfl).1.model.ratIndicator y m
    obtain ⟨j, k⟩ := embedInterval ⊤ A (trivial_valuation_eq_one (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')) m t (fun _ => trivial) hT fun l h =>
      trivial_valuation_eq_one (div_ne_zero (Finset.prod_ne_zero_iff.1 u l h) t)
    have := exists_point4 m (show W.S j ≤ W.L y from fun _ u => ((mem_preimageSubring_iff m).1 (k u)).elim fun _ h => h.2.mem_hom_iff_intertwines)
    obtain ⟨a, ha, φ, g, x, b, e⟩ := ok.2.2 j ℂ _
    exact ⟨a, ha, x, _, (b.on _ _ _).2 ⟨e ▸ this, rfl⟩⟩
  · obtain ⟨j, k⟩ := embedInterval v.V A (valuation_natCast_eq_one2 _ p1 n v.lt) m t r hT u
    obtain ⟨ε, q⟩ := exists_evalHom_to_valuation v fun _ u => (mem_preimageSubring_iff m).1 (k u)
    have := residueField_isAlgClosed7 v.V
    obtain ⟨a, ha, φ, g, x, b, e⟩ := ok.2.2 j _ ((residue v.V).comp ε)
    obtain ⟨x, ⟨rfl, -⟩, -⟩ := (hElim2 _ _ φ b.intervalProjection2.1).1 v.V ε x e
    exact ⟨a, ha, flattenMatrix v x, _, (b.on _ _ _).2 ⟨q, rfl⟩, fun r => (x r).2⟩
  all_goals
    obtain ⟨j, φ, g, b⟩ := ok.2.1 a ha
    obtain ⟨j', φ', g', b'⟩ := ok.2.1 a' ha'
    obtain ⟨hLeftCond, rfl⟩ := (b.on _ _ _).1 weight_one
    obtain ⟨hRightCond, rfl⟩ := (b'.on _ _ _).1 hCompat46
  · rw [((b.on _ _ _).1 hOnLeft).2, ((b'.on _ _ _).1 hOnRight).2]
    exact (commute_conj_iff D C s K W l H N A j j' σ d α β y y' u u' f h m m' hPairCond).2.2.2 _ _ c hLeftCond.le hRightCond.le e
  obtain ⟨c₀, q, q'⟩ := (A.hk j j' d α h).2 y hLeftCond.mem_hom_iff_intertwines hLeftCond.le hRightCond.le
  rw [Matrix.mul_assoc, q', ← Matrix.mul_assoc, ← Matrix.mul_assoc] at e
  obtain ⟨g₁, g1⟩ := b.intervalProjection2.2.1.1.exists_right_inv
  rw [← mul_one c, ← map_one x.mapMatrix, ← g1, map_mul, ← mul_assoc, RingHom.mapMatrix_apply, ← matrix_cancel_of_period_rank A hLeftCond.mem_hom_iff_intertwines hLeftCond.le e]
  simp only [Matrix.mul_apply]
  have le : W.S j ⊔ W.pS α (W.S j') ⊔ constantLift W.F v.V.toSubring ≤ W.pullbackSubring2 y v.V.toSubring :=
    sup_le (sup_le (fun z u => (mem_preimageSubring_iff hLeftCond.mem_hom_iff_intertwines).2 ⟨_, r _, hLeftCond ⟨z, u⟩⟩) (by
      rintro _ ⟨z, u, rfl⟩
      exact (mem_preimageSubring_iff hLeftCond.mem_hom_iff_intertwines).2 ⟨_, r' _, (A.pull d α h y hLeftCond.mem_hom_iff_intertwines _ _).2 (hRightCond ⟨z, u⟩)⟩))
      (lift_le2 fun c h => (mem_preimageSubring_iff hLeftCond.mem_hom_iff_intertwines).2 ⟨_, h, A.eval_apply2 hLeftCond.mem_hom_iff_intertwines c⟩)
  exact fun i k => sum_mem fun a _ => mul_mem (sum_mem fun b _ => mul_mem (r' _) ((q b a).int (fun _ u => (mem_preimageSubring_iff hLeftCond.mem_hom_iff_intertwines).1 (le u))
    ((((reg D C s K W l H N A j j').2.2 d α h).2 _ (G p p1 n v d al)).1 b a).2.2)) (r _)
end PureShimura2.extendLie.HeightBoundStatement3
