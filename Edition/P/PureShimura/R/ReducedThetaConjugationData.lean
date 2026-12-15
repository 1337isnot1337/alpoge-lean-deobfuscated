/- Reading edition
Packages coefficientwise residue reductions of a chart expansion and its automorphic
transform with kernel, relation and integrality compatibilities. Then derives the
lower‑or‑periodic dichotomy from auxiliary inputs.
-/

import P.PureShimura.E.EulerDerivationAndAutomorphicVanishing
import P.PureShimura.F.FiniteOrderOverAlgebraicPrimeFields

set_option autoImplicit false
noncomputable section
namespace PureShimura2.keyEstimate
open PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius PureShimura2.ModPFrobenius.P PureShimura2.Lattice3 MvPowerSeries IsLocalRing
open scoped Classical
variable {T : AuxiliaryBounds} {m : T.termModel} {V : ValuationSubring ℂ} {y : T.X} {p : ℕ} {I : LayeredIndex m} {τ : ExponentVector T} {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ}
  {φ : κ →+* κ} {Φ : IsIntegralAutomorph T} {t t' : m.A V ⊤ →+* productCoeff T (residueField5 V)}

variable (m) in
def netParams (w : algebraicValuationSubring V) : m.A V ⊤ := ⟨_, m.algebraMap_mem5 (c := w.1) w.2⟩
theorem pieceRange {Ω : Type} [CommRing Ω] [Algebra (residueField5 V) Ω] (β : m.A V ⊤ →+* Ω) (h : ∀ w, β (netParams m w) = algebraMap _ Ω (residue _ w)) (c : Ω) :
    c ∈ Algebra.adjoin (residueField5 V) (.range fun i => β (intCastMatrixHom m V i)) ↔ ∃ a, β a = c := by
  refine ⟨fun q => Algebra.adjoin_le (S := ⟨β.range.toSubsemiring, fun r => (residue_surjective r).elim fun w e =>
    ⟨_, (h w).trans (congrArg _ e)⟩⟩) (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩) q, ?_⟩
  rintro ⟨a, rfl⟩
  obtain ⟨b, q, e⟩ := m.aLeM (S := ((Algebra.adjoin (residueField5 V) (.range fun i => β (intCastMatrixHom m V i))).toSubring.comap β).map (m.A V ⊤).subtype)
    (fun c o => ⟨netParams m ⟨c, o⟩, show β _ ∈ Algebra.adjoin _ _ from (h _).symm ▸ Subalgebra.algebraMap_mem _ _, rfl⟩)
    (fun i => ⟨intCastMatrixHom m V i, Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩) a.2
  exact (Subtype.ext e : b = a) ▸ q
variable (τ r φ Φ t t') in
structure Reduction18 : Prop where
  co : ∀ a μ, coeff μ (t a) = reduce2 V (coeff μ (τ a.1)) ∧ coeff μ (t' a) = reduce2 V (coeff μ (τ (Φ a.1)))
  mem_family : ∀ a : m.A V ⊤, τ a.1 ∈ integralSeries V _ ∧ τ (Φ a.1) ∈ integralSeries V _
  ker : ∀ a, r a = 0 ↔ t a = 0
  rel : ∀ a b c d, φ (r a) * r b = φ (r c) * r d ↔ t' a * t b = t' c * t d
  int : ∀ a, IsIntegral (m.A V ⊤) (Φ.symm a.1) → (φ.comp r).IsIntegralElem (r a)
theorem evalRight (hInjective28 : GoodPointStatement) (exists_theta_specialSet : expansion_coeff_algebraic_and_equivariant) (G : TaggedIndex m V p) (R : LevelFunction r) (c : IsGoodPoint4 m V y I τ) (q : m.CoordinatesIn AlgNumbers y) (k : IsCongruenceCompatible Φ r r φ τ) :
    ∃ t t', Reduction18 τ r φ Φ t t' := by
  have i := (hInjective28 T m V p G y).2 I τ c
  let o := ((τ : T.R →+* productCoeff T ℂ).comp (m.A V ⊤).subtype).codRestrict (integralSeries V _) fun a => mem_family exists_theta_specialSet G c q (i a).1
  let ψ : T.R →+* productCoeff T ℂ := (τ : T.R →+* productCoeff T ℂ).comp (Φ : T.R →+* T.R)
  let o' := (ψ.comp (m.A V ⊤).subtype).codRestrict (integralSeries V _) fun a => mem_family exists_theta_specialSet G c q (k a).1
  have z : ∀ a, r a = 0 ↔ project2 (o a) = 0 := fun a => (R.1 a).trans ((i a).2.symm.trans (series_eq_zero_iff (o a)).symm)
  have j := IsFractionRing.injective (productCoeff T (residueField5 V)) (FractionRing (productCoeff T (residueField5 V)))
  generalize algebraMap (productCoeff T (residueField5 V)) (FractionRing (productCoeff T (residueField5 V))) = ι at j
  obtain ⟨θ, e⟩ := copyIndex r R.2 (ι.comp (project2.comp o)) fun a => (z a).trans (map_eq_zero_iff ι j).symm
  have e' : ∀ a, θ (φ (r a)) = ι.comp (project2.comp o') a := fun a => (rescaleUnit R (φ (r a))).elim fun b ⟨d, n, u⟩ =>
    mul_right_cancel₀ ((map_ne_zero θ).2 n) (by
      have := (series_eq_zero_iff (o' a * o d - o b)).2 (show Condition V (τ (Φ a.1) * τ d.1 - τ b.1) by
        simpa only [map_sub, map_mul] using (k a).2 b d u)
      rw [map_sub, map_mul, sub_eq_zero] at this
      rw [← map_mul, u, e, e]
      exact (congrArg ι this.symm).trans (map_mul ι _ _))
  refine ⟨project2.comp o, project2.comp o', fun a μ => ⟨coeff_reduceSeries _ μ, coeff_reduceSeries _ μ⟩, fun a => ⟨(o a).2, (o' a).2⟩, z, fun a b c d => by
    rw [← θ.injective.eq_iff, ← j.eq_iff, map_mul, map_mul, map_mul, map_mul, e, e, e', e']; rfl,
    fun a ⟨P, u, v⟩ => ⟨P, u, θ.injective ?_⟩⟩
  rw [Polynomial.hom_eval₂, e, show θ.comp (φ.comp r) = (ι.comp project2).comp o' from RingHom.ext e', map_zero]
  refine (Polynomial.hom_eval₂ P o' (ι.comp project2) (o a)).symm.trans ((congrArg _ (Subtype.ext ((Polynomial.hom_eval₂ P o' (integralSeries V _).subtype
    (o a)).trans ?_))).trans (map_zero _))
  have := (Polynomial.hom_eval₂ P _ ψ _).symm.trans ((congrArg ψ v).trans (map_zero ψ))
  rwa [show ψ (Φ.symm a.1) = τ a.1 from congrArg τ (Φ.apply_symm_apply _)] at this
theorem Reduction18.reduce_eq (h : Reduction18 τ r φ Φ t t') {a : m.A V ⊤} {H} (e : τ a.1 = map (valuationEmbedding V) H) : t a = map (residue _) H :=
  MvPowerSeries.ext fun μ => (h.co a μ).1.trans ((congrArg (reduce2 V <| coeff μ ·) e).trans (reduce_embed_eq_residue _))
theorem Reduction18.degreeBlock (h : Reduction18 τ r φ Φ t t') (w : algebraicValuationSubring V) : t (netParams m w) = C (residue _ w) :=
  (h.reduce_eq (H := C w) ((τ.commutes w.1).trans (map_C (valuationEmbedding V) w).symm)).trans (map_C _ _)
theorem Reduction18.selectCoordinateBlock (h : Reduction18 τ r φ Φ t t') (c : IsGoodPoint4 m V y I τ) (q : m.CoordinatesIn AlgNumbers y) (b) : ∃ a, t (intCastMatrixHom m V (I b)) = C a + X b :=
  (ev_mem_embed_range q (c.1.1 (I b))).elim fun w e => ⟨_, (h.reduce_eq (H := C w + X b) ((c.2.2.2 b).trans (by rw [map_add, map_C, map_X, e]))).trans
    (by rw [map_add, map_C, map_X])⟩
theorem Reduction18.shiftDerivation (h : Reduction18 τ r φ Φ t t') (G : TaggedIndex m V p) (c : IsGoodPoint4 m V y I τ) (q : m.CoordinatesIn AlgNumbers y) (δ : m.A V ⊤ →+ residueField5 V)
    (l : ∀ f g, δ (f * g) = constantCoeff (t f) * δ g + constantCoeff (t g) * δ f) (z : ∀ w, δ (netParams m w) = 0) (f : m.A V ⊤) :
    δ f = ∑ b, δ (intCastMatrixHom m V (I b)) * coeff (.single b 1) (t f) := by
  obtain ⟨d, e, u⟩ := c.2.1
  let _ := Module.compHom (residueField5 V) (constantCoeff.comp t)
  obtain ⟨N, s⟩ := (parameterCoord T m V p G d e I (residueField5 V)).2 (.mk' (fun f => δ f - ∑ b, δ (intCastMatrixHom m V (I b)) * coeff (.single b 1) (t f)) fun f g => by
      simp only [map_add, mul_add, Finset.sum_add_distrib]; ring) (fun f g => by
      change _ = constantCoeff (t f) * _ + constantCoeff (t g) * _
      simp only [AddMonoidHom.mk'_apply, l, map_mul, pre_finiteness_statement_holds, mul_add, Finset.sum_add_distrib, mul_left_comm _ (constantCoeff _), ← Finset.mul_sum]
      ring) (by
      rintro ⟨_, k⟩ (⟨w, ⟨o, -⟩, rfl⟩ | ⟨b, rfl⟩)
      · change δ (netParams m ⟨w, o⟩) - ∑ b, _ * coeff _ (t (netParams m ⟨w, o⟩)) = 0
        simp [z, h.degreeBlock, coeff_C]
      · change δ (intCastMatrixHom m V (I b)) - ∑ b', _ * coeff _ (t (intCastMatrixHom m V (I b))) = 0
        obtain ⟨a, o⟩ := h.selectCoordinateBlock c q b
        simp only [o, finiteness_statement_holds]
        simp) f ⟨_, monomial_mem3 G d I⟩ rfl
  refine sub_eq_zero.1 ((mul_eq_zero.1 (show constantCoeff (t (_ ^ N)) * (_ - _) = 0 from s)).resolve_left ?_)
  rw [map_pow, map_pow]
  exact pow_ne_zero N fun o => u.not_lt (c.2.2.1 _ ▸ (reduce_eq_zero_iff5 (mem_integralSeries_iff.1 (h.mem_family _).1 0)).1 ((h.co _ 0).1.symm.trans o))
theorem Reduction18.reg2 (h : Reduction18 τ r φ Φ t t') (G : TaggedIndex m V p) (R : LevelFunction r) (c : IsGoodPoint4 m V y I τ) (q : m.CoordinatesIn AlgNumbers y) (a : m.A V ⊤) :
    ∃ e d, constantCoeff (t e) ≠ 0 ∧ t' a * t e = t' 1 * t d := by
  have g := pieceRange t h.degreeBlock
  have := Algebra.FiniteType.adjoin_of_finite (R := residueField5 V) (Set.finite_range fun i => t (intCastMatrixHom m V i))
  have := Algebra.FiniteType.isNoetherianRing (residueField5 V) (Algebra.adjoin (residueField5 V) (.range fun i => t (intCastMatrixHom m V i)))
  obtain ⟨b, d, n, u⟩ := rescaleUnit R (φ (r a))
  obtain ⟨e, e1, e2, hESpec⟩ := exists_unit_multiplier_of_derivations_vanish (F := t' a) _ (fun b => (h.selectCoordinateBlock c q b).elim fun s o => eq_sub_of_add_eq' o.symm ▸
    sub_mem ((g _).2 ⟨_, rfl⟩) (Subalgebra.algebraMap_mem _ s)) (fun μ l z f o => by
      obtain ⟨f, rfl⟩ := (g f).1 o
      have k : ∀ s, μ (C s) = 0 := fun s => by
        rw [← mul_one (C s), ← smul_eq_C_mul, map_smul, show μ 1 = 0 by simpa using l 1 (one_mem _) 1 (one_mem _), smul_zero]
      exact (h.shiftDerivation G c q (μ.toAddMonoidHom.comp t) (fun f f' => (congrArg μ (map_mul t f f')).trans (l _ ((g _).2 ⟨_, rfl⟩) _ ((g _).2 ⟨_, rfl⟩)))
        (fun w => (congrArg μ (h.degreeBlock w)).trans (k _)) f).trans (Finset.sum_eq_zero fun b _ => mul_eq_zero_of_left ((h.selectCoordinateBlock c q b).elim
          fun s o => (congrArg μ o).trans (by rw [map_add, k, z, add_zero])) _)) ((g _).2 ⟨d, rfl⟩) (mt (h.ker d).2 n)
    ((g _).2 ⟨b, by simpa [mul_comm] using ((h.rel a d 1 b).1 (by simpa using u)).symm⟩)
  obtain ⟨e, rfl⟩ := (g _).1 e1
  obtain ⟨d, o⟩ := (g _).1 hESpec
  exact ⟨e, d, e2, by rw [map_one, one_mul, o, mul_comm]⟩

theorem lower_or_periodic_of_auxiliary (hInjective28 : GoodPointStatement) (exists_theta_specialSet : expansion_coeff_algebraic_and_equivariant) (intervalProjection2 : integral_expansion_and_rigid_ring_maps) (eg : exists_etale_subgroup_with_invariants) (hProjFiltration : lower_of_linear_coeff_vanishing) (nm : ModPFrobenius.GaloisEquivThetaRatios) : LowerOrPeriodicOrbit := by
  intro T m m' V p κ κ' _ _ r r' G G' R R' x s δ Φ φ Δ hPhiCondition hMapCondition hDeltaCondition le hbMem
  refine or_iff_not_imp_left.2 fun nd => ?_
  have pt := hPhiCondition.fix.1
  obtain ⟨I, τ, c⟩ := (hInjective28 T m V p G x).1 pt
  obtain ⟨j, f, f1, f2, hTauImageCondition, hVanishesToOrder, hFConclusion⟩ : ∃ j, ∃ f ∈ m.B V ⊥, T.extendedDegree j f ∧ (∀ y I τ, IsGoodPoint4 m V y I τ → rescaleRange V (τ f)) ∧ VanishesAtPoint V Δ x f ∧
      ¬ ∀ b, V.valuation (coeff (.single b 1) (τ f)) < 1 :=
    by_contra fun n => nd (hProjFiltration T m V p G Δ x I τ hDeltaCondition c fun j f a b d e => by_contra fun o => n ⟨j, f, a, b, d, e, o⟩)
  obtain ⟨i, ja⟩ := valuation_lt_one_of_chart G hPhiCondition c f2 (hTauImageCondition _ _ _ c) (by simpa using hVanishesToOrder 1 (one_mem _) 1 (map_one _)) hFConclusion
  have pf := hPhiCondition.pf i
  have fx := (hPhiCondition.fix.2 i).1
  have hbMem := hbMem i
  refine ⟨i, ?_⟩
  generalize δ i = g, s i = s, Φ i = Φ, φ i = φ at pf fx hbMem ja ⊢
  have := Fact.mk G.1
  obtain ⟨_, _, _, -, hGSpec⟩ := G.2
  obtain ⟨_, _⟩ := residueField_algebraic_over_zmod hGSpec.exists_poly_derivation_extends.1
  have := charP_of_injective_algebraMap (algebraMap (ZMod p) (residueField5 V)).injective p
  let un : (algebraicValuationSubring V)ˣ →* ℂˣ := Units.map (valuationEmbedding V)
  have hUnitValuationOne : ∀ t, V.valuation (un t).1 = 1 := fun t => ((V.valuation_le_one_iff _).2 t.1.2).eq_of_not_lt
    (mt (residue_eq_zero_iff10 t.1).2 (t.isUnit.map (residue _)).ne_zero)
  have hEvalUnitSmul : ∀ t y i, T.ev (un t • y) (m.z i) = valuationEmbedding V t.1 * T.ev y (m.z i) := fun t y i => (m.hOneLeZ2 i _ y).trans (congrArg (· * _) (pow_one _))
  have P : ∀ t, ∀ η ∈ Δ, m.CoordinateFamily V (un t • η • x) ∧ m.CoordinatesIn AlgNumbers (un t • η • x) := fun t η a =>
    ⟨smul7 (hUnitValuationOne t) (((hDeltaCondition η a).1.2 x).2 pt), fun i => (hEvalUnitSmul t _ i).symm ▸ mul_mem t.1.1.2 (smul8 hMapCondition η i)⟩
  have gy : ∀ t η, s • g • un t • η • x = un t • (g * η * g⁻¹) • x := fun t η => by rw [T.stabilizer_proj_eq_of_cond_indep, smul_comm, conj_pointToModel fx]
  choose E hE using fun t η a => limitForm ((T.ev (un t • η • x) : T.R →+* ℂ).comp (integralClosure (m.A V ⊤) T.R).val.toRingHom)
    fun f => ev_mem_embed_range (P t η a).2 (m.mem_of_isIntegral _ V (m.ev_mem_of_coords_mem (P t η a).1.1) f.2)
  let 𝒢 := {a : (algebraicValuationSubring V)ˣ × T.G // a.2 ∈ Δ ∧ g * a.2 * g⁻¹ ∈ Δ}
  obtain ⟨α, hα⟩ : ∃ α : m.A V ⊤ →+* 𝒢 → residueField5 V, ∀ b a, α b a = reduce2 V (T.ev (un a.1.1 • a.1.2 • x) b.1) :=
    ⟨(RingHom.pi fun a : 𝒢 => E a.1.1 _ a.2.1).comp (algebraMap _ _), fun _ _ => hE _ _ _ _⟩
  obtain ⟨β, hβ, it⟩ : ∃ β : m.A V ⊤ →+* 𝒢 → residueField5 V, (∀ b a, β b a = reduce2 V (T.ev (un a.1.1 • (g * a.1.2 * g⁻¹) • x) b.1)) ∧
      ∀ i, β.IsIntegralElem (α (intCastMatrixHom m V i)) := ⟨(RingHom.pi fun a : 𝒢 => E a.1.1 _ a.2.2).comp (algebraMap _ _), fun _ _ => hE _ _ _ _,
    fun i => by
      convert RingHom.IsIntegralElem.map (integralClosure.isIntegral ⟨_, pf.int i⟩) (RingHom.pi fun a : 𝒢 => E a.1.1 _ a.2.2) using 1
      exact funext fun a => (hα _ a).trans ((hE _ _ _ _).trans (congrArg (reduce2 V) (show T.ev _ (Φ.symm _) = _ by
        rw [← gy, ← pf.pb, Φ.apply_symm_apply]; rfl))).symm⟩
  have hAlphaResidue : ∀ w, α (netParams m w) = algebraMap _ _ (residue _ w) := fun w => funext fun a =>
    (hα _ a).trans ((congrArg (reduce2 V) (AlgHom.commutes _ _)).trans (reduce_embed_eq_residue w))
  have hAlphaRange := pieceRange α hAlphaResidue
  have hBetaRange := pieceRange β fun w => funext fun a => (hβ _ a).trans ((congrArg (reduce2 V) (AlgHom.commutes _ _)).trans (reduce_embed_eq_residue w))
  have hReducedEvalMul : ∀ t, ∀ η ∈ Δ, ∀ t' i, reduce2 V (T.ev (un (t' * t) • η • x) (m.z i)) = residue _ t'.1 * reduce2 V (T.ev (un t • η • x) (m.z i)) :=
    fun t η a t' i => (ev_mem_embed_range (P t η a).2 ((P t η a).1.1 i)).elim fun w e => by rw [map_mul, mul_smul, hEvalUnitSmul, ← e, ← map_mul, reduce_embed_eq_residue, reduce_embed_eq_residue, map_mul]
  have hEvalGammaInvariant : ∀ t η, ∀ γ ∈ m.Γ, ∀ b : m.A V ⊤, T.ev (un t • (γ * η) • x) b.1 = T.ev (un t • η • x) b.1 := fun t η γ a b => by
    rw [mul_smul, ← T.stabilizer_proj_eq_of_cond_indep, ev_smul_of_invariant a (m.mem_invariants_of_mem_A b.2)]
  have D : ∀ a : 𝒢, ∃ I τ t t', IsGoodPoint4 m V (un a.1.1 • a.1.2 • x) I τ ∧ Reduction18 τ r φ Φ t t' ∧
      ∀ b, constantCoeff (t b) = α b a ∧ constantCoeff (t' b) = β b a := fun a => by
    obtain ⟨I, τ, c⟩ := (hInjective28 T m V p G _).1 (P a.1.1 _ a.2.1).1
    obtain ⟨t, t', d⟩ := evalRight hInjective28 exists_theta_specialSet G R c (P _ _ a.2.1).2 (valuation_map_eq_one2 pf c ((gy _ _).symm ▸ (P _ _ a.2.2).1))
    exact ⟨I, τ, t, t', c, d, fun b => ⟨(d.co b 0).1.trans ((congrArg (reduce2 V) (c.2.2.1 _)).trans (hα b a).symm),
      (d.co b 0).2.trans ((congrArg (reduce2 V) ((c.2.2.1 _).trans ((pf.pb _ _).trans (by rw [gy])))).trans (hβ b a).symm)⟩⟩
  have tr : ∀ a b c d, φ (r a) * r b = φ (r c) * r d → β a * α b = β c * α d := fun a b c d e => funext fun y => by
    obtain ⟨_, _, t, t', -, h, k⟩ := D y
    simpa only [map_mul, k, Pi.mul_apply] using congrArg constantCoeff ((h.rel a b c d).1 e)
  obtain ⟨C, hC⟩ : ∃ C, C = Algebra.adjoin (residueField5 V) (.range fun i => β (intCastMatrixHom m V i)) := ⟨_, rfl⟩
  rw [← hC] at hBetaRange
  have hAlphaIntegral : ∀ i, IsIntegral C (α (intCastMatrixHom m V i)) := fun i => (it i).elim fun Q q =>
    ⟨Q.map (β.codRestrict C fun a => (hBetaRange _).2 ⟨a, rfl⟩), q.1.map _, (Polynomial.eval₂_map _ _ _).trans q.2⟩
  have : Algebra.FiniteType (residueField5 V) C := hC ▸ Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  have := Algebra.FiniteType.isNoetherianRing (residueField5 V) C
  have hLocalPowDenominator : ∀ (a : 𝒢) i, ∃ e ∈ C, e a ≠ 0 ∧ e * α (intCastMatrixHom m V i) ^ p ∈ C := fun a i => by
    obtain ⟨_, _, t, t', -, h, -⟩ := D a
    obtain ⟨b, e⟩ := pf.ins.1 (r (intCastMatrixHom m V i))
    obtain ⟨I', _, -, ⟨d, d1, d2⟩, -⟩ := (hInjective28 T m V p G _).1 (P a.1.1 _ a.2.2).1
    obtain ⟨Q, hQMonic, hQEvalZero⟩ : r.IsIntegralElem b := RingHom.IsIntegralElem.of_map φ.injective
      (e ▸ @IsIntegral.pow _ _ _ _ (φ.comp r).toAlgebra _ (h.int _ (pf.int i)) p)
    obtain ⟨N, u, o⟩ := nm T m m' V p κ κ' r r' G G' R R' d d1 I' ⟨_, monomial_mem3 G d I'⟩ rfl b fun O o _ _ =>
      (IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral O b from ⟨Q.map (r.codRestrict O o), hQMonic.map _,
        (Polynomial.eval₂_map _ _ _).trans hQEvalZero⟩)).elim fun w e => e ▸ w.2
    refine ⟨β (⟨_, monomial_mem3 G d I'⟩ ^ (N + 1)), (hBetaRange _).2 ⟨_, rfl⟩, ?_, (hBetaRange _).2 ⟨u, ?_⟩⟩
    · rw [map_pow]
      exact pow_ne_zero _ fun z => d2.not_lt ((reduce_eq_zero_iff5 (ev_mem_embed_range (P _ _ a.2.2).2 ((V.valuation_le_one_iff _).1 d2.le))).1 ((hβ _ a).symm.trans z))
    · rw [← map_pow α, tr _ _ u 1 (by rw [map_one, mul_one, ← o, map_mul, e, map_pow r, map_pow r]), map_one, mul_one]
  have hLocalDenominator : ∀ η (h : η ∈ Δ ∧ g * η * g⁻¹ ∈ Δ) i, ∃ e ∈ C, e (⟨(1, η), h⟩ : 𝒢) ≠ 0 ∧ e * α (intCastMatrixHom m V i) ∈ C := fun η h =>
    exists_odd_annihilator p C _ (Pi.evalAlgHom (residueField5 V) (fun _ => residueField5 V) (⟨(1, η), h⟩ : 𝒢)) hAlphaIntegral (hLocalPowDenominator _) fun F μ l u lb z i => by
      obtain ⟨I', τ', t, t', c', d, k⟩ := D ⟨(1, η), h⟩
      have q := (P 1 η h.1).2
      have hAlphaMemF : ∀ b, α b ∈ F := fun b => Algebra.adjoin_le (Set.range_subset_iff.2 u) ((hAlphaRange _).2 ⟨b, rfl⟩)
      have de : ∀ b, μ (α b) = ∑ n, μ (α (intCastMatrixHom m V (I' n))) * coeff (.single n 1) (t b) := d.shiftDerivation G c' q (μ.toAddMonoidHom.comp α)
        (fun a b => (congrArg μ (map_mul α a b)).trans ((lb _ (hAlphaMemF a) _ (hAlphaMemF b)).trans (by rw [(k a).1, (k b).1]; rfl)))
        fun w => (congrArg μ (hAlphaResidue w)).trans (z _ (C.algebraMap_mem _))
      choose w hw using fun n => residue_surjective (μ (α (intCastMatrixHom m V (I' n))))
      obtain ⟨v1, v2⟩ := tangentFunctional_isDerivation c'.2.2 fun n => valuationEmbedding V (w n)
      have hValuationLtOneIff : ∀ f H, τ' f ∈ integralSeries V _ → (∀ ν, coeff ν H = reduce2 V (coeff ν (τ' f))) → (V.valuation (linearPart2 τ' (fun n => valuationEmbedding V (w n)) f) < 1 ↔
          ∑ n, μ (α (intCastMatrixHom m V (I' n))) * coeff (.single n 1) H = 0) := fun f H ⟨J, e⟩ o => by
        simp only [tangentFunctional_apply, o, ← e, coeff_map, reduce_embed_eq_residue, ← hw, ← map_mul, ← map_sum, residue_eq_zero_iff10]
      rw [map_one, one_smul] at c' v1 q
      refine (de _).trans ((hValuationLtOneIff _ _ (d.mem_family (intCastMatrixHom m V i)).1 fun ν => (d.co _ ν).1).1 (exists_poly_derivation_extends hInjective28 intervalProjection2 eg G hDeltaCondition le hMapCondition ⟨f1, hTauImageCondition, hVanishesToOrder⟩ c pf.pb fx ja h.1 h.2 c' v1
        (fun n => (v2 n).symm ▸ (w n).2) (fun b o n => (hValuationLtOneIff _ _ (d.mem_family ⟨b, o⟩).1 fun ν => (d.co _ ν).1).2 ((de _).symm.trans ?_))
        (fun n => (hValuationLtOneIff _ _ (d.mem_family (intCastMatrixHom m V n)).2 fun ν => (d.co _ ν).2).2 ?_) i))
      · rw [show α ⟨b, o⟩ = 0 from funext fun a => (hα _ a).trans ((reduce_eq_zero_iff5 (ev_mem_embed_range (P _ _ a.2.1).2 (m.ev_mem_of_coords_mem (P _ _ a.2.1).1.1 b o))).2
          (n _ a.2.1 _ (hUnitValuationOne _))), map_zero]
      · obtain ⟨e, b, e1, e2⟩ := d.reg2 G R c' q (intCastMatrixHom m V n)
        have := congrArg μ (tr _ _ _ _ ((d.rel _ _ _ _).2 e2))
        rw [map_one, one_mul] at this e2
        rw [lb _ (l ((hBetaRange _).2 ⟨_, rfl⟩)) _ (hAlphaMemF e), z _ ((hBetaRange _).2 ⟨_, rfl⟩), mul_zero, add_zero, de b, de e, ← e2] at this
        simp only [pre_finiteness_statement_holds, mul_add, Finset.sum_add_distrib, mul_left_comm _ (constantCoeff _), ← Finset.mul_sum] at this
        rw [(k _).2] at this
        exact (mul_eq_zero.1 (left_eq_add.1 this)).resolve_left e1
  obtain ⟨N, n0, h⟩ := exists_period2 (p := p) (u := fun a i => α (intCastMatrixHom m V i) a) (u' := fun a i => β (intCastMatrixHom m V i) a) hC (Set.Subset.antisymm (by
      rintro _ ⟨a, rfl⟩
      obtain ⟨γ, b, d⟩ := (hbMem _ a.2.1).2
      have e : g * (g⁻¹ * (γ * a.1.2) * g) * g⁻¹ = γ * a.1.2 := by group
      exact ⟨⟨(a.1.1, _), d, e.symm ▸ mul_mem (le b) a.2.1⟩, funext fun i => by simp only [hα, hβ, e, hEvalGammaInvariant _ _ _ b]⟩) (by
      rintro _ ⟨a, rfl⟩
      obtain ⟨γ, b, d⟩ := (hbMem _ a.2.2).1
      exact ⟨⟨(a.1.1, _), mul_mem (le b) a.2.2, d⟩, funext fun i => by simp only [hα, hβ, hEvalGammaInvariant _ _ _ b]⟩)) (fun t z a => by
      obtain ⟨w, rfl⟩ := residue_surjective t
      obtain ⟨w, rfl⟩ := (residue_ne_zero_iff_isUnit w).1 z
      exact ⟨⟨(w * a.1.1, a.1.2), a.2⟩, funext fun i => (hα _ _).trans ((hReducedEvalMul _ _ a.2.1 w i).trans (congrArg (_ * ·) (hα (intCastMatrixHom m V i) a).symm)),
        funext fun i => (hβ _ _).trans ((hReducedEvalMul _ _ a.2.2 w i).trans (congrArg (_ * ·) (hβ (intCastMatrixHom m V i) a).symm))⟩) hAlphaIntegral
    fun a => ⟨⟨(1, a.1.2), a.2⟩, residue _ a.1.1⁻¹.1, (a.1.1⁻¹.isUnit.map (residue _)).ne_zero, funext fun i => (hβ _ _).trans
      ((inv_mul_cancel a.1.1 ▸ hReducedEvalMul _ _ a.2.2 a.1.1⁻¹ i).trans (congrArg (_ * ·) (hβ (intCastMatrixHom m V i) a).symm)), hLocalDenominator _ a.2⟩
  refine ⟨N, n0, fun η a k => ⟨((hDeltaCondition _ (k N).1).1.2 x).2 pt, ((hDeltaCondition _ (k 0).1).1.2 x).2 pt, fun b q => ?_⟩⟩
  have := h (fun n => ⟨(1, a n * η n), mul_mem (le (k n).2.1) (k n).1, (k n).2.2 ▸ (k (n + 1)).1⟩) fun n => funext fun i => by
    simp only [hα, hβ, hEvalGammaInvariant _ _ _ (k _).2.1, (k n).2.2]
  have q' := hGSpec.inv2 (m.mem_integral_iff.1 q).1 (m.mem_integral_iff.1 q).2
  have := (hα _ _).symm.trans ((Algebra.adjoin_le (S := AlgHom.equalizer (Pi.evalAlgHom (residueField5 V) (fun _ => residueField5 V) _)
    (Pi.evalAlgHom (residueField5 V) (fun _ => residueField5 V) _)) (Set.range_subset_iff.2 (congrFun this)) ((hAlphaRange _).2 ⟨⟨b, q'⟩, rfl⟩)).trans (hα _ _))
  simp only [map_one, one_smul, mul_smul, ev_smul_of_invariant (k _).2.1 (m.mem_integral_iff.1 q).1] at this
  exact (decomp_eq_reduce (ev_mem_embed_range (smul8 hMapCondition _) (termModel.ev_mem (((hDeltaCondition _ (k N).1).1.2 x).2 pt).1 q))
    (ev_mem_embed_range (smul8 hMapCondition _) (termModel.ev_mem (((hDeltaCondition _ (k 0).1).1.2 x).2 pt).1 q))).1 this

end PureShimura2.keyEstimate
