/- Reading edition
Establishes integrality and unit properties of integer coordinates under valued
specializations, p-power congruences, dominant coordinate subsets, and transports channel
relations to assemble the stage statement.
-/

import P.PureShimura.C.ChartGeneratorsAndPairRealization
import P.PureShimura.G.GaloisActionEtaleLocalization

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie.ExtendCore
open Matrix MvPolynomial NumberField PureShimura2.normProduct Subring CompatibleTransport DerivationTools
variable {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} {W : CompatibleTransport D C s K} {p : ℕ} [hp : Fact p.Prime] {v : Place2 p} {𝓗 : Set (SquareMatrix D.n ℚ)}
  {l N e M M' : ℕ} {H : Transfer4.WeightedLieData s.N l} {R R' U B Z : Type} [CommRing R] [CommRing R'] [CommRing U] [CommRing B] [CommRing Z]
  {δ : W.GaussianFiltrationData v M R} {a : GaussianRayAgreement v C s M} {ι₀ : R →+* a.R} {δ' : W.GaussianFiltrationData v M' R'} {x : a.R →+* v.V} {y : Vec2 D.n ℝ}
  {E : Matrix (Fin s.N) (Fin D.n) ℂ} {i : Fin (C.r 3)} {f : Fin (C.r 3) → a.R}

theorem isUnit_natCast_prime {k : Type} [Field k] [CharZero k] : IsUnit (p : k) := (Nat.cast_ne_zero.2 hp.out.ne_zero).isUnit
theorem pow_dvd_of_div_mem (h : ∀ r, ¬ (p : a.R) ∣ r → ∃ x y E, a.On2 x y E ∧ IsUnit (x r)) (k : ℕ) (r)
    (u : ∀ x y E, a.On2 x y E → (x r : ℂ) / p ^ k ∈ v.V) : (p : a.R) ^ k ∣ r := by
  have p0 : (p : ℂ) ≠ 0 := isUnit_natCast_prime.ne_zero
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    obtain ⟨r, rfl⟩ : (p : a.R) ∣ r := by_contra fun n => by
      obtain ⟨x, y, E, o, i⟩ := h r n
      rw [show x r = p * (p ^ k * ⟨_, u x y E o⟩) from Subtype.ext (by simp; field_simp; ring)] at i
      exact v.lt.ne ((v.V.valuation_eq_one_iff _).1 (isUnit_of_mul_isUnit_left i))
    exact pow_succ' (p : a.R) k ▸ mul_dvd_mul_left _ (ih r fun x y E o => by convert u x y E o using 1; simp; field_simp; ring)
omit hp in
theorem integer_mem_valuation (b : 𝓞 K) : ((b : K) : ℂ) ∈ v.V :=
  let ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((b.isIntegral_coe.map K.val.toRingHom.toIntAlgHom).tower_top (A := v.V))
  (show w.1 = (b : K) from e) ▸ w.2
theorem witt_family_of_pullback (hs : Has2 a δ ι₀) (o : a.On2 x y E) : W.CoordinateFamily y ((flattenMatrix v (x.comp ι₀)).comp δ.φ) := ((hs.on x y E).1 o).1.upper_companion δ.hModLoc.le
variable (A : W.FieldOfDefinition H N)
theorem eval_integer_coord (hs : Has2 a δ ι₀) (o : a.On2 x y E) (b : 𝓞 K) : (x (ι₀ (δ.φ (hCubicLower A _ b))) : ℂ) = (b : K) :=
  (witt_family_of_pullback hs o _).model_hom_ext_of_projection (A.consistentBlockSum_kappa (witt_family_of_pullback hs o).mem_hom_iff_intertwines b)
theorem apply_index_mul_eq_one (hf : ∀ l, f l * ι₀ (δ.φ (coordinateElement2 A _ i)) = ι₀ (δ.φ (coordinateElement2 A _ l))) : f (W.i δ.j) * ι₀ (δ.φ (coordinateElement2 A _ i)) = 1 := by
  rw [hf, coord_self_eq_one, map_one, map_one]
theorem ratio_family_of_coord {b : GaussianRayAgreement v C s 3} {ι : R →+* b.R} {f : Fin (C.r 3) → b.R} (hf : ∀ l, f l * ι (δ.φ (coordinateElement2 A _ i)) = ι (δ.φ (coordinateElement2 A _ l))) (r : R) :
    algebraicOverCoordinates b f (ι r) := fun F _ _ z => by
  set L := Subring.closure (z '' (Set.range f ∪ {c | ∀ i, b.d i c = 0}))
  let k : Subfield F := { (Subalgebra.algebraicClosure L F).toSubring with inv_mem' := fun _ h => IsAlgebraic.inv h }
  have hInvMem39 : ∀ a c, a * c = 1 → z c ∈ k → z a ∈ k := fun a c u w =>
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, u, map_one] : z a * z c = 1) ▸ inv_mem w
  have hAlgebraic : ∀ l, z (f l) ∈ k := fun l => isAlgebraic_algebraMap (⟨_, subset_closure ⟨_, .inl ⟨l, rfl⟩, rfl⟩⟩ : L)
  have m := mem_of_generators_mem A (T := k.toSubring.comap ((z.comp ι).comp δ.φ)) (fun a c u => hInvMem39 _ _ (by rw [← map_mul, ← map_mul, u, map_one, map_one]))
    (fun a => (a.isIntegral.map_of_comp_eq (Int.castRingHom L) (((z.comp ι).comp δ.φ).comp (hCubicLower A _)) (RingHom.ext_int _ _)).isAlgebraic)
    fun l => show z _ ∈ k from hf l ▸ map_mul z _ _ ▸ mul_mem (hAlgebraic l) (hInvMem39 _ _ (by rw [mul_comm, hf, coord_self_eq_one, map_one, map_one]) (hAlgebraic _))
  have : Algebra.IsAlgebraic L (Subalgebra.algebraicClosure L F) := ⟨fun x => (isAlgebraic_algHom_iff (Subalgebra.val _) Subtype.val_injective).1 x.2⟩
  exact IsIntegral.trans_isAlgebraic L (S := Subalgebra.algebraicClosure L F) (isIntegral_of_etale_over_subfield δ.inducedMap.1 (z.comp ι) k
    (fun _ => eval₂_mem (s := k.toSubring.comap (z.comp ι)) (fun _ _ => intCast_mem _ _) fun _ => m _) r)
variable (V : W.GoodPrimeData N v) (sat : ChartAdmissibilityStatement) (hs : Has2 a δ ι₀)
include V sat hs
theorem isUnit_of_unit_valuation {b : 𝓞 K} (h : v.V.valuation (b : K) = 1) : IsUnit (ι₀ (δ.φ (hCubicLower A _ b))) := by
  have := a.torsion_bound_of_projection_inputs
  have n : ((b : K) : ℂ) ≠ 0 := fun e => by simp [e] at h
  obtain ⟨z, u⟩ := V.pr.2.2.2 _ (inv_mem (b : K).2) ((v.V.valuation_le_one_iff _).1 (by simp [h]))
  refine isUnit_of_mul_isUnit_left (y := z) (Ideal.isUnit_of_sub_one_mem_jacobson_bot _ (IsAdicComplete.le_jacobson_bot
    (Ideal.span {(p : a.R)}) (Ideal.mem_span_singleton.2 (pow_one (p : a.R) ▸ pow_dvd_of_div_mem (sat _ _ _ _ W _ H N A p v V M R δ a ι₀ hs).1 1 _
      fun x y E o => ?_))))
  convert neg_mem (mul_mem (integer_mem_valuation b) u) using 1
  simp [-RingHom.coe_comp, eval_integer_coord A hs o]; field_simp; ring
theorem pow_p_dvd_of_congruence {b : 𝓞 K} {z : ℤ} {k : ℕ} (u : (((b : K) : ℂ) - z) / p ^ k ∈ v.V) (ξ : a.R →+* Z) :
    (p : Z) ^ k ∣ ξ (ι₀ (δ.φ (hCubicLower A _ b))) - z := by
  simpa using map_dvd ξ (pow_dvd_of_div_mem (sat _ _ _ _ W _ H N A p v V M R δ a ι₀ hs).1 k (ι₀ (δ.φ (hCubicLower A _ b)) - z) fun x y E o => by
    simpa [-RingHom.coe_comp, eval_integer_coord A hs o] using u)
omit V sat hs

variable [Algebra B U] [IsLocalization.Away (p : B) U] {Q : Subring (𝓗 → W.F)} {μ : ↥(W.S δ.j ⊔ constantLift W.F (decompositionFixedSubring v)) →+* Q} {G : Fin (C.r 3) → Q}
  {ι : a.R →+* B} {η : Q →+* U} {g : Fin (C.r 3) → B} {w : U}
omit hp in
variable (U) in
theorem ignoreExtra (x : B →+* Z) (u : IsUnit (p : Z)) : ∃ z : U →+* Z, ∀ b, z (algebraMap B U b) = x b :=
  ⟨_, IsLocalization.Away.lift_eq (p : B) (map_natCast x p ▸ u)⟩
variable (ι η) in
def On2 (x : B →+* v.V) (y : Vec2 D.n ℝ) (β : SquareMatrix D.n ℚ) : Prop := (∃ E, a.On2 (x.comp ι) y E) ∧ ∃ (h : β ∈ 𝓗) (z : U →+* ℂ),
  (∀ b, z (algebraMap B U b) = x b) ∧ ∀ q : Q, W.consistentBlockSum y (q.1 ⟨β, h⟩) (z (η q))
variable (T : IsChartData Q μ G) (sq : ∀ r, η (μ (inclusion le_sup_left r)) = algebraMap B U (ι (ι₀ (δ.φ r))))
  (hg : ∀ l, algebraMap B U (g l) = w * η (G l))
include T sq hg
theorem channel_relation_of_ratio {Y o m e₀} (hIgnore : W.shareChannel (T := Y) o m e₀) (hf : ∀ l, f l * ι₀ (δ.φ (coordinateElement2 A _ i)) = ι₀ (δ.φ (coordinateElement2 A _ l))) :
    powerSeriesChartCompatible a ι (On2 ι η) g o m e₀ f := by
  rintro x y β I τ ϑ ⟨-, b, z, hz, ev⟩ hCond cc h j l
  obtain ⟨τ', t1, t2⟩ := hIgnore y τ hCond.2.2.1
  have := NoZeroDivisors.to_isDomain (ModPFrobenius.productCoeff Y ℂ)
  obtain ⟨z0, hz0⟩ := t2 _ (A.theta_zero_ne_zero (j := δ.j) (ev 1).1 fun r u => (T.mu (inclusion le_sup_left ⟨r, u⟩) _ ▸ ev _ :).mem_hom_iff_intertwines)
  obtain ⟨θ, k⟩ := ignoreExtra U ϑ (map_natCast (algebraMap ℂ (ModPFrobenius.productCoeff Y ℂ)) p ▸ isUnit_natCast_prime.map _)
  let χ : Q →+* W.L (o.pr y) := ((Pi.evalRingHom _ (⟨_, b⟩ : 𝓗)).comp Q.subtype).codRestrict _ fun q => (ev q).mem_hom_iff_intertwines
  have c : ∀ q, MvPowerSeries.constantCoeff (θ.comp η q) = MvPowerSeries.constantCoeff (τ'.comp χ q) := fun q =>
    (RingHom.congr_fun (IsLocalization.ringHom_ext (.powers (p : B)) (j := MvPowerSeries.constantCoeff.comp θ) (k := z)
      (RingHom.ext fun r => ((congrArg _ (k r)).trans (cc r)).trans (hz r).symm)) _).trans ((t1 _).trans (ev q).2.2).symm
  have al : ∀ r O, r.1 ∈ constantLift W.F O → (θ.comp η).comp μ r = (τ'.comp χ).comp μ r := fun r O u => eq_of_isAlgebraic_of_eval_eq (ε := MvPowerSeries.constantCoeff)
    (fun _ => rfl) (isAlgebraic_of_mem_constantLift u) (c _)
  have key := RingHom.congr_fun (AsympMonotone.T.etale_hom_eq_of_congruent T.intervalProjection2.1 _ (RingHom.ker_ne_top MvPowerSeries.constantCoeff) (θ.comp η) (τ'.comp χ)
    (ringHom_ext_sup (ringHom_ext_of_generators A (fun r => al _ _ (A.integer_mem_constantLift ⊤ r)) fun l => mul_right_cancel₀ (b := τ (m.z (e₀ (W.i δ.j))))
      (fun e => z0 ((hCond.2.2.1 _).symm.trans (e ▸ map_zero _))) ?_) (RingHom.ext fun r => al _ _ r.2))
    fun q => (RingHom.sub_mem_ker_iff _).2 (c q))
  · rw [← k, ← k, hg, hg, map_mul, map_mul, ← hz0 β l (χ (G l)) (T.g l _), ← hz0 β j (χ (G j)) (T.g j _), show θ (η (G j)) = τ' _ from key _,
      show θ (η (G l)) = τ' _ from key _]
    ring
  refine Eq.trans ?_ (hz0 1 l _ ((T.mu _ _).trans (by rw [map_one]; rfl))).symm
  rw [show ((θ.comp η).comp μ).comp _ _ = _ from (congrArg θ (sq _)).trans (k _), ← hf, map_mul, map_mul, mul_right_comm, h, mul_right_comm,
    ← map_mul, ← map_mul, apply_index_mul_eq_one A hf]
  simp
variable (t : Stab v C e 𝓗) (hUnit18 : IsUnit w)
include V sat hs t hUnit18
include A in
theorem exists_dominant_coord_subset (theorem_of_points_transfer : projectiveValuationBound) (k : Type) [Field k] [CharZero k] (O : ValuationSubring k) (x : B →+* O) :
    ∃ T ∈ C.𝒯 3, ∀ l ∈ T, x (g l) ≠ 0 ∧ ∀ l', x (g l) ∣ x (g l') := by
  obtain ⟨z, hz⟩ := ignoreExtra (p := p) U (O.subtype.comp x) isUnit_natCast_prime
  obtain ⟨β, b⟩ := T.pr _ (RingHom.ker_isPrime (z.comp η))
  let pr := ((Pi.evalRingHom _ β).comp Q.subtype).rangeRestrict
  obtain ⟨ζ, k⟩ : ∃ ζ : _ →+* k, ∀ q, ζ (pr q) = z (η q) := ⟨pr.liftOfSurjective (RingHom.rangeRestrict_surjective _)
    ⟨z.comp η, fun q u => b q (congrArg Subtype.val u)⟩, RingHom.liftOfRightInverse_comp_apply _ _ _ _⟩
  have r : ∀ c (r : W.S δ.j), c.1 = r.1 → ζ c = x (ι (ι₀ (δ.φ r))) := fun c r u => (congrArg ζ (show c = pr (μ (inclusion le_sup_left r)) from
    Subtype.ext (u.trans (T.mu (inclusion le_sup_left r) β).symm))).trans ((k _).trans ((congrArg z (sq r)).trans (hz _)))
  obtain ⟨S, m, h⟩ := theorem_of_points_transfer _ _ _ _ W _ H N A p v V δ.j _ β _ (pr ∘ G) _ (t _ β.2).1 (fun c u => ⟨_, T.mu (inclusion le_sup_left ⟨c, u⟩) β⟩)
    (fun l => (T.g l β).trans (div_eq_inv_mul _ _)) _ O ζ (fun c u => r c ⟨_, u⟩ rfl ▸ Subtype.prop _)
    (fun c b u n => r c (hCubicLower A _ b) u ▸ (O.valuation_eq_one_iff _).1 (((isUnit_of_unit_valuation A V sat hs n).map ι).map x)) (by_contra fun n =>
      RingHom.ker_ne_top (ζ.comp pr) (top_le_iff.1 (T.sp.ge.trans (Ideal.span_le.2 (Set.range_subset_iff.2 fun l => by_contra fun u => n ⟨l, u⟩)))))
  have e : ∀ l, (x (g l) : _) = z w * ζ ((pr ∘ G) l) := fun l => (hz _).symm.trans (by rw [hg, map_mul, ← k]; rfl)
  refine ⟨S, m, fun l u => ⟨fun n => mul_ne_zero (hUnit18.map z).ne_zero (h l u).1 ((e l).symm.trans (congrArg _ n)),
    fun l' => ⟨⟨_, (h l u).2 l'⟩, Subtype.ext ((e l').trans (Eq.trans ?_ (congrArg (· * _) (e l).symm)))⟩⟩⟩
  rw [mul_assoc, mul_div_cancel₀ _ (h l u).1]
theorem compatible_pair_of_ratios (pushout_with_derivations_exists : PushoutProperties) {δ' : W.GaussianFiltrationData v 3 R'} {b : GaussianRayAgreement v C s 3} {ι₁ : R' →+* b.R} (hb : Has2 b δ' ι₁) {f : Fin (C.r 3) → b.R}
    (hf : ∀ l, f l * ι₁ (δ'.φ (coordinateElement2 A _ i)) = ι₁ (δ'.φ (coordinateElement2 A _ l))) : transitionCompatible a b ι (On2 ι η) g i f := by
  obtain ⟨Y, _, lam, φ', d, c, h⟩ := paired_bounds_of_height_and_growth (j' := δ'.j) A t T
  obtain ⟨Z, _, i₁, i₂, -, top, -, -, un, -⟩ := pushout_with_derivations_exists ℤ U R' (Int.castRingHom U) (Int.castRingHom R')
  obtain ⟨m, hm⟩ := h.ext Z (i₁.comp η) (i₂.comp δ'.φ)
  obtain ⟨n, u, o, eq⟩ := exists_sum_smul_map_of_sup_range top (δ'.g.map i₂ * m * δ.g⁻¹.map (((i₁.comp (algebraMap B U)).comp ι).comp ι₀))
  obtain ⟨⟨_, k, rfl⟩, hu⟩ := IsLocalization.exist_integer_multiples_of_finite (.powers (p : B)) u
  choose u' hu using hu
  replace hu : ∀ i, algebraMap B U (u' i) = p ^ k * u i := fun i => (hu i).trans (by simp [Algebra.smul_def])
  have core : ∀ (S : Type) [CommRing S] (x : B →+* S) (z : U →+* S) (ψ : R' →+* S), (∀ b, z (algebraMap B U b) = x b) →
      (∀ l, z (η (G l)) = z (η (G (W.i δ'.j))) * ψ (δ'.φ (coordinateElement2 A _ l))) → (∀ c, x (ι (ι₀ (δ.φ (hCubicLower A _ c)))) = ψ (δ'.φ (hCubicLower A _ c))) →
      ∃ β : Y →+* S, β.comp lam = z.comp η ∧ β.comp φ' = ψ.comp δ'.φ ∧ ∑ i, x (u' i) • (o i).map ψ =
        (p : S) ^ k • (δ'.g.map ψ * c.map β * (δ.g.map ((x.comp ι).comp ι₀))⁻¹) := fun S _ x z ψ hz h1 h2 => by
    obtain ⟨Λ, rfl, rfl⟩ := un S z ψ (RingHom.ext_int _ _)
    obtain rfl : (Λ.comp i₁).comp (algebraMap B U) = x := RingHom.ext hz
    obtain ⟨β, b1, b2, hEval45⟩ := hm _ Λ h1 fun c => (congrArg (Λ.comp i₁) (sq _)).trans (h2 c)
    refine ⟨β, b1, b2, ?_⟩
    have := congrArg (·.map Λ) eq
    simp only [Matrix.map_mul] at this
    rw [hEval45, ← map_inv_of_isUnit _ δ.iso.1.1]
    exact Eq.trans (Matrix.ext fun _ _ => by simp [Matrix.sum_apply, hu, Finset.mul_sum, mul_assoc]) (congrArg _ this.symm)
  refine ⟨k, n, u', fun i => (o i).map ι₁, ⟨fun _ _ _ => ratio_family_of_coord A hf _, fun j => (hb.t j).1 ▸ ratio_family_of_coord A hf _⟩, ?_, ?_⟩
  · rintro x ψ y β E E' ⟨-, hβ, z, hz, ev⟩ on hOn
    have p1 := witt_family_of_pullback hs on
    have p2 := witt_family_of_pullback hb hOn
    obtain ⟨c₀, c1, c2⟩ := (A.hk _ _ _ _ (t _ hβ).1).2 y p1.mem_hom_iff_intertwines p1.le p2.le
    obtain ⟨γ, b1, -, hEval45⟩ := core ℂ (flattenMatrix v x) z (flattenMatrix v (ψ.comp ι₁)) hz (fun l => (ev _).model_hom_ext_of_projection (G_apply_eq (j' := δ'.j) A t T ⟨β, hβ⟩ l ▸
      (ev _).mul ((A.pull _ _ (t _ hβ).1 y p1.mem_hom_iff_intertwines _ _).2 (p2 _)))) fun c => (eval_integer_coord A hs on c).trans (eval_integer_coord A hb hOn c).symm
    obtain rfl : c.map γ = c₀ := Matrix.ext fun a b => h.ev y ⟨β, hβ⟩ γ a b _ (fun q => (RingHom.congr_fun b1 q : γ _ = z _) ▸ ev q) (c1 a b)
    rw [show Matrix.map _ (fun z : v.V => (z : ℂ)) = _ from Eq.trans (Matrix.ext fun _ _ => by simp [Matrix.sum_apply]) hEval45,
      ((hs.on _ _ _).1 on).2, ((hb.on _ _ _).1 hOn).2, Matrix.mul_assoc, c2, Matrix.smul_mul, Matrix.mul_assoc (_ * _), Matrix.mul_assoc]
    congr 3
    exact (nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 (map21 δ.iso.1 (flattenMatrix v ((x.comp ι).comp ι₀))).1)).symm
  rintro S _ x ψ hPsi hh hx _ rfl
  let F := algebraMap S (Localization.Away (p : S))
  obtain ⟨z, hz⟩ := ignoreExtra U (F.comp x) (map_natCast F p ▸ IsLocalization.Away.algebraMap_isUnit _)
  have g1 : ∀ l, z (η (G l)) = z (η (G i)) * F.comp ψ (f l) := fun l => (hUnit18.map z).mul_left_cancel (by
    rw [← mul_assoc, ← map_mul, ← map_mul, ← hg, ← hg, hz, hz]; exact (congrArg F (hx l)).trans (map_mul F _ _))
  obtain ⟨γ, b1, b2, hEval45⟩ := core _ _ z ((F.comp ψ).comp ι₁) hz (fun l => by
      rw [g1 l, g1 (W.i _), RingHom.comp_apply _ ι₁, ← hf, mul_assoc, ← map_mul, mul_left_comm, apply_index_mul_eq_one A hf, mul_one])
    fun c => congrArg F (sub_eq_zero.1 (eq_zero_of_dvd_all_pow hh fun k => let ⟨z, u⟩ := exists_int_pow_approx hp.out.ne_zero V.pr.2.2.2 (c : K).2 (integer_mem_valuation c) k
      sub_sub_sub_cancel_right _ _ (z : S) ▸ dvd_sub (pow_p_dvd_of_congruence A V sat hs u (x.comp ι)) (pow_p_dvd_of_congruence A V sat hb u ψ)))
  have hComp : γ.comp (lam.comp (μ.comp (inclusion le_sup_left))) = (((F.comp x).comp ι).comp ι₀).comp δ.φ := RingHom.ext fun r =>
    (RingHom.congr_fun b1 _).trans ((congrArg z (sq r)).trans (hz _))
  obtain ⟨m1, hm1, hm1Eq⟩ := matrixSubring2.P.transport_compatibility_assembly s _ _ _ _ _ _ _ _ d c γ _ _ (map20 (A.intervalProjection2 _).2.2.1 (γ.comp φ')) h.mor (hComp ▸ map21 δ.iso.1 _)
    (b2 ▸ map21 δ'.iso.1 _)
  obtain ⟨witness, hWitness, hEq⟩ := transfer_of_map_eq_smul (f := F) (c := ∑ i, x (u' i) • ((o i).map ι₁).map ψ) (k := (p : S) ^ k) (IsLocalization.injective _
    (Submonoid.powers_le.2 hPsi.mem_nonZeroDivisors)) (Eq.trans (Matrix.ext fun _ _ => by simp [Matrix.sum_apply])
      (hEval45.trans (by rw [map_pow, map_natCast])))
  refine ⟨witness m1, hWitness hm1, fun d₀ => ?_⟩
  obtain ⟨d', r⟩ := exists_derivation_localization_away (R := Localization.Away (p : S)) d₀ p
  refine hEq d₀ d' _ _ r (by simp) ?_
  convert hm1Eq d' _ _ (hComp ▸ natSmulCancels_sum_partials δ.inducedMap.1 hs.t a.dt _ d') (b2 ▸ natSmulCancels_sum_partials δ'.inducedMap.1 hb.t b.dt _ d') fun q => sub_eq_zero.1
    (h.shiftDerivation _ _ _ (isDerivation_twisted_difference d' γ (.id _) _ d) (fun j => ?_) q) using 3
  · congr 1; ext; simp [F, r, Algebra.smul_def]
  · ext; simp [F, r, Algebra.smul_def]
  have := fun i => (h.mor.ext i).1 ((W.P δ.j).t j)
  simp only [RingHom.comp_apply, ((A.intervalProjection2 _).2.1.dt _ _).1] at this
  simp [this, apply_ite]
omit T sq hg V hs t hUnit18 hp
theorem hC8Le (hKindsBound : heckeOperatorAxioms) (sigma_equivariant : transferAcrossDomain) (reg : GramDeterminantAndGenerationBounds) (commute_conj_iff : galoisConjugationCompatibility) (pushout_with_derivations_exists : PushoutProperties) (etale_finite_of_bounded_derivations : FiniteEtaleFromDerivations) (pt : MixedArithmeticStatement) (torsion_bound_of_projection_inputs : UniversalLiftExists) (etale_localization_integral_closure_holds : IntegralModelExtension) (theorem_of_points_transfer : projectiveValuationBound) : ConjugateSubvarietyRigidity := by
  refine fun D C s K W l H N A p hp v V Y o m e₀ hIgnore => ⟨W.k, fun M e 𝓗 t a ⟨R, _, δ, ι₀, hs⟩ i f cf => ?_⟩
  obtain ⟨Q, μ, G, T⟩ := exists_chartData (j := δ.j) A t V hKindsBound sigma_equivariant reg commute_conj_iff pushout_with_derivations_exists etale_finite_of_bounded_derivations pt
  obtain ⟨-, -, hSurj, κ, hKappa, hKappaSpec⟩ := sat _ _ _ _ W _ H N A p v V M R δ a ι₀ hs
  have hf := (hSurj (coordinateElement2 A _) fun _ => rfl).2 i f cf
  obtain ⟨U, _, ρ, η, sq, top, u1, hSq, un, -⟩ := pushout_with_derivations_exists _ _ _ κ μ
  obtain ⟨-, _, hBijective, ⟨ε, hEps, -⟩, -⟩ := (torsion_bound_of_projection_inputs p _ R _ hp.out δ.inducedMap).2 _ ι₀ hs.cp
  obtain ⟨B, ι, b1, b2, hEval45, hDomain, _⟩ := etale_localization_integral_closure_holds p a.R U ρ a.eq_one_of_pow_eq_one_of_reduction (have := δ.inducedMap.2.2; (RingEquiv.ofBijective _ hBijective).symm.toMulEquiv.isDomain _)
    (letI := ε.toAlgebra; haveI : Algebra.FiniteType _ _ := finiteType_of_etale2 hEps; Algebra.FiniteType.isNoetherianRing (MvPolynomial (Fin s.m) (ZMod p)) _)
    (u1 T.intervalProjection2.1) (hSq T.intervalProjection2.2)
  replace b1 : ∀ r, algebraMap B U (ι r) = ρ (algebraMap _ _ r) := RingHom.congr_fun b1
  have sq' : ∀ r, η (μ (inclusion le_sup_left r)) = algebraMap B U (ι (ι₀ (δ.φ r))) := fun r =>
    (RingHom.congr_fun sq _).symm.trans ((congrArg ρ (RingHom.congr_fun hKappa r)).trans (b1 _).symm)
  obtain ⟨⟨_, k, rfl⟩, hg⟩ := IsLocalization.exist_integer_multiples_of_finite (.powers (p : B)) fun l => ι (f (W.i δ.j)) • η (G l)
  choose g hg using hg
  replace hg : ∀ l, algebraMap B U (g l) = algebraMap B U (p ^ k * ι (f (W.i δ.j))) * η (G l) := fun l =>
    (hg l).trans ((smul_smul _ _ _).trans (Algebra.smul_def _ _))
  have hUnit := IsLocalization.Away.algebraMap_isUnit (S := U) (p : B)
  have hUnit18 : IsUnit (algebraMap B U (p ^ k * ι (f (W.i δ.j)))) := by
    rw [map_mul, map_pow]; exact (hUnit.pow k).mul (((IsUnit.of_mul_eq_one _ (apply_index_mul_eq_one A hf)).map ι).map _)
  refine ⟨B, _, ι, On2 ι η, k, g, ⟨b2, isRegular_iff_mem_nonZeroDivisors.2 (mem_nonZeroDivisors_iff_right.2 fun r u =>
    Subtype.ext (hUnit.mul_left_eq_zero.1 (congrArg Subtype.val u))), hEval45, hDomain, fun x y E on β hβ => ?_, fun x y E on => ?_, ?_,
    exists_dominant_coord_subset A V sat hs T sq' hg t hUnit18 theorem_of_points_transfer⟩, channel_relation_of_ratio A T sq' hg hIgnore hf, fun b ⟨R', _, δ', ι₁, hb⟩ i' f' cf' => compatible_pair_of_ratios A V sat hs T sq' hg t hUnit18 pushout_with_derivations_exists hb
      (((sat _ _ _ _ W _ H N A p v V 3 R' δ' b ι₁ hb).2.2.1 (coordinateElement2 A _) fun _ => rfl).2 i' f' cf')⟩
  · have p1 := witt_family_of_pullback hs on
    obtain ⟨z₀, h0⟩ := ignoreExtra (p := p) (Localization.Away (p : a.R)) (flattenMatrix v x) isUnit_natCast_prime
    have p2 := hKappaSpec x y E z₀ on (RingHom.ext h0)
    let χ : Q →+* W.L y := ((Pi.evalRingHom _ (⟨_, hβ⟩ : 𝓗)).comp Q.subtype).codRestrict _ fun q => (T.pt y p1.mem_hom_iff_intertwines p1.le).1 q _
    obtain ⟨z, hzComp, hzEq⟩ := un _ z₀ ((W.ev y).comp χ) (RingHom.ext fun r => (p2 r).model_hom_ext_of_projection
      ((congrArg (W.consistentBlockSum y · _) (T.mu r ⟨_, hβ⟩)).mp (consistentBlockSum_ev p1.mem_hom_iff_intertwines (χ (μ r)))))
    have hzAlg : ∀ r, z (algebraMap B U (ι r)) = x r := fun r => (congrArg z (b1 r)).trans ((RingHom.congr_fun hzComp _).trans (h0 r))
    have hInvMem39 : ∀ b, z.comp (algebraMap B U) b ∈ v.V := fun b => by
      letI := ι.toAlgebra
      obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.map_of_comp_eq x (z.comp (algebraMap B U)) (RingHom.ext hzAlg).symm
        (b2.to_isIntegral b))
      exact e ▸ w.2
    have e : (RingHom.codRestrict _ _ hInvMem39).comp ι = x := RingHom.ext fun r => Subtype.ext (hzAlg r)
    have ev : ∀ q : Q, W.consistentBlockSum y (q.1 ⟨β, hβ⟩) (z (η q)) := fun q => ⟨p1.mem_hom_iff_intertwines, _, (RingHom.congr_fun hzEq q).symm⟩
    refine ⟨_, ⟨e, ⟨E, e.symm ▸ on⟩, hβ, z, fun _ => rfl, ev⟩, fun x' ⟨e', _, _, z', h', hEq2⟩ => RingHom.ext fun b => Subtype.ext
      ((h' b).symm.trans (top.ge.trans (sup_le (c := z'.eqLocus z) ?_ ?_) trivial))⟩
    · rintro _ ⟨r, rfl⟩
      exact RingHom.congr_fun (IsLocalization.ringHom_ext (.powers (p : a.R)) (j := z'.comp ρ) (k := z.comp ρ) (RingHom.ext fun r =>
        ((congrArg z' (b1 r)).symm.trans ((h' _).trans (congrArg _ (RingHom.congr_fun e' r)))).trans ((hzAlg r).symm.trans (congrArg z (b1 r))))) r
    rintro _ ⟨q, rfl⟩
    exact (hEq2 q).model_hom_ext_of_projection (ev q)
  · have p1 := witt_family_of_pullback hs on
    obtain ⟨z, hz⟩ := ignoreExtra (p := p) U (flattenMatrix v x) isUnit_natCast_prime
    obtain ⟨β, h⟩ := (T.pt y p1.mem_hom_iff_intertwines p1.le).2 (z.comp η) (by
      rw [RingHom.comp_assoc, ← sq]; exact hKappaSpec _ y E (z.comp ρ) on (RingHom.ext fun r => (congrArg z (b1 r)).symm.trans (hz _)))
    refine ⟨β, β.2, fun β' => ⟨fun ⟨_, b, z', h', ev⟩ => (h ⟨β', b⟩).1 ?_, fun ⟨γ, c, e⟩ =>
      ⟨⟨E, on⟩, e ▸ congruence_mul_mem A t β c, z, hz, (h ⟨β', _⟩).2 ⟨γ, c, e⟩⟩⟩⟩
    rwa [IsLocalization.ringHom_ext (.powers (p : B)) (j := z) (k := z') (RingHom.ext fun r => (hz r).trans (h' r).symm)]
  rintro x y β ⟨⟨E, on⟩, hβ, z, hz, ev⟩ l
  have p1 := witt_family_of_pullback hs on
  have n := A.theta_zero_ne_zero p1.mem_hom_iff_intertwines p1.le
  obtain ⟨hVal, v1⟩ := (A.val _ _ (t _ hβ).1 (W.i δ.j) l).2 y p1.mem_hom_iff_intertwines
  obtain ⟨⟨-, n', -⟩, v2⟩ := cf _ y E on
  rw [← hz, hg, map_mul, hz, (ev _).model_hom_ext_of_projection (T.g l ⟨β, hβ⟩ ▸ (v1 n).1 :), map_mul, MulMemClass.coe_mul, show (x (ι _) : ℂ) = _ from v2 _]
  simp; field_simp

end PureShimura2.extendLie.ExtendCore
