/- Reading edition
Shows complex valuation residue fields are algebraically closed with p mapping to zero,
specializations are unique, and finite étale covers capture every point valued in the
valuation ring.
-/

import P.PureShimura.N.NumberFieldCoordinateRings

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie.pointAtSix
open Matrix MvPolynomial NumberField PureShimura2.normProduct CompatibleTransport
open Subring (inclusion closure)
variable {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} {W : CompatibleTransport D C s K} {y y' : Vec2 D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : SquareMatrix D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → SquareMatrix D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : Place2 p} {H : Transfer4.WeightedLieData s.N l}
open IsLocalRing
theorem algClosedField (V : ValuationSubring ℂ) : IsAlgClosed (ResidueField V) := IsAlgClosed.of_exists_root _ fun P m ir => by
  obtain ⟨Q, e, d, hQMonic⟩ := Polynomial.lifts_and_degree_eq_and_monic ((Polynomial.mem_lifts P).2
    (Polynomial.map_surjective (residue V) residue_surjective P)) m
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective ℂ (R := V) Subtype.val_injective Q
    (d ▸ (Polynomial.degree_pos_of_irreducible ir).ne')
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (⟨Q, hQMonic, hz⟩ : IsIntegral V z)
  refine ⟨residue V z, ?_⟩
  rw [Polynomial.aeval_algebraMap_apply, map_eq_zero_iff _ (IsFractionRing.injective V ℂ), Polynomial.coe_aeval_eq_eval] at hz
  rw [← e, Polynomial.eval_map, Polynomial.eval₂_at_apply, hz, map_zero]
theorem natCast_mem_maximalIdeal2 (v : Place2 p) : (p : v.V) ∈ maximalIdeal v.V := (v.V.valuation_lt_one_iff p).2 v.lt
theorem residue_p_eq_zero2 (v : Place2 p) : (p : ResidueField v.V) = 0 := (map_natCast (residue v.V) p).symm.trans ((residue_eq_zero_iff _).2 (natCast_mem_maximalIdeal2 v))
theorem specialization_unique2 {ε ε' : S →+* v.V} (h : W.CoordinateFamily y (flattenMatrix v ε)) (h' : W.CoordinateFamily y (flattenMatrix v ε')) : ε = ε' :=
  RingHom.ext fun a => Subtype.ext ((h a).model_hom_ext_of_projection (h' a))
section
variable {S₀ S₁ : Type} [CommRing S₀] [CommRing S₁] (𝔪 : Ideal S₀) [𝔪.IsMaximal]
theorem interp : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (x : S₀ →+* k), RingHom.ker x = 𝔪 := by
  let := Ideal.Quotient.field 𝔪
  exact ⟨_, _, inferInstance, (algebraMap (S₀ ⧸ 𝔪) (AlgebraicClosure (S₀ ⧸ 𝔪))).comp (Ideal.Quotient.mk 𝔪), by
    rw [RingHom.ker_comp_of_injective _ (RingHom.injective _), Ideal.mk_ker]⟩
theorem copyIndex [Algebra.FiniteType ℤ S₀] (hp : p.Prime) (m : (p : S₀) ∈ 𝔪) {k : Type} [Field k] [IsAlgClosed k] (e : (p : k) = 0) :
    ∃ x : S₀ →+* k, RingHom.ker x = 𝔪 := by
  have := Fact.mk hp
  let := Ideal.Quotient.field 𝔪
  have : Algebra.FiniteType ℤ (S₀ ⧸ 𝔪) := .of_surjective (Ideal.Quotient.mk 𝔪).toIntAlgHom Ideal.Quotient.mk_surjective
  have : CharP (S₀ ⧸ 𝔪) p := (CharP.charP_iff_prime_eq_zero hp).2 ((map_natCast (Ideal.Quotient.mk 𝔪) p).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.2 m))
  have : CharP k p := (CharP.charP_iff_prime_eq_zero hp).2 e
  let := ZMod.algebra (S₀ ⧸ 𝔪) p
  let := ZMod.algebra k p
  have : Algebra.FiniteType (ZMod p) (S₀ ⧸ 𝔪) := .of_restrictScalars_finiteType ℤ _ _
  have := finite_of_finite_type_of_isJacobsonRing (ZMod p) (S₀ ⧸ 𝔪)
  exact ⟨(IsAlgClosed.lift (R := ZMod p) (S := S₀ ⧸ 𝔪) (M := k)).toRingHom.comp (Ideal.Quotient.mk 𝔪), by
    rw [RingHom.ker_comp_of_injective _ (RingHom.injective _), Ideal.mk_ker]⟩
theorem etale_cover (etale_coordinate_ring_properties : EtaleCoordinateProperties) (cmp : HolomorphicCoordinateHeightComparison) (pushout_with_derivations_exists : PushoutProperties) (hElim2 : HenselianLifting) (cast_val_of_dvd : PeriodRepresentationOfChartBounds) {n : ℕ} {t : Fin n → S₀} (hRegular38 : IsEtaleCoordinates t) {ψ : S₀ →+* S₁}
    (intervalProjection2 : ψ.Etale) (hp : p.Prime) (v : Place2 p) (pairConsistencyIndicator : ∀ (R : Type) [CommRing R], (S₀ →+* R) → Prop)
    (mp : ∀ (R R' : Type) [CommRing R] [CommRing R'] φ (η : R →+* R'), pairConsistencyIndicator R φ → pairConsistencyIndicator R' (η.comp φ))
    (h : ∀ (k : Type) [Field k] [IsAlgClosed k] (x : S₀ →+* k), ∃ (R : Type) (_ : CommRing R) (φ : S₀ →+* R) (y : R →+* k),
      φ.Etale ∧ pairConsistencyIndicator R φ ∧ y.comp φ = x) : ∃ (ι : Type) (_ : Finite ι) (Q : ι → Type) (_ : ∀ a, CommRing (Q a)) (μ : ∀ a, S₁ →+* Q a),
      (∀ a, EtaleCoordsWithDomainQuotient p ((μ a).comp ψ ∘ t) ∧ pairConsistencyIndicator _ ((μ a).comp ψ)) ∧ ∀ ε : S₁ →+* v.V, ∃ (a : ι) (x : Q a →+* v.V), x.comp (μ a) = ε := by
  have : ∀ 𝔪 : MaximalSpectrum S₀, ∃ (R : Type) (_ : CommRing R) (φ : S₀ →+* R), φ.Etale ∧ pairConsistencyIndicator R φ ∧
      ∃ q : Ideal R, q.IsPrime ∧ q.comap φ = 𝔪.1 := fun 𝔪 => by
    have := 𝔪.2
    obtain ⟨k, _, _, x, e⟩ := interp 𝔪.1
    obtain ⟨R, _, φ, y, a, b, rfl⟩ := h k x
    exact ⟨R, _, φ, a, b, _, RingHom.ker_isPrime y, e⟩
  choose R _ φ hFinite40 hPeriodic10 q using this
  obtain ⟨E, hE⟩ := (cast_val_of_dvd _ _ R φ hFinite40).2 ⊥ fun 𝔪 m _ => ⟨⟨𝔪, m⟩, q _⟩
  choose Q _ η η' e1 _ e3 _ hLift32 _ using fun b => pushout_with_derivations_exists S₀ (R b) S₁ (φ b) ψ
  choose F f1 f2 using fun b => cmp _ _ _ (((etale_coordinate_ring_properties _ _ t hRegular38).2.2.2.1 _ _).1.2 (etale_comp4 (hFinite40 b) (e3 b intervalProjection2))) p (.inr hp)
  refine ⟨Σ b : E, F b, inferInstance, fun z => Localization.Away z.2.1, inferInstance, fun z => (algebraMap (Q z.1) _).comp (η' z.1),
    fun z => ?_, fun ε => ?_⟩
  · rw [RingHom.comp_assoc, ← e1]
    exact ⟨(f1 _ _ z.2.2).2, mp _ _ _ _ (mp _ _ _ _ (hPeriodic10 _))⟩
  have := algClosedField v.V
  obtain ⟨b, hb, x₀, e⟩ := hE _ ((residue v.V).comp (ε.comp ψ)) fun a m => by rw [Ideal.mem_bot.1 m, map_zero]
  obtain ⟨x, x1, -⟩ := ((hElim2 _ _ _ (hFinite40 b)).1 v.V _ x₀ e).exists
  obtain ⟨ζ, -, rfl⟩ := hLift32 b _ x ε x1
  obtain ⟨w, hw, h1⟩ := f2 b _ ((residue v.V).comp ζ) ((map_natCast _ p).trans (residue_p_eq_zero2 v))
  have u : IsUnit (ζ w) := (residue_ne_zero_iff_isUnit _).1 (h1.trans_ne one_ne_zero)
  exact ⟨⟨⟨b, hb⟩, w, hw⟩, IsLocalization.Away.lift w u, by rw [← RingHom.comp_assoc, IsLocalization.Away.lift_comp]⟩
end
variable (A : W.FieldOfDefinition H N)
include A
theorem squareInterp (etale_coordinate_ring_properties : EtaleCoordinateProperties) {R : Type} [CommRing R] (δ : W.GaussianFiltrationData v M R) (e : j = δ.j) : ∃ φ : W.S j →+* R, φ.Etale ∧
    (∀ b, φ b = δ.φ ⟨b.1, e ▸ b.2⟩) ∧ ∀ x y, δ.FieldInequalityAt x y → W.CoordinateFamily y (flattenMatrix v (RingHom.comp x φ)) := by
  subst e
  exact ⟨δ.φ, (boundedHomInputs_iff_etale A etale_coordinate_ring_properties _).1 δ.inducedMap.1, fun _ => rfl, fun _ _ h => h.upper_companion δ.hModLoc.le⟩
variable (P : W.GoodPrimeData N v)
include P
theorem exists_chart_specialization_of_local (h : inSomeLocalChart v C y) : ∃ j, ∃ ε : W.S j →+* v.V, W.CoordinateFamily y (flattenMatrix v ε) := by
  obtain ⟨i, m, n, hIndexCondition, T, hT, hu⟩ := h
  obtain ⟨ε, t⟩ := exists_evalHom_to_valuation (S := W.pullbackSubring2 y v.V.toSubring) v fun s => (mem_preimageSubring_iff m).1
  have k := fun a => (mem_preimageSubring_iff (O := v.V.toSubring) m).2 ⟨_, (integersToValuation A v.V a).2, A.consistentBlockSum_kappa m a⟩
  have f := fun l => (mem_preimageSubring_iff (O := v.V.toSubring) m).2 ⟨_, hIndexCondition l, A.hasValue_ratio_theta m n l⟩
  have hInvMemOfUnit : ∀ a, IsUnit (ε a) → a.1⁻¹ ∈ W.pullbackSubring2 y v.V.toSubring := fun a u => (mem_preimageSubring_iff m).2 ⟨_, by
    obtain ⟨b, e⟩ := u.exists_right_inv
    exact (eq_inv_of_mul_eq_one_right (congrArg Subtype.val e) ▸ b.2 : (ε a).1⁻¹ ∈ v.V), A.inv2 (t a) (u.map v.V.subtype).ne_zero⟩
  have z := ((A.reg y m i).1 n).1
  have hEpsilonNUnit : IsUnit (ε N) := (map_natCast ε N).symm ▸ (v.V.valuation_eq_one_iff N).2 (valuation_level_eq_one P)
  obtain ⟨a, r, b, e⟩ := A.cast_val_of_dvd T hT i z
  let F : _ → W.pullbackSubring2 y v.V.toSubring := fun l => ⟨_, f l⟩
  let G : _ → W.pullbackSubring2 y v.V.toSubring := fun Q => ⟨_, eval_mem_of_coeffs_mem k f Q⟩
  have e' : (N : W.pullbackSubring2 y v.V.toSubring) ^ a * (∏ l ∈ T, F l) ^ r = ∑ j, G (b j) * G (W.U j) := (Subring.subtype_injective _) (by
    simp only [map_mul, map_pow, map_natCast, map_prod, map_sum]
    simp only [eval₂_mul] at e
    exact e)
  have u := (hEpsilonNUnit.pow a).mul (((IsUnit.prod_iff (s := T) (f := fun l => ε (F l))).2 fun l c => (v.V.valuation_eq_one_iff _).2
    ((congrArg _ ((t (F l)).model_hom_ext_of_projection (A.hasValue_ratio_theta m n l))).trans (hu l c))).pow r)
  rw [← map_prod, ← map_pow, ← map_pow, ← map_mul, e', map_sum] at u
  obtain ⟨j, -, u⟩ := exists_of_isUnit_sum u
  rw [map_mul] at u
  have le := A.pullSubring_one.ge.trans (A.pullSubring_le_of_inverses (j' := j) absoluteHeight_self z k (hInvMemOfUnit _ hEpsilonNUnit) f (hInvMemOfUnit _ (isUnit_of_mul_isUnit_right u)))
  exact ⟨j, ε.comp (inclusion le), t.upper_companion le⟩
theorem reduce2 (etale_coordinate_ring_properties : EtaleCoordinateProperties) (hElim2 : HenselianLifting) (pt : MixedArithmeticStatement) (𝔪 : Ideal (W.S j)) [𝔪.IsMaximal] (h : ∀ a, integersToValuation A v.V a ∈ maximalIdeal v.V → kappaRestrict A j a ∈ 𝔪) :
    ∃ (ε : W.S j →+* v.V) (y : _), W.CoordinateFamily y (flattenMatrix v ε) ∧ RingHom.ker ((residue v.V).comp ε) = 𝔪 := by
  have := algClosedField v.V
  have := (etale_coordinate_ring_properties _ _ _ (A.intervalProjection2 j).1).2.1
  obtain ⟨x, rfl⟩ := copyIndex 𝔪 P.pr.1 (map_natCast (kappaRestrict A j) p ▸ h p ((map_natCast (integersToValuation A v.V) p).symm ▸ natCast_mem_maximalIdeal2 v)) (residue_p_eq_zero2 v)
  choose τ hτ using fun b => residue_surjective (x ((W.P j).t b))
  have k : ∀ a, x (kappaRestrict A j a) = residue v.V (integersToValuation A v.V a) := fun a => by
    obtain ⟨z, m⟩ := P.pr.2.2.2 _ (a : K).2 (integersToValuation A v.V a).2
    have q : integersToValuation A v.V (a - z) ∈ maximalIdeal v.V := by
      rw [show integersToValuation A v.V (a - z) = p * ⟨_, m⟩ from Subtype.ext (by
        rw [map_sub, map_intCast]; exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.2 P.pr.1.ne_zero)).symm)]
      exact Ideal.mul_mem_right _ _ (natCast_mem_maximalIdeal2 v)
    have hMapEqZero := RingHom.mem_ker.1 (h _ q)
    have hResidueEqZero := (residue_eq_zero_iff _).2 q
    rw [map_sub, map_sub, map_intCast, map_intCast, sub_eq_zero] at hMapEqZero hResidueEqZero
    exact hMapEqZero.trans hResidueEqZero.symm
  obtain ⟨ε, e1, e2⟩ := ((hElim2 _ _ _ ((A.intervalProjection2 j).2.2.2.2 (kappaRestrict A j) fun _ => rfl)).1 v.V (eval₂Hom (integersToValuation A v.V) τ) x (ringHom_ext
    (fun a => by simp only [RingHom.comp_apply, eval₂Hom_C, k]) fun b => by simp only [RingHom.comp_apply, eval₂Hom_X', hτ])).exists
  obtain ⟨y, t⟩ := ((pt D C s K W l H N A j).2.1 (flattenMatrix v ε)).1.2 fun b a e => by
    have := DFunLike.congr_fun e1 (.C a)
    rw [RingHom.comp_apply, eval₂Hom_C, eval₂Hom_C, ← show b = kappaRestrict A j a from Subtype.ext e] at this
    exact congrArg Subtype.val this
  exact ⟨ε, y, t, by rw [e2]⟩
end PureShimura2.extendLie.pointAtSix
