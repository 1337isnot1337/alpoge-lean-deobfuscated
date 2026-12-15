/- Reading edition
Combines Hensel lifting, étale chart facts and determinant multiplicativity for
weight-restricted minors to prove the chart lifting and comparison statements, plus unit
criteria for weight minors.
-/

import P.PureShimura.F.FrobeniusLiftingStatements
import P.PureShimura.E.EtaleCoordinateLiftsAndHensel
import P.PureShimura.E.EtaleLiftingAcrossAdicQuotients
import P.PureShimura.F.FrobeniusLiftsAndLocalIntegrality

set_option autoImplicit false
noncomputable section
namespace PureShimura2.IsPrimrecBoundedIndex
open Matrix Filter PureShimura2.LatticeModel PureShimura2.LatticeModel.TriBits
open Transfer4 (WeightedLieData)
variable {n l m p : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
  {t : Fin m → R} {η : R →+* S} {h : R} {M N : SquareMatrix n A}

theorem EtaleCoordinates3.intervalProjection2 (r : EtaleCoordinates3 p t) : EtaleIdentityChart p t := fun B _ I c pIdeal x τ s =>
  by simpa only [RingHom.ext_iff, RingHom.comp_apply, Ideal.Quotient.eq] using
    EtaleLifting.levelSubgroupEtaleReduction_holds p m R t r.1 r.2.2 B I c pIdeal ((Ideal.Quotient.mk I).comp x) τ fun i => Ideal.Quotient.eq.2 (s i)
theorem EtaleCoordinates3.prime2 (r : EtaleCoordinates3 p t) : Prime (p : R) :=
  have := r.2.1
  have := (Ideal.Quotient.mk (Ideal.span {(p : R)})).domain_nontrivial
  (Ideal.span_singleton_prime r.1.1.ne_zero).1 ((Ideal.Quotient.isDomain_iff_prime _).1 r.2.1)
theorem EtaleCoordinates3.charP_quotient_span_p (r : EtaleCoordinates3 p t) (hp : p.Prime) : CharP (R ⧸ Ideal.span {(p : R)}) p :=
  have := r.2.1
  (CharP.charP_iff_prime_eq_zero hp).2 ((Ideal.Quotient.eq_zero_iff_dvd _ _).2 dvd_rfl)
theorem paddedTensor.discriminant_ne_zero_of_adjoint (P : Prime (p : R)) (c : paddedTensor p η h) : ¬ (p : R) ∣ h := fun d => P.not_dvd_one (c.2.2.1 1
  ((map_natCast η p ▸ map_dvd η d).trans c.2.1.dvd))
theorem etaleChartLifting_holds : EtaleChartLiftingStatement := fun p m R _ t hp r => by
  have := Fact.mk hp
  have := r.charP_quotient_span_p hp
  obtain ⟨pa, _, f, hEqOfFEq, hfX2⟩ := id r
  obtain ⟨_, _, -⟩ := etale_coordinates_properties hEqOfFEq hfX2
  have := pa.2
  obtain ⟨φ, ⟨e, -⟩, -⟩ := EtaleLifting.levelSubgroupEtaleReduction_holds p m R t pa r.2.2 R _ this (Ideal.mem_span_singleton_self _)
    ((frobenius _ p).comp (Ideal.Quotient.mk _)) (fun i => t i ^ p) fun i => rfl
  refine ⟨r.prime2, (domain_integrallyClosed_of_complete r.prime2 pa.1).1, (domain_integrallyClosed_of_complete r.prime2 pa.1).2, r.intervalProjection2, ⟨φ, fun f => Ideal.Quotient.eq.1
    (DFunLike.congr_fun e f)⟩, fun S _ η h c => ?_⟩
  obtain ⟨hLeft, hRight⟩ := quotientMap_injective2 c.2.1 c.2.2.1 c.2.2.2
  let _ := (Ideal.quotientMap _ η (span_p_le_comap (p := p) η)).toAlgebra
  have r' : EtaleCoordinates3 p (η ∘ t) := ⟨c.1, IsLocalization.isDomain_of_le_nonZeroDivisors _ (powers_le_nonZeroDivisors_of_noZeroDivisors
    (mt (Ideal.Quotient.eq_zero_iff_dvd _ _).1 (c.discriminant_ne_zero_of_adjoint r.prime2))), _, RingHom.Etale.stableUnderComposition _ _ hEqOfFEq
      (Algebra.Etale.of_isLocalizationAway (Ideal.Quotient.mk _ h)), fun i => congrArg (Ideal.quotientMap _ η (span_p_le_comap η)) (hfX2 i)⟩
  refine ⟨r', (injective_iff_map_eq_zero _).2 fun z e => (hausdorff_factor_out_pi_powers (π := (p : R))).1 z fun k =>
    pow_dvd_of_map_pow_dvd2 c.1.1 c.2.2.1 k z (e ▸ dvd_zero _), fun A _ I x _ pIdeal u => existsUnique_of_exists_of_unique ?_ fun y y' a b => ?_⟩
  · have u' : IsUnit (Ideal.quotientMap (I := .span {(p : R)}) I x ((Ideal.span_singleton_le_iff_mem _).2 (by simpa))
      (Ideal.Quotient.mk _ h)) := u.map (Ideal.Quotient.mk I)
    have k := fun z => IsLocalization.Away.lift_eq (S := S ⧸ Ideal.span {(p : S)}) _ u' (Ideal.Quotient.mk _ z)
    obtain ⟨y, ⟨hyFirst, y2⟩, -⟩ := EtaleLifting.levelSubgroupEtaleReduction_holds p m S _ c.1 r'.2.2 A I ‹_› pIdeal ((IsLocalization.Away.lift _ u').comp
      (Ideal.Quotient.mk (.span {(p : S)}))) (fun i => x (t i)) fun i => (k _).symm
    exact ⟨y, r.intervalProjection2.ext pIdeal (fun z => Ideal.Quotient.eq.1 ((DFunLike.congr_fun hyFirst _).trans (k z))) y2⟩
  · have a : ∀ z, y (η z) = x z := DFunLike.congr_fun a
    have b : ∀ z, y' (η z) = x z := DFunLike.congr_fun b
    refine r'.intervalProjection2.ext pIdeal (fun s => ?_) fun i => (a _).trans (b _).symm
    obtain ⟨k, z, w, e⟩ := c.2.2.2 s
    have e1 := congrArg y e
    have e2 := congrArg y' e
    simp only [map_sub, map_mul, map_pow, map_natCast, a, b] at e1 e2
    rw [← I.unit_mul_mem_iff_mem (u.pow k), show x h ^ k * (y s - y' s) = p * (y w - y' w) by linear_combination e1 - e2]
    exact I.mul_mem_right _ pIdeal
theorem exists_frobenius_lift4 (hp : p.Prime) {t' : Fin m → S} (r : EtaleCoordinates3 p t') (e : EtaleIdentityChart p t) (e' : EtaleIdentityChart p (η ∘ t)) {φ : R →+* R} (c : Lift p φ) :
    ∃ φ', Lift p φ' ∧ φ'.comp η = η.comp φ := by
  obtain ⟨ψ, k⟩ := (etaleChartLifting_holds p m S t' hp r).2.2.2.2.1
  have := r.1.2
  obtain ⟨φ', ⟨a, b⟩, -⟩ := e' S _ this (Ideal.mem_span_singleton_self _) ψ (fun i => η (φ (t i))) fun i => by
    simpa using neg_mem (frobenius_congr_mod_p (x := η) k c (t i))
  have k' : Lift p φ' := fun f => by simpa using add_mem (a f) (k f)
  exact ⟨φ', k', e.ext (Ideal.mem_span_singleton_self _) (frobenius_congr_mod_p k' c) b⟩
theorem isWeightLowerTriangular_map_derivation (d : right2 A) (a : isWeightTriangular H μ M) : isWeightTriangular H μ (M.map d) := fun i j c => (congrArg d (a i j c)).trans (map_zero d)
theorem chartComparison_holds : ChartComparisonStatement := fun _ _ H s => (curve_point_gives_solution s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R S _ _ a b η o _ r k o' ⟨e, he⟩ r' idealUnit bounds_pull fl => by
  have := o'.pad.2
  have := Fact.mk hp
  have G := (g.2 p μ hp l w).2 S _ o'.pad.2 (Ideal.mem_span_singleton_self _)
  have J : IsUnit (of fun i j => b.d i (η (a.t j))).det := by
    refine isUnit_of_mul_isUnit_left (y := (of fun i j => (k⁻¹ *ᵥ fun c => η (a.A i c)) (e j).1).det) ?_
    rw [← det_mul]
    convert he using 2
    ext i j
    have q : ∀ v, (adjointProjector H μ S *ᵥ ad H.L S v *ᵥ G.h) (e j).1 = v (e j).1 := fun v => by
      rw [L.ad_mul_vec_antisymm _ G.h, G.ad_gradingElement]; simp [adjointProjector, weightDiagonal2, mulVec_diagonal, (e j).2.1]
    have := congrArg (fun M => (adjointProjector H μ S *ᵥ (k⁻¹ * M) *ᵥ G.h) (e j).1) (fl i)
    simp only [mul_add, nonsing_inv_mul_cancel_left _ _ (bounded_det2 idealUnit), ← mul_assoc k⁻¹ _ k, (nonsing_inv idealUnit).1.2,
      nonsing_inv_mul_cancel_right _ _ (bounded_det2 idealUnit), add_mulVec, mulVec_add, G.projector_mulVec_mulVec_h_eq_zero (isWeightTriangular_mul (inv10 bounds_pull (bounded_det2 idealUnit)) (isWeightLowerTriangular_map_derivation _ bounds_pull)),
      zero_add, q] at this
    simpa [o'.dt, mulVec_sum, mulVec_smul, mul_apply, ite_apply] using this.symm
  have e' : EtaleIdentityChart p (η ∘ a.t) := o'.intervalProjection2.segre_closed_of_polynomial_maps o'.dt J
  obtain ⟨-, _, f, hEqOfFEq, hfX2⟩ := id r
  obtain ⟨-, _, f', hFactorSpec, ft'⟩ := id r'
  have := r'.charP_quotient_span_p hp
  refine ⟨J, fun z d => by_contra fun c => ?_, fun φ => exists_frobenius_lift4 hp r' o.intervalProjection2 e', fun V _ _ x x' _ u v =>
    (etale_coordinates_properties hFactorSpec ft').2.2.1.elim fun _ y => e'.compare_of_coordinate_dependence y u fun i => DFunLike.congr_fun v _⟩
  obtain ⟨Q, q, y⟩ := (etale_coordinates_properties hEqOfFEq hfX2).2.2.2 z c
  obtain ⟨u, v, y⟩ := Ideal.mem_span_pair.1 y
  refine e'.not_dvd_aeval (Ideal.Quotient.mk (.span {(p : S)})) q ?_
  rw [show MvPolynomial.aeval (η ∘ a.t) Q = η (MvPolynomial.aeval a.t Q) from
    ((MvPolynomial.map_aeval _ η Q).trans (MvPolynomial.eval₂Hom_congr (Subsingleton.elim _ _) rfl rfl)).symm, ← y, map_add, map_mul, map_mul, map_natCast]
  exact dvd_add (d.mul_left _) (dvd_mul_left _ _)⟩

theorem map_weightMinor (τ : A →+* S) : τ (LatticeModel.weightOneMinor H μ M) = LatticeModel.weightOneMinor H μ (M.map τ) := τ.map_det _
theorem weightOneMinor_mul (c : ∀ i j k, H.wt i ⬝ᵥ μ = 1 → H.wt j ⬝ᵥ μ = 1 → H.wt k ⬝ᵥ μ ≠ 1 → M i k * N k j = 0) :
    LatticeModel.weightOneMinor H μ (M * N) = LatticeModel.weightOneMinor H μ M * LatticeModel.weightOneMinor H μ N := (congrArg det (Matrix.ext fun i j => by
  rw [submatrix_apply, mul_apply, ← Fintype.sum_subtype_add_sum_subtype (H.wt · ⬝ᵥ μ = 1),
    Finset.sum_eq_zero (s := .univ) fun (k : {k // ¬ H.wt k ⬝ᵥ μ = 1}) _ => c _ _ _ i.2 j.2 k.2, add_zero]; rfl)).trans (det_mul _ _)
theorem weightMinor_mul_of_lowerTriangular (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (f : isWeightTriangular H μ N) : LatticeModel.weightOneMinor H μ (M * N) = LatticeModel.weightOneMinor H μ M * LatticeModel.weightOneMinor H μ N :=
  weightOneMinor_mul fun _ j k _ a b => mul_eq_zero_of_right _ (f k j (by have := abs_le.1 (w k); omega))
theorem isUnit_weightMinor (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (a : isLatticeAutomorphism H Λ M) (f : isWeightTriangular H μ M) : IsUnit (LatticeModel.weightOneMinor H μ M) :=
  isUnit_of_mul_isUnit_right (x := LatticeModel.weightOneMinor H μ M⁻¹) (by
    rw [← weightMinor_mul_of_lowerTriangular w f, nonsing_inv_mul _ (bounded_det2 a), LatticeModel.weightOneMinor, submatrix_one _ Subtype.val_injective, det_one]; exact isUnit_one)
theorem transport_refl4 {a : LocalAlgebraicChart n m R} {I : Ideal A} {x : R →+* A} : IsPrimrecBoundedIndex H a I x x 1 := by
  refine ⟨fun _ => by simp, fun J => if J = 0 then 1 else 0, fun J => ?_, fun j => (eventually_gt_atTop 0).mono fun N z r c => ?_⟩
  · by_cases c : J = 0
    · simp [c]
    · simp only [if_neg c, sub_self, smul_zero]; exact (AdicSummationData.monomial_zero_of_ne_zero c).symm
  · rw [Finset.sum_eq_single_of_mem 0 (by simpa using fun _ => z) fun J _ c => by simp only [if_neg c, zero_smul],
      show ((List.finRange m).flatMap fun i => List.replicate ((0 : Fin m → ℕ) i) i) = [] from
        List.flatMap_eq_nil_iff.2 fun _ _ => rfl]
    simp [LatticeModel.jets]
theorem evaluation_eq_and_mem_of_height_bounds : LiftingStatement4 := fun _ _ H s => (curve_point_gives_solution s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ => by
  have o := withinBounds_zero ok
  have p2 : p ≠ 2 := by have := (g.2 p μ hp l w).1; omega
  obtain ⟨k, hAdjoint, hkAddTwo⟩ := ok.wn
  refine ⟨?_, fun φ x e => ⟨1, e ▸ transport_refl4, (one_mul _).symm⟩, ?_, fun f => ?_, fun u => ?_⟩
  · rintro m' b η k _ hEta fl ⟨Y₀, t₀, rfl⟩ cm B _ ψ x _ _ pa ignoreExtra ⟨Y₁, t₁, rfl⟩ ⟨Y₂, t₂, rfl⟩
    have h := isChartPlace_span_p hp p2 pa
    obtain ⟨Y₃, t₃, -⟩ := o.exists_unique_transport hp h (x := (x.comp b.φ).comp η) (x' := (ψ.comp x).comp η) fun f => t₁.1 (η f)
    have z := transport_map x (span_le_comap x) t₀
    rw [Intertwining2, (o.exists_unique_transport hp h t₂.1).unique t₂ (o.transport_trans hp h z.1 z t₃.1 t₃), show a.G.map (x.comp η) = (a.G.map η).map x from rfl,
      mul_assoc Y₃, mul_assoc Y₃, ← Matrix.map_mul, ← Matrix.map_mul, cm, Matrix.map_mul, ← mul_assoc, ← mul_assoc]
    exact congrArg (· * _) ((withinBounds_zero hEta).transport_comm_gauge hp h t₁.1 t₁ o fl t₃)
  · rintro φ x _ _ f pa ignoreExtra ⟨Y, y, rfl⟩ ⟨k', -, rfl⟩ idealUnit bounds_pull cm
    have a' := map_ringHom2 idealUnit φ
    refine ⟨⟨fun z => by
      simpa only [cm.trans rfl, nonsing_inv_mul_cancel_left _ _ (bounded_det2 a')] using isWeightTriangular_mul (inv10 (isWeightTriangular_map bounds_pull φ) (bounded_det2 a')) (isWeightTriangular_mul z bounds_pull),
      fun z => weightLowerTriangular_of_mul_right bounds_pull (bounded_det2 idealUnit).isRegular (cm.symm ▸ isWeightTriangular_mul (isWeightTriangular_map bounds_pull φ) z)⟩, ?_⟩
    obtain ⟨u, hu⟩ := isUnit_weightMinor w a' (isWeightTriangular_map bounds_pull φ)
    obtain ⟨v, hvSpec⟩ := isUnit_weightMinor w idealUnit bounds_pull
    refine ⟨u⁻¹ * v, u.isUnit.dvd_mul_left.1 ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 ?_)⟩
    have := congrArg (fun M => Ideal.Quotient.mk (.span {(p : A)}) (LatticeModel.weightOneMinor H μ M)) cm
    beta_reduce at this
    rw [weightMinor_mul_of_lowerTriangular w bounds_pull, map_mul, map_weightMinor, map_weightMinor (M := _ * _), Matrix.map_mul,
      show Y.map (Ideal.Quotient.mk (.span {(p : A)})) = (1 : SquareMatrix _ A).map (Ideal.Quotient.mk _) from
      Matrix.ext fun i j => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ((o.transport_weight_and_congr hp (isChartPlace_span_p hp p2 pa) y.1 y).2 i j)),
      ← Matrix.map_mul, one_mul, Matrix.map_mul, weightOneMinor_mul (N := (hCofWeight p H μ A * k').map (Ideal.Quotient.mk (.span {(p : A)}))) fun i j r _ _ z => mul_eq_zero_of_right _
        ((Ideal.Quotient.eq_zero_iff_dvd _ _).2 (by
          rw [hCofWeight, diagonal_mul]; exact (dvd_pow_self _ (by have := abs_le.1 (w r); omega)).mul_right _))] at this
    simp only [← map_weightMinor] at this hu
    rw [← hu, ← hvSpec] at this
    rw [mul_sub, Units.val_mul, mul_assoc, u.mul_inv_cancel_left, map_sub, map_mul, map_mul, ← this, mul_comm, sub_self]
  · rw [hkAddTwo, show LatticeModel.weightOneMinor H μ (hCofWeight p H μ R * k) = LatticeModel.weightOneMinor H μ k from congrArg det (Matrix.ext fun i j => by simp [hCofWeight, i.2])]
    exact isUnit_weightMinor w hAdjoint fun i j c => (o.pad.1.pow _).1 ((diagonal_mul _ k i j).symm.trans
      ((congrFun₂ hkAddTwo i j).symm.trans ((f i j c).trans (mul_zero _).symm)))
  have G := (g.2 p μ hp l w).2 R _ o.pad.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨Z, ⟨hZFirst, hZSecond⟩, -⟩ := G.hundred_le_lam (nonsing_inv hAdjoint) (G.isUnit_lift_inv_of_neg_det hAdjoint (by rwa [hkAddTwo, weightOneDet_shift_mul_eq_lift_det] at u))
  have y : a.G * (k⁻¹ * ex H Z) = ex H ((p : R) • Z) * hCofWeight p H μ R := by
    rw [hkAddTwo, mul_assoc, mul_nonsing_inv_cancel_left _ _ (bounded_det2 hAdjoint), G.shift_mul_exp hZFirst]
  have d : isWeightTriangular H μ (hCofWeight p H μ R) := fun i j c => diagonal_apply_ne _ (ne_of_apply_ne (H.wt · ⬝ᵥ μ) c.ne)
  have q : ∀ Y, isWeightTriangular H μ (Y * ex H ((p : R) • Z)) ↔ isWeightTriangular H μ (Y * a.G) := fun Y =>
    ⟨fun z => weightLowerTriangular_of_mul_right hZSecond (bounded_det2 (bounded_mul4 (nonsing_inv hAdjoint) (G.exp_isLatticeAutomorphism hZFirst))).isRegular (by rw [mul_assoc, y, ← mul_assoc]; exact isWeightTriangular_mul z d),
      fun z => weightLowerTriangular_of_mul_right d (by rw [hCofWeight, det_diagonal, Finset.prod_pow_eq_pow_sum]; exact o.pad.1.pow _)
        (by rw [mul_assoc, ← y, ← mul_assoc]; exact isWeightTriangular_mul z hZSecond)⟩
  obtain ⟨e, he⟩ := ok.hsCompat
  exact (existsUnique_congr fun φ => ⟨fun ⟨b, Y, c, d⟩ => ⟨fun f => by simpa using add_mem (b f) (ok.pad.2 f), _, ⟨Y, c, rfl⟩,
    (q Y).1 d⟩, fun ⟨_, _, ⟨Y, c, e⟩, d⟩ => ⟨c.1, Y, c, (q Y).2 (e ▸ d :)⟩⟩).1 (o.existsUnique_lift4 hp (isChartPlace_span_p hp p2 o.pad) G e he a.φ Z hZFirst)⟩

end PureShimura2.IsPrimrecBoundedIndex
