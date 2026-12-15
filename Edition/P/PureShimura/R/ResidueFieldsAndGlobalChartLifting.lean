/- Reading edition
Proves residue fields of finitely generated rings are finite of prime characteristic,
residue fields of complex valuations are algebraically closed, and combines these to lift
étale charts to global models.
-/

import P.PureShimura.D.DerivationStableSubringsAndTransitions
set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie.HeightBoundStatement3
open Matrix MvPolynomial NumberField PureShimura2.normProduct Subring CompatibleTransport Filter Topology IsLocalRing
open matrixSubring2 (EquivariantBasisChanges isChartPlace natSmulCancels UniformResiduesBelowDepth)
section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {s : GradedPairingData} {n : ℕ} {P : isChartPlace A s.N n} {φ : A →+* B} {g : SquareMatrix s.N B}
theorem equivariantBasisChanges_map {𝒬} (h : EquivariantBasisChanges P 𝒬 φ g) (ψ : B →+* B') : EquivariantBasisChanges P 𝒬 (ψ.comp φ) (g.map ψ) := by
  refine ⟨⟨h.1.1.map ψ.mapMatrix, ?_, ?_⟩, fun Q m => ?_⟩
  · have := matrixSubring2.P.intertwining_map_ringHom (c' := fun i => (s.L.c i).map (Int.cast : ℤ → B)) h.1.2.1 ψ
    simp only [Matrix.map_map, show ψ ∘ Int.cast = Int.cast from funext (map_intCast ψ)] at this
    exact this
  · have := congrArg (·.map ψ) h.1.2.2
    simp only [Matrix.map_mul, matrixSubring2.P.grading_map, isChartPlace.ad, matrixSubring2.P.structureCombination_map] at this
    exact this
  rw [← MvPolynomial.map_map, ← h.2 Q m, matrixSubring2.hbStep, matrixSubring2.hbStep, eval₂_comp_left (MvPolynomial.map ψ)]
  exact congrArg₂ (eval₂ · · Q) (RingHom.ext_int _ _) (funext fun i => by simp [mulVec, dotProduct])
theorem uniformResidues_map (h : UniformResiduesBelowDepth s A) (φ : A →+* B) : UniformResiduesBelowDepth s B := ⟨map_ofNat φ 2 ▸ h.1.map φ, by
  have := h.2.map φ
  rwa [RingHom.map_det, show φ.mapMatrix (killingMatrix2 s.L A) = killingMatrix2 s.L B from Matrix.ext fun _ _ => map_intCast φ _] at this⟩
end
theorem finite_residue_frobenius_fixed {S k : Type} [CommRing S] [Field k] [Algebra.FiniteType ℤ S] (φ : S →+* k) (h : Function.Surjective φ) :
    ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ CharP k p ∧ ∀ a : k, a ^ p ^ e = a := by
  have : Algebra.FiniteType ℤ k := .of_surjective φ.toIntAlgHom h
  have : IsJacobsonRing ℤ := isJacobsonRing_iff_prime_eq.2 fun P hP => by
    obtain rfl | n := eq_or_ne P ⊥
    · refine eq_bot_iff.2 fun x m => mul_self_eq_zero.1 ?_
      have := Int.isUnit_iff.1 (Ideal.mem_jacobson_bot.1 m x)
      have := mul_self_nonneg x
      omega
    have := hP.isMaximal n
    exact Ideal.jacobson_eq_self_of_isMaximal
  have := finite_of_finite_type_of_isJacobsonRing ℤ k
  obtain ⟨p, hp⟩ := CharP.exists k
  have p0 : p ≠ 0 := by
    rintro rfl
    have := CharP.charP_to_charZero k
    exact Int.not_isField (isField_of_isIntegral_of_isField (algebraMap ℤ k).injective_int (Field.toIsField k))
  have := Module.finite_of_fg_torsion k fun x => ⟨⟨p, mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.2 p0)⟩,
    show (p : ℤ) • x = 0 by simp⟩
  have := Fintype.ofFinite k
  obtain ⟨e, a, b⟩ := FiniteField.card k p
  exact ⟨p, e, a, e.2, hp, b ▸ FiniteField.pow_card⟩
theorem exists_closed_point_of_maximal {S : Type} [CommRing S] [Algebra.FiniteType ℤ S] (𝔪 : Ideal S) [𝔪.IsMaximal] : ∃ (p e : ℕ) (k : Type) (_ : Field k)
    (_ : IsAlgClosed k) (_ : CharP k p) (x : S →+* k), p.Prime ∧ 0 < e ∧ RingHom.ker x = 𝔪 ∧ ∀ a, x a ^ p ^ e = x a := by
  letI := Ideal.Quotient.field 𝔪
  obtain ⟨p, e, p1, e0, _, f⟩ := finite_residue_frobenius_fixed (k := S ⧸ 𝔪) (Ideal.Quotient.mk 𝔪) Ideal.Quotient.mk_surjective
  exact ⟨p, e, AlgebraicClosure (S ⧸ 𝔪), inferInstance, inferInstance, inferInstance,
    (algebraMap (S ⧸ 𝔪) _).comp (Ideal.Quotient.mk 𝔪), p1, e0,
    Ideal.ext fun a => (map_eq_zero (algebraMap (S ⧸ 𝔪) (AlgebraicClosure (S ⧸ 𝔪)))).trans Ideal.Quotient.eq_zero_iff_mem,
    fun a => by rw [RingHom.comp_apply, ← map_pow, f]⟩
variable (V : ValuationSubring ℂ)
theorem residueField_isAlgClosed7 : IsAlgClosed (ResidueField V) := .of_exists_root _ fun q m i => by
  obtain ⟨r, rfl, a, b⟩ := Polynomial.lifts_and_degree_eq_and_monic (Polynomial.map_surjective _ residue_surjective q) m
  obtain ⟨x, e⟩ := IsAlgClosed.exists_eval₂_eq_zero_of_injective (algebraMap V ℂ) Subtype.val_injective r
    (a ▸ (Polynomial.degree_pos_of_irreducible i).ne')
  obtain ⟨x, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (⟨r, b, e⟩ : IsIntegral V x)
  rw [Polynomial.eval₂_hom] at e
  exact ⟨residue V x, by rw [Polynomial.eval_map, Polynomial.eval₂_hom, show r.eval x = 0 from Subtype.ext e, map_zero]⟩
theorem trivial_valuation_eq_one {z : ℂ} (h : z ≠ 0) : (⊤ : ValuationSubring ℂ).valuation z = 1 :=
  (ValuationSubring.valuation_eq_one_iff ⊤ ⟨z, trivial⟩).1 (.of_mul_eq_one ⟨z⁻¹, trivial⟩ (Subtype.ext (mul_inv_cancel₀ h)))
theorem valuation_natCast_eq_one2 {p N : ℕ} (h : p.Prime) (n : ¬p ∣ N) (l : V.valuation p < 1) : V.valuation N = 1 := by
  obtain ⟨a, b, e⟩ : IsCoprime (N : V) p := (h.coprime_iff_not_dvd.2 n).symm.cast
  exact (V.valuation_eq_one_iff N).1 ((isUnit_or_isUnit_of_add_one e).elim isUnit_of_mul_isUnit_right fun u =>
    (l.ne ((V.valuation_eq_one_iff p).1 (isUnit_of_mul_isUnit_right u))).elim)
variable {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} {W : CompatibleTransport D C s K} {j : Fin W.n} {l N : ℕ} {H : Transfer4.WeightedLieData s.N l} (A : W.FieldOfDefinition H N)
include A
theorem embedInterval {y i} (n : V.valuation N = 1) (m : y ∈ D.X) (t : C.θ 3 y i ≠ 0) (r : ∀ l, C.θ 3 y l / C.θ 3 y i ∈ V)
    {T} (hT : T ∈ C.𝒯 3) (u : ∀ l ∈ T, V.valuation (C.θ 3 y l / C.θ 3 y i) = 1) : ∃ j, W.S j ≤ W.pullbackSubring2 y V.toSubring := by
  have z := ((A.reg y m i).1 t).1
  have k : ∀ a, W.κ a ∈ W.pullbackSubring2 y V.toSubring := fun a => lift_le2 (fun c h => (mem_preimageSubring_iff m).2 ⟨_, h, A.eval_apply2 m c⟩) (A.integer_mem_constantLift V a)
  have f : ∀ l, W.f i l ∈ W.pullbackSubring2 y V.toSubring := fun l => (mem_preimageSubring_iff m).2 ⟨_, r l, A.hasValue_ratio_theta m t l⟩
  have hInvMem : ∀ {a w}, W.consistentBlockSum y a w → V.valuation w = 1 → a⁻¹ ∈ W.pullbackSubring2 y V.toSubring := fun e h => (mem_preimageSubring_iff m).2
    ⟨_, (V.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one]), A.inv2 e fun z => by simp [z] at h⟩
  obtain ⟨a, e, b, q⟩ := A.cast_val_of_dvd T hT i z
  choose x x1 hxSpec11 using fun j => (mem_preimageSubring_iff m).1 (eval_mem_of_coeffs_mem k f (b j))
  choose w hWidthBound hwSpec10 using fun j => (mem_preimageSubring_iff m).1 (eval_mem_of_coeffs_mem k f (W.U j))
  obtain ⟨c, c1, c2⟩ := Finset.prod_induction (W.f i) (fun a => ∃ z, W.consistentBlockSum y a z ∧ V.valuation z = 1)
    (fun _ _ ⟨_, p, q⟩ ⟨_, p', q'⟩ => ⟨_, p.mul p', by rw [map_mul, q, q', one_mul]⟩) ⟨1, consistentBlockSum_one m, map_one _⟩
    fun l h => ⟨_, A.hasValue_ratio_theta m t l, u l h⟩
  have := ((hasValue_natCast (W := W) m N).pow a).mul (c1.pow e)
  simp only [q, eval₂_mul] at this
  obtain ⟨j, h⟩ : ∃ j, V.valuation (w j) = 1 := by_contra fun h => (V.valuation.map_sum_lt one_ne_zero fun j _ => by
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right ((V.valuation_le_one_iff _).2 (x1 j)) zero_le'
      (((V.valuation_le_one_iff _).2 (hWidthBound j)).lt_of_ne fun e => h ⟨j, e⟩)).ne (show V.valuation (∑ j, x j * w j) = 1 by
        rw [← this.model_hom_ext_of_projection (consistentBlockSum_sum m _ fun j _ => (hxSpec11 j).mul (hwSpec10 j)), map_mul, map_pow, map_pow, n, c2, one_pow, one_pow, one_mul])
  exact ⟨j, A.pullSubring_one.ge.trans (A.pullSubring_le_of_inverses absoluteHeight_self z k (hInvMem (hasValue_natCast m N) n) f (hInvMem (hwSpec10 j) h))⟩
theorem etaOfScale (etale_coordinate_ring_properties : EtaleCoordinateProperties) {R : Type} [CommRing R] [IsDomain R] {φ : W.S j →+* R} (e : φ.Etale) {t : Set R}
    (h : t = Set.range (φ.comp (W.κ.codRestrict _ A.integer_mem_baseChart)) ∪ Set.range fun l => φ ⟨_, A.ratio_mem_baseChart l⟩) :
    ∃ u : Rˣ, u.1 ∈ closure t ∧ (closure (insert u⁻¹.1 t)).subtype.Etale := by
  have hFieldProp := (A.intervalProjection2 j).1
  have q : ∀ (R : Type) [CommRing R] [IsDomain R], IsDomain (R ⧸ Ideal.span {((0 : ℕ) : R)}) := fun R _ _ =>
    (Ideal.Quotient.isDomain_iff_prime _).2 (by simpa using Ideal.isPrime_bot)
  have inj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun r z => by
    simpa using ((etale_coordinate_ring_properties _ _ _ hFieldProp).2.2.2.1 R φ).2 0 e ⟨hFieldProp, inferInstance, q _⟩
      ⟨((etale_coordinate_ring_properties _ _ _ hFieldProp).2.2.2.1 R φ).1.2 e, inferInstance, q _⟩ r (z ▸ dvd_zero _)
  have pb : ∀ (T : Subring R) (a : W.S j), a.1 ∈ (T.comap φ).map (W.S j).subtype ↔ φ a ∈ T := fun T a =>
    ⟨fun ⟨_, p, q⟩ => Subtype.ext q ▸ p, fun p => ⟨a, p, rfl⟩⟩
  have g : ∀ T : Subring R, t ⊆ T → (∀ a, W.κ a ∈ (T.comap φ).map (W.S j).subtype) ∧
      ∀ l, W.f (W.i j) l ∈ (T.comap φ).map (W.S j).subtype := fun T k =>
    ⟨fun a => (pb T ⟨_, A.integer_mem_baseChart a⟩).2 (k (h ▸ .inl ⟨a, rfl⟩)), fun l => (pb T ⟨_, A.ratio_mem_baseChart l⟩).2 (k (h ▸ .inr ⟨l, rfl⟩))⟩
  have n0 : (N : W.F) ≠ 0 := Nat.cast_ne_zero.2 A.fin.2.2.1.ne'
  have h0 := (A.gen j).2.1
  let u : (W.S j)ˣ := .mkOfMulEqOne ⟨_, mul_mem (natCast_mem _ N) (A.generator_mem_baseChart j)⟩ ⟨_, mul_mem (A.S_le_iff.1 le_rfl).2.1 (A.S_le_iff.1 le_rfl).2.2⟩
    (Subtype.ext ((congrArg _ (mul_inv _ _).symm).trans (mul_inv_cancel₀ (mul_ne_zero n0 h0))))
  refine ⟨Units.map φ.toMonoidHom u, (pb _ u.1).1 (mul_mem (natCast_mem _ N) (eval_mem_of_coeffs_mem (g _ subset_closure).1 (g _ subset_closure).2 _)), ?_⟩
  obtain ⟨g1, g2⟩ := g (closure (insert (φ u⁻¹.1) t)) ((Set.subset_insert _ _).trans subset_closure)
  have hInvMulMem : (N : W.F)⁻¹ * _ ∈ _ := (pb _ u⁻¹.1).2 (subset_closure (Set.mem_insert _ t))
  rw [show closure (insert (Units.map φ.toMonoidHom u)⁻¹.1 t) = φ.range from le_antisymm (closure_le.2 (Set.insert_subset ⟨_, rfl⟩
    (h ▸ Set.union_subset (fun _ ⟨_, e⟩ => ⟨_, e⟩) fun _ ⟨_, e⟩ => ⟨_, e⟩))) fun _ ⟨a, e⟩ => e ▸ (pb _ a).1 (A.S_le_iff.2 ⟨⟨g1, g2⟩,
      inv_mul_cancel_right₀ h0 (N : W.F)⁻¹ ▸ mul_mem hInvMulMem (eval_mem_of_coeffs_mem g1 g2 _),
      mul_inv_cancel_left₀ n0 (W.h (W.i j) j 1)⁻¹ ▸ mul_mem (natCast_mem _ N) hInvMulMem⟩ a.2)]
  let r := RingEquiv.ofBijective φ.rangeRestrict ⟨fun _ _ e => inj (congrArg Subtype.val e), φ.rangeRestrict_surjective⟩
  rw [show φ.range.subtype = φ.comp r.symm.toRingHom from RingHom.ext fun a => congrArg Subtype.val (r.apply_symm_apply a).symm]
  exact RingHom.Etale.stableUnderComposition _ _ (.of_bijective r.symm.bijective) e
theorem analyticOnNhd_of_differentiableOn (shiftDerivation : existsWeightZeroQuotient) (imp : AnalyticEtaleLifting) {R : Type} [CommRing R] {φ : W.S j →+* R} {g : SquareMatrix s.N R} (e : φ.Etale) (hFieldProp : IsEtaleCoordinates (φ ∘ (W.P j).t))
    {d : Fin s.m → Derivation ℤ R R} {a : Fin s.m → Vec2 s.N R}
    (du : DualCoordinates2 d (φ ∘ (W.P j).t)) (cn : ∀ b, natSmulCancels (W.P j) φ g (d b) (a b)) {x : R →+* ℂ} {w : ℂ → Vec2 D.n ℝ}
    (p : W.CoordinateFamily (w 0) (x.comp φ)) (r : D.LocalModelGrowth w) :
    ∃ ξ : ℂ → R →+* ℂ, ξ 0 = x ∧ ∀ᶠ z in 𝓝 (0 : ℂ), W.CoordinateFamily (w z) ((ξ z).comp φ) ∧ (∀ h, DifferentiableAt ℂ (ξ · h) z) ∧
      ∀ c k, HasDerivAt (fun z => (g.map (ξ z) * W.E j (w z)) c k) ((ad s.L ℂ (∑ b, deriv (ξ · (φ ((W.P j).t b))) z •
        fun c' => ξ z (a b c')) * (g.map (ξ z) * W.E j (w z))) c k) z := by
  obtain ⟨ε, h⟩ := A.arithmetic_action_preserves_curve j _ _ w p r rfl
  obtain ⟨ξ, x0, h'⟩ := imp _ _ φ ε x e (p.model_hom_ext_of_projection h.self_of_nhds.1) (h.mono fun _ k => k.2.1)
  refine ⟨ξ, x0, (h.and h'.eventually_nhds).mono fun z ⟨⟨h1, _, h2⟩, h3⟩ => ?_⟩
  obtain ⟨h4, h5⟩ := h3.self_of_nhds
  refine ⟨h4 ▸ h1, h5, fun c k => ?_⟩
  have e1 : ∀ b, deriv (ε · b) z = deriv (ξ · (φ b)) z := fun b =>
    EventuallyEq.deriv_eq (h3.mono fun _ q => (RingHom.congr_fun q.1 b).symm)
  have e2 : ∀ r, deriv (ξ · r) z = ∑ b, deriv (ξ · (φ ((W.P j).t b))) z * ξ z (d b r) := ((shiftDerivation _ _ _ hFieldProp).2 d du).2 ℂ (ξ z)
    (.mk' (fun r => deriv (ξ · r) z) fun a b => by simp only [map_add]; exact deriv_fun_add (h5 a) (h5 b)) fun a b => by
      show deriv _ z = _
      simp only [map_mul]
      exact (deriv_fun_mul (h5 a) (h5 b)).trans (add_comm _ _)
  have e3 : ∀ b, (g.map (d b)).map (ξ z) + g.map (ξ z) * ((W.P j).Γ b).map (ε z) = ad s.L ℂ (fun c' => ξ z (a b c')) * g.map (ξ z) :=
    fun b => by
      have := congrArg (·.map (ξ z)) (cn b).2
      simp only [isChartPlace.localPairing, show ∀ i, d b (φ ((W.P j).t i)) = _ from du b, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, Matrix.map_add _ (map_add (ξ z)), Matrix.map_mul, matrixSubring2.P.ad_map_ringHom] at this
      exact h4 ▸ this
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun m _ => (h5 (g c m)).hasDerivAt.fun_mul (h2 m k)).congr_deriv ?_
  rw [← Matrix.mul_assoc, L.ad_sum, Finset.sum_mul]
  simp only [L.ad_smul, smul_mul_assoc, ← e3, smul_add, Finset.sum_add_distrib, ← mul_smul_comm, ← Finset.mul_sum, e1]
  rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.add_apply]
  refine congrArg₂ (· + ·) ?_ rfl
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun m _ => by rw [e2 (g c m), Matrix.sum_apply]; rfl
theorem exists_global_chart_over_prime (shiftDerivation : existsWeightZeroQuotient) (etale_coordinate_ring_properties : EtaleCoordinateProperties) (imp : AnalyticEtaleLifting) (pt : MixedArithmeticStatement) (conn : matrixSubring2.FrameChartExistence) {R : Type} [CommRing R] [IsDomain R] {φ : W.S j →+* R} {g}
    (e : φ.Etale) (i : EquivariantBasisChanges (W.P j) W.𝒬 φ g) (q : Ideal R) (k : q.IsPrime) : ∃ (a : GlobalChartModel C s K N) (φ' : _) (g' : _), W.IsEtaleChartWitness a j φ' g' ∧
      ∃ q' : Ideal a.R, q'.IsPrime ∧ q'.comap φ' = q.comap φ := by
  obtain ⟨e0, ok, un, -, e1⟩ := A.intervalProjection2 j
  have hFieldProp := ((etale_coordinate_ring_properties _ _ _ e0).2.2.2.1 R φ).1.2 e
  obtain ⟨⟨d, du⟩, d1⟩ := shiftDerivation _ _ _ hFieldProp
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
    analyticOnNhd_of_differentiableOn := ?_ }, φ, g, ⟨⟨e, i⟩, fun b => ⟨rfl, ha b⟩, fun _ _ _ => Iff.rfl⟩, q, k, rfl⟩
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
  obtain ⟨ξ, rfl, h⟩ := analyticOnNhd_of_differentiableOn A shiftDerivation imp e hFieldProp du ha u r
  exact ⟨ξ, fun z => g.map (ξ z) * W.E j (w z), rfl, rfl, h.mono fun z h => ⟨⟨h.1, rfl⟩, h.2⟩⟩
omit A

theorem hGlb (cmp : HolomorphicCoordinateHeightComparison) (cast_val_of_dvd : PeriodRepresentationOfChartBounds) (shiftDerivation : existsWeightZeroQuotient) (etale_coordinate_ring_properties : EtaleCoordinateProperties) (imp : AnalyticEtaleLifting) (hElim2 : HenselianLifting) (pt : MixedArithmeticStatement) (reg : GramDeterminantAndGenerationBounds) (commute_conj_iff : galoisConjugationCompatibility)
    (conn : matrixSubring2.FrameChartExistence) : discLiftingCriterion := fun D C s K W l H N A G => by
  have k : ∀ j (𝔪 : MaximalSpectrum (W.S j)), ∃ (a : GlobalChartModel C s K N) (φ : _) (g : _), W.IsEtaleChartWitness a j φ g ∧
      ∃ q : Ideal a.R, q.IsPrime ∧ q.comap φ = 𝔪.asIdeal := fun j 𝔪 => by
    have hFieldProp := (A.intervalProjection2 j).1
    have := (etale_coordinate_ring_properties _ _ _ hFieldProp).2.1
    obtain ⟨p, e, k, _, _, _, x, p1, e0, x0, f⟩ := exists_closed_point_of_maximal 𝔪.asIdeal
    obtain ⟨R, _, ι, g, y, a, b, c, -⟩ := A.bounded_of_bounded_mul j p e p1 e0 k x f
    obtain ⟨E, e1, e2⟩ := cmp _ _ _ (((etale_coordinate_ring_properties _ _ _ hFieldProp).2.2.2.1 R ι).1.2 a) 0 (.inl rfl)
    obtain ⟨h, m, hEq⟩ := e2 _ y (by simp)
    obtain ⟨R', _, _, η, y', e3, rfl⟩ : ∃ (R' : Type) (_ : CommRing R') (_ : IsDomain R') (η : R →+* R') (y' : R' →+* k),
        η.Etale ∧ y'.comp η = y := ⟨Localization.Away h, inferInstance, (e1 h m).2.2.1, algebraMap R _, _,
      RingHom.etale_algebraMap.2 (.of_isLocalizationAway h), IsLocalization.Away.lift_comp h (hEq.symm ▸ isUnit_one)⟩
    have := exists_global_chart_over_prime A shiftDerivation etale_coordinate_ring_properties imp pt conn (RingHom.Etale.stableUnderComposition _ _ a e3) (equivariantBasisChanges_map b η) _ (RingHom.ker_isPrime y')
    rwa [RingHom.comap_ker, ← RingHom.comp_assoc, c, x0] at this
  choose a φ g h1 h2 using k
  choose E hE using fun j => (cast_val_of_dvd _ _ (fun 𝔪 => (a j 𝔪).R) (φ j) fun 𝔪 => (h1 j 𝔪).intervalProjection2.1).2 ⊥ fun 𝔪 m _ => ⟨⟨𝔪, m⟩, h2 j _⟩
  obtain ⟨𝒢, ok⟩ : ∃ 𝒢, W.isFiniteChartCover N 𝒢 := ⟨⋃ j, a j '' E j, Set.finite_iUnion fun j => (E j).finite_toSet.image _, fun _ m =>
    (Set.mem_iUnion.1 m).imp fun j ⟨𝔪, _, e⟩ => e ▸ ⟨_, _, h1 j 𝔪⟩, fun j k _ _ x => by
      obtain ⟨𝔪, m, y, e⟩ := hE j k x fun _ z => (congrArg x z).trans x.map_zero
      exact ⟨_, Set.mem_iUnion.2 ⟨j, 𝔪, m, rfl⟩, _, _, y, h1 j 𝔪, e⟩⟩
  clear hE E h1 h2 g φ a
  refine ⟨𝒢, ok, ⟨ok.1, A.fin.1, A.fin.2.1⟩, fun y m => ?_, fun p p1 n v y ⟨i, m, t, r, T, hT, u⟩ => ?_,
    fun a ha a' ha' σ d α β x x' y y' E E' F F' u u' c f h m m' hPairCond weight_one hCompat46 hOnLeft hOnRight e => ?_,
    fun p p1 n v d al a ha a' ha' α x x' y E E' c h weight_one hCompat46 r r' e => ?_⟩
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
    obtain ⟨hWidthBound, rfl⟩ := (b.on _ _ _).1 weight_one
    obtain ⟨hwSpec10, rfl⟩ := (b'.on _ _ _).1 hCompat46
  · rw [((b.on _ _ _).1 hOnLeft).2, ((b'.on _ _ _).1 hOnRight).2]
    exact (commute_conj_iff D C s K W l H N A j j' σ d α β y y' u u' f h m m' hPairCond).2.2.2 _ _ c hWidthBound.le hwSpec10.le e
  obtain ⟨c₀, q, q'⟩ := (A.hk j j' d α h).2 y hWidthBound.mem_hom_iff_intertwines hWidthBound.le hwSpec10.le
  rw [Matrix.mul_assoc, q', ← Matrix.mul_assoc, ← Matrix.mul_assoc] at e
  obtain ⟨g₁, g1⟩ := b.intervalProjection2.2.1.1.exists_right_inv
  rw [← mul_one c, ← map_one x.mapMatrix, ← g1, map_mul, ← mul_assoc, RingHom.mapMatrix_apply, ← matrix_cancel_of_period_rank A hWidthBound.mem_hom_iff_intertwines hWidthBound.le e]
  simp only [Matrix.mul_apply]
  have le : W.S j ⊔ W.pS α (W.S j') ⊔ constantLift W.F v.V.toSubring ≤ W.pullbackSubring2 y v.V.toSubring :=
    sup_le (sup_le (fun z u => (mem_preimageSubring_iff hWidthBound.mem_hom_iff_intertwines).2 ⟨_, r _, hWidthBound ⟨z, u⟩⟩) (by
      rintro _ ⟨z, u, rfl⟩
      exact (mem_preimageSubring_iff hWidthBound.mem_hom_iff_intertwines).2 ⟨_, r' _, (A.pull d α h y hWidthBound.mem_hom_iff_intertwines _ _).2 (hwSpec10 ⟨z, u⟩)⟩))
      (lift_le2 fun c h => (mem_preimageSubring_iff hWidthBound.mem_hom_iff_intertwines).2 ⟨_, h, A.eval_apply2 hWidthBound.mem_hom_iff_intertwines c⟩)
  exact fun i k => sum_mem fun a _ => mul_mem (sum_mem fun b _ => mul_mem (r' _) ((q b a).int (fun _ u => (mem_preimageSubring_iff hWidthBound.mem_hom_iff_intertwines).1 (le u))
    ((((reg D C s K W l H N A j j').2.2 d α h).2 _ (G p p1 n v d al)).1 b a).2.2)) (r _)
end PureShimura2.extendLie.HeightBoundStatement3
