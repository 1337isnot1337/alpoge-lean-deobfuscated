/- Reading edition
Shows eigenvalues of residually unipotent matrices are p-power roots of unity, forces such
roots to equal one under a rank bound, and derives power membership and monomial
conjugators for torus elements.
-/

import P.PureShimura.C.ChevalleyIntegralModelsAndEstimates
import P.PureShimura.Z.ZilberPinkReductionStatementsPart3
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R]
open SecondAuxIndex (WittMultiIndex IntLatticeAut AdmissibleRing IsRegularCoweight)
open IsLocalRing Polynomial
variable {Λ : AuxVar2 l} {p : ℕ}

theorem eigenvalue_eq_one_of_pPower_root {K F : Type} [Field K] [Field F] {W : ValuationSubring K} {σ : W →+* W} (w : FrobeniusLiftDatum p σ) (f : K →+* F) (h : n + 1 < p)
    {M : SquareMatrix n K} {z : F} {v} (v0 : v ≠ 0) (hWitness : f.mapMatrix M *ᵥ v = z • v) (r : ℕ) (e : z ^ p ^ r = 1) : z = 1 := by
  have := Fact.mk w.hp
  have scale2 : ∀ i : ℕ, f.mapMatrix (M ^ i) *ᵥ v = z ^ i • v := fun i => i.rec (by simp) fun i ih => by
    rw [pow_succ', map_mul, ← mulVec_mulVec, ih, mulVec_smul, hWitness, smul_smul, pow_succ]
  induction r with
  | zero => simpa using e
  | succ r ih =>
    refine ih (by_contra fun t => ?_)
    rw [pow_succ, pow_mul] at e
    replace scale2 := scale2 (p ^ r)
    generalize z ^ p ^ r = z, M ^ p ^ r = M at scale2 e t
    let _ := f.toAlgebra
    have E := cyclotomic_comp_X_add_one_isEisensteinAt p
    have m : ((cyclotomic p ℤ).comp (X + 1)).Monic := (cyclotomic.monic p ℤ).comp_X_add_C 1
    have d : ((cyclotomic p ℤ).comp (X + 1)).natDegree = p - 1 := by
      rw [natDegree_comp, natDegree_cyclotomic, Nat.totient_prime w.hp, ← C_1, natDegree_X_add_C, mul_one]
    have c0 : ((cyclotomic p ℤ).comp (X + 1)).coeff 0 = p := by simp [coeff_zero_eq_eval_zero, eval_comp]
    have z0 : aeval (z - 1) ((cyclotomic p ℤ).comp (X + 1)) = 0 := by
      have := (geom_sum_mul z p).trans (sub_eq_zero.2 e)
      simpa [aeval_comp, cyclotomic_prime, sub_eq_zero, t] using this
    generalize (cyclotomic p ℤ).comp (X + 1) = P at E m d c0 z0
    have m' := m.map (Int.castRingHom W)
    have i := m'.irreducible_iff_irreducible_map_fraction_map (K := K) |>.1 ((m'.isEisensteinAt_of_mem_of_notMem (maximalIdeal.isMaximal W).ne_top
      (fun {a} b => by
        rw [coeff_map, w.max, Ideal.mem_span_singleton]
        simpa using map_dvd (Int.castRingHom W) (Ideal.mem_span_singleton.1 (E.mem (m.natDegree_map (Int.castRingHom W) ▸ b)))) (by
        rw [coeff_map, c0, map_natCast, w.max, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        rintro ⟨b, hb⟩
        exact one_ne_zero ((map_one (residue W)).symm.trans (w.upper_companion.2 ⟨b, w.reg.left (by simpa [pow_two, mul_assoc] using hb)⟩)))).irreducible
      inferInstance m'.isPrimitive (by rw [m.natDegree_map]; omega))
    rw [Polynomial.map_map, RingHom.ext_int (RingHom.comp _ _) (algebraMap ℤ K)] at i
    have := natDegree_le_of_dvd (minpoly.dvd K (z - 1) (p := (M - 1).charpoly) (by
      rw [aeval_def, ← eval_map, ← charpoly_map, eval_charpoly]
      refine exists_mulVec_eq_zero_iff.1 ⟨v, v0, ?_⟩
      rw [show (M - 1).map (algebraMap K F) = f.mapMatrix (M - 1) from rfl, map_sub f.mapMatrix, map_one, sub_mulVec, sub_mulVec, scale2, one_mulVec]
      ext; simp [mulVec_diagonal, sub_mul])) (charpoly_monic _).ne_zero
    rw [← minpoly.eq_of_irreducible_of_monic i (by rwa [aeval_map_algebraMap]) (m.map _), m.natDegree_map, charpoly_natDegree_eq_dim, Fintype.card_fin] at this
    omega
theorem eigenvalue_pPower_of_unipotent_mod {F : Type} [Field F] (V : ValuationSubring F) (hp : p.Prime) (hPNonunit : (p : F) ∈ V.nonunits) {M : SquareMatrix n F} (h : ∀ a b, ((M - 1) ^ n) a b ∈ V.nonunits)
    {z : F} {v} (v0 : v ≠ 0) (hWitness : M *ᵥ v = z • v) {m : ℕ} (m0 : m ≠ 0) (e : z ^ m = 1) : ∃ r, z ^ p ^ r = 1 := by
  obtain ⟨z, rfl⟩ : ∃ y : V, y = z := ⟨⟨z, V.mem_of_valuation_le_one z ((pow_eq_one_iff_of_nonneg zero_le' m0).1
    ((map_pow V.valuation z m).symm.trans (by rw [e, map_one]))).le⟩, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : SquareMatrix n V, V.subtype.mapMatrix A = (M - 1) ^ n := ⟨of fun a b => ⟨_, V.nonunits_subset (h a b)⟩, rfl⟩
  have scale2 : ∀ i : ℕ, (M - 1) ^ i *ᵥ v = (z.1 - 1) ^ i • v := fun i => i.rec (by simp) fun i ih => by
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, sub_mulVec, hWitness, one_mulVec, pow_succ, mul_smul, sub_smul, one_smul]
  have d := congrArg (residue V) (V.subtype_injective (a₁ := (diagonal (fun _ => (z - 1) ^ n) - A).det) (a₂ := 0) (by
    rw [RingHom.map_det, map_zero, map_sub, hA]
    exact exists_mulVec_eq_zero_iff.1 ⟨v, v0, by rw [sub_mulVec, scale2]; ext; simp [mulVec_diagonal]⟩))
  rw [RingHom.map_det, map_sub, show (residue V).mapMatrix A = 0 from Matrix.ext fun a b => (residue_eq_zero_iff _).2
    (V.coe_mem_nonunits_iff.1 (Set.mem_of_eq_of_mem (congrFun₂ hA a b) (h a b)))] at d
  have hOneLeZ2 : residue V z = 1 := sub_eq_zero.1 (by_contra fun t => by simp [t] at d)
  obtain ⟨r, b, b1, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m0 p hp.ne_one
  obtain ⟨s, t, f⟩ := Nat.Coprime.cast (R := ResidueField V) (hp.coprime_iff_not_dvd.2 b1)
  rw [← map_natCast (residue V) p, (residue_eq_zero_iff _).2 (V.coe_mem_nonunits_iff.1 hPNonunit), mul_zero, zero_add] at f
  refine ⟨r, congrArg Subtype.val (sub_eq_zero.1 ((mul_eq_zero.1 ((geom_sum_mul (z ^ p ^ r) b).trans
    (sub_eq_zero.2 ((pow_mul z _ b).symm.trans (Subtype.ext e))))).resolve_left fun o => right_ne_zero_of_mul_eq_one f ?_))⟩
  simpa [hOneLeZ2] using congrArg (residue V) o
variable {k : Type} [Field k] (γ : IsGoodRing H k) (δ : AdmissibleRing H k) (μ : ControlAssignment H k) {g g' t t' u : SquareMatrix n k}
include γ δ μ
theorem IsGoodRing.exists_pos_pow_mem_G (hm : harm H.L g) (e : g * g' = 1) (p : g' ∈ PrimeFieldClosure2 H k Λ) (p' : g' ∈ PrimeFieldClosure2 H k (Λ : Set _)ᶜ) : ∃ r, 0 < r ∧ g ^ r ∈ G H Λ ⊤ := by
  have hPowMulPowEqOne : ∀ r : ℕ, g ^ r * g' ^ r = 1 := fun r => by rw [← Commute.mul_pow (e.trans (mul_eq_one_comm.1 e).symm), e, one_pow]
  choose w a a' s h using fun r : ℕ => γ.level2 δ μ (.id k) (fun _ s s' h => ⟨s, s', h⟩) ((heightSubmodule H k ⊤).pow_mem (x := g) ⟨hm, fun _ _ z => (z trivial).elim⟩ r).1
    (hPowMulPowEqOne r) (pow_mem p r) (pow_mem p' r)
  obtain ⟨i, j, lt, f⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun r b => w r (H.wt b)) (t := {f | ∀ b, f b ∈ Set.range H.wt})
    (fun r b => exists_weight_preimage (s r).mon (s r).inv b) (Set.Finite.pi' fun _ => Set.finite_range _)
  obtain ⟨y, theta_mem_projective_cone, -, y2⟩ := γ.G_le_units (h i)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt lt
  have := mul_mem theta_mem_projective_cone (h (i + r + 1))
  rw [← (MatchedBasic.model_hom_ext_of_projection δ (exists_weight_preimage (s i).mon (s i).inv) (s i) (show MatchedBasic H (w i) (a (i + r + 1)) (a' (i + r + 1)) by
    rw [γ.standard_statement.weight_equiv_ext (congrFun f)]; exact s _)).2, add_assoc, pow_add, ← mul_assoc _ (g ^ i), ← mul_assoc, y2,
    one_mul] at this
  exact ⟨_, r.succ_pos, this⟩
theorem IsGoodRing.exists_monomial_of_conj_torus (ht : t ∈ T H ⊤) (r : ∀ i, H.wt i ≠ 0 → t i i ≠ 1) (ht' : t' ∈ T H ⊤) (hu : u ∈ Upper H ⊤ ⊤ 1) (c : t' * u = u * t')
    (hg : g ∈ G H ⊤ ⊤) (e : g * t = t' * u * g) : ∃ w, WittMultiIndex H w g := by
  have hIntertwinerMem : ∀ {s s' a : SquareMatrix n k}, s ∈ T H ⊤ → s' ∈ T H ⊤ → (∀ i, H.wt i ≠ 0 → s' i i ≠ 1) → a * s = s' * a → a ∈ PrimeFieldClosure2 H k {0} := fun {s s' a} p q r e =>
    mem_stabilizer_iff_entries_zero.2 fun i j f o => by
      obtain ⟨y, -, rfl⟩ := SecondAuxIndex.mem_torus_iff.1 p
      obtain ⟨d, rfl⟩ := exists_diagonal_of_mem_T q
      have := congrFun₂ e i j
      rw [SecondAuxIndex.torusElement2, mul_diagonal, diagonal_mul, show H.wt j = 0 from o, SecondAuxIndex.selectCoordinateBlock_zero, Units.val_one, mul_one] at this
      exact by_contra fun z => r i f ((diagonal_apply_eq d i).trans ((mul_eq_right₀ z).1 this.symm))
  have r' : ∀ i, H.wt i ≠ 0 → t' i i ≠ 1 := by
    obtain ⟨a, a1, s, s1, v, v1, rfl⟩ := γ.bruhat_decomposition (SecondAuxIndex.ones_coweight_regular γ.standard_statement) (SecondAuxIndex.ones_coweight_regular γ.standard_statement) hg
    obtain ⟨y, theta_mem_projective_cone, y2⟩ := SecondAuxIndex.torus_mul_unipotent_eq ht' (mul_mem hu a1)
    obtain ⟨a', a2, -, a3⟩ := γ.exists_inv_mem a1
    obtain ⟨v', v2, v3, -⟩ := γ.exists_inv_mem v1
    obtain ⟨q, hQCond, hQSpec, hQBound⟩ := T_le_units ht
    obtain ⟨z, hOneLeZ2, hZSpec⟩ := SecondAuxIndex.torus_mul_unipotent_eq hQCond v1
    obtain ⟨b, w, b1, -⟩ := mul_mem (torus_le_monomialSubmonoid ht') s1
    obtain ⟨b', w', b2, -⟩ := mul_mem s1 (torus_le_monomialSubmonoid ht)
    have f := δ.target_matches (γ.G_le_heightSubmodule b).1 (by simpa only [map_zero] using b1.isActiveSlot 0) b' b2 (mul_mem a2 theta_mem_projective_cone) (mul_mem hOneLeZ2 v2) (by
      rw [mul_assoc a', ← mul_assoc y, ← y2, ← mul_one (t' * (u * a) * s), ← v3, ← mul_assoc _ v, ← mul_assoc t', mul_assoc (t' * u), mul_assoc (t' * u), ← e,
        ← mul_one z, ← hQBound, ← mul_assoc z, ← hZSpec]
      simp only [mul_assoc, ← mul_assoc a', ← mul_assoc t q, a3, hQSpec, one_mul])
    obtain ⟨s2, w, hWCond, -⟩ := s1
    obtain ⟨d, rfl⟩ := exists_diagonal_of_mem_T ht
    obtain ⟨d', rfl⟩ := exists_diagonal_of_mem_T ht'
    intro i hi
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Matrix.mul_apply.symm.trans (congrFun₂ (γ.G_le_units s2).choose_spec.2.1 i i)).trans_ne (by simp))
    have := congrFun₂ f i j
    rw [mul_diagonal, diagonal_mul, mul_comm] at this
    rw [diagonal_apply_eq, mul_left_cancel₀ (left_ne_zero_of_mul hj) this, ← diagonal_apply_eq d]
    exact r j fun o => left_ne_zero_of_mul hj (hWCond i j (by rwa [o, map_zero]))
  obtain ⟨h, d, hd, h0, -, d2⟩ := γ.reg2
  have q := (γ.mem_upper_iff.1 hu).1 h
  rw [show u *ᵥ h = h from funext fun a => (em (H.wt a = 0)).elim (γ.upper_mulVec_weight_zero_coord hu h0) fun f => by rw [hIntertwinerMem ht' ht' r' c.symm h h0 a f, h0 a f], hd] at q
  obtain rfl := γ.upper_eq_one_of_nonpos_graded hu fun a b f => (d2 a b fun z => f (by rw [z, sub_self]; exact zero_mem (natSmulCancels _))).mul_right_eq_zero.1 (by
    have := congrFun₂ q a b
    rw [mul_diagonal, diagonal_mul] at this
    linear_combination -this)
  obtain ⟨g', -, g1, g2⟩ := γ.G_le_units hg
  rw [mul_one] at e
  exact γ.degree_le_of_bounded_shear μ (γ.G_le_heightSubmodule hg).1 g1 (hIntertwinerMem ht ht' r' e) (hIntertwinerMem ht' ht r (by
    rw [← mul_one (g' * t'), ← g1, ← mul_assoc, mul_assoc g', ← e, ← mul_assoc, g2, one_mul]))
omit γ δ μ
theorem unipotentCriterion_holds (fiberWitnesses : LatticeModel.boundedFiberWitnesses) (reg : GramDeterminantAndGenerationBounds) : TangentSymplecticCorrespondence.UnipotentCriterion := fun s => by
  obtain ⟨c, c0, hc⟩ := s.hH.1.dominanceTransferBound
  obtain ⟨c', -, hr⟩ := exists_good_field_bound reg s.hH.1
  refine ⟨c + s.s.N + 1, by omega, ?_⟩
  rintro p e rfl hp Λ _ j ϱ m m0 ⟨k, hKCond, rfl⟩ ⟨t1, -, hRhoAux⟩ ⟨-, b2⟩ ⟨hFirstCond, hSum⟩ hCubic hEstimate hMulAux
  have w := frobeniusLiftDatum_of_loc fiberWitnesses e
  obtain ⟨hWSpec, hWAux, -⟩ := hc e.W (w.scaleParameter (w.hp.coprime_factorial_of_lt (by omega)))
  obtain ⟨γ, δ, μ, -⟩ := hc ℂ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit
  obtain ⟨rhoInv, r1, r2, hInverseSpec⟩ := γ.G_le_units t1
  obtain rfl := inv_eq_right_inv r2
  have hCancelConjugation : ∀ g, ϱ * (ϱ⁻¹ * g * ϱ) = g * ϱ := fun g => by rw [← mul_assoc, ← mul_assoc, r2, one_mul]
  have hCMemGroup : e.C j ∈ G e.H ⊤ ⊤ := by
    rw [← mul_one (e.C j), ← r2, ← mul_assoc, ← hCancelConjugation]; exact mul_mem (mul_mem t1 (T_le_G hSum)) r1
  have nu : ∀ {a : ℂ}, e.v.ν a < 1 → a ∈ e.w.V.nonunits := fun {a} h => e.w.V.mem_nonunits_iff_or.2 ((eq_or_ne a 0).imp_right fun z f =>
    ((e.hMemIff14 _).1 f).not_gt (by rw [map_inv₀]; exact (one_lt_inv₀ (e.v.ν.pos z)).2 h))
  obtain ⟨J', hJMem, hPowMulJEqOne, hJInvSpec⟩ := γ.G_le_units (pow_mem hCMemGroup m)
  have p1 : J' ∈ PrimeFieldClosure2 e.H ℂ Λ := fun y a i f => by_contra fun z => f (hMulAux _ (by
    rw [mulVec_mulVec, hPowMulJEqOne, one_mulVec]; exact fun i z => by_contra fun f => z (a i f)) i z)
  have p2 : e.C j ^ m ∈ PrimeFieldClosure2 e.H ℂ Λ := fun y a => by
    obtain ⟨⟨v, v1⟩, v2⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (J'.mulVecLin.restrict p1) from fun a b f =>
      Subtype.ext (mulVec_injective_of_isUnit (γ.mem_lieAut_of_mem_G hJMem).1 (congrArg Subtype.val f))) ⟨y, a⟩
    rwa [← show J' *ᵥ v = y from congrArg Subtype.val v2, mulVec_mulVec, hPowMulJEqOne, one_mulVec]
  obtain ⟨r, hRCond, hG⟩ := γ.exists_pos_pow_mem_G δ μ (γ.G_le_heightSubmodule (pow_mem hCMemGroup m)).1 hPowMulJEqOne p1 (γ.traceOrthogonal (γ.G_le_heightSubmodule hJMem).1 hJInvSpec (by simp) p2)
  rw [← pow_mul] at hG
  let Ω := algebraicClosure ↥(e.K ⊓ RingHom.eqLocusField e.v.σ.toRingHom (RingHom.id ℂ)) ℂ
  have : IsAlgClosed Ω := (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed
  obtain ⟨auxData, hAuxCond, hAuxSpec⟩ := hr c' le_rfl Ω (Nat.cast_ne_zero.2 c'.factorial_ne_zero).isUnit
  obtain ⟨f, f1⟩ : ∃ f : SquareMatrix _ Ω, (algebraMap Ω ℂ).mapMatrix f = e.C j := ⟨of fun a b => ⟨_, Ω.algebraMap_mem ⟨(j a b).1, (j a b).2,
    (e.hK.1 _).symm.trans (congrArg Subtype.val (congrFun₂ hFirstCond a b))⟩⟩, rfl⟩
  obtain ⟨h, h1, t, h2, u, h3, h4, h5⟩ := auxData.exists_jordan_conj hAuxCond (hAuxSpec Λ) (ChevalleyLocal.mem_of_map_mem ⟨auxData, hAuxCond⟩ (algebraMap Ω ℂ) (g := f ^ (m * r))
    (show (algebraMap Ω ℂ).mapMatrix _ ∈ _ by rwa [map_pow, f1]))
  obtain ⟨h', hInvMem, h7, -⟩ := auxData.G_le_units h1
  have a1 := map_mem_group (algebraMap Ω ℂ) auxData.two h1
  have a2 := map_mem_group (algebraMap Ω ℂ) auxData.two hInvMem
  have a3 := congrArg (algebraMap Ω ℂ).mapMatrix h7
  have hEntriesAlgebraic : ∀ a b, IsAlgebraic _ ((algebraMap Ω ℂ).mapMatrix h' a b) := fun a b => mem_algebraicClosure_iff.1 (h' a b).2
  have x1 := mul_mem (G_mono le_top a1) t1
  obtain ⟨ω, hOmegaSpec⟩ := γ.exists_monomial_of_conj_torus δ μ (pow_mem hSum (m * r)) (fun i hi z => hCubic i hi (by
      obtain ⟨d, hd⟩ := exists_diagonal_of_mem_T hSum
      obtain ⟨a, ha⟩ := SecondAuxIndex.exists_ne_zero_of_mul_eq_one r2 i
      have v0 : ϱ *ᵥ Pi.single i 1 ≠ 0 := fun o => ha (by simpa using congrFun o a)
      have hWitness : e.K.subtype.mapMatrix j *ᵥ ϱ *ᵥ Pi.single i 1 = d i • ϱ *ᵥ Pi.single i 1 := by
        rw [mulVec_mulVec, ← mulVec_smul, ← SecondAuxIndex.diagonal_mulVec_single2, mulVec_mulVec, ← hd, hCancelConjugation]; rfl
      rw [hd, diagonal_pow, diagonal_apply_eq] at z
      obtain ⟨q, hq⟩ := eigenvalue_pPower_of_unipotent_mod e.w.V w.hp (nu (e.v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast w.hp.one_lt)))) (fun a b => by
        rw [← map_one e.K.subtype.mapMatrix, ← map_sub, ← map_pow]; exact nu (hEstimate a b)) v0 hWitness (Nat.mul_pos m0 hRCond).ne' z
      rw [hd, diagonal_apply_eq, eigenvalue_eq_one_of_pPower_root w e.K.subtype (by omega) v0 hWitness q hq])) (map_mem_torus (algebraMap Ω ℂ) h2) (SecondAuxIndex.unipotent_induction (P := (· ∈ Upper e.H ⊤ ⊤ 1)) (one_mem _) (fun _ _ a _ _ => SecondAuxIndex.rootElt_mem_upper trivial a.2 trivial)
      (fun _ _ => mul_mem) (map_mem_unipotent (algebraMap Ω ℂ) auxData.two h3))
    (by rw [← map_mul, h5, map_mul]) x1 (by
      rw [mul_assoc, (SemiconjBy.pow_right (hCancelConjugation _) _).eq, ← f1, ← map_pow, ← mul_assoc, ← map_mul, h4, map_mul, map_mul, mul_assoc])
  rw [map_mul, map_one] at a3
  generalize (algebraMap Ω ℂ).mapMatrix h = h, (algebraMap Ω ℂ).mapMatrix h' = h' at a1 a2 a3 hEntriesAlgebraic x1 hOmegaSpec
  have hInverseEq := SecondAuxIndex.mul_inv_pair a3 r2
  have it : ∀ g, ϱ⁻¹ * g * ϱ ∈ T e.H ⊤ → h * g * h' ∈ T e.H ⊤ := fun g a => by
    have := conj_mem_group_of_weight_permutation (Λ := ⊥) (Λ' := ⊥) δ (γ.G_le_heightSubmodule x1).1 hInverseEq hOmegaSpec (exists_weight_preimage hOmegaSpec hInverseEq) (by simp) (T_le_G a)
    rw [mul_assoc h, hCancelConjugation, mul_assoc h, mul_assoc g, ← mul_assoc ϱ, r2, one_mul, ← mul_assoc] at this
    exact sup_le le_rfl (unipotentSubmonoid_le fun i p q => (p q).elim) this
  refine ⟨⟨k, SecondAuxIndex.AdmissibleRing.int (O := e.W) hWAux ?_ (G_entries_mem (A := e.W.toSubring) hWAux.two hKCond), rfl⟩, h', ⟨a2, hEntriesAlgebraic, fun τ o => ?_⟩,
    fun g a => ⟨a.1, (inv_eq_left_inv a3).symm ▸ it _ a.2⟩⟩
  · rw [← mul_one k, ← SecondAuxIndex.tensorPow_mul_neg (H := e.H) e.μ e.ϖ, ← mul_assoc]
    refine mul_mem (ChevalleyLocal.mem_of_map_mem ⟨hWSpec.map e.W.subtype, hWAux.map e.W.subtype⟩ e.K.subtype ?_) (T_le_G (SecondAuxIndex.torusElt_mem_torus2 _ _))
    have := mul_mem (mul_mem a2 (T_le_G (it _ b2))) a1
    rwa [mul_assoc, mul_assoc, mul_eq_one_comm.1 a3, mul_one, ← mul_assoc, mul_eq_one_comm.1 a3, one_mul] at this
  obtain ⟨-, v, v1, -⟩ := δ.mem_goodSet_of_mem_N (hRhoAux τ o)
  have theta_mem_projective_cone := mul_mem a1 (map_mem_group τ.toRingHom γ.two a2)
  have y2 := (hOmegaSpec.mul v1).mul (monomial_map τ.toRingHom (hOmegaSpec.inv2 hInverseEq))
  rw [mul_assoc h, ← mul_assoc ϱ, r2, one_mul, mul_assoc, show ϱ.map τ = τ.toRingHom.mapMatrix ϱ from rfl, ← map_mul, ← mul_assoc ϱ, r2, one_mul] at y2
  rw [inv_eq_left_inv a3]
  exact ⟨theta_mem_projective_cone, fun a b => let ⟨i, q, _⟩ := y2.ex γ.toTaggedIndex theta_mem_projective_cone a; ⟨i, y2.mapVector b q⟩⟩

end PureShimura2.FiniteGrowthAlgebra
