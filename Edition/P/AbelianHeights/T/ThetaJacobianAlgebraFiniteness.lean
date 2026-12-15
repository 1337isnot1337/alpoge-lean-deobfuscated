/- Reading edition
Introduces a degree filtration on the theta Jacobian algebra, bounds its dimensions by
homogeneous pieces, and deduces finite type and finite generation over rational theta
constants for admissible levels.
-/

module
public import P.AbelianHeights.G.GenericRootLiftingForThetaCoordinates
public import P.AbelianHeights.C.CyclotomicAdjoinScalarDescent
public import P.AbelianHeights.U.UniformThetaReductionLevels

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension

private def thetaDegreeFiltration (g M D : ℕ) : Submodule ℂ (SiegelChartAlgebra g) :=
  Submodule.span ℂ {F | F ∈ thetaJacobianAlgebra g M ∧ ∃ e < D, isHomogeneousInScale e F}

private theorem thetaDegreeFiltration_mono {M A B : ℕ} (h : A ≤ B) : thetaDegreeFiltration g M A ≤ thetaDegreeFiltration g M B :=
  Submodule.span_mono fun _ ⟨hF, e, he, hd⟩ => ⟨hF, e, he.trans_le h, hd⟩

private theorem mem_thetaDegreeFiltration_of_homogeneous {M D e : ℕ} {F : SiegelChartAlgebra g} (hF : F ∈ thetaJacobianAlgebra g M)
    (hd : isHomogeneousInScale e F) (he : e < D) : F ∈ thetaDegreeFiltration g M D :=
  Submodule.subset_span ⟨hF, e, he, hd⟩

private theorem thetaDegreeFiltration_zero (g M : ℕ) : thetaDegreeFiltration g M 0 = ⊥ := by
  rw [thetaDegreeFiltration, Submodule.span_eq_bot]
  rintro _ ⟨_, e, he, _⟩
  exact absurd he (Nat.not_lt_zero e)

private theorem thetaDegreeFiltration_succ (g M D : ℕ) : thetaDegreeFiltration g M (D + 1) = thetaDegreeFiltration g M D ⊔ boundedDegreeSpan2 g M D := by
  rw [thetaDegreeFiltration, thetaDegreeFiltration, boundedDegreeSpan2, ← Submodule.span_union]
  congr 1
  ext F
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨hF, e, he, hd⟩
    rcases Nat.lt_add_one_iff_lt_or_eq.1 he with he | rfl
    · exact Or.inl ⟨hF, e, he, hd⟩
    · exact Or.inr ⟨hF, hd⟩
  · rintro (⟨hF, e, he, hd⟩ | ⟨hF, hd⟩)
    · exact ⟨hF, e, he.trans (Nat.lt_add_one D), hd⟩
    · exact ⟨hF, D, Nat.lt_add_one D, hd⟩

private theorem finrank_thetaDegreeFiltration_le {M C n : ℕ} (hC : ∀ d : ℕ, FiniteDimensional ℂ (boundedDegreeSpan2 g M d) ∧
      Module.finrank ℂ (boundedDegreeSpan2 g M d) ≤ C * (d + 1) ^ n) (D : ℕ) :
    FiniteDimensional ℂ (thetaDegreeFiltration g M D) ∧ Module.finrank ℂ (thetaDegreeFiltration g M D) ≤ D * (C * D ^ n) := by
  induction D with
  | zero =>
    rw [thetaDegreeFiltration_zero]
    exact ⟨inferInstance, by simp⟩
  | succ D ih =>
    obtain ⟨hfin, hle⟩ := ih
    obtain ⟨hC2, hle'⟩ := hC D
    rw [thetaDegreeFiltration_succ]
    refine ⟨inferInstance, (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_⟩
    have hp : D ^ n ≤ (D + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ D) n
    calc Module.finrank ℂ (thetaDegreeFiltration g M D) + Module.finrank ℂ (boundedDegreeSpan2 g M D)
        ≤ D * (C * D ^ n) + C * (D + 1) ^ n := add_le_add hle hle'
      _ ≤ D * (C * (D + 1) ^ n) + C * (D + 1) ^ n := by gcongr
      _ = (D + 1) * (C * (D + 1) ^ n) := by ring

private theorem mul_mem_thetaDegreeFiltration {M A B : ℕ} {F G : SiegelChartAlgebra g} (hF : F ∈ thetaDegreeFiltration g M A)
    (hG : G ∈ thetaDegreeFiltration g M B) : F * G ∈ thetaDegreeFiltration g M (A + B) := by
  have h : thetaDegreeFiltration g M A * thetaDegreeFiltration g M B ≤ thetaDegreeFiltration g M (A + B) := by
    rw [thetaDegreeFiltration, thetaDegreeFiltration, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨F, ⟨hF, e, he, hd⟩, G, ⟨hG, e', hGSpec, hd'⟩, rfl⟩
    exact mem_thetaDegreeFiltration_of_homogeneous (mul_mem hF hG) (hd.mul hd') (by omega)
  exact h (Submodule.mul_mem_mul hF hG)

private theorem one_mem_thetaDegreeFiltration (g M : ℕ) : (1 : SiegelChartAlgebra g) ∈ thetaDegreeFiltration g M 1 :=
  mem_thetaDegreeFiltration_of_homogeneous (one_mem _) (by simpa using is_homogeneous_in_scale_const (g := g) 1) Nat.zero_lt_one

private theorem pow_mem_thetaDegreeFiltration {M D : ℕ} {F : SiegelChartAlgebra g} (hF : F ∈ thetaDegreeFiltration g M D) (a : ℕ) :
    F ^ a ∈ thetaDegreeFiltration g M (D * a + 1) := by
  induction a with
  | zero => simpa using one_mem_thetaDegreeFiltration g M
  | succ a ih =>
    rw [pow_succ]
    have h := mul_mem_thetaDegreeFiltration ih hF
    rwa [show D * a + 1 + D = D * (a + 1) + 1 by ring] at h

private theorem exists_mem_thetaDegreeFiltration {M : ℕ} {F : SiegelChartAlgebra g} (hF : F ∈ thetaGeneratorAlgebra g M) :
    ∃ D, F ∈ thetaDegreeFiltration g M D := by
  rw [thetaGeneratorAlgebra] at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    obtain ⟨D, G, hG, rfl⟩ := theta_jacobian_homogeneous_decomp g M F hF
    exact ⟨D, Submodule.sum_mem _ fun d hd => mem_thetaDegreeFiltration_of_homogeneous (hG d).1 (hG d).2 (Finset.mem_range.1 hd)⟩
  | algebraMap c =>
    refine ⟨1, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (one_mem_thetaDegreeFiltration g M)
  | add F G _ _ hF hG =>
    obtain ⟨A, hA⟩ := hF
    obtain ⟨B, hB⟩ := hG
    exact ⟨A + B, add_mem (thetaDegreeFiltration_mono (Nat.le_add_right A B) hA)
      (thetaDegreeFiltration_mono (Nat.le_add_left B A) hB)⟩
  | mul F G _ _ hF hG =>
    obtain ⟨A, hA⟩ := hF
    obtain ⟨B, hB⟩ := hG
    exact ⟨A + B, mul_mem_thetaDegreeFiltration hA hB⟩

private theorem normalization_form_mem_filtration_two {M : ℕ} (N : ThetaNormalization g M) (i : ExtendedSymmetricIndex g) :
    N.normalizedGenerator i ∈ thetaDegreeFiltration g M 2 :=
  Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
    (mem_thetaDegreeFiltration_of_homogeneous (theta_constant_mem_jacobian_algebra M a) (scaled_theta_constant_homogeneous M a) one_lt_two)

private theorem monomial_mem_thetaDegreeFiltration {M : ℕ} (N : ThetaNormalization g M) (k : ℕ)
    (f : ExtendedSymmetricIndex g → Fin (k + 1)) :
    ∏ i, N.normalizedGenerator i ^ (f i : ℕ) ∈ thetaDegreeFiltration g M (Fintype.card (ExtendedSymmetricIndex g) * (2 * k + 1) + 1) := by
  classical
  have key : ∀ s : Finset (ExtendedSymmetricIndex g),
      ∏ i ∈ s, N.normalizedGenerator i ^ (f i : ℕ) ∈ thetaDegreeFiltration g M (s.card * (2 * k + 1) + 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using one_mem_thetaDegreeFiltration g M
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have hTriplePow : N.normalizedGenerator a ^ (f a : ℕ) ∈ thetaDegreeFiltration g M (2 * k + 1) :=
        thetaDegreeFiltration_mono (by have := (f a).is_lt; omega) (pow_mem_thetaDegreeFiltration (normalization_form_mem_filtration_two N a) (f a))
      have h := mul_mem_thetaDegreeFiltration hTriplePow ih
      refine thetaDegreeFiltration_mono (le_of_eq ?_) h
      ring
  exact key Finset.univ

private theorem card_le_of_linearIndependent {M C : ℕ}
    (hC : ∀ d : ℕ, FiniteDimensional ℂ (boundedDegreeSpan2 g M d) ∧
      Module.finrank ℂ (boundedDegreeSpan2 g M d) ≤ C * (d + 1) ^ Fintype.card (SymmetricIndex g))
    (N : ThetaNormalization g M) {ι : Type*} [Fintype ι] (y : ι → SiegelChartAlgebra g)
    (hy : ∀ i, y i ∈ thetaGeneratorAlgebra g M)
    (hind : ∀ p : ι → MvPolynomial (ExtendedSymmetricIndex g) ℂ,
      ∑ i, MvPolynomial.aeval N.normalizedGenerator (p i) * y i = 0 → ∀ i, p i = 0) :
    Fintype.card ι ≤ C * (2 * Fintype.card (ExtendedSymmetricIndex g) + 1) ^ Fintype.card (ExtendedSymmetricIndex g) := by
  classical
  choose D hD using fun i => exists_mem_thetaDegreeFiltration (hy i)
  set k := ∑ i, D i with hk
  set m := Fintype.card (ExtendedSymmetricIndex g) with hm
  set n := Fintype.card (SymmetricIndex g) with hn
  have hmn : m = n + 1 := by simp [hm, hn]
  set L := m * (2 * k + 1) + 1 + k with hL
  let v : (ExtendedSymmetricIndex g → Fin (k + 1)) × ι → SiegelChartAlgebra g := fun p => (∏ i, N.normalizedGenerator i ^ (p.1 i : ℕ)) * y p.2
  have hvMem : ∀ p, v p ∈ thetaDegreeFiltration g M L := fun p =>
    mul_mem_thetaDegreeFiltration (monomial_mem_thetaDegreeFiltration N k p.1)
      (thetaDegreeFiltration_mono (Finset.single_le_sum (fun j _ => Nat.zero_le (D j)) (Finset.mem_univ p.2)) (hD p.2))
  let e : (ExtendedSymmetricIndex g → Fin (k + 1)) → (ExtendedSymmetricIndex g →₀ ℕ) := fun f =>
    Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)
  have he : Function.Injective e := by
    intro f f' h
    funext i
    exact Fin.ext (by simpa [e] using DFunLike.congr_fun h i)
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    let q : ι → MvPolynomial (ExtendedSymmetricIndex g) ℂ := fun i => ∑ f, MvPolynomial.monomial (e f) (c (f, i))
    have hq : ∑ i, MvPolynomial.aeval N.normalizedGenerator (q i) * y i = 0 := by
      rw [← hc, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Algebra.smul_def,
        mul_assoc]
      simp [e, v]
    have h := congrArg (fun r : MvPolynomial (ExtendedSymmetricIndex g) ℂ => r.coeff (e p.1)) (hind q hq p.2)
    simpa [q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, he.eq_iff] using h
  obtain ⟨hfin, hle⟩ := finrank_thetaDegreeFiltration_le hC L
  have hw : LinearIndependent ℂ (fun p => (⟨v p, hvMem p⟩ : thetaDegreeFiltration g M L)) :=
    LinearIndependent.of_comp (thetaDegreeFiltration g M L).subtype hli
  have hcard := hw.fintype_card_le_finrank
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hcard
  have hLLe : L ≤ (2 * m + 1) * (k + 1) := by rw [hL]; nlinarith
  have h1 : (k + 1) ^ m * Fintype.card ι ≤ C * L ^ m := by
    calc (k + 1) ^ m * Fintype.card ι ≤ L * (C * L ^ n) := hcard.trans hle
      _ = C * L ^ m := by rw [hmn, pow_succ]; ring
  have h2 : C * L ^ m ≤ C * (2 * m + 1) ^ m * (k + 1) ^ m := by
    rw [mul_assoc, ← mul_pow]
    gcongr
  have hpos : 0 < (k + 1) ^ m := by positivity
  have h3 : (k + 1) ^ m * Fintype.card ι ≤ (k + 1) ^ m * (C * (2 * m + 1) ^ m) := by
    calc (k + 1) ^ m * Fintype.card ι ≤ C * (2 * m + 1) ^ m * (k + 1) ^ m := h1.trans h2
      _ = (k + 1) ^ m * (C * (2 * m + 1) ^ m) := by ring
  exact Nat.le_of_mul_le_mul_left h3 hpos

universe u in
private theorem module_finite_of_bounded_independent {P : Type*} {A : Type u} [CommRing P] [IsDomain P] [IsIntegrallyClosed P]
    [IsNoetherianRing P] [CharZero P] [CommRing A] [IsDomain A] [Algebra P A]
    (hinj : Function.Injective (algebraMap P A)) (hint : ∀ a : A, IsIntegral P a) (n : ℕ)
    (hRankBound11 : ∀ (ι : Type u) [Fintype ι] (y : ι → A),
      (∀ p : ι → P, ∑ i, p i • y i = 0 → ∀ i, p i = 0) → Fintype.card ι ≤ n) :
    Module.Finite P A := by
  classical
  have hInj : Function.Injective (algebraMap A (FractionRing A)) := IsFractionRing.injective A _
  have hPL : Function.Injective (algebraMap P (FractionRing A)) := by
    rw [IsScalarTower.algebraMap_eq P A (FractionRing A)]
    exact hInj.comp hinj
  have : FaithfulSMul P (FractionRing A) := (faithfulSMul_iff_algebraMap_injective _ _).2 hPL
  let _ : Algebra (FractionRing P) (FractionRing A) := FractionRing.liftAlgebra P _
  have : CharZero (FractionRing P) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective P (FractionRing P))
  have hfd : FiniteDimensional (FractionRing P) (FractionRing A) := by
    refine Module.rank_lt_aleph0_iff.1
      ((rank_le (n := n) fun s hs => ?_).trans_lt (Cardinal.natCast_lt_aleph0))
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A) s
    choose z hz using hb
    have hbNe : algebraMap A (FractionRing A) b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
    have hc := hRankBound11 s (fun x => z x x.2) fun p hp x => ?_
    · simpa using hc
    apply IsFractionRing.injective P (FractionRing P)
    rw [map_zero]
    refine Fintype.linearIndependent_iff.1 hs (fun x => algebraMap P (FractionRing P) (p x)) ?_ x
    have h1 := congrArg (algebraMap A (FractionRing A)) hp
    rw [map_sum, map_zero] at h1
    apply mul_right_injective₀ hbNe
    simp only [mul_zero, Finset.mul_sum]
    rw [← h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Algebra.smul_def (p x), map_mul, hz x x.2, Algebra.smul_def (b : A) (x : FractionRing A),
      ← IsScalarTower.algebraMap_apply P A (FractionRing A),
      IsScalarTower.algebraMap_apply P (FractionRing P) (FractionRing A), Algebra.smul_def]
    ring
  have : Module.Finite P (integralClosure P (FractionRing A)) :=
    IsIntegralClosure.finite P (FractionRing P) (FractionRing A) (integralClosure P (FractionRing A))
  let ψ : A →ₗ[P] integralClosure P (FractionRing A) :=
    { toFun := fun a => ⟨algebraMap A (FractionRing A) a, (hint a).map (IsScalarTower.toAlgHom P A _)⟩
      map_add' := fun a b => Subtype.ext (map_add _ a b)
      map_smul' := fun r a => Subtype.ext (by
        simp [Algebra.smul_def, IsScalarTower.algebraMap_apply P A (FractionRing A)]) }
  have hψ : Function.Injective ψ := fun a b hab => hInj (congrArg Subtype.val hab)
  have : IsNoetherian P A := isNoetherian_of_ker_bot ψ (LinearMap.ker_eq_bot.2 hψ)
  exact Module.IsNoetherian.finite P A

private theorem finiteType_of_integral_over_normalization {M C : ℕ}
    (hC : ∀ d : ℕ, FiniteDimensional ℂ (boundedDegreeSpan2 g M d) ∧
      Module.finrank ℂ (boundedDegreeSpan2 g M d) ≤ C * (d + 1) ^ Fintype.card (SymmetricIndex g))
    (N : ThetaNormalization g M)
    (hν : ∀ y ∈ thetaGeneratorAlgebra g M, ∃ ν : Polynomial (MvPolynomial (ExtendedSymmetricIndex g) ℂ), ν.Monic ∧
      Polynomial.eval₂ (MvPolynomial.aeval N.normalizedGenerator).toRingHom y ν = 0) :
    Algebra.FiniteType ℂ (thetaGeneratorAlgebra g M) := by
  classical
  have hBasisMem5 : ∀ i, N.normalizedGenerator i ∈ thetaGeneratorAlgebra g M := fun i =>
    Subalgebra.sum_mem _ fun a _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (theta_constant_mem_jacobian_algebra M a)) _
  let φ : MvPolynomial (ExtendedSymmetricIndex g) ℂ →ₐ[ℂ] thetaGeneratorAlgebra g M :=
    MvPolynomial.aeval fun i => (⟨N.normalizedGenerator i, hBasisMem5 i⟩ : thetaGeneratorAlgebra g M)
  have hcomp : (thetaGeneratorAlgebra g M).val.comp φ = MvPolynomial.aeval N.normalizedGenerator :=
    MvPolynomial.algHom_ext fun i => by simp [φ]
  have hPhiEval : ∀ p, (φ p : SiegelChartAlgebra g) = MvPolynomial.aeval N.normalizedGenerator p := fun p =>
    congrArg (fun ψ : MvPolynomial (ExtendedSymmetricIndex g) ℂ →ₐ[ℂ] SiegelChartAlgebra g => ψ p) hcomp
  have hPhiInj : Function.Injective φ := by
    intro p q hpq
    have h := congrArg (fun a : thetaGeneratorAlgebra g M => (a : SiegelChartAlgebra g)) hpq
    simp only [hPhiEval] at h
    exact N.algIndep h
  let _ : Algebra (MvPolynomial (ExtendedSymmetricIndex g) ℂ) (thetaGeneratorAlgebra g M) := φ.toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (ExtendedSymmetricIndex g) ℂ) (thetaGeneratorAlgebra g M) :=
    IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have hint : ∀ a : thetaGeneratorAlgebra g M, IsIntegral (MvPolynomial (ExtendedSymmetricIndex g) ℂ) a := by
    intro a
    obtain ⟨ν, hNuMem5, hKeyProp2⟩ := hν a a.2
    refine ⟨ν, hNuMem5, Subtype.ext ?_⟩
    have h1 := Polynomial.hom_eval₂ ν (algebraMap (MvPolynomial (ExtendedSymmetricIndex g) ℂ) (thetaGeneratorAlgebra g M))
      (thetaGeneratorAlgebra g M).val.toRingHom a
    have hCompEq : (thetaGeneratorAlgebra g M).val.toRingHom.comp (algebraMap (MvPolynomial (ExtendedSymmetricIndex g) ℂ) (thetaGeneratorAlgebra g M)) =
        (MvPolynomial.aeval N.normalizedGenerator).toRingHom :=
      RingHom.ext hPhiEval
    change (thetaGeneratorAlgebra g M).val.toRingHom
      (Polynomial.eval₂ (algebraMap (MvPolynomial (ExtendedSymmetricIndex g) ℂ) (thetaGeneratorAlgebra g M)) a ν) = 0
    rw [h1, hCompEq]
    exact hKeyProp2
  have : Module.Finite (MvPolynomial (ExtendedSymmetricIndex g) ℂ) (thetaGeneratorAlgebra g M) :=
    module_finite_of_bounded_independent hPhiInj hint _ fun ι _ y hy => by
      refine card_le_of_linearIndependent hC N (fun i => (y i : SiegelChartAlgebra g)) (fun i => (y i).2) fun p hp => hy p ?_
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero, ← hp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, MulMemClass.coe_mul]
      exact congrArg (· * (y i : SiegelChartAlgebra g)) (hPhiEval (p i))
  exact Algebra.FiniteType.trans (S := MvPolynomial (ExtendedSymmetricIndex g) ℂ) inferInstance inferInstance

theorem thetaGeneratorAlgebra_finiteType {g M : ℕ} {c : ℝ} (hL : IsAdmissibleThetaLevel g c M) :
    Algebra.FiniteType ℂ (thetaGeneratorAlgebra g M) := by
  obtain ⟨N⟩ := nonempty_theta_normalization hL
  obtain ⟨C, hC⟩ := finrank_homogeneous_le_poly hL
  refine finiteType_of_integral_over_normalization hC N fun y hy => ?_
  obtain ⟨ν, δ, hNuMem5, -, hKeyProp2, -⟩ := ThetaNormalization.exists_monic_relation_with_lifts hL N y hy
  exact ⟨ν, hNuMem5, hKeyProp2⟩

theorem eventually_thetaGeneratorAlgebra_finiteType (h : UniformThetaChartReduction) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    Algebra.FiniteType ℂ (thetaGeneratorAlgebra g M) := by
  obtain ⟨c, M₀, hAdmissible52⟩ := exists_eventually_admissible_level h g
  exact ⟨M₀, fun M hM hMPos10 h4 => thetaGeneratorAlgebra_finiteType (hAdmissible52 M hM hMPos10 h4)⟩

private abbrev rationalThetaConstantAlgebra (g M : ℕ) : Subalgebra ℚ (SiegelChartAlgebra g) :=
  Algebra.adjoin ℚ (Set.range (thetaGenerator (g := g) M))

private theorem discriminantTwistRoot_isPrimitiveRoot {M : ℕ} (hM : 0 < M) : IsPrimitiveRoot (thetaRootOfUnity M) (8 * M ^ 2) := by
  have hN : 8 * M ^ 2 ≠ 0 := by positivity
  have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) hN
  rw [thetaRootOfUnity]
  convert h using 3
  push_cast
  ring

private theorem root_field_mem_root_algebra {M : ℕ} (hM : 0 < M) (k : IntermediateField.adjoin ℚ {thetaRootOfUnity M}) :
    (k : ℂ) ∈ Algebra.adjoin ℚ {thetaRootOfUnity M} := by
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    ((discriminantTwistRoot_isPrimitiveRoot hM).isIntegral (by positivity)).tower_top.isAlgebraic]
  exact k.2

private theorem algebraMap_mem_of_root_mem {M : ℕ} {S : Subalgebra ℚ (SiegelChartAlgebra g)}
    (hS : algebraMap ℂ (SiegelChartAlgebra g) (thetaRootOfUnity M) ∈ S) {k : ℂ} (hk : k ∈ Algebra.adjoin ℚ {thetaRootOfUnity M}) :
    algebraMap ℂ (SiegelChartAlgebra g) k ∈ S := by
  induction hk using Algebra.adjoin_induction with
  | mem k hk => rwa [Set.mem_singleton_iff.1 hk]
  | algebraMap q =>
    rw [← IsScalarTower.algebraMap_apply]
    exact S.algebraMap_mem q
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

private theorem mem_span_root_field_of_mem_span {M : ℕ} (hM : 0 < M) {T : Set (SiegelChartAlgebra g)} (hT : T ⊆ thetaJacobianAlgebra g M)
    {y : SiegelChartAlgebra g} (hy : y ∈ thetaJacobianAlgebra g M) (hyT : y ∈ Submodule.span ℂ T) :
    y ∈ Submodule.span (IntermediateField.adjoin ℚ {thetaRootOfUnity M}) T := by
  classical
  set K := IntermediateField.adjoin ℚ {thetaRootOfUnity M}
  obtain ⟨b, hbSub, hGenerators4, hli⟩ := exists_linearIndependent K T
  by_contra hnot
  rw [← hGenerators4] at hnot
  have hyb : y ∉ b := fun h => hnot (Submodule.subset_span h)
  have hInsertIndep : LinearIndepOn K id (insert y b) := (linearIndepOn_id_insert hyb).2 ⟨hli, hnot⟩
  have hmem : ∀ x : (insert y b : Set (SiegelChartAlgebra g)), (x : SiegelChartAlgebra g) ∈ thetaJacobianAlgebra g M := by
    rintro ⟨x, hx | hx⟩
    · exact hx ▸ hy
    · exact hT (hbSub hx)
  have hC : LinearIndepOn ℂ id (insert y b) := level_structure_scalar_descent hM _ _ hmem hInsertIndep
  refine ((linearIndepOn_id_insert hyb).1 hC).2 ((Submodule.span_le.2 fun x hx => ?_) hyT)
  have hx : x ∈ Submodule.span K b := hGenerators4 ▸ Submodule.subset_span hx
  exact Submodule.span_le_restrictScalars K ℂ b hx

private theorem isIntegral_of_power_relation {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] {y : B} {m : ℕ}
    (c : ℕ → B) (hc : ∀ i, c i ∈ integralClosure R B) (hy : y ^ m = ∑ i ∈ Finset.range m, c i * y ^ i) :
    IsIntegral R y := by
  let c' : Fin m → integralClosure R B := fun j => -⟨c j, hc j⟩
  have hyA : IsIntegral (integralClosure R B) y := by
    refine ⟨Polynomial.X ^ m + ∑ j : Fin m, Polynomial.C (c' j) * Polynomial.X ^ (j : ℕ),
      Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt c'), ?_⟩
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C]
    rw [hy, Finset.sum_range, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    change c j * y ^ (j : ℕ) + ((-⟨c j, hc j⟩ : integralClosure R B) : B) * y ^ (j : ℕ) = 0
    rw [NegMemClass.coe_neg, neg_mul, add_neg_cancel]
  exact isIntegral_trans y hyA

private theorem mem_integralClosure_thetaConstants {M : ℕ} (hM : 0 < M) (N : ThetaNormalization g M)
    (hν : ∀ y ∈ thetaGeneratorAlgebra g M, ∃ ν : Polynomial (MvPolynomial (ExtendedSymmetricIndex g) ℂ), ν.Monic ∧
      Polynomial.eval₂ (MvPolynomial.aeval N.normalizedGenerator).toRingHom y ν = 0)
    {y : SiegelChartAlgebra g} (hy : y ∈ thetaJacobianAlgebra g M) : y ∈ integralClosure (rationalThetaConstantAlgebra g M) (SiegelChartAlgebra g) := by
  classical
  obtain ⟨ν, hNuMem5, hKeyProp2⟩ := hν y (Algebra.subset_adjoin hy)
  set m := ν.natDegree
  have hGeneratorsSubset : (rationalThetaConstantAlgebra g M : Set (SiegelChartAlgebra g)) ⊆ thetaJacobianAlgebra g M :=
    Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact theta_constant_mem_jacobian_algebra M a)
  have hAevalMem : ∀ p : MvPolynomial (ExtendedSymmetricIndex g) ℂ,
      MvPolynomial.aeval N.normalizedGenerator p ∈ Submodule.span ℂ (rationalThetaConstantAlgebra g M : Set (SiegelChartAlgebra g)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (Submodule.subset_span (one_mem _))
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      have hf : N.normalizedGenerator i ∈ Submodule.span ℂ (rationalThetaConstantAlgebra g M : Set (SiegelChartAlgebra g)) :=
        Submodule.sum_mem _ fun a _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span (Algebra.subset_adjoin ⟨a, rfl⟩))
      have h := Submodule.mul_mem_mul hp hf
      rw [Submodule.span_mul_span] at h
      refine Submodule.span_mono ?_ h
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact mul_mem ha hb
  let T : Set (SiegelChartAlgebra g) := {z | ∃ r ∈ rationalThetaConstantAlgebra g M, ∃ i < m, z = r * y ^ i}
  have hT : T ⊆ thetaJacobianAlgebra g M := by
    rintro _ ⟨r, hr, i, -, rfl⟩
    exact mul_mem (hGeneratorsSubset hr) (pow_mem hy i)
  have hSpanProp : ∀ z ∈ Submodule.span ℂ (rationalThetaConstantAlgebra g M : Set (SiegelChartAlgebra g)), ∀ i < m,
      z * y ^ i ∈ Submodule.span ℂ T := by
    intro z hz i hi
    induction hz using Submodule.span_induction with
    | mem r hr => exact Submodule.subset_span ⟨r, hr, i, hi, rfl⟩
    | zero => rw [zero_mul]; exact zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
  have hyT : y ^ m ∈ Submodule.span ℂ T := by
    rw [hNuMem5.as_sum, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at hKeyProp2
    rw [eq_neg_of_add_eq_zero_left hKeyProp2]
    refine neg_mem (Submodule.sum_mem _ fun i hi => ?_)
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    exact hSpanProp _ (hAevalMem _) i (Finset.mem_range.1 hi)
  have hIntegral64 := mem_span_root_field_of_mem_span hM hT (pow_mem hy m) hyT
  have hRA : ∀ r ∈ rationalThetaConstantAlgebra g M, r ∈ integralClosure (rationalThetaConstantAlgebra g M) (SiegelChartAlgebra g) :=
    fun r hr => isIntegral_algebraMap (x := (⟨r, hr⟩ : rationalThetaConstantAlgebra g M))
  have hIntegral : algebraMap ℂ (SiegelChartAlgebra g) (thetaRootOfUnity M) ∈ integralClosure (rationalThetaConstantAlgebra g M) (SiegelChartAlgebra g) := by
    have h := ((discriminantTwistRoot_isPrimitiveRoot hM).isIntegral (by positivity)).map
      (algebraMap ℂ (SiegelChartAlgebra g)).toIntAlgHom
    exact h.tower_top
  have hsum : ∀ z ∈ Submodule.span (IntermediateField.adjoin ℚ {thetaRootOfUnity M}) T,
      ∃ c : ℕ → SiegelChartAlgebra g, (∀ i, c i ∈ integralClosure (rationalThetaConstantAlgebra g M) (SiegelChartAlgebra g)) ∧
        z = ∑ i ∈ Finset.range m, c i * y ^ i := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨r, hr, i, hi, rfl⟩ := hz
      refine ⟨fun j => if j = i then r else 0, fun j => ?_, ?_⟩
      · show (if j = i then r else 0) ∈ integralClosure (rationalThetaConstantAlgebra g M) (SiegelChartAlgebra g)
        split_ifs
        · exact hRA r hr
        · exact zero_mem _
      · simp [Finset.mem_range.2 hi]
    | zero => exact ⟨0, fun _ => zero_mem _, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨c, hc, rfl⟩ := ha
      obtain ⟨c', hc', rfl⟩ := hb
      exact ⟨c + c', fun i => add_mem (hc i) (hc' i), by simp [add_mul, Finset.sum_add_distrib]⟩
    | smul k a _ ha =>
      obtain ⟨c, hc, rfl⟩ := ha
      have hk : algebraMap ℂ (SiegelChartAlgebra g) (k : ℂ) ∈ integralClosure (rationalThetaConstantAlgebra g M) (SiegelChartAlgebra g) :=
        algebraMap_mem_of_root_mem (S := (integralClosure (rationalThetaConstantAlgebra g M) (SiegelChartAlgebra g)).restrictScalars ℚ) hIntegral
          (root_field_mem_root_algebra hM k)
      refine ⟨fun i => algebraMap ℂ (SiegelChartAlgebra g) (k : ℂ) * c i, fun i => mul_mem hk (hc i), ?_⟩
      change algebraMap ℂ (SiegelChartAlgebra g) (k : ℂ) * _ = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  obtain ⟨c, hc, hcSum⟩ := hsum _ hIntegral64
  exact isIntegral_of_power_relation c hc hcSum

private theorem exists_finite_rational_generators2 {M : ℕ} (hM : 0 < M) (hfin : Algebra.FiniteType ℂ (thetaGeneratorAlgebra g M)) :
    ∃ G : Finset (SiegelChartAlgebra g), (G : Set (SiegelChartAlgebra g)) ⊆ thetaJacobianAlgebra g M ∧
      thetaJacobianAlgebra g M ≤ Algebra.adjoin ℚ (G : Set (SiegelChartAlgebra g)) := by
  classical
  obtain ⟨t, ht⟩ := hfin.out
  have hGenerators4 : ∀ a : thetaGeneratorAlgebra g M, ∃ T : Finset (SiegelChartAlgebra g), (T : Set (SiegelChartAlgebra g)) ⊆ thetaJacobianAlgebra g M ∧
      (a : SiegelChartAlgebra g) ∈ Submodule.span ℂ (T : Set (SiegelChartAlgebra g)) := by
    intro a
    have ha : (a : SiegelChartAlgebra g) ∈ Algebra.adjoin ℂ (thetaJacobianAlgebra g M : Set (SiegelChartAlgebra g)) := a.2
    have hClosureEq : Submonoid.closure (thetaJacobianAlgebra g M : Set (SiegelChartAlgebra g)) = (thetaJacobianAlgebra g M).toSubmonoid :=
      Submonoid.closure_eq (thetaJacobianAlgebra g M).toSubmonoid
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, hClosureEq] at ha
    exact Submodule.mem_span_finite_of_mem_span ha
  choose T hT hAdjoin8 using hGenerators4
  set S := t.biUnion T
  have hS : (S : Set (SiegelChartAlgebra g)) ⊆ thetaJacobianAlgebra g M := by
    intro x hx
    obtain ⟨a, -, hxa⟩ := Finset.mem_biUnion.1 hx
    exact hT a hxa
  have hCS : thetaGeneratorAlgebra g M ≤ Algebra.adjoin ℂ (S : Set (SiegelChartAlgebra g)) := by
    intro y hy
    have hy' : (⟨y, hy⟩ : thetaGeneratorAlgebra g M) ∈ Algebra.adjoin ℂ (t : Set (thetaGeneratorAlgebra g M)) :=
      ht ▸ Algebra.mem_top
    have hyMap : y ∈ (Algebra.adjoin ℂ (t : Set (thetaGeneratorAlgebra g M))).map (thetaGeneratorAlgebra g M).val :=
      Subalgebra.mem_map.2 ⟨_, hy', rfl⟩
    rw [AlgHom.map_adjoin] at hyMap
    refine Algebra.adjoin_le ?_ hyMap
    rintro _ ⟨a, ha, rfl⟩
    exact (Submodule.span_le (p := Subalgebra.toSubmodule (Algebra.adjoin ℂ (S : Set (SiegelChartAlgebra g))))).2
      (fun x hx => Algebra.subset_adjoin (Finset.mem_biUnion.2 ⟨a, ha, hx⟩)) (hAdjoin8 a)
  set ζ := algebraMap ℂ (SiegelChartAlgebra g) (thetaRootOfUnity M)
  refine ⟨insert ζ S, ?_, ?_⟩
  · rw [Finset.coe_insert]
    exact Set.insert_subset (twist_root_mem_jacobian_algebra M) hS
  have hClosureLe : Submonoid.closure (S : Set (SiegelChartAlgebra g)) ≤
      (Algebra.adjoin ℚ ((insert ζ S : Finset (SiegelChartAlgebra g)) : Set (SiegelChartAlgebra g))).toSubmonoid :=
    Submonoid.closure_le.2 fun x hx => Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_insert_of_mem hx))
  have hζ : ζ ∈ Algebra.adjoin ℚ ((insert ζ S : Finset (SiegelChartAlgebra g)) : Set (SiegelChartAlgebra g)) :=
    Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_insert_self ζ S))
  intro y hy
  have hyAdjoin : y ∈ Algebra.adjoin ℂ (S : Set (SiegelChartAlgebra g)) := hCS (Algebra.subset_adjoin hy)
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hyAdjoin
  obtain ⟨U, hUSub, hyU⟩ := Submodule.mem_span_finite_of_mem_span hyAdjoin
  have hUSubset : (U : Set (SiegelChartAlgebra g)) ⊆ thetaJacobianAlgebra g M := fun x hx =>
    (Submonoid.closure_le.2 hS : Submonoid.closure (S : Set (SiegelChartAlgebra g)) ≤ (thetaJacobianAlgebra g M).toSubmonoid) (hUSub hx)
  have hIntegral64 := mem_span_root_field_of_mem_span hM hUSubset hy hyU
  clear hy hyAdjoin hyU
  induction hIntegral64 using Submodule.span_induction with
  | mem x hx => exact hClosureLe (hUSub hx)
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul k x _ hx =>
    change algebraMap ℂ (SiegelChartAlgebra g) (k : ℂ) * x ∈ _
    exact mul_mem (algebraMap_mem_of_root_mem hζ (root_field_mem_root_algebra hM k)) hx

theorem thetaJacobianModuleFinite_of_admissible {g M : ℕ} {c : ℝ} (hL : IsAdmissibleThetaLevel g c M) : thetaJacobianModuleFinite g M := by
  classical
  have hMPos10 : 0 < M := hL.scaled_adjoint_product_nonneg
  obtain ⟨N⟩ := nonempty_theta_normalization hL
  have hν : ∀ y ∈ thetaGeneratorAlgebra g M, ∃ ν : Polynomial (MvPolynomial (ExtendedSymmetricIndex g) ℂ), ν.Monic ∧
      Polynomial.eval₂ (MvPolynomial.aeval N.normalizedGenerator).toRingHom y ν = 0 := fun y hy => by
    obtain ⟨ν, δ, hNuMem5, -, hKeyProp2, -⟩ := ThetaNormalization.exists_monic_relation_with_lifts hL N y hy
    exact ⟨ν, hNuMem5, hKeyProp2⟩
  obtain ⟨G, hGFirst, hGSecond⟩ := exists_finite_rational_generators2 hMPos10 (thetaGeneratorAlgebra_finiteType hL)
  obtain ⟨s, hs⟩ := fg_adjoin_of_finite (R := rationalThetaConstantAlgebra g M) G.finite_toSet
    fun x hx => mem_integralClosure_thetaConstants hMPos10 N hν (hGFirst hx)
  refine ⟨s, ?_⟩
  rw [hs, Subalgebra.coe_toSubmodule]
  ext y
  constructor
  · intro hy
    have hsub : (G : Set (SiegelChartAlgebra g)) ⊆
        ((Algebra.adjoin (rationalThetaConstantAlgebra g M) (G : Set (SiegelChartAlgebra g))).restrictScalars ℚ : Set (SiegelChartAlgebra g)) :=
      Algebra.subset_adjoin
    exact Algebra.adjoin_le hsub (hGSecond hy)
  · intro hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact hGFirst hx
    | algebraMap r =>
      exact Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact theta_constant_mem_jacobian_algebra M a) r.2
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb

theorem eventually_thetaJacobianModuleFinite (h : UniformThetaChartReduction) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    thetaJacobianModuleFinite g M := by
  obtain ⟨c, M₀, hAdmissible52⟩ := exists_eventually_admissible_level h g
  exact ⟨M₀, fun M hM hMPos10 h4 => thetaJacobianModuleFinite_of_admissible (hAdmissible52 M hM hMPos10 h4)⟩

end ArithmeticCore.AbelianHeights2
