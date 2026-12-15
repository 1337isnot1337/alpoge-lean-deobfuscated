/- Reading edition
Bounds cyclotomic coefficients, identifies specialized equation ideals, and uses
weight-zero projection and colon criteria to show two chosen elements form a regular
sequence modulo the special ideal.
-/

module
public import P.AbelianHeights.C.CyclotomicSpecializationPrimality
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 Fintype
open scoped Nat Pointwise

variable {g M : ℕ}

private theorem bounded_mono193 {σ : Type} {a b : ℕ} (hab : a ≤ b) {F : MvPolynomial σ ℤ} (h : Bounded2 a F) :
    Bounded2 b F :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem bounded_X {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : Bounded2 b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_X i).le.trans hb, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (hab : a ≤ b)
    (h : AlgOfSize2 a y x) : AlgOfSize2 b y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, bounded_mono193 hab hb, hz⟩

private theorem cyclotomic_coeff_natAbs_le {n : ℕ} (hn : 0 < n) (i : ℕ) :
    ((Polynomial.cyclotomic n ℤ).coeff i).natAbs ≤ 2 ^ n := by
  have hm := Polynomial.cyclotomic.monic n ℤ
  have hroots : ∀ z ∈ ((Polynomial.cyclotomic n ℤ).map (Int.castRingHom ℂ)).roots, ‖z‖ ≤ 1 := by
    intro z hz
    rw [Polynomial.map_cyclotomic] at hz
    have : NeZero (n : ℂ) := ⟨by exact_mod_cast hn.ne'⟩
    rw [Polynomial.mem_roots (Polynomial.cyclotomic_ne_zero n ℂ), Polynomial.isRoot_cyclotomic_iff] at hz
    exact (hz.norm'_eq_one hn.ne').le
  have h := Polynomial.coeff_le_of_roots_le i hm (IsAlgClosed.splits _) hroots
  rw [Polynomial.coeff_map, one_pow, one_mul, eq_intCast, Complex.norm_intCast] at h
  have h2 : (((Polynomial.cyclotomic n ℤ).natDegree.choose i : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num)
      ((Polynomial.natDegree_cyclotomic n ℤ).le.trans (Nat.totient_le n)))
  have h3 : (((Polynomial.cyclotomic n ℤ).coeff i).natAbs : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact h.trans h2
  exact_mod_cast h3

private def specializeHom (g : ℕ) : FunctionField3 g →+* ThetaFiberFractionField g := baseFractionToFiberField g

private theorem difference_equations_eq_ideal (P : NormalThetaPresentation g M) :
    differenceChartEquations (fun l => baseFractionToFiberField g (P.generator4 l)) = P.relationIdeal2 := by
  ext G
  have h : aeval (fun l => specializeHom g (P.generator4 l)) G = specializeHom g (aeval P.generator4 G) := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, aeval_X]
  change aeval (fun l => specializeHom g (P.generator4 l)) G = 0 ↔ _
  rw [h, map_eq_zero_iff _ (specializeHom g).injective, P.mem_relation_ideal_iff]

private theorem stableLead_eq_specialIdeal (P : NormalThetaPresentation g M) (k : Type) [Field k] (ω : k) :
    stableLead (fun l => baseFractionToFiberField g (P.generator4 l)) (X (Sum.inr P.root)) ω = specializedIdeal P k ω := by
  rw [stableLead, difference_equations_eq_ideal]
  rfl

private theorem aeval_eq_weighted_component_zero {σ R : Type*} [CommRing R] (w : σ → ℕ) (F : MvPolynomial σ R) :
    aeval (fun i => if w i = 0 then X i else 0) F = weightedHomogeneousComponent w 0 F := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [aeval_monomial, weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w u c rfl)]
    have hsum : Finsupp.weight w u = ∑ i ∈ u.support, u i * w i := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      rfl
    split_ifs with h
    · rw [monomial_eq, algebraMap_eq]
      congr 1
      refine Finsupp.prod_congr fun i hi => ?_
      have hProdZero : u i * w i = 0 := (Finset.sum_eq_zero_iff.1 (hsum ▸ h.symm)) i hi
      simp [(mul_eq_zero.1 hProdZero).resolve_left (Finsupp.mem_support_iff.1 hi)]
    · obtain ⟨i, hi, hw⟩ : ∃ i ∈ u.support, u i * w i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact h (hsum ▸ (Finset.sum_eq_zero hcon).symm)
      rw [Finsupp.prod, Finset.prod_eq_zero hi (by
        simp [right_ne_zero_of_mul hw, zero_pow (Finsupp.mem_support_iff.1 hi)]), mul_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq]

private theorem coordinate_has_loss_weight (P : NormalThetaPresentation g M) (s : P.PresentationVariable2) :
    IsHomogeneousFraction (P.lossWeight s) (P.generator4 s) := by
  cases s with
  | inl a => exact homogeneous_fraction_of_algebra_map (scaled_theta_constant_homogeneous M a)
  | inr y => exact P.weightSpec y

private def zeroWeightProjection (P : NormalThetaPresentation g M) (R : Type) [CommRing R] :
    MvPolynomial P.PresentationVariable2 R →ₐ[R] MvPolynomial P.PresentationVariable2 R :=
  aeval fun i => if P.lossWeight i = 0 then X i else 0

private theorem zero_weight_projection_mem_ideal (P : NormalThetaPresentation g M) {G : MvPolynomial P.PresentationVariable2 ℤ} (hG : G ∈ P.relationIdeal2) :
    zeroWeightProjection P ℤ G ∈ P.relationIdeal2 := by
  rw [zeroWeightProjection, aeval_eq_weighted_component_zero, P.mem_relation_ideal_iff]
  exact aeval_weighted_component_eq_zero (coordinate_has_loss_weight P) ((P.mem_relation_ideal_iff G).1 hG) 0

private theorem zero_weight_projection_eq_zero_of_pos (P : NormalThetaPresentation g M) {G : MvPolynomial P.PresentationVariable2 ℤ} {d : ℕ} (hd : 0 < d)
    (hG : G.IsWeightedHomogeneous P.lossWeight d) : zeroWeightProjection P ℤ G = 0 := by
  classical
  rw [zeroWeightProjection, aeval_eq_weighted_component_zero, weightedHomogeneousComponent_of_mem hG]
  simp [hd.ne]

private theorem zero_weight_projection_map_int (P : NormalThetaPresentation g M) (k : Type) [CommRing k] (G : MvPolynomial P.PresentationVariable2 ℤ) :
    zeroWeightProjection P k (MvPolynomial.map (Int.castRingHom k) G) =
      MvPolynomial.map (Int.castRingHom k) (zeroWeightProjection P ℤ G) := by
  set f := (zeroWeightProjection P k).toRingHom.comp (MvPolynomial.map (Int.castRingHom k))
  set f' := (MvPolynomial.map (Int.castRingHom k)).comp (zeroWeightProjection P ℤ).toRingHom
  have h : f = f' :=
    MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n)
      fun i => by
        simp only [f, f', zeroWeightProjection, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_X, aeval_X]
        split_ifs <;> simp
  exact RingHom.congr_fun h G

private theorem specialIdeal_le_comap_weightZero (P : NormalThetaPresentation g M) {k : Type} [Field k] (ω : k) :
    specializedIdeal P k ω ≤ (specializedIdeal P k ω).comap (zeroWeightProjection P k) := by
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro G hG
    rw [Ideal.mem_comap, Ideal.mem_comap, zero_weight_projection_map_int]
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (zero_weight_projection_mem_ideal P hG))
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    have h : zeroWeightProjection P k (MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - C ω) =
        MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - C ω := by
      simp [zeroWeightProjection, NormalThetaPresentation.lossWeight, P.genEq]
    rw [h]
    exact Ideal.mem_sup_right (Ideal.subset_span rfl)

private theorem span_weighted_homogeneous_pair_ne_top (P : NormalThetaPresentation g M) {k : Type} [Field k] (ω : k)
    [Nontrivial (MvPolynomial P.PresentationVariable2 k ⧸ specializedIdeal P k ω)]
    {G₁ G₂ : MvPolynomial P.PresentationVariable2 ℤ} {d₁ d₂ : ℕ} (h₁ : 0 < d₁) (h₂ : 0 < d₂)
    (hG₁ : G₁.IsWeightedHomogeneous P.lossWeight d₁) (hG₂ : G₂.IsWeightedHomogeneous P.lossWeight d₂) :
    Ideal.span {Ideal.Quotient.mk (specializedIdeal P k ω) (MvPolynomial.map (Int.castRingHom k) G₁),
      Ideal.Quotient.mk (specializedIdeal P k ω) (MvPolynomial.map (Int.castRingHom k) G₂)} ≠ ⊤ := by
  let π := Ideal.quotientMap (specializedIdeal P k ω) (zeroWeightProjection P k).toRingHom
    (specialIdeal_le_comap_weightZero P ω)
  have hWeightedHom : ∀ (G : MvPolynomial P.PresentationVariable2 ℤ) (d : ℕ), 0 < d → G.IsWeightedHomogeneous P.lossWeight d →
      π (Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G)) = 0 := fun G d hd hG => by
    simp only [π, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, zero_weight_projection_map_int,
      zero_weight_projection_eq_zero_of_pos P hd hG, map_zero]
  have hle : Ideal.span {Ideal.Quotient.mk (specializedIdeal P k ω) (MvPolynomial.map (Int.castRingHom k) G₁),
      Ideal.Quotient.mk (specializedIdeal P k ω) (MvPolynomial.map (Int.castRingHom k) G₂)} ≤ RingHom.ker π :=
    Ideal.span_le.2 <| by rintro x (rfl | rfl) <;> [exact hWeightedHom G₁ d₁ h₁ hG₁; exact hWeightedHom G₂ d₂ h₂ hG₂]
  intro htop
  have h1 : (1 : MvPolynomial P.PresentationVariable2 k ⧸ specializedIdeal P k ω) ∈ RingHom.ker π :=
    hle (htop ▸ Submodule.mem_top)
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

private theorem is_regular_pair_of_smul_regular {R : Type*} [CommRing R] {x y : R} (hx : IsSMulRegular R x)
    (hy : IsSMulRegular (R ⧸ Ideal.span {x}) y) (hxy : Ideal.span {x, y} ≠ ⊤) :
    RingTheory.Sequence.IsRegular R [x, y] where
  toIsWeaklyRegular := by
    have hSmulTop : x • (⊤ : Submodule R R) = Ideal.span {x} := by
      rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    exact ⟨hx, ((Submodule.quotEquivOfEq _ _ hSmulTop).isSMulRegular_congr y).2 hy⟩
  top_ne_smul h := by
    apply hxy
    rw [Ideal.ofList_cons, Ideal.ofList_singleton, Ideal.smul_eq_mul, Ideal.mul_top] at h
    rw [Ideal.span_insert]
    exact h.symm

private theorem double_quotient_mk_eq_zero_iff {R : Type*} [CommRing R] (F : Ideal R) (a t : R) :
    Ideal.Quotient.mk (Ideal.span {Ideal.Quotient.mk F a}) (Ideal.Quotient.mk F t) = 0 ↔
      t ∈ F ⊔ Ideal.span {a} := by
  rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, ← Set.image_singleton, ← Ideal.map_span,
    Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, sup_comm]

private theorem isSMulRegular_of_colon {R : Type*} [CommRing R] {F : Ideal R} {a b : R}
    (h : ∀ x, b * x ∈ F ⊔ Ideal.span {a} → x ∈ F ⊔ Ideal.span {a}) :
    IsSMulRegular ((R ⧸ F) ⧸ Ideal.span {Ideal.Quotient.mk F a}) (Ideal.Quotient.mk F b) := by
  intro z₁ z₂ hz
  obtain ⟨y₁, rfl⟩ := Ideal.Quotient.mk_surjective z₁
  obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective y₁
  obtain ⟨y₂, rfl⟩ := Ideal.Quotient.mk_surjective z₂
  obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective y₂
  simp only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul] at hz
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ← mul_sub, double_quotient_mk_eq_zero_iff] at hz
  rw [← sub_eq_zero, ← map_sub, ← map_sub, double_quotient_mk_eq_zero_iff]
  exact h _ hz

theorem regular_sequence_of_nondegenerate {G : ℕ → ℕ} (hG : Good G) (hT : IsAdmissibleGrowth G) {P : NormalThetaPresentation g M}
    {s B : ℕ} (hP : BoundedPresentation2 P s) (hsB : s ≤ B) (hGood : IsAdmissibleLevel g M)
    {σ₀ : ThetaCharacteristic g 2 → ThetaCharacteristic g M} {n₂ : (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ}
    (hPlaneModel : IsRegularPair P σ₀ n₂)
    {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.PresentationVariable2 ℤ)
    (hW : ∀ f, aeval P.generator4 (W f) = c * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (frameJacobianForm M f))
    (hWBounded2 : ∀ f, Bounded2 B (W f)) (D : (Fin g → ThetaCharacteristic g M) → MvPolynomial P.PresentationVariable2 ℤ)
    (hD : ∀ E, aeval P.generator4 (D E) = c * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (scaledGradientDet M E))
    (hDBounded5 : ∀ E, Bounded2 B (D E)) {r : ℕ} (ch : Fin r → MvPolynomial P.PresentationVariable2 ℤ)
    (hch : ∀ k, ∃ n : (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ, (∀ σ, n σ ≠ 0 → IsParityLift σ) ∧
      aeval P.generator4 (ch k) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (thetaProductLinearCombination M n))
    (hChBounded2 : ∀ k, Bounded2 B (ch k))
    (k₁ k₂ : Fin r) (hk₁ : aeval P.generator4 (ch k₁) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (selectedThetaProduct M σ₀).1)
    (hk₂ : aeval P.generator4 (ch k₂) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (thetaProductLinearCombination M n₂))
    (hh₁ : (ch k₁).IsWeightedHomogeneous P.lossWeight (4 ^ g)) (hh₂ : (ch k₂).IsWeightedHomogeneous P.lossWeight (4 ^ g)) :
    ∃ N : ℕ, 0 < N ∧ N ∣ (G^[3] B)! ∧ ∀ p : ℕ, p.Prime → ¬p ∣ N →
      ((Polynomial.cyclotomic (8 * M ^ 2) ℤ).map (Int.castRingHom (ZMod p))).Separable ∧
      ∀ (k : Type) [Field k] [CharP k p] (ω : k), Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 →
        (specializedIdeal P k ω).IsPrime ∧
        (∀ k', ch k' ∉ P.relationIdeal2 → MvPolynomial.map (Int.castRingHom k) (ch k') ∉ specializedIdeal P k ω) ∧
        (∀ f, W f ∉ P.relationIdeal2 → MvPolynomial.map (Int.castRingHom k) (W f) ∉ specializedIdeal P k ω) ∧
        (∀ E, D E ∉ P.relationIdeal2 → MvPolynomial.map (Int.castRingHom k) (D E) ∉ specializedIdeal P k ω) ∧
        RingTheory.Sequence.IsRegular (MvPolynomial P.PresentationVariable2 k ⧸ specializedIdeal P k ω)
          [Ideal.Quotient.mk (specializedIdeal P k ω) (MvPolynomial.map (Int.castRingHom k) (ch k₁)),
            Ideal.Quotient.mk (specializedIdeal P k ω) (MvPolynomial.map (Int.castRingHom k) (ch k₂))] := by
  classical
  have hGProp : PrimeFiberAndRegularityTransfer G := hT.2.2.2.2.2.2.1
  obtain ⟨τ, hτ, y, hy, hYSpec⟩ := hP.sized
  let paramField : IndependentParameterField := IndependentParameterField.mk (ThetaFiberFractionField g) τ y hy
  let w : P.PresentationVariable2 → ThetaFiberFractionField g := fun l => baseFractionToFiberField g (P.generator4 l)
  set b := G^[2] B with hbDef2
  have hg2 : 2 ≤ g := hGood.1
  have hMPos : 0 < M := hGood.2.1
  have hLevel := hP.level
  have hBLeb : B ≤ b := hG.le_growth_iterate 2 B
  have hSLeB : s ≤ b := hsB.trans hBLeb
  have hEightLeIter : 8 ≤ G^[1] B := by
    refine le_trans ?_ (hG.2 B)
    calc 8 ≤ (B + 2) ^ 2 := by nlinarith
      _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hMSqLeIter : M ^ 2 ≤ G^[1] B := hG.twice_pow_le (i := 0) (by simp; omega) (by simp; omega)
  have hOrderLeB : 8 * M ^ 2 ≤ b := hG.val_prod_le_add (i := 1) hEightLeIter hMSqLeIter
  have hGradedB : paramField.StructuralData b w := by
    refine ⟨hYSpec.1.trans hSLeB, le_trans ?_ (hYSpec.2.1.trans hSLeB), fun l => alg_of_size_mono2 hSLeB (hYSpec.2.2 (Sum.inl l))⟩
    exact Fintype.card_le_of_injective Sum.inl Sum.inl_injective
  have hu : Bounded2 b (X (Sum.inr P.root) : MvPolynomial P.PresentationVariable2 ℤ) := bounded_X (by omega) _
  have hCycloMonic : (Polynomial.cyclotomic (8 * M ^ 2) ℤ).Monic := Polynomial.cyclotomic.monic _ ℤ
  have hCycloDegLe : (Polynomial.cyclotomic (8 * M ^ 2) ℤ).natDegree ≤ b :=
    ((Polynomial.natDegree_cyclotomic _ ℤ).le.trans (Nat.totient_le _)).trans hOrderLeB
  have hCycloCoeffLe : ∀ i, ((Polynomial.cyclotomic (8 * M ^ 2) ℤ).coeff i).natAbs ≤ 2 ^ b := fun i =>
    (cyclotomic_coeff_natAbs_le (by positivity) i).trans (Nat.pow_le_pow_right (by norm_num) hOrderLeB)
  have hζ : IsPrimitiveRoot (w (Sum.inr P.root)) (8 * M ^ 2) := by
    have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) (by positivity)
    push_cast at h
    have h' := h.map_of_injective ((specializeHom g).comp (algebraMap ℂ (FunctionField3 g))).injective
    convert h' using 1
    simp only [w, NormalThetaPresentation.generator4, Sum.elim_inr, P.genRootEq, thetaRootOfUnity]
    rfl
  have hrel : Polynomial.aeval (X (Sum.inr P.root) : MvPolynomial P.PresentationVariable2 ℤ) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) ∈
      differenceChartEquations w := by
    rw [RingHom.mem_ker, ← Polynomial.aeval_algHom_apply, aeval_X, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact (hζ.isRoot_cyclotomic (by positivity))
  have hcx : ∀ ω : ℂ, Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 →
      (stableLead w (X (Sum.inr P.root)) ω).IsPrime := fun ω hω => by
    rw [stableLead_eq_specialIdeal]
    exact specialized_ideal_is_prime hGood P ω hω
  have key := hGProp paramField b P.PresentationVariable2 w (X (Sum.inr P.root)) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) hGradedB hu hCycloMonic hCycloDegLe
    hCycloCoeffLe hrel hcx
  have hGbEqIter : G b = G^[3] B := (Function.iterate_succ_apply' G 2 B).symm
  refine ⟨(G^[3] B)!, Nat.factorial_pos _, dvd_rfl, fun p hp hpNotDvd => ?_⟩
  have hBLtP : b < p := by
    by_contra hle
    exact hpNotDvd (Nat.dvd_factorial hp.pos ((not_lt.1 hle).trans (hGbEqIter ▸ (hG.lowerTail b).le)))
  have hPNotDvdOrder : ¬p ∣ 8 * M ^ 2 := fun h => absurd (Nat.le_of_dvd (by positivity) h) (by omega)
  refine ⟨?_, fun k _ _ ω hω => ?_⟩
  · have := Fact.mk hp
    have : NeZero ((8 * M ^ 2 : ℕ) : ZMod p) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
    rw [Polynomial.map_cyclotomic_int]
    exact Polynomial.separable_cyclotomic _ _
  have hk : ((G b)! : k) ≠ 0 := by
    rw [hGbEqIter, Ne, CharP.cast_eq_zero_iff k p]
    exact hpNotDvd
  obtain ⟨hprime, hout⟩ := key k ω hk hω
  rw [stableLead_eq_specialIdeal] at hprime hout
  have hMapNotMem : ∀ h, Bounded2 B h → h ∉ P.relationIdeal2 →
      MvPolynomial.map (Int.castRingHom k) h ∉ specializedIdeal P k ω := fun h hb hn =>
    (hout h (bounded_mono193 hBLeb hb) (by rwa [difference_equations_eq_ideal])).1
  have hc₁ : ch k₁ ∉ P.relationIdeal2 := by
    rw [P.mem_relation_ideal_iff, hk₁]
    exact fun h => hPlaneModel.2.2.1 ((map_eq_zero_iff _ (IsFractionRing.injective (SiegelChartAlgebra g) (FunctionField3 g))).1 h)
  refine ⟨hprime, fun k' hk' => hMapNotMem _ (hChBounded2 k') hk', fun f hf => hMapNotMem _ (hWBounded2 f) hf,
    fun E hE => hMapNotMem _ (hDBounded5 E) hE, ?_⟩
  have hreg := (hout (ch k₁) (bounded_mono193 hBLeb (hChBounded2 k₁)) (by rwa [difference_equations_eq_ideal])).2 (ch k₂)
    (bounded_mono193 hBLeb (hChBounded2 k₂)) (div_mem_adjoin_of_scaled_mem hPlaneModel (ch k₁) (ch k₂) hk₁ hk₂)
  have : IsDomain (MvPolynomial P.PresentationVariable2 k ⧸ specializedIdeal P k ω) := Ideal.Quotient.isDomain _
  refine is_regular_pair_of_smul_regular ?_ (isSMulRegular_of_colon hreg)
    (span_weighted_homogeneous_pair_ne_top P ω (by positivity) (by positivity) hh₁ hh₂)
  intro x y hxy
  exact mul_left_cancel₀ (fun h0 => hMapNotMem _ (hChBounded2 k₁) hc₁ (Ideal.Quotient.eq_zero_iff_mem.1 h0)) hxy

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
