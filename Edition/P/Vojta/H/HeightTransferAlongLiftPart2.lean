/- Reading edition
Collects homogeneity, monotonicity, discriminant and growth inequalities, and combines
them to show box estimates and generic hypotheses for one growth function transfer to a
lifted growth function.
-/

module
public import P.Vojta.E.EffectiveLogFormSchemeBounds
import P.Vojta.F.FunctionFieldDifferentialRank
import P.Vojta.P.PolynomialNormAndCoefficientBounds

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry CategoryTheory NumberField Module MvPolynomial SmoothProjModel
open ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.PolynomialBoundProperties

private theorem aeval_smul_of_homogeneous {σ F : Type} [Finite σ] [Field F]
    {g : MvPolynomial σ ℤ} {n : ℕ} (hg : g.IsHomogeneous n) (c : F) (y : σ → F) :
    aeval (c • y) g = c ^ n * aeval y g := by
  have := Fintype.ofFinite σ
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hIndexWeightEq : ∑ i, e i = n := by
    rw [← hg (mem_support_iff.mp he), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hIndexWeightEq]
  ring

private theorem trunc_count_smul (P : StatementData.Pair) {F : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) {c : F} (hc : c ≠ 0) :
    P.truncCount2 (c • y) = P.truncCount2 y := by
  unfold StatementData.Pair.truncCount2
  congr 1
  refine finsum_congr fun v => ?_
  have hValPos : (0 : WithZero (Multiplicative ℤ)) < v.valuation F c :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc)
  have key : (∀ j, ∃ b, v.valuation F (aeval (c • y) (P.g j)) <
      v.valuation F ((c • y) b) ^ P.deg j) ↔
      (∀ j, ∃ b, v.valuation F (aeval y (P.g j)) < v.valuation F (y b) ^ P.deg j) := by
    refine forall_congr' fun j => exists_congr fun b => ?_
    rw [aeval_smul_of_homogeneous (P.homogeneous j), Pi.smul_apply, smul_eq_mul, map_mul,
      map_mul, map_pow, mul_pow]
    exact mul_lt_mul_iff_right₀ (pow_pos hValPos _)
  rw [key]

private theorem algebra_map_germ_const {k : Type} [Field k] (V : SmoothProjModel k)
    (x : V.X) (c : k) :
    algebraMap (V.X.presheaf.stalk x) V.K (V.X.presheaf.germ ⊤ x trivial (V.const c)) =
      algebraMap k V.K c := by
  rw [V.algebraMap_eq, RingHom.algebraMap_toAlgebra]
  simp only [const]
  have h := V.X.presheaf.germ_stalkSpecializes_apply (U := ⊤) (y := x) trivial
    ((genericPoint_spec V.X).specializes trivial)
    (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ V.toBase.appTop).hom c)
  exact h.trans rfl

private theorem aeval_map_eq_map_aeval {σ A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (c : σ → A)
    (f : MvPolynomial σ ℤ) : aeval (fun j => ρ (c j)) f = ρ (aeval c f) := by
  induction f using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem exceptional_mono {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional2 e t) : Exceptional2 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, polynomial_bound_mono h hb, hz⟩

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K}
    (h : g ≤ g') (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x :=
  exceptional_mono h hx

private theorem pair_bounded_mono {g g' : ℕ} {P : StatementData.Pair} {T : Fin P.n → Fin (P.M + 1)}
    (h : g ≤ g') (hP : PairBounded2 g P T) : PairBounded2 g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => alg_of_size_mono2 h (hP.2.2.1 b),
    fun j => polynomial_bound_mono h (hP.2.2.2 j)⟩

private theorem cone_even_coord_eq_div {k : Type} [Field k] [NumberField k]
    (V : SmoothProjModel k) (θ : 𝓞 k) (i : Fin (V.M + 1)) :
    V.thetaInterleavedCoords θ (evenCoordIndex i) = V.coord i / V.coord 0 := by
  have e1 : (2 * i.val) / 2 = i.val := by omega
  have e2 : (2 * i.val) % 2 = 0 := by omega
  simp [thetaInterleavedCoords, interleaveWithTheta, evenCoordIndex, e1, e2]

private theorem cone_coord_one_eq_algebra_map {k : Type} [Field k] [NumberField k]
    (V : SmoothProjModel k) (θ : 𝓞 k) :
    V.thetaInterleavedCoords θ ⟨1, by omega⟩ = algebraMap k V.K (θ : k) := by
  simp [thetaInterleavedCoords, interleaveWithTheta, div_self (V.coordNeZero 0)]


private theorem four_mul_succ_sq_le_growth {G : ℕ → ℕ} (hG : Good G) (g : ℕ) : 4 * (g + 1) ^ 2 ≤ G g := by
  refine le_trans ?_ (hG.2 g)
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · norm_num
  · calc 4 * (g + 1) ^ 2 ≤ (g + 2) ^ 3 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem exists_stalk_lift_of_projective_reduction {k : Type} [Field k] [NumberField k] {V : SmoothProjModel k}
    {F : Type} [Field F] [Algebra k F] (θ : 𝓞 k) (P : V.RationalPoint2 F) {y : Fin (V.M + 1) → F}
    (hy : IsProjectiveReduction P V.coord y) (hy0 : y 0 ≠ 0) :
    ∃ c : Fin (2 * V.M + 1 + 1) → V.X.presheaf.stalk P.pt,
      (∀ j, algebraMap _ V.K (c j) = V.thetaInterleavedCoords θ j) ∧
      ∀ j, P.iso ((V.X.residue P.pt).hom (c j)) = (y 0)⁻¹ * interleaveWithTheta V.M θ y j := by
  obtain ⟨w, b, hw, hb, -, hyb⟩ := hy
  have hunit : IsUnit (b 0) := by
    by_contra h
    apply hy0
    rw [hyb 0]
    have : (V.X.residue P.pt).hom (b 0) = 0 :=
      (IsLocalRing.residue_eq_zero_iff (b 0)).mpr ((IsLocalRing.mem_maximalIdeal _).mpr h)
    rw [this, map_zero]
  have hB0Ne : algebraMap _ V.K (b 0) ≠ 0 := (hunit.map _).ne_zero
  have hCoordRatio : ∀ i, V.coord i / V.coord 0 =
      algebraMap _ V.K (b i) / algebraMap _ V.K (b 0) := by
    intro i; rw [hb i, hb 0, smul_eq_mul, smul_eq_mul, mul_div_mul_right _ _ hw]
  refine ⟨fun j => b ⟨j / 2, by have := j.isLt; omega⟩ * ↑hunit.unit⁻¹ *
      V.X.presheaf.germ ⊤ P.pt trivial (V.const (θ : k)) ^ (j.val % 2), fun j => ?_, fun j => ?_⟩
  · simp only [map_mul, map_pow, algebra_map_germ_const, thetaInterleavedCoords, interleaveWithTheta, hCoordRatio, map_units_inv,
      IsUnit.unit_spec]
    rw [div_eq_mul_inv]
  · have hρ : ∀ s, P.iso ((V.X.residue P.pt).hom s) =
        (P.iso.toRingHom.comp (V.X.residue P.pt).hom) s := fun s => rfl
    rw [hρ, map_mul, map_mul, map_pow, map_units_inv, IsUnit.unit_spec, ← hρ, ← hρ, ← hρ,
      P.constResidue, ← hyb, ← hyb, interleaveWithTheta]
    ring


private theorem interleave_height_and_field_bounds (hScaledEq2 : DetPairingExists) (hoff : NonvanishingFormAtPoint)
    (hLogBound28 : TopFormLogEstimate) {G : ℕ → ℕ} (hG : Good G) (hSize26 : Size2.BoxEstimates G)
    (hgen : IntegralGeneratorBounds G) (hcomp : PairHeightCountComparison G) (g : ℕ) {k : Type} [Field k]
    [NumberField k] {V : SmoothProjModel k} {D : V.X.IdealSheafData} (d : V.ArithmeticData D)
    (T : Fin V.dim → Fin (V.M + 1)) {a N : ℕ} {ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]}
    (hD : IsStrictNormalCrossingsDivisor D) (hω : ∀ i, V.IsSaturatedForm D a (ω i)) (ha : a ≤ g)
    (hParams22 : LogFormDataBounded g d T ω)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F) (hP : P.pt ∉ D.support)
    {y : Fin (V.M + 1) → F} {z : Fin (N + 1) → F} (hy : IsProjectiveReduction P V.coord y)
    (hz : IsProjectiveReduction P ω z) (hy0 : y 0 ≠ 0) :
    ∃ (f : Fin (N + 1) → V.K) (p : Fin (N + 1) → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ)
      (q : V.K) (y' : Fin (2 * V.M + 1 + 1) → F),
      EffectiveHeights.FormsBounded2 (G g) d.toPair2 (fun l => evenCoordIndex (T l)) 1 a f ∧
      (∀ i, d.toPair2.IsLogForm2 1 a (f i)) ∧ (∀ i, Bounded2 (G g) (p i)) ∧
      (∀ i, q * f i = aeval d.toPair2.x (p i)) ∧ Specialises2 d.toPair2.x y' ∧
      (y' ∘ fun l => evenCoordIndex (T l)) = (fun l => y (T l) / y 0) ∧
      (Exceptional2 (G (G g)) (fun l => y (T l) / y 0) ∨
        Height.logHeight (fun i => aeval y' (p i)) = Height.logHeight z) ∧
      d.toPair2.truncCount2 y' = d.toPair2.truncCount2 (interleaveWithTheta V.M d.θ y) ∧
      Height.logHeight y' = Height.logHeight (interleaveWithTheta V.M d.θ y) ∧
      (finrank ℚ k : ℝ) * d.toPair2.truncCount2 (interleaveWithTheta V.M d.θ y) ≤
        V.truncatedCount2 D y + G (G (g + 1)) ∧
      Height.logHeight (interleaveWithTheta V.M d.θ y) ≤
        Height.logHeight y + G (G (g + 1)) * finrank k F ∧
      finrank ℚ k ≤ G (g + 1) ∧ |discr k| ≤ G (G (g + 1)) := by
  classical
  have hSqLe : 4 * (g + 1) ^ 2 ≤ G g := four_mul_succ_sq_le_growth hG g
  have hNLe : N + 1 ≤ g := hParams22.2.1
  have hM : 2 * V.M + 1 + d.r ≤ g := hParams22.1.1
  have hn : V.dim ≤ g + 1 := by
    have hinj := (hParams22.1.2.1.injective).of_comp
    have := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at this
    change V.dim ≤ 2 * V.M + 1 + 1 at this
    omega
  set x := V.thetaInterleavedCoords d.θ with hx
  obtain ⟨E, hE, hEProp⟩ := hScaledEq2 k V.K V.dim (differential_rank_eq_dim k V) d.basisOfQDerivations
  choose scalar3 hPhiComp hOmegaEq15 using hParams22.2.2
  choose hInPolar nb hna hnb hNumNeZero2 hnab using hPhiComp
  set W := exteriorPower.ιMulti V.K V.dim
    (fun l => KaehlerDifferential.D k V.K (V.coord (T l) / V.coord 0)) with hW
  have hEOmega : ∀ i, E (ω i) = scalar3 i * E W := fun i => by rw [hOmegaEq15 i, map_smul, smul_eq_mul]
  obtain ⟨w, α, hw, hα, ⟨i₁, hi₁⟩, hZRest⟩ := hz
  have hOmegaNe : ω i₁ ≠ 0 := by rw [hα i₁]; exact smul_ne_zero (hi₁.map _).ne_zero hw
  have hEOmegaNe : E (ω i₁) ≠ 0 := fun h => hOmegaNe (hEProp (h.trans (map_zero E).symm))
  have hEWNe : E W ≠ 0 := fun h => hEOmegaNe (by rw [hEOmega, h, mul_zero])
  have hu : ∀ l, x (evenCoordIndex (T l)) ≠ 0 := fun l => V.thetaCoords_ne_zero d.θ d.hThetaNe3 _
  have hPairEval : d.toPair2.logJacobian2 (d.toPair2.x ∘ fun l => evenCoordIndex (T l)) =
      (∏ l, x (evenCoordIndex (T l)))⁻¹ * E W := by
    rw [hW, hE, ← Finset.prod_inv_distrib, ← Matrix.det_mul_column]
    change (Matrix.of fun i j => d.basisOfQDerivations j (x (evenCoordIndex (T i))) / x (evenCoordIndex (T i))).det = _
    congr 1
    ext i j
    simp only [Matrix.of_apply, hx, cone_even_coord_eq_div]
    rw [div_eq_inv_mul]
  set q := (∏ i, aeval x (nb i)) / E W with hqDef2
  have hQNe : q ≠ 0 := div_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hNumNeZero2 i) hEWNe
  set p : Fin (N + 1) → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ :=
    fun i => hInPolar i * ∏ j ∈ Finset.univ.erase i, nb j with hpDef
  have hq : ∀ i, q * E (ω i) = aeval x (p i) := by
    intro i
    have h1 : q * (scalar3 i * E W) = (∏ j, aeval x (nb j)) * scalar3 i := by
      rw [hqDef2]; field_simp
    rw [hEOmega, h1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hpDef]
    simp only [map_mul, map_prod]
    rw [← hnab i]
    ring
  have hp : ∀ i, Bounded2 (G g) (p i) := by
    intro i
    refine polynomial_bound_mono ?_ (bounded_mul44 (hna i) (bounded_prod17 _ nb fun j _ => hnb j))
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
    have : N * g ≤ g * g := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hFamily35 : EffectiveHeights.FormsBounded2 (G g) d.toPair2 (fun l => evenCoordIndex (T l)) 1 a
      fun i => E (ω i) := by
    refine ⟨pair_bounded_mono (by nlinarith) hParams22.1, by nlinarith, fun i => ?_⟩
    refine ⟨hInPolar i * ∏ l, X (evenCoordIndex (T l)), nb i,
      polynomial_bound_mono ?_ (bounded_mul44 (hna i) (bounded_prod17 _ _ fun l _ => bounded_X _)),
      polynomial_bound_mono (by nlinarith) (hnb i), hNumNeZero2 i, ?_⟩
    · rw [Finset.card_univ, Fintype.card_fin]
      nlinarith
    · have key : aeval x (nb i) * (E (ω i) / ((∏ l, x (evenCoordIndex (T l)))⁻¹ * E W)) =
          aeval x (hInPolar i * ∏ l, X (evenCoordIndex (T l))) := by
        rw [hEOmega, map_mul, map_prod]
        simp only [aeval_X]
        rw [← hnab i]
        have hProdNe : ∏ l, x (evenCoordIndex (T l)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun l _ => hu l
        field_simp
        exact mul_comm _ _
      rw [pow_one, hPairEval]
      exact key
  have hOmegaBound8 : ∀ i, d.toPair2.IsLogForm2 1 a (E (ω i)) := fun i =>
    hLogBound28 k V D hD d E hE a (ω i) (hω i)
  obtain ⟨c, hc, hCProp⟩ := exists_stalk_lift_of_projective_reduction d.θ P hy hy0
  set ρ : V.X.presheaf.stalk P.pt →+* F := P.iso.toRingHom.comp (V.X.residue P.pt).hom with hρ
  set y' : Fin (2 * V.M + 1 + 1) → F := fun j => ρ (c j) with hDecomp4
  have hy' : y' = (y 0)⁻¹ • interleaveWithTheta V.M d.θ y := funext fun j => hCProp j
  have hcx : (fun j => algebraMap _ V.K (c j)) = x := funext hc
  have hEvalImp : ∀ f : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ,
      algebraMap _ V.K (aeval c f) = aeval x f := fun f => by rw [← aeval_map_eq_map_aeval, hcx]
  have hEvalZeroImp : ∀ f : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ, aeval x f = 0 →
      aeval y' f = 0 := by
    intro f hf
    have h0 : aeval c f = 0 :=
      IsFractionRing.injective _ V.K (by rw [hEvalImp, map_zero]; exact hf)
    rw [hDecomp4, aeval_map_eq_map_aeval, h0, map_zero]
  have hspec : Specialises2 d.toPair2.x y' := hEvalZeroImp
  have hyT : (y' ∘ fun l => evenCoordIndex (T l)) = fun l => y (T l) / y 0 := by
    funext l
    have e1 : (2 * (T l).val) / 2 = (T l).val := by omega
    have e2 : (2 * (T l).val) % 2 = 0 := by omega
    simp only [Function.comp_apply, hy', Pi.smul_apply, smul_eq_mul, interleaveWithTheta, evenCoordIndex, e1,
      e2, pow_zero, mul_one]
    rw [div_eq_inv_mul]
  set s := aeval c (p i₁) * ↑hi₁.unit⁻¹ with hsDef
  have hα0 : algebraMap _ V.K (α i₁) ≠ 0 := (hi₁.map _).ne_zero
  have hs : algebraMap _ V.K s = q * E w := by
    rw [hsDef, map_mul, map_units_inv, IsUnit.unit_spec, hEvalImp, ← hq, hα i₁, map_smul, smul_eq_mul]
    field_simp
  have hps : ∀ i, aeval c (p i) = α i * s := fun i =>
    IsFractionRing.injective _ V.K (by
      rw [hEvalImp, ← hq, map_mul, hs, hα i, map_smul, smul_eq_mul]
      ring)
  have hpz : (fun i => aeval y' (p i)) = ρ s • z := by
    funext i
    rw [hDecomp4, aeval_map_eq_map_aeval, hps, map_mul, Pi.smul_apply, smul_eq_mul, hZRest i, mul_comm]
    rfl
  let envData : IndependentParameterField :=
    { K := V.K, τ := Fin V.dim, y := (fun l => x (evenCoordIndex (T l))), indep := hParams22.1.2.1 }
  have hExceptional6 : Exceptional2 (G (G g)) (fun l => y (T l) / y 0) ∨
      Height.logHeight (fun i => aeval y' (p i)) = Height.logHeight z := by
    by_cases hRhoZero3 : ρ s = 0
    · left
      have hp1 : aeval x (p i₁) ≠ 0 := by rw [← hq]; exact mul_ne_zero hQNe hEOmegaNe
      obtain ⟨H, hHNeZero, hHBound, hHs⟩ := hSize26.2.2.2.2.2.2.2.2.1 envData (G g) (Fin (2 * V.M + 1 + 1)) x
        (fun l => evenCoordIndex (T l)) (p i₁) rfl
        (fun l => alg_of_size_mono2 (by nlinarith) (hParams22.1.2.2.1 l)) (hp i₁) hp1
      refine ⟨H, hHNeZero, hHBound, ?_⟩
      have h0 : aeval y' (p i₁) = 0 := by
        have := congrFun hpz i₁
        rw [Pi.smul_apply, hRhoZero3, zero_smul] at this
        exact this
      rw [← hyT]
      exact hHs F y' hEvalZeroImp h0
    · right
      rw [hpz, Height.logHeight_smul_eq_logHeight _ hRhoZero3]
  have hExcK : Exceptional2 (G (g + 1)) (fun _ : Unit => algebraMap k V.K (d.θ : k)) := by
    refine hSize26.2.2.1 envData (g + 1) Unit (fun _ => algebraMap k V.K (d.θ : k))
      ⟨by simp only [envData, Fintype.card_fin]; omega, by simp only [Fintype.card_unit]; omega,
        fun _ => ?_⟩ ?_
    · rw [← cone_coord_one_eq_algebra_map V d.θ]
      exact alg_of_size_mono2 (Nat.le_succ g) (hParams22.1.2.2.1 ⟨1, by change 1 < 2 * V.M + 1 + 1; omega⟩)
    · intro hind
      exact hind.transcendental () (Algebra.IsAlgebraic.isAlgebraic (d.θ : k)).algebraMap
  have hExcTheta : Exceptional2 (G (g + 1)) (fun _ : Unit => (d.θ : k)) := by
    obtain ⟨H, h0, hb, hHEq⟩ := hExcK
    refine ⟨H, h0, hb, (algebraMap k V.K).injective ?_⟩
    rw [map_zero, ← aeval_map_eq_map_aeval]
    exact hHEq
  obtain ⟨hκ, hdisc, -⟩ := hgen (G (g + 1)) k d.θ d.hThetaNe3 d.hThetaGenerates hExcTheta
  obtain ⟨hc1, hComp37⟩ := hcomp (G (g + 1)) k V D d hExcTheta F y (hoff k V D F P y hP hy)
    (fun h => hy0 (by rw [h]; rfl))
  refine ⟨fun i => E (ω i), p, q, y', hFamily35, hOmegaBound8, hp, hq, hspec, hyT, hExceptional6, ?_, ?_, hc1, hComp37,
    hκ, hdisc⟩
  · rw [hy']
    exact trunc_count_smul d.toPair2 (interleaveWithTheta V.M d.θ y) (inv_ne_zero hy0)
  · rw [hy', Height.logHeight_smul_eq_logHeight _ (inv_ne_zero hy0)]


private theorem lift_growth_bounds2 {G G' : ℕ → ℕ} (hLift57 : Lift G G') {g a r κ : ℕ} (ha : a ≤ g)
    (hr : 1 ≤ r) (hκ : κ ≤ G (g + 1)) :
    G (G g + κ * r) ≤ G' (g + r) ∧ G (G g) ≤ G' g ∧ G (G g) ≤ G' (g + r) ∧
      G (G (g + 1)) + (a + 1) * G (G (g + 1)) + κ * G (G g + κ * r) + G (G (g + 1)) ≤
        G' (g + r) := by
  have hG := hLift57.1
  have hmono : Monotone G := hG.1
  have hlt : ∀ c, c < G c := fun c =>
    lt_of_lt_of_le (lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) (c + 2))) (hG.2 c)
  have hsq : ∀ c, (c + 2) ^ 2 ≤ G c := fun c =>
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 c)
  have hIterMono : ∀ j i b, G^[i] b ≤ G^[i + j] b := by
    intro j
    induction j with
    | zero => intro i b; rfl
    | succ j ih =>
      intro i b
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
      exact (ih i b).trans (hlt _).le
  have h2 : ∀ c, G (G c) ≤ G' c := fun c => (hIterMono 97 2 c).trans (hLift57.2 c)
  have h4 : ∀ c, G (G (G (G c))) ≤ G' c := fun c => (hIterMono 95 4 c).trans (hLift57.2 c)
  have hSixLe : ∀ c, G (G (G (G (G (G c))))) ≤ G' c := fun c => (hIterMono 93 6 c).trans (hLift57.2 c)
  set b := g + r with hb
  set A := G (G b) with hA
  have hGLe : G (g + 1) ≤ G b := hmono (by omega)
  have hc1 : G (G (g + 1)) ≤ A := hmono hGLe
  have hBLeA : b ≤ A := ((hlt b).trans (hlt (G b))).le
  have hKappaLe : κ ≤ A := hκ.trans (hGLe.trans (hlt (G b)).le)
  have hGLe10 : G g ≤ A := (hmono (by omega : g ≤ b)).trans (hlt (G b)).le
  have hRLeA : r ≤ A := (by omega : r ≤ b).trans hBLeA
  have hProdLe : κ * r ≤ A * A := Nat.mul_le_mul hKappaLe hRLeA
  have hSumLe : G g + κ * r ≤ G A := by nlinarith [hsq A]
  have hGSumLe : G (G g + κ * r) ≤ G (G A) := hmono hSumLe
  have hALe3 : A ≤ G (G A) := ((hlt A).trans (hlt (G A))).le
  have hSqDouble : 2 * (G (G A) + 2) ^ 2 ≤ G (G (G A)) + G (G (G A)) := by
    nlinarith [hsq (G (G A))]
  refine ⟨hGSumLe.trans (h4 b), h2 g, (hmono (hmono (by omega : g ≤ b))).trans (h2 b), ?_⟩
  have t1 : (a + 1) * G (G (g + 1)) ≤ G (G A) * G (G A) :=
    Nat.mul_le_mul ((by omega : a + 1 ≤ b).trans (hBLeA.trans hALe3)) (hc1.trans hALe3)
  have t2 : κ * G (G g + κ * r) ≤ G (G A) * G (G A) := Nat.mul_le_mul (hKappaLe.trans hALe3) hGSumLe
  have hDoubleLe : G (G (G A)) + G (G (G A)) ≤ G (G (G (G A))) := by
    nlinarith [hsq (G (G (G A)))]
  have hBProp := hSixLe b
  nlinarith [hc1.trans hALe3]

private theorem rescale_height_inequality {lhs3 heightNum denomHeight firstTerm2 rhsConst c X ε ε' a κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r)
    (hEpsLe6 : ε' ≤ ε) (hEpsLeOne6 : ε' ≤ 1) (ha : 0 ≤ a) (hε0 : 0 ≤ ε') (hNonneg63 : 0 ≤ denomHeight) (hc : 0 ≤ c)
    (htop : lhs3 / (κ * r) ≤ ((1 : ℕ) : ℝ) * firstTerm2 + (a + ε') * (heightNum / (κ * r)) + X)
    (htc : κ * firstTerm2 ≤ rhsConst + c) (hHs : heightNum ≤ denomHeight + c * r) :
    lhs3 / r ≤ rhsConst + (a + ε) * (denomHeight / r) + (κ * X + c + (a + 1) * c) := by
  have e1 : lhs3 / r = κ * (lhs3 / (κ * r)) := by field_simp
  have e2 : κ * (((1 : ℕ) : ℝ) * firstTerm2 + (a + ε') * (heightNum / (κ * r)) + X) =
      κ * firstTerm2 + (a + ε') * (heightNum / r) + κ * X := by
    field_simp
    ring
  have h1 := mul_le_mul_of_nonneg_left htop hκ.le
  rw [e2, ← e1] at h1
  have h3 : heightNum / r ≤ denomHeight / r + c := by
    rw [div_add' _ _ _ hr.ne', div_le_div_iff_of_pos_right hr]
    linarith
  have hMulSplit : (a + ε') * (heightNum / r) ≤ (a + ε') * (denomHeight / r) + (a + ε') * c := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h3 (by linarith)
  have h4 : (a + ε') * (denomHeight / r) ≤ (a + ε) * (denomHeight / r) :=
    mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hNonneg63 hr.le)
  have h5 : (a + ε') * c ≤ (a + 1) * c := mul_le_mul_of_nonneg_right (by linarith) hc
  linarith


private theorem log_abs_discr_le_of_abs_discr_le {k : Type} [Field k] [NumberField k] {c : ℕ}
    (h : |discr k| ≤ c) : Real.log |(discr k : ℝ)| ≤ c := by
  have hpos : (0 : ℝ) < |(discr k : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero k)
  have hc : |(discr k : ℝ)| ≤ c := by exact_mod_cast h
  linarith [Real.log_le_sub_one_of_pos hpos]

private theorem log_abs_discr_nonneg21 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| := by
  refine Real.log_nonneg ?_
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

private theorem one_div_growth_add_one_le {G : ℕ → ℕ} (hG : Good G) (g : ℕ) :
    1 / (((G g : ℕ) : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) := by
  have h : g ≤ G g := (four_mul_succ_sq_le_growth hG g).trans' (by nlinarith)
  have h' : (g : ℝ) ≤ G g := by exact_mod_cast h
  gcongr

private theorem one_div_growth_add_one_le_one {G : ℕ → ℕ} (g : ℕ) : 1 / (((G g : ℕ) : ℝ) + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ _)]

theorem box_estimates_transfer_lift : LogFormHeightBoundReduction := by
  intro hScaledEq2 hoff hLogBound28 G G' hLift57 hSize26 hgen hcomp
  refine ⟨fun hForward => ?_, fun hBackward => ?_⟩
  · intro g k _ _ V D d T a N ω hD hω ha hParams22 F _ _ _ P hP y z hy hz hy0
    obtain ⟨f, p, q, y', hFamily35, hOmegaBound8, hp, hq, hspec, hyT, hExceptional6, htc, hHs, hc1, hComp37, hκ, hdisc⟩ :=
      interleave_height_and_field_bounds hScaledEq2 hoff hLogBound28 hLift57.1 hSize26 hgen hcomp g d T hD hω ha hParams22 P hP hy hz hy0
    have hIndexWeightEq : finrank ℚ k * finrank k F = finrank ℚ F := Module.finrank_mul_finrank ℚ k F
    have hr : 1 ≤ finrank k F := Module.finrank_pos
    have hFinrankPos10 : 0 < finrank ℚ k := Module.finrank_pos
    obtain ⟨hb1, -, hBound, hFactorBound10⟩ := lift_growth_bounds2 hLift57 ha hr hκ
    rcases hForward (G g) d.toPair2 _ 1 a (N + 1) f p q hFamily35 hOmegaBound8 hp hq F y' hspec with hex | hineq
    · left
      have hex' : Exceptional2 (G (G g + finrank ℚ F)) (fun l => y' (evenCoordIndex (T l))) := hex
      rw [show (fun l => y' (evenCoordIndex (T l))) = fun l => y (T l) / y 0 from hyT] at hex'
      refine exceptional_mono ?_ hex'
      simp only [growthValue]
      rw [← hIndexWeightEq]
      exact hb1
    rcases hExceptional6 with hex | hH
    · exact Or.inl (exceptional_mono hBound hex)
    right
    have hHeightBound56 : Height.logHeight (fun i => aeval y' (p i)) / (finrank ℚ F : ℝ) ≤
        ((1 : ℕ) : ℝ) * d.toPair2.truncCount2 y' +
          ((a : ℝ) + 1 / ((G g : ℕ) + 1)) * (Height.logHeight y' / finrank ℚ F) +
          (((1 : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| / finrank ℚ F) +
            ((G (G g + finrank ℚ F) : ℕ) : ℝ)) := hineq
    rw [hH, htc, hHs] at hHeightBound56
    have hFinrankMul4 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by exact_mod_cast hIndexWeightEq.symm
    rw [hFinrankMul4] at hHeightBound56
    have hRescaled2 := rescale_height_inequality (ε := 1 / ((g : ℝ) + 1)) (by exact_mod_cast hFinrankPos10)
      (by exact_mod_cast hr) (one_div_growth_add_one_le hLift57.1 g) (one_div_growth_add_one_le_one g)
      (Nat.cast_nonneg a) (by positivity) (Height.logHeight_nonneg y) (Nat.cast_nonneg _)
      hHeightBound56 hc1 hComp37
    refine hRescaled2.trans ?_
    have hDisc := log_abs_discr_le_of_abs_discr_le hdisc
    have hTotalBound10 : ((G (G (g + 1)) + (a + 1) * G (G (g + 1)) +
        finrank ℚ k * G (G g + finrank ℚ k * finrank k F) + G (G (g + 1)) : ℕ) : ℝ) ≤
        G' (g + finrank k F) := by exact_mod_cast hFactorBound10
    push_cast at hTotalBound10
    have hFinrankPos : (0 : ℝ) < finrank ℚ k := by exact_mod_cast hFinrankPos10
    have hrR : (0 : ℝ) < finrank k F := by exact_mod_cast hr
    have e : (finrank ℚ k : ℝ) * (((1 : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| /
        ((finrank ℚ k : ℝ) * finrank k F))) = Real.log |(discr F : ℝ)| / finrank k F := by
      rw [Nat.cast_one, one_mul]
      field_simp
    have e' : ((G (G g + finrank ℚ k * finrank k F) : ℕ) : ℝ) =
        ((G (G g + finrank ℚ F) : ℕ) : ℝ) := by rw [hIndexWeightEq]
    rw [mul_add, e, ← e']
    linarith
  · intro g k _ _ V D d T a N ω hD hω ha hParams22 F _ _ _ P hP y z hy hz hy0
    obtain ⟨f, p, q, y', hFamily35, hOmegaBound8, hp, hq, hspec, hyT, hExceptional6, htc, hHs, hc1, hComp37, hκ, -⟩ :=
      interleave_height_and_field_bounds hScaledEq2 hoff hLogBound28 hLift57.1 hSize26 hgen hcomp g d T hD hω ha hParams22 P hP hy hz hy0
    have hIndexWeightEq : finrank ℚ k * finrank k F = finrank ℚ F := Module.finrank_mul_finrank ℚ k F
    have hr : 1 ≤ finrank k F := Module.finrank_pos
    have hFinrankPos10 : 0 < finrank ℚ k := Module.finrank_pos
    obtain ⟨-, hb2, -, hFactorBound10⟩ := lift_growth_bounds2 hLift57 ha hr hκ
    rcases hBackward (G g) d.toPair2 _ 1 a (N + 1) f p q hFamily35 hOmegaBound8 hp hq F y' hspec with hex | hineq
    · left
      have hex' : Exceptional2 (G (G g)) (fun l => y' (evenCoordIndex (T l))) := hex
      rw [show (fun l => y' (evenCoordIndex (T l))) = fun l => y (T l) / y 0 from hyT] at hex'
      exact exceptional_mono hb2 hex'
    rcases hExceptional6 with hex | hH
    · exact Or.inl (exceptional_mono hb2 hex)
    right
    have hHeightBound56 : Height.logHeight (fun i => aeval y' (p i)) / (finrank ℚ F : ℝ) ≤
        ((1 : ℕ) : ℝ) * d.toPair2.truncCount2 y' +
          ((a : ℝ) + 1 / ((G g : ℕ) + 1)) * (Height.logHeight y' / finrank ℚ F) +
          ((G (G g + finrank ℚ F) : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := hineq
    rw [hH, htc, hHs] at hHeightBound56
    have hFinrankMul4 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by exact_mod_cast hIndexWeightEq.symm
    rw [hFinrankMul4] at hHeightBound56
    have hRescaled2 := rescale_height_inequality (ε := 1 / ((g : ℝ) + 1)) (by exact_mod_cast hFinrankPos10)
      (by exact_mod_cast hr) (one_div_growth_add_one_le hLift57.1 g) (one_div_growth_add_one_le_one g)
      (Nat.cast_nonneg a) (by positivity) (Height.logHeight_nonneg y) (Nat.cast_nonneg _)
      hHeightBound56 hc1 hComp37
    refine hRescaled2.trans ?_
    have hTotalBound10 : ((G (G (g + 1)) + (a + 1) * G (G (g + 1)) +
        finrank ℚ k * G (G g + finrank ℚ k * finrank k F) + G (G (g + 1)) : ℕ) : ℝ) ≤
        G' (g + finrank k F) := by exact_mod_cast hFactorBound10
    push_cast at hTotalBound10
    have hL := log_abs_discr_nonneg21 F
    have e' : ((G (G g + finrank ℚ k * finrank k F) : ℕ) : ℝ) =
        ((G (G g + finrank ℚ F) : ℕ) : ℝ) := by rw [hIndexWeightEq]
    rw [← e'] at hRescaled2 ⊢
    beta_reduce
    set c : ℝ := ((G (G (g + 1)) : ℕ) : ℝ)
    set IsGoodRing : ℝ := ((G (G g + finrank ℚ k * finrank k F) : ℕ) : ℝ)
    have hc0 : 0 ≤ c := Nat.cast_nonneg _
    have hNonneg : 0 ≤ IsGoodRing := Nat.cast_nonneg _
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    have hsum : c + (a + 1) * c + (finrank ℚ k : ℝ) * IsGoodRing ≤ G' (g + finrank k F) := by
      linarith
    have h1 := mul_le_mul_of_nonneg_right hsum
      (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    have h2 : c + (a + 1) * c ≤ (c + (a + 1) * c) * (1 + Real.log |(discr F : ℝ)|) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    nlinarith

end ArithmeticCore.V.SchemeSetting2
