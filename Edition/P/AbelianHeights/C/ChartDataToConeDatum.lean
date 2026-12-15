/- Reading edition
Packages weighted frame, determinant and character polynomials with étale chart
presentations into a structure, then shows a sized instance yields a bounded cone datum,
using radical and localization lemmas.
-/

module
public import P.AbelianHeights.Z.ZilberPinkPipelineStatements
public import P.AbelianHeights.R.RegularSequenceChartConstruction

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
open MvPolynomial ArithmeticCore.V.Vojta Fintype

variable {g M : ℕ}

def specializedIdeal (P : NormalThetaPresentation g M) (k : Type) [Field k] (ω : k) : Ideal (MvPolynomial P.PresentationVariable2 k) :=
  P.relationIdeal2.map (MvPolynomial.map (Int.castRingHom k)) ⊔
    Ideal.span {MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - MvPolynomial.C ω}

def complementVariables (P : NormalThetaPresentation g M) (f : Frame g M) : Finset P.PresentationVariable2 :=
  (Finset.univ.image fun i => (Sum.inl (f i) : P.PresentationVariable2))ᶜ

structure ChartData2 (P : NormalThetaPresentation g M) where
  c : ℕ
  hCPos9 : 0 < c
  W : Frame g M → MvPolynomial P.PresentationVariable2 ℤ
  weightedHomogeneous : ∀ f, (W f).IsWeightedHomogeneous P.lossWeight (thetaFrameExponent g)
  wEval : ∀ f, aeval P.generator4 (W f) = c * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (frameJacobianForm M f)
  D : (Fin g → ThetaCharacteristic g M) → MvPolynomial P.PresentationVariable2 ℤ
  hDSize : ∀ E, (D E).IsWeightedHomogeneous P.lossWeight (g + 2)
  dEval : ∀ E, aeval P.generator4 (D E) = c * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (scaledGradientDet M E)
  r : ℕ
  ch : Fin r → MvPolynomial P.PresentationVariable2 ℤ
  hChHomogeneous : ∀ k, (ch k).IsWeightedHomogeneous P.lossWeight (4 ^ g)
  hChExpansion : ∀ k, ∃ n : (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ, (∀ σ, n σ ≠ 0 → IsParityLift σ) ∧
    aeval P.generator4 (ch k) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (thetaProductLinearCombination M n)
  hChEvalNe : ∀ k, aeval P.generator4 (ch k) ≠ 0
  hExistsChart : ∀ σ, IsParityLift σ → (selectedThetaProduct M σ).1 ≠ 0 → ∃ k,
    aeval P.generator4 (ch k) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (selectedThetaProduct M σ).1
  k₁ : Fin r
  k₂ : Fin r
  a : ℤ
  a_ne_zero : a ≠ 0
  m : ℕ
  chart2 : Fin m → Fin r × Frame g M × (Fin g → ThetaCharacteristic g M)
  eqn : ∀ α, complementVariables P (chart2 α).2.1 → MvPolynomial P.PresentationVariable2 ℤ
  Δ : Fin m → MvPolynomial P.PresentationVariable2 ℤ
  genMem : ∀ α i, eqn α i ∈ P.relationIdeal2
  homogeneous2 : ∀ α, ∃ e, (Δ α).IsWeightedHomogeneous P.lossWeight e
  dvd2 : ∀ α, (Matrix.of fun i j : complementVariables P (chart2 α).2.1 =>
    pderiv (j : P.PresentationVariable2) (eqn α i)).det ∣ Δ α
  span : ∀ α, ∀ G ∈ P.relationIdeal2, Δ α * G ∈ Ideal.span (Set.range (eqn α))
  hChartNotMem : ∀ α, W (chart2 α).2.1 ∉ P.relationIdeal2 ∧ D (chart2 α).2.2 ∉ P.relationIdeal2 ∧
    C a * (ch (chart2 α).1 * D (chart2 α).2.2 * W (chart2 α).2.1) ∣ Δ α
  hChartRadical : ∀ k f E, C a * (ch k * D E * W f) ∈ (P.relationIdeal2 ⊔ Ideal.span (Set.range Δ)).radical
  etale : ∀ k f E, (aeval fun i : ExtendedSymmetricIndex g => algebraMap P.differenceQuotient
      (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 (C a * (ch k * D E * W f))))
      (Ideal.Quotient.mk P.relationIdeal2 (X (Sum.inl (f i)))) :
    MvPolynomial (ExtendedSymmetricIndex g) ℤ →ₐ[ℤ] Localization.Away (Ideal.Quotient.mk P.relationIdeal2 (C a * (ch k * D E * W f)))).toRingHom.Etale
  N₁ : ℕ
  hNOnePos2 : 0 < N₁
  radicalMem : ∀ k, C (N₁ : ℤ) * ch k ∈ (P.relationIdeal2 ⊔ Ideal.span (Set.range W)).radical ∧
    C (N₁ : ℤ) * ch k ∈ (P.relationIdeal2 ⊔ Ideal.span (Set.range D)).radical
  Nf : ℕ
  hNfPos : 0 < Nf
  fibre : ∀ p : ℕ, p.Prime → ¬p ∣ Nf →
    ((Polynomial.cyclotomic (8 * M ^ 2) ℤ).map (Int.castRingHom (ZMod p))).Separable ∧
    ∀ (k : Type) [Field k] [CharP k p] (ω : k), Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 →
      (specializedIdeal P k ω).IsPrime ∧
      (∀ k', ch k' ∉ P.relationIdeal2 → MvPolynomial.map (Int.castRingHom k) (ch k') ∉ specializedIdeal P k ω) ∧
      (∀ f, W f ∉ P.relationIdeal2 → MvPolynomial.map (Int.castRingHom k) (W f) ∉ specializedIdeal P k ω) ∧
      (∀ E, D E ∉ P.relationIdeal2 → MvPolynomial.map (Int.castRingHom k) (D E) ∉ specializedIdeal P k ω) ∧
      RingTheory.Sequence.IsRegular (MvPolynomial P.PresentationVariable2 k ⧸ specializedIdeal P k ω)
        [Ideal.Quotient.mk (specializedIdeal P k ω) (MvPolynomial.map (Int.castRingHom k) (ch k₁)),
          Ideal.Quotient.mk (specializedIdeal P k ω) (MvPolynomial.map (Int.castRingHom k) (ch k₂))]

structure ChartData2.IsBounded4 {P : NormalThetaPresentation g M} (d : ChartData2 P) (S : ℕ) : Prop where
  level : g + M + card (Frame g M) ≤ S
  sized : IsSizedOverIndependent S (Sum.elim (fun l => baseFractionToFiberField g (P.generator4 l)) (fiberTheta M))
  weight : ∀ y, P.wt y ≤ S
  baseLe3 : d.c ≤ S ∧ d.r ≤ S ∧ (Polynomial.cyclotomic (8 * M ^ 2) ℤ).natDegree ≤ S ∧ d.m ≤ S ∧
    d.a.natAbs * d.N₁ * d.Nf ∣ S.factorial
  forms2 : (∀ f, Bounded2 S (d.W f)) ∧ (∀ E, Bounded2 S (d.D E)) ∧ (∀ k, Bounded2 S (d.ch k)) ∧
    Bounded2 S (X (Sum.inr P.root) : MvPolynomial P.PresentationVariable2 ℤ)
  toChartAtlas : ∃ f : Fin S → MvPolynomial P.PresentationVariable2 ℤ,
    (∀ j, f j ∈ P.relationIdeal2 ∧ Bounded2 S (f j) ∧ ∃ e, (f j).IsWeightedHomogeneous P.lossWeight e) ∧
    (∀ F ∈ P.relationIdeal2, ∃ a : ℕ, S.factorial ^ a • F ∈ Ideal.span (Set.range f)) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (ThetaCharacteristic g M) ℤ), q.Monic ∧ UnivariateCoefficientBound S q ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y) : MvPolynomial P.PresentationVariable2 ℤ) ∈ Ideal.span (Set.range f)) ∧
    ∀ α, (∀ i, d.eqn α i ∈ Set.range f) ∧ ∃ (n : ℕ) (Δ : MvPolynomial P.PresentationVariable2 ℤ),
      (∃ a, n ∣ S.factorial ^ a) ∧ d.Δ α = n • Δ ∧ Bounded2 S Δ ∧
      (Matrix.of fun i j : complementVariables P (d.chart2 α).2.1 => pderiv (j : P.PresentationVariable2) (d.eqn α i)).det ∣ Δ ∧
      ∀ j, Δ * f j ∈ Ideal.span (Set.range (d.eqn α))

private theorem ring_hom_C_int_eq {σ S : Type*} [CommRing S] (f f' : MvPolynomial σ ℤ →+* S) (n : ℤ) :
    f (C n) = f' (C n) :=
  RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n

private theorem C_mul_mem_of_dvd {σ : Type*} {J : Ideal (MvPolynomial σ ℤ)} {a N : ℤ} (h : a ∣ N)
    {y : MvPolynomial σ ℤ} (hy : C a * y ∈ J) : C N * y ∈ J := by
  obtain ⟨q, rfl⟩ := h
  rw [C_mul, mul_comm (C a), mul_assoc]
  exact J.mul_mem_left _ hy

private theorem mk_mem_radical_span_of_mem_radical_sup {σ ι : Type*} (I : Ideal (MvPolynomial σ ℤ)) (v : ι → MvPolynomial σ ℤ)
    {x : MvPolynomial σ ℤ} (hx : x ∈ (I ⊔ Ideal.span (Set.range v)).radical) :
    Ideal.Quotient.mk I x ∈ (Ideal.span (Set.range fun i => Ideal.Quotient.mk I (v i))).radical := by
  have h := Ideal.map_radical_le (f := Ideal.Quotient.mk I) (Ideal.mem_map_of_mem _ hx)
  rwa [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span, ← Set.range_comp] at h

private theorem span_localization_eq_top_of_mem_radical {R ι : Type*} [CommRing R] (v : ι → R) {t : R}
    (ht : t ∈ (Ideal.span (Set.range v)).radical) :
    Ideal.span (Set.range fun i => algebraMap R (Localization.Away t) (v i)) = ⊤ := by
  obtain ⟨n, hn⟩ := ht
  have h := Ideal.mem_map_of_mem (algebraMap R (Localization.Away t)) hn
  rw [Ideal.map_span, ← Set.range_comp] at h
  refine Ideal.eq_top_of_isUnit_mem _ h ?_
  rw [map_pow]
  exact (IsLocalization.Away.algebraMap_isUnit t).pow n

private theorem exists_map_ne_zero_of_mem_radical {R ι : Type*} [CommRing R] (φ : R →+* ℂ) (v : ι → R) {x : R}
    (hx : x ∈ (Ideal.span (Set.range v)).radical) (hφ : φ x ≠ 0) : ∃ i, φ (v i) ≠ 0 := by
  by_contra h
  push Not at h
  have hle : Ideal.span (Set.range v) ≤ RingHom.ker φ :=
    Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i)
  exact hφ ((RingHom.ker_isPrime φ).radical_le_iff.2 hle hx)

private theorem etale_aeval_away_of_etale_away {R ι : Type} [CommRing R] (t u : R) (x : ι → R)
    (h : (aeval fun i => algebraMap R (Localization.Away u) (x i) :
      MvPolynomial ι ℤ →ₐ[ℤ] Localization.Away u).toRingHom.Etale) :
    (aeval fun i => algebraMap (Localization.Away t)
        (Localization.Away (algebraMap R (Localization.Away t) u))
        (algebraMap R (Localization.Away t) (x i)) :
      MvPolynomial ι ℤ →ₐ[ℤ] Localization.Away (algebraMap R (Localization.Away t) u)).toRingHom.Etale := by
  have h' := CotangentLifting.aeval_etale_away_of_mem_radical (A := ℤ) x (fun _ : Unit => u) (u * t)
    (Ideal.le_radical (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨(), rfl⟩))) fun _ => h
  have : IsLocalization.Away (u * t) (Localization.Away (algebraMap R (Localization.Away t) u)) :=
    IsLocalization.Away.mul (S := Localization.Away t) _ t u
  let e := IsLocalization.algEquiv (Submonoid.powers (u * t)) (Localization.Away (u * t))
    (Localization.Away (algebraMap R (Localization.Away t) u))
  have he : (e.toAlgHom.toRingHom).Etale := RingHom.Etale.of_bijective e.bijective
  have h'' := RingHom.Etale.stableUnderComposition _ _ h' he
  convert h'' using 1
  refine MvPolynomial.ringHom_ext (fun n => ring_hom_C_int_eq _ _ n) (fun i => ?_)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, aeval_X]
  rw [← IsScalarTower.algebraMap_apply]
  exact (e.commutes (x i)).symm

private theorem localized_frame_evaluation_identity (P : NormalThetaPresentation g M) {c : ℕ}
    (W : Frame g M → MvPolynomial P.PresentationVariable2 ℤ)
    (hW : ∀ f, aeval P.generator4 (W f) = c * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (frameJacobianForm M f))
    {Ψ : Type} (U : Ψ → P.differenceQuotient) (fr : Ψ → Frame g M)
    (hU : ∀ l, (aeval fun i : ExtendedSymmetricIndex g => algebraMap P.differenceQuotient (Localization.Away (U l))
      (Ideal.Quotient.mk P.relationIdeal2 (X (Sum.inl (fr l i)))) :
        MvPolynomial (ExtendedSymmetricIndex g) ℤ →ₐ[ℤ] Localization.Away (U l)).toRingHom.Etale)
    {denom7 : MvPolynomial P.PresentationVariable2 ℤ} (hNotMem37 : denom7 ∉ P.relationIdeal2)
    (ht : Ideal.Quotient.mk P.relationIdeal2 denom7 ∈ (Ideal.span (Set.range U)).radical)
    [Algebra.Smooth ℤ (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7))]
    (f : Frame g M) (hf : W f ∉ P.relationIdeal2) {localizer : MvPolynomial P.PresentationVariable2 ℤ} (hProdNotMem : localizer ∉ P.relationIdeal2)
    (hfu : (aeval fun i : ExtendedSymmetricIndex g => algebraMap P.differenceQuotient (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 localizer))
      (Ideal.Quotient.mk P.relationIdeal2 (X (Sum.inl (f i)))) :
        MvPolynomial (ExtendedSymmetricIndex g) ℤ →ₐ[ℤ] Localization.Away (Ideal.Quotient.mk P.relationIdeal2 localizer)).toRingHom.Etale) :
    Nonempty (SlotRelation.JacobianCoordinates ℤ
      (fun s => algebraMap P.differenceQuotient (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7))
        (Ideal.Quotient.mk P.relationIdeal2 (X (Sum.inl (f s)))))
      (algebraMap P.differenceQuotient (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7)) (Ideal.Quotient.mk P.relationIdeal2 (W f)))) := by
  classical
  have hFormallySmooth : Algebra.FormallySmooth ℤ (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7)) := inferInstance
  let ι : P.differenceQuotient →+* FunctionField3 g := Ideal.Quotient.lift P.relationIdeal2 (aeval P.generator4).toRingHom fun a ha => ha
  have hι : ∀ G, ι (Ideal.Quotient.mk P.relationIdeal2 G) = aeval P.generator4 G := fun G => rfl
  have hInjective : Function.Injective ι := RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  have hNonzero : ∀ G, G ∉ P.relationIdeal2 → aeval P.generator4 G ≠ 0 := fun G hG h => hG ((P.mem_relation_ideal_iff G).2 h)
  have htu : IsUnit (ι (Ideal.Quotient.mk P.relationIdeal2 denom7)) := (hNonzero denom7 hNotMem37).isUnit
  let : Algebra (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7)) (FunctionField3 g) :=
    (IsLocalization.Away.lift (Ideal.Quotient.mk P.relationIdeal2 denom7) htu).toAlgebra
  have : @IsScalarTower ℤ (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7)) (FunctionField3 g) Algebra.toSMul
      Algebra.toSMul Algebra.toSMul := IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  have hlift : ∀ r, algebraMap (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7)) (FunctionField3 g)
      (algebraMap P.differenceQuotient (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7)) r) = ι r :=
    fun r => IsLocalization.lift_eq _ r
  have hinj : Function.Injective
      (algebraMap (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7)) (FunctionField3 g)) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (Ideal.Quotient.mk P.relationIdeal2 denom7)) b
    have h1 := congrArg (algebraMap (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7)) (FunctionField3 g))
      (IsLocalization.mk'_spec (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7)) r s)
    rw [map_mul, hb, zero_mul, hlift] at h1
    rw [hInjective (h1.symm.trans (map_zero ι).symm)]
    exact IsLocalization.mk'_zero _
  let d : ExtendedSymmetricIndex g → @Derivation ℤ (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7)) (FunctionField3 g) _ _ _ _
      Algebra.toModule Algebra.toModule :=
    fun a => ((normalizedChartDerivation a).restrictScalars ℤ).compAlgebraMap
      (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7))
  have hd : ∀ a r, d a (algebraMap P.differenceQuotient (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7)) r) =
      normalizedChartDerivation a (ι r) := fun a r => by
    rw [← hlift r]
    rfl
  have hFrameMatrix : ∀ f' : Frame g M, (Matrix.of fun a j => d a
      (algebraMap P.differenceQuotient (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7))
        (Ideal.Quotient.mk P.relationIdeal2 (X (Sum.inl (f' j)))))).det =
      algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (frameJacobianForm M f') := by
    intro f'
    rw [show frameJacobianForm M f' = normalizedJacobian fun s => thetaGenerator M (f' s) from rfl, ← det_chart_derivations_eq_jacobian]
    congr 1
    ext a j
    rw [Matrix.of_apply, Matrix.of_apply, hd, hι, aeval_X]
    rfl
  have hSpan : Submodule.span (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7))
      (Set.range fun a => KaehlerDifferential.D ℤ (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7))
        (algebraMap P.differenceQuotient (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7))
          (Ideal.Quotient.mk P.relationIdeal2 (X (Sum.inl a))))) = ⊤ := by
    have h := CotangentLifting.kaehler_span_eq_top_of_cover (A := ℤ)
      (B := Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7)) (Ideal.Quotient.mk P.relationIdeal2 denom7) U ht
      (fun l i => Ideal.Quotient.mk P.relationIdeal2 (X (Sum.inl (fr l i)))) hU
    rw [eq_top_iff, ← h]
    exact Submodule.span_mono (by rintro _ ⟨p, rfl⟩; exact ⟨fr p.1 p.2, rfl⟩)
  have hAlgebraMapEq : algebraMap P.differenceQuotient (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7))
      (Ideal.Quotient.mk P.relationIdeal2 localizer) ≠ 0 := fun h => hNonzero localizer hProdNotMem (by rw [← hι, ← hlift, h, map_zero])
  have hframe : algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (frameJacobianForm M f) ≠ 0 := fun h =>
    hNonzero _ hf (by rw [hW, h, mul_zero])
  refine ArithmeticCore.HeightUnderFieldExtension.nonempty_scaledPartials_of_det hinj _
    (fun f' => algebraMap P.differenceQuotient (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7)) (Ideal.Quotient.mk P.relationIdeal2 (W f'))) d (c : FunctionField3 g) (fun f' => ?_) hSpan
    (fun ω hω => @CotangentLifting.kaehler_eq_zero_of_derivations_vanish ℤ _ (FunctionField3 g) (ExtendedSymmetricIndex g) _ _ _ _ _ _ _ _
      hFormallySmooth _ _ hinj _ _ hAlgebraMapEq (etale_aeval_away_of_etale_away _ _ _ hfu) d
      (by have h := hFrameMatrix f; rw [← h] at hframe; exact hframe) ω hω) f
  rw [hlift, hι, hW, hFrameMatrix]

private theorem aeval_cyclotomic_discriminant_twist_root (hM : 0 < M) :
    Polynomial.aeval (thetaRootOfUnity M) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 := by
  have hn : 8 * M ^ 2 ≠ 0 := by positivity
  have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) hn
  have hl : thetaRootOfUnity M = Complex.exp (2 * Real.pi * Complex.I / ((8 * M ^ 2 : ℕ) : ℂ)) := by
    rw [thetaRootOfUnity, Nat.cast_mul, Nat.cast_pow]
    norm_num
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic, hl]
  exact h.isRoot_cyclotomic (by positivity)

theorem ChartData2.exists_bounded_cone_datum {P : NormalThetaPresentation g M} (d : ChartData2 P) {S : ℕ} (hd : d.IsBounded4 S)
    (hGood : IsAdmissibleLevel g M) : ∃ T : ThetaConeRealization g M, BoundedConeDatum T S := by
  classical
  obtain ⟨-, hM, -, hfin, hGoodFifth, -, -, hGoodEighth, -⟩ := hGood
  have hNonzero : ∀ G, G ∉ P.relationIdeal2 ↔ aeval P.generator4 G ≠ 0 := fun G => (P.mem_relation_ideal_iff G).not
  obtain ⟨value, hValueSpec⟩ : ∃ value : P.η → Matrix (Fin g) (Fin g) ℂ → ℂ, ∀ τ, sourceSiegel τ →
      ∀ (G : MvPolynomial P.PresentationVariable2 ℤ) (F : SiegelChartAlgebra g), aeval P.generator4 G = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) F →
        ∀ x : siegelChartOpen g, x.1 none = 1 → symmetricMatrixOfCoordinates x.1 = τ →
          aeval (Sum.elim (thetaConstant M τ) fun y => value y τ) G = F.1 x :=
    ⟨fun y τ => if h : sourceSiegel τ then (P.exists_specialization_at_theta_constants h).choose y else 0, fun τ hτ => by
      simpa only [hτ, ↓reduceDIte] using (P.exists_specialization_at_theta_constants hτ).choose_spec⟩
  have hProdPos : 0 < d.a.natAbs * d.N₁ * d.Nf :=
    Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.2 d.a_ne_zero) d.hNOnePos2) d.hNfPos
  have haN : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → d.a ∣ (N : ℤ) := fun N h =>
    Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (((dvd_mul_right d.a.natAbs d.N₁).mul_right d.Nf).trans h))
  have hN1Dvd : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → (d.N₁ : ℤ) ∣ (N : ℤ) := fun N h =>
    Int.natCast_dvd_natCast.2 (((dvd_mul_left d.N₁ d.a.natAbs).mul_right d.Nf).trans h)
  have hNfDvd : d.Nf ∣ d.a.natAbs * d.N₁ * d.Nf := dvd_mul_left _ _
  have hChMem3 : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → ∀ k, Ideal.Quotient.mk P.relationIdeal2 (C (N : ℤ) * d.ch k) ∈
      (Ideal.span (Set.range fun f => Ideal.Quotient.mk P.relationIdeal2 (d.W f))).radical := fun N hN k =>
    mk_mem_radical_span_of_mem_radical_sup _ _ (C_mul_mem_of_dvd (hN1Dvd N hN) (d.radicalMem k).1)
  have hChMem2 : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → ∀ k, Ideal.Quotient.mk P.relationIdeal2 (C (N : ℤ) * d.ch k) ∈
      (Ideal.span (Set.range fun E => Ideal.Quotient.mk P.relationIdeal2 (d.D E))).radical := fun N hN k =>
    mk_mem_radical_span_of_mem_radical_sup _ _ (C_mul_mem_of_dvd (hN1Dvd N hN) (d.radicalMem k).2)
  have hChMem : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → ∀ k, Ideal.Quotient.mk P.relationIdeal2 (C (N : ℤ) * d.ch k) ∈
      (Ideal.span (Set.range fun p : Frame g M × (Fin g → ThetaCharacteristic g M) =>
        Ideal.Quotient.mk P.relationIdeal2 (C d.a * (d.ch k * d.D p.2 * d.W p.1)))).radical := by
    intro N hN k
    have h₁ : Ideal.Quotient.mk P.relationIdeal2 (C (N : ℤ) * d.ch k) ∈
        (Ideal.span {Ideal.Quotient.mk P.relationIdeal2 (C d.a * d.ch k)}).radical := by
      refine Ideal.le_radical ?_
      obtain ⟨b, hb⟩ := haN N hN
      have hCMul : C (N : ℤ) * d.ch k = C b * (C d.a * d.ch k) := by rw [hb, C_mul]; ring
      rw [hCMul, map_mul (Ideal.Quotient.mk P.relationIdeal2) (C b)]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self (Ideal.Quotient.mk P.relationIdeal2 (C d.a * d.ch k)))
    have hmem : Ideal.Quotient.mk P.relationIdeal2 (C (N : ℤ) * d.ch k) ∈
        (Ideal.span {Ideal.Quotient.mk P.relationIdeal2 (C d.a * d.ch k)} *
          Ideal.span (Set.range fun f => Ideal.Quotient.mk P.relationIdeal2 (d.W f)) *
          Ideal.span (Set.range fun E => Ideal.Quotient.mk P.relationIdeal2 (d.D E))).radical := by
      rw [Ideal.radical_mul, Ideal.radical_mul]
      exact ⟨⟨h₁, hChMem3 N hN k⟩, hChMem2 N hN k⟩
    refine Ideal.radical_mono ?_ hmem
    rw [Ideal.span_mul_span, Ideal.span_mul_span, Ideal.span_le]
    intro z hz
    obtain ⟨xy, hxy, w, hw, rfl⟩ := Set.mem_mul.1 hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.1 hxy
    obtain ⟨E, rfl⟩ := hw
    obtain ⟨f, rfl⟩ := hy
    rw [Set.mem_singleton_iff.1 hx]
    refine Ideal.subset_span ⟨(f, E), ?_⟩
    simp only [map_mul]
    ring
  have hsmooth : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → ∀ k,
      Algebra.Smooth ℤ (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 (C (N : ℤ) * d.ch k))) :=
    fun N hN k => CotangentLifting.smooth_away_of_mem_radical _ _ (hChMem N hN k) fun p =>
      CotangentLifting.smooth_of_aeval_etale _ (d.etale k p.1 p.2)
  have hint : ∀ y, ∃ q : Polynomial (MvPolynomial (ThetaCharacteristic g M) ℤ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y) : MvPolynomial P.PresentationVariable2 ℤ) ∈ P.relationIdeal2 := by
    intro y
    obtain ⟨q, hq, hAevalEq⟩ := P.integral y
    refine ⟨q, hq, (P.mem_relation_ideal_iff _).2 ?_⟩
    have hφ : (aeval P.generator4 : MvPolynomial P.PresentationVariable2 ℤ →ₐ[ℤ] FunctionField3 g).toRingHom.comp
        (rename Sum.inl).toRingHom = eval₂Hom (Int.castRingHom (FunctionField3 g)) (thetaFraction M) :=
      MvPolynomial.ringHom_ext (fun n => ring_hom_C_int_eq _ _ n)
        (fun a => by simp [NormalThetaPresentation.generator4])
    have h := Polynomial.hom_eval₂ q (rename Sum.inl).toRingHom
      (aeval P.generator4 : MvPolynomial P.PresentationVariable2 ℤ →ₐ[ℤ] FunctionField3 g).toRingHom (X (Sum.inr y))
    rw [hφ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
    exact h.trans hAevalEq
  refine ⟨{
      cone :=
        { θ := ThetaCharacteristic g M, η := P.η, Φ := Frame g M, A := Fin d.m, wt := P.wt, «I» := P.relationIdeal2,
          blockOfSubmodules := fun G hG n => P.weighted_component_mem_kernel hG n, integral := hint,
          k₁ := thetaFrameExponent g, W := d.W, weightedHomogeneous := d.weightedHomogeneous,
          bound := fun α => complementVariables P (d.chart2 α).2.1,
          eqn := d.eqn, genMem := d.genMem, Δ := d.Δ, homogeneous2 := d.homogeneous2,
          dvd2 := d.dvd2, span := d.span }
      thetaEquiv := Equiv.refl _, frameEquiv := Equiv.refl _, value := value, c := d.c, hCPos9 := d.hCPos9, k₁_eq := rfl,
      vanishing3 := ?_, ρ := (aeval P.generator4 : MvPolynomial P.PresentationVariable2 ℤ →ₐ[ℤ] FunctionField3 g).toRingHom,
      hRhoDef4 := rfl, hRhoX2 := fun a => aeval_X _ _, hWEvaluation := d.wEval, D := d.D, hDSize := d.hDSize,
      hD4 := d.dEval, root := X (Sum.inr P.root), hRootWeightZero := ?_,
      hRhoRoot := (aeval_X _ _).trans P.genRootEq,
      r := d.r, ch := d.ch, hChHomogeneous := d.hChHomogeneous, hChExpansion := ?_,
      hChNonzero := fun k => (hNonzero _).2 (d.hChEvalNe k),
      hPolynomialLift := fun F hF => P.exists_pos_nat_mul_eq_aeval2 hF, reduceExists := ?_,
      hHomogeneousLift := fun G d hG => P.homogeneous_fraction_aeval hG,
      N₀ := d.a.natAbs * d.N₁ * d.Nf, hNPos17 := hProdPos, smooth := hsmooth,
      spanTop := fun N hN k => span_localization_eq_top_of_mem_radical _ (hChMem3 N hN k),
      spanDivisors := fun N hN k => span_localization_eq_top_of_mem_radical _ (hChMem2 N hN k), polynomialJacobianCoords := ?_,
      Φ := Polynomial.cyclotomic (8 * M ^ 2) ℤ, hPhiMonic := Polynomial.cyclotomic.monic _ _,
      hReduction13 := ?_, hPhiSeparable := fun p hp hNotDvd => (d.fibre p hp fun h => hNotDvd (h.trans hNfDvd)).1,
      k₁ := d.k₁, k₂ := d.k₂, fibre := ?_, hDeltaDivisors := ?_, radicalMem := ?_ },
    hd.level, ?_, hd.weight,
    ⟨hd.baseLe3.1, hd.baseLe3.2.1, hd.baseLe3.2.2.1, (Fintype.card_fin d.m).trans_le hd.baseLe3.2.2.2.1,
      hd.baseLe3.2.2.2.2⟩, hd.forms2, hd.toChartAtlas⟩
  · intro τ hτ
    obtain ⟨x₀, hRootMem, hRootSpec⟩ := exists_siegelChart_point hτ 1
    have hv : ∀ (G : MvPolynomial P.PresentationVariable2 ℤ) (F : SiegelChartAlgebra g),
        aeval P.generator4 G = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) F →
        aeval (Sum.elim (thetaConstant M τ) fun y => value y τ) G = ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.value2 x₀ F :=
      fun G F h => hValueSpec τ hτ G F h x₀ hRootSpec hRootMem
    have hValueEq : ∀ f, ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.value2 x₀ (frameJacobianForm M f) = thetaFrameDeterminant M τ f := fun f => by
      change (frameJacobianForm M f).1 x₀ = _
      rw [frameJacobianForm_apply, hRootSpec, hRootMem, one_pow, one_mul]
    have hT : ∀ σ, ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.value2 x₀ (selectedThetaProduct M σ).1 = selectedThetaConstantProduct M τ σ := by
      intro σ
      rw [selectedThetaProduct, SubmonoidClass.coe_finsetProd, map_prod, selectedThetaConstantProduct]
      refine Finset.prod_congr rfl fun s _ => ?_
      change (thetaGenerator M (σ s)).1 x₀ = _
      rw [scaledThetaConstant_apply, hRootSpec, hRootMem, one_mul]
    have hWEval : ∀ f, aeval (Sum.elim (thetaConstant M τ) fun y => value y τ) (d.W f) =
        d.c * thetaFrameDeterminant M τ f := fun f => by
      rw [hv (d.W f) ((d.c : SiegelChartAlgebra g) * frameJacobianForm M f) (by rw [map_mul, map_natCast]; exact d.wEval f),
        map_mul, map_natCast, hValueEq]
    have hDEval : ∀ E, aeval (Sum.elim (thetaConstant M τ) fun y => value y τ) (d.D E) =
        d.c * ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.value2 x₀ (scaledGradientDet M E) := fun E => by
      rw [hv (d.D E) ((d.c : SiegelChartAlgebra g) * scaledGradientDet M E) (by rw [map_mul, map_natCast]; exact d.dEval E),
        map_mul, map_natCast]
    have hI : ∀ G ∈ P.relationIdeal2, aeval (Sum.elim (thetaConstant M τ) fun y => value y τ) G = 0 := fun G hG =>
      (hv G 0 (by rw [map_zero]; exact (P.mem_relation_ideal_iff G).1 hG)).trans (map_zero _)
    obtain ⟨σ, hσ, hστ⟩ := hGoodEighth.2 τ hτ
    let φ : thetaJacobianAlgebra g M →+* ℂ :=
      (ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.value2 x₀).toRingHom.comp (thetaJacobianAlgebra g M).val.toRingHom
    have hPhiNe : φ (selectedThetaProduct M σ) ≠ 0 := by
      change ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.value2 x₀ (selectedThetaProduct M σ).1 ≠ 0
      rw [hT]
      exact hστ
    obtain ⟨f, hf⟩ := exists_map_ne_zero_of_mem_radical φ _ (hGoodEighth.1 σ hσ).1 hPhiNe
    obtain ⟨E, hE⟩ := exists_map_ne_zero_of_mem_radical φ _ (hGoodEighth.1 σ hσ).2 hPhiNe
    change ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.value2 x₀ (frameJacobianForm M f) ≠ 0 at hf
    change ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.value2 x₀ (scaledGradientDet M E) ≠ 0 at hE
    rw [hValueEq] at hf
    have hc' : (d.c : ℂ) ≠ 0 := by exact_mod_cast d.hCPos9.ne'
    change (∀ G ∈ P.relationIdeal2, aeval (Sum.elim (thetaConstant M τ) fun y => value y τ) G = 0) ∧
      (∃ α, aeval (Sum.elim (thetaConstant M τ) fun y => value y τ) (d.Δ α) ≠ 0) ∧
      (∃ f, aeval (Sum.elim (thetaConstant M τ) fun y => value y τ) (d.W f) ≠ 0) ∧
      ∀ f, aeval (Sum.elim (thetaConstant M τ) fun y => value y τ) (d.W f) = d.c * thetaFrameDeterminant M τ f
    refine ⟨hI, ?_, ⟨f, by rw [hWEval]; exact mul_ne_zero hc' hf⟩, hWEval⟩
    obtain ⟨hSigmaLeft, hSigmaRight⟩ := d.hExistsChart σ hσ fun h => hστ (by rw [← hT, h, map_zero])
    by_contra imported_bound_spec
    push Not at imported_bound_spec
    let ψ : MvPolynomial P.PresentationVariable2 ℤ →+* ℂ :=
      (aeval (Sum.elim (thetaConstant M τ) fun y => value y τ) : MvPolynomial P.PresentationVariable2 ℤ →ₐ[ℤ] ℂ).toRingHom
    have hle : P.relationIdeal2 ⊔ Ideal.span (Set.range d.Δ) ≤ RingHom.ker ψ :=
      sup_le (fun G hG => hI G hG) (Ideal.span_le.2 (by rintro _ ⟨α, rfl⟩; exact imported_bound_spec α))
    have h0 := (RingHom.ker_isPrime ψ).radical_le_iff.2 hle (d.hChartRadical hSigmaLeft f E)
    rw [RingHom.mem_ker] at h0
    change aeval (Sum.elim (thetaConstant M τ) fun y => value y τ) (C d.a * (d.ch hSigmaLeft * d.D E * d.W f)) = 0 at h0
    rw [map_mul, map_mul, map_mul, aeval_C, hv _ _ hSigmaRight, hT, hDEval, hWEval] at h0
    refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero hστ (mul_ne_zero hc' hE)) (mul_ne_zero hc' hf)) h0
    simpa using d.a_ne_zero
  · rw [← P.genEq]
    exact isWeightedHomogeneous_X ℤ _ (Sum.inr P.root : P.PresentationVariable2)
  · intro k
    obtain ⟨n, hn, e⟩ := d.hChExpansion k
    refine ⟨n, hn, e.trans ?_⟩
    simp only [thetaProductLinearCombination, map_sum, map_mul, map_intCast]
  · intro G k
    obtain ⟨n, hn, e⟩ := d.hChExpansion k
    obtain ⟨hx, hxi⟩ := P.aeval_mem_field_and_isIntegral G
    obtain ⟨m', hm'⟩ := integral_mul_product_pow_mem hfin hGoodFifth hGoodEighth hn hx hxi
    obtain ⟨F, hF, hFEq⟩ := Subalgebra.mem_map.1 hm'
    refine ⟨m', F, hF, ?_⟩
    change aeval P.generator4 G * aeval P.generator4 (d.ch k) ^ m' = _
    rw [e, ← hFEq]
    rfl
  · intro N hN k f hf
    change d.W f ∉ P.relationIdeal2 at hf
    by_cases ht : C (N : ℤ) * d.ch k ∈ P.relationIdeal2
    · have h0 : (0 : P.differenceQuotient) ∈ Submonoid.powers (Ideal.Quotient.mk P.relationIdeal2 (C (N : ℤ) * d.ch k)) :=
        (Submonoid.mem_powers_iff _ _).2 ⟨1, by rw [pow_one, Ideal.Quotient.eq_zero_iff_mem.2 ht]⟩
      have : Subsingleton (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 (C (N : ℤ) * d.ch k))) :=
        IsLocalization.subsingleton h0
      exact ⟨fun _ => 0, fun _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
    · refine Classical.choice ?_
      have hChEvalNe2 : aeval P.generator4 (d.ch k) ≠ 0 := fun h =>
        ht ((P.mem_relation_ideal_iff _).2 (by rw [map_mul, h, mul_zero]))
      obtain ⟨E, hE⟩ : ∃ E, d.D E ∉ P.relationIdeal2 := by
        by_contra imported_bound_spec
        push Not at imported_bound_spec
        obtain ⟨n, hn⟩ := hChMem2 N hN k
        have hSpanBot : Ideal.span (Set.range fun E => Ideal.Quotient.mk P.relationIdeal2 (d.D E)) = ⊥ :=
          Ideal.span_eq_bot.2 (by rintro _ ⟨E, rfl⟩; exact Ideal.Quotient.eq_zero_iff_mem.2 (imported_bound_spec E))
        rw [hSpanBot, Ideal.mem_bot, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, P.mem_relation_ideal_iff, map_pow] at hn
        exact ht ((P.mem_relation_ideal_iff _).2 (pow_eq_zero_iff'.1 hn).1)
      have hProdNotMem : C d.a * (d.ch k * d.D E * d.W f) ∉ P.relationIdeal2 := by
        rw [hNonzero, map_mul, map_mul, map_mul, aeval_C]
        refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero hChEvalNe2 ((hNonzero _).1 hE)) ((hNonzero _).1 hf))
        rw [algebraMap_int_eq, eq_intCast]
        have : CharZero (FunctionField3 g) := charZero_of_injective_algebraMap (algebraMap ℚ (FunctionField3 g)).injective
        exact_mod_cast d.a_ne_zero
      have := hsmooth N hN k
      exact localized_frame_evaluation_identity P d.W d.wEval
        (fun p : Frame g M × (Fin g → ThetaCharacteristic g M) =>
          Ideal.Quotient.mk P.relationIdeal2 (C d.a * (d.ch k * d.D p.2 * d.W p.1)))
        Prod.fst (fun p => d.etale k p.1 p.2) ht (hChMem N hN k) f hf hProdNotMem (d.etale k f E)
  · change Polynomial.aeval (X (Sum.inr P.root) : MvPolynomial P.PresentationVariable2 ℤ) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) ∈
      P.relationIdeal2
    rw [P.mem_relation_ideal_iff, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    change Polynomial.aeval (P.gen P.root) _ = 0
    rw [P.genRootEq, Polynomial.aeval_algebraMap_apply, aeval_cyclotomic_discriminant_twist_root hM, map_zero]
  · intro p hp hNotDvd hFibre _ _ ω hω
    exact (d.fibre p hp fun h => hNotDvd (h.trans hNfDvd)).2 hFibre ω hω
  · intro α
    exact ⟨(d.chart2 α).1, (d.chart2 α).2.1, (d.chart2 α).2.2, (d.hChartNotMem α).1, (d.hChartNotMem α).2.1,
      (dvd_mul_left _ _).trans (d.hChartNotMem α).2.2⟩
  · intro k f E
    obtain ⟨b, hb⟩ := haN _ dvd_rfl
    have h := Ideal.mul_mem_left _ (C b) (d.hChartRadical k f E)
    convert h using 1
    rw [hb, C_mul]
    ring
  · refine (congrArg (IsSizedOverIndependent S) (funext fun x => ?_)).mpr hd.sized
    rcases x with l | c
    · exact congrArg (baseFractionToFiberField g) (aeval_X P.generator4 l)
    · rfl

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
