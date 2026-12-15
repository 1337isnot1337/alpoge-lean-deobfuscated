/- Reading edition
Uses an augmented Jacobian matrix and dual derivations to show regular systems yield
transcendence bases, expresses derivations through adjugates and clears denominators,
proving the generic sequence dichotomy.
-/

module
public import P.AbelianHeights.H.HeightBoundStatementCatalog
public import P.Vojta.G.GenericRegularPointViaAdjugate
public import P.Vojta.R.RegularityViaAugmentedJacobian
public import P.Vojta.B.BoundedIntegerPolynomialClosure
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.A.AssembledLogJacobianBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
open MvPolynomial Matrix ArithmeticCore.V.Vojta

namespace liftGenericSequence

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def regularJacobian (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) : Matrix ι ι (MvPolynomial ι ℤ) :=
  Matrix.of fun i l => if i ∈ T then if i = l then 1 else 0 else pderiv l (ρ i)

private lemma regularJacobian_mulVec_eq_zero_iff {F : Type} [Field F] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ) (x v : ι → F) :
    (aeval x).mapMatrix (regularJacobian T ρ) *ᵥ v = 0 ↔
      (∀ l ∈ T, v l = 0) ∧ ∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0 := by
  simp only [_root_.funext_iff, Matrix.mulVec, dotProduct, regularJacobian, AlgHom.mapMatrix_apply,
    Matrix.map_apply]
  refine ⟨fun h => ⟨fun l hl => by simpa [hl] using h l, fun i hi => by
    simpa [hi, mul_comm] using h i⟩, fun ⟨h₁, h₂⟩ i => ?_⟩
  by_cases hi : i ∈ T
  · simpa [hi] using h₁ i hi
  · simpa [hi, mul_comm] using h₂ i hi

private lemma aeval_det_regularJacobian_ne_zero {F : Type} [Field F] {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ}
    {x : ι → F} (hx : IsRegularSystemAt T ρ x) : aeval x (regularJacobian T ρ).det ≠ 0 := by
  rw [AlgHom.map_det, Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨v, hWitness, hM⟩
  have key := (regularJacobian_mulVec_eq_zero_iff T ρ x v).1 hM
  exact hWitness (hx.2 v key.1 key.2)

private theorem derivation_aeval_eq_sum_pderiv31 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)
    (x : ι → K) (q : MvPolynomial ι ℤ) : D (aeval x q) = ∑ l, aeval x (pderiv l q) * D (x l) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, map_add, pderiv_X, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, Pi.single_apply]
    simp [mul_comm, mul_left_comm]

private theorem derivation_eq_zero_of_generators3 {K : Type} [Field K] [CharZero K] {w : ι → K}
    (hw : gen w = ⊤) (D : Derivation ℚ K K) (hD : ∀ l, D (w l) = 0) : D = 0 := by
  refine Derivation.ext fun a => ?_
  rw [Derivation.zero_apply]
  have ha : a ∈ gen w := hw ▸ IntermediateField.mem_top
  induction ha using IntermediateField.adjoin_induction with
  | mem b hb => obtain ⟨l, rfl⟩ := hb; exact hD l
  | algebraMap q => exact D.map_algebraMap q
  | add b c _ _ hb hc => rw [map_add, hb, hc, add_zero]
  | inv b _ hb => rw [Derivation.leibniz_inv, hb, smul_zero]
  | mul b c _ _ hb hc => rw [Derivation.leibniz, hb, hc, smul_zero, smul_zero, add_zero]

private theorem derivation_eq_zero_of_regularSystem {K : Type} [Field K] [CharZero K] {T : Finset ι}
    {ρ : ι → MvPolynomial ι ℤ} {w : ι → K} (hgen : gen w = ⊤) (hw : IsRegularSystemAt T ρ w)
    (D : Derivation ℚ K K) (hD : ∀ l ∈ T, D (w l) = 0) : D = 0 := by
  have hWitness : (fun l => D (w l)) = 0 := hw.2 _ hD fun i hi => by
    have h := congrArg D (hw.1 i hi)
    rw [map_zero, derivation_aeval_eq_sum_pderiv31] at h
    rw [← h]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  exact derivation_eq_zero_of_generators3 hgen D fun l => congrFun hWitness l

private theorem exists_dual_derivations {K : Type} [Field K] [CharZero K] {κ : Type} [Finite κ] [DecidableEq κ]
    {y : κ → K} (hy : IsTranscendenceBasis ℚ y) :
    ∃ D : κ → Derivation ℚ K K, ∀ i j, D i (y j) = if i = j then 1 else 0 := by
  have := Fintype.ofFinite κ
  let e := Fintype.equivFin κ
  have hy' : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) (y ∘ e.symm) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ _).1 ((isTranscendenceBasis_equiv e.symm).2 hy)
  obtain ⟨D, -, hD⟩ := ArithmeticCore.V.LogJacobianBounds.finite_dual_derivations_exist K ⊥ _ (y ∘ e.symm) hy'
  refine ⟨fun i => D (e i), fun i j => ?_⟩
  simpa [e.injective.eq_iff] using hD (e i) (e j)

private theorem isTranscendenceBasis_of_regularSystem {K : Type} [Field K] [CharZero K] {T : Finset ι}
    {ρ : ι → MvPolynomial ι ℤ} {w : ι → K} (hgen : gen w = ⊤) (hw : IsRegularSystemAt T ρ w)
    (hind : AlgebraicIndependent ℚ fun t : T => w t) : IsTranscendenceBasis ℚ fun t : T => w t := by
  classical
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range w)) K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top,
      show IntermediateField.adjoin ℚ _ = ⊤ from hgen, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨u, hLowerSub, hUpperSub, hu⟩ := exists_isTranscendenceBasis_between (R := ℚ)
    (Set.range fun t : T => w t) (Set.range w) (by rintro _ ⟨t, rfl⟩; exact ⟨t, rfl⟩)
    hind.to_subtype_range
  have : Finite u := (Set.finite_range w).subset hUpperSub
  obtain ⟨D, hD⟩ := exists_dual_derivations hu
  have hURange : u = Set.range fun t : T => w t := by
    refine Set.Subset.antisymm (fun a ha => ?_) hLowerSub
    by_contra hna
    have h0 := derivation_eq_zero_of_regularSystem hgen hw (D ⟨a, ha⟩) fun l hl => ?_
    · simpa [h0] using hD ⟨a, ha⟩ ⟨a, ha⟩
    · refine (hD ⟨a, ha⟩ ⟨w l, hLowerSub ⟨⟨l, hl⟩, rfl⟩⟩).trans (ite_eq_right_iff.2 fun h => ?_)
      exact absurd ⟨⟨l, hl⟩, (congrArg Subtype.val h).symm⟩ hna
  subst hURange
  exact (isTranscendenceBasis_subtype_range hind.injective).1 hu

private theorem regularJacobian_mulVec_derivation {K : Type} [Field K] [CharZero K] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ) (w : ι → K) (hw : ∀ i ∉ T, aeval w (ρ i) = 0)
    (D : Derivation ℚ K K) {t : ι} (ht : t ∈ T) (hD : ∀ l ∈ T, D (w l) = if l = t then 1 else 0) :
    (aeval w).mapMatrix (regularJacobian T ρ) *ᵥ (fun l => D (w l)) = Pi.single t 1 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, regularJacobian, AlgHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.of_apply, Pi.single_apply]
  by_cases hi : i ∈ T
  · simp [hi, hD i hi]
  · have h := congrArg D (hw i hi)
    rw [map_zero, derivation_aeval_eq_sum_pderiv31] at h
    simpa [hi, show i ≠ t from fun h => hi (h ▸ ht)] using h

private theorem det_mul_deriv_eq_adjugate {K : Type} [Field K] [CharZero K] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ) (w : ι → K) (hw : ∀ i ∉ T, aeval w (ρ i) = 0)
    (D : Derivation ℚ K K) {t : ι} (ht : t ∈ T) (hD : ∀ l ∈ T, D (w l) = if l = t then 1 else 0)
    (l : ι) : aeval w (regularJacobian T ρ).det * D (w l) = aeval w ((regularJacobian T ρ).adjugate l t) := by
  have h := congrArg (fun u => ((aeval w).mapMatrix (regularJacobian T ρ)).adjugate *ᵥ u)
    (regularJacobian_mulVec_derivation T ρ w hw D ht hD)
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_single_one, Matrix.col_apply] at h
  have hl := congrFun h l
  rw [← AlgHom.map_adjugate] at hl
  rw [AlgHom.map_det]
  simpa [Matrix.col_apply] using hl

private theorem exists_pow_mul_aeval_eq {J : Type} (d : MvPolynomial ι ℤ) (a : J → MvPolynomial ι ℤ)
    (f : MvPolynomial (ι ⊕ J) ℤ) :
    ∃ (N : ℕ) (g : MvPolynomial ι ℤ), ∀ (L : Type) [CommRing L] (z : ι → L) (u : J → L),
      (∀ j, aeval z d * u j = aeval z (a j)) → aeval z d ^ N * aeval (Sum.elim z u) f = aeval z g := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, fun L _ z u _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨N, g, hg⟩ := hp
    obtain ⟨N', g', hg'⟩ := hq
    refine ⟨N + N', d ^ N' * g + d ^ N * g', fun L _ z u hu => ?_⟩
    rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, ← hg L z u hu, ← hg' L z u hu]
    ring
  | mul_X p i hp =>
    obtain ⟨N, g, hg⟩ := hp
    rcases i with l | j
    · refine ⟨N, g * X l, fun L _ z u hu => ?_⟩
      rw [map_mul, aeval_X, map_mul, aeval_X, ← hg L z u hu, Sum.elim_inl]
      ring
    · refine ⟨N + 1, g * a j, fun L _ z u hu => ?_⟩
      rw [map_mul, aeval_X, map_mul, ← hg L z u hu, ← hu j, Sum.elim_inr]
      ring

private theorem specialises_extend_by_fractions {K F J : Type} [Field K] [Field F] {w : ι → K} {x : ι → F}
    (hwx : Specialises2 w x) (d : MvPolynomial ι ℤ) (a : J → MvPolynomial ι ℤ) (hd : aeval x d ≠ 0)
    (u : J → K) (u' : J → F) (hu : ∀ j, aeval w d * u j = aeval w (a j))
    (hu' : ∀ j, aeval x d * u' j = aeval x (a j)) : Specialises2 (Sum.elim w u) (Sum.elim x u') := by
  intro f hf
  obtain ⟨N, g, hg⟩ := exists_pow_mul_aeval_eq d a f
  have h1 : aeval w g = 0 := by rw [← hg K w u hu, hf, mul_zero]
  have h2 := hg F x u' hu'
  rw [hwx g h1] at h2
  exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hd)

private theorem exceptional_mono {σ L : Type} [CommRing L] {e e' : ℕ} {z : σ → L} (h : e ≤ e')
    (he : Exceptional2 e z) : Exceptional2 e' z :=
  let ⟨H, h0, hb, hz⟩ := he
  ⟨H, h0, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

end liftGenericSequence

open liftGenericSequence in
public theorem genericSequence_holds : liftGenericSequence := by
  intro G G' hGG' hT s ι F _ _ _ _ T ρ x a₀ hcard hρ hx hx₀
  obtain ⟨⟨⟨-, -, -, -, -, -, -, -, hnorm, hNormAux, -, -⟩, -⟩, -⟩ := hT
  obtain ⟨K, _, _, w, hgen, hwx, hSpec, hind⟩ := ArithmeticCore.V.Vojta.Field.regular_system_generic_lift ι F T ρ x hx
  have hFieldCondition : IsRegularSystemAt T ρ w := ArithmeticCore.V.Vojta.Field.regularity_of_specialisation ι K F T ρ w x hwx hSpec hx
  let E : IndependentParameterField := IndependentParameterField.mk K T (fun t : T => w t) hind
  have hsize : ∀ l, AlgOfSize2 (G s) E.y (w l) := hNormAux s ι K T ρ w hcard (fun i _ => hρ i) hFieldCondition
  have hGLe : G s ≤ G' s := hGG'.le (i := 1) le_rfl (by norm_num)
  have hs : s ≤ G' s := (hGG'.1.lowerTail s).le.trans hGLe
  by_cases h1 : w a₀ = 1
  · right
    obtain ⟨hEmb, hEmbSpec⟩ := exists_dual_derivations (isTranscendenceBasis_of_regularSystem hgen hFieldCondition hind)
    have hdx := aeval_det_regularJacobian_ne_zero hx
    refine ⟨K, inferInstance, inferInstance, w, hind, hEmb,
      fun t l => aeval x ((regularJacobian T ρ).adjugate l t) * (aeval x (regularJacobian T ρ).det)⁻¹,
      ⟨⟨(Fintype.card_le_of_injective _ Subtype.val_injective).trans (hcard.trans hs),
        hcard.trans hs, fun l => exceptional_mono hGLe (hsize l)⟩, h1, rfl, hEmbSpec, ?_⟩⟩
    refine specialises_extend_by_fractions hwx (regularJacobian T ρ).det
      (fun q : T × ι => (regularJacobian T ρ).adjugate q.2 q.1) hdx _ _ (fun q => ?_) (fun q => ?_)
    · refine det_mul_deriv_eq_adjugate T ρ w hSpec (hEmb q.1) q.1.2 (fun l hl => ?_) q.2
      refine (hEmbSpec q.1 ⟨l, hl⟩).trans ?_
      split_ifs with h₁ h₂ h₂
      · rfl
      · exact absurd (congrArg Subtype.val h₁).symm h₂
      · exact absurd (Subtype.ext h₂.symm) h₁
      · rfl
    · change aeval x (regularJacobian T ρ).det * (aeval x ((regularJacobian T ρ).adjugate q.2 q.1) *
        (aeval x (regularJacobian T ρ).det)⁻¹) = _
      rw [mul_comm, mul_assoc, inv_mul_cancel₀ hdx, mul_one]
  · left
    have hb : Bounded2 (G s) (X a₀ + C (-1) : MvPolynomial ι ℤ) := by
      have hL := polynomial_bound_properties2 ι ι 1 1 (X a₀) (C (-1))
      have h2 : Bounded2 2 (X a₀ + C (-1) : MvPolynomial ι ℤ) :=
        hL.2.2.2.2.2.1 (hL.2.2.1 a₀) (hL.2.2.2.1 (-1) (by norm_num))
      exact ⟨h2.1.trans (by have := hGG'.1.add_two_le_growth s; omega),
        h2.2.trans (Nat.pow_le_pow_right (by norm_num) (by have := hGG'.1.add_two_le_growth s; omega))⟩
    obtain ⟨H, hHBound, hHSpec, hH⟩ := hnorm E (G s) ι w Subtype.val _ rfl hsize hb (by
      simpa [sub_eq_zero, add_neg_eq_zero] using h1)
    exact exceptional_mono (hGG'.le (i := 2) le_rfl (by norm_num))
      ⟨H, hHBound, hHSpec, hH F x hwx (by simp [hx₀])⟩

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
