/- Reading edition
Develops homogenization by coordinate scaling, evaluation of homogenized polynomials at
integer points, and specialization of generic minimal polynomials and coefficient
polynomials to concrete number field data.
-/

module
public import P.AbelianHeights.S.ScaledConeChartArithmeticConditions

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.CoordinateSpecialization

open MvPolynomial ArithmeticCore.AbelianHeights2 ArithmeticCore.AbelianHeights2.AtlasAssembly

section Lemmas7

variable {ι K : Type} [Field K] (T : ι → Prop) [DecidablePred T]

def scaleByCoord (n : ι) (v : ι → K) : ι → K := fun i => if T i then v i / v n else v i

private theorem monomial_prod_scale (n : ι) (v : ι → K) (hWitness : v n ≠ 0) (m : ι →₀ ℕ) :
    m.prod (fun i e => v i ^ e) =
      v n ^ markedDegree T m * m.prod (fun i e => scaleByCoord T n v i ^ e) := by
  unfold markedDegree Finsupp.prod Finsupp.sum
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold scaleByCoord
  dsimp only
  split_ifs
  · rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hWitness)]
  · simp

theorem eval_homogenizeTo (n : ι) (D : ℕ) (E : MvPolynomial ι ℤ) (v : ι → K)
    (hWitness : v n ≠ 0) (hD : ∀ m ∈ E.support, markedDegree T m ≤ D) :
    eval₂ (Int.castRingHom K) v (homogenizeTo T n D E) =
      v n ^ D * eval₂ (Int.castRingHom K) (scaleByCoord T n v) E := by
  unfold homogenizeTo
  conv_rhs => rw [E.as_sum]
  rw [eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval₂_monomial, eval₂_monomial,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), monomial_prod_scale T n v hWitness m]
  have h := hD m hm
  conv_rhs => rw [← Nat.add_sub_cancel' h, pow_add]
  ring

theorem eval_homogenization_of_ne_zero (n : ι) (E : MvPolynomial ι ℤ) (v : ι → K) (hWitness : v n ≠ 0) :
    eval₂ (Int.castRingHom K) v (homogenize14 T n E) =
      v n ^ maxMarkedDegree T E * eval₂ (Int.castRingHom K) (scaleByCoord T n v) E :=
  eval_homogenizeTo T n _ E v hWitness fun _ hm => Finset.le_sup (f := markedDegree T) hm

theorem marked_degree_preserved_homogenizeTo (T' : ι → Prop) [DecidablePred T'] (n : ι) (D : ℕ)
    (E : MvPolynomial ι ℤ) (hn : ¬ T' n) (m : ι →₀ ℕ) (hm : m ∈ (homogenizeTo T n D E).support) :
    ∃ m₀ ∈ E.support, markedDegree T' m = markedDegree T' m₀ := by
  classical
  unfold homogenizeTo at hm
  obtain ⟨m₀, hm₀, hm'⟩ := Finset.mem_biUnion.1 (support_sum hm)
  refine ⟨m₀, hm₀, ?_⟩
  rw [Finset.mem_singleton.1 (support_monomial_subset hm')]
  unfold markedDegree
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun i a b => by split_ifs <;> simp),
    Finsupp.sum_single_index (by simp)]
  simp [hn]

end Lemmas7

section Values

variable {𝒞 : Cone} {d₀ d' : ℕ}

def normalizedPoint (ζ : AtlasAssembly 𝒞 d₀ d' → ℤ) : AtlasAssembly 𝒞 d₀ d' → ℚ := fun l =>
  if isCopyCoord true l then ζ l / ζ (den true)
  else if isCopyCoord false l then ζ l / ζ (den false)
  else if isTransitionCoord l then ζ l / ζ sharedDen else ζ l

private theorem rat_cast_eval_eq_eval_map {ι : Type} (ζ : ι → ℤ) (P : MvPolynomial ι ℤ) :
    ((eval ζ P : ℤ) : ℚ) = eval₂ (Int.castRingHom ℚ) (fun l => (ζ l : ℚ)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C, eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem scale_composition_eq_normalized (ζ : AtlasAssembly 𝒞 d₀ d' → ℤ) :
    scaleByCoord isTransitionCoord sharedDen (scaleByCoord (isCopyCoord false) (den false)
      (scaleByCoord (isCopyCoord true) (den true) fun l => (ζ l : ℚ))) = normalizedPoint ζ ∧
    scaleByCoord (isCopyCoord true) (den true) (scaleByCoord (isCopyCoord false) (den false)
      (scaleByCoord isTransitionCoord sharedDen fun l => (ζ l : ℚ))) = normalizedPoint ζ := by
  constructor <;> funext l <;> rcases l with ⟨c, _ | _⟩ | (_ | _) | _ <;>
    (try cases c) <;> simp [scaleByCoord, normalizedPoint, isCopyCoord, isTransitionCoord, den, sharedDen]

theorem eval_homogenizeAll_eq_unit_mul (ζ : AtlasAssembly 𝒞 d₀ d' → ℤ) (h₁ : ζ (den true) ≠ 0)
    (h₂ : ζ (den false) ≠ 0) (h₃ : ζ sharedDen ≠ 0) (E : CoordPoly 𝒞 d₀ d') :
    ∃ u : ℚ, u ≠ 0 ∧
      ((eval ζ (homogenizeAll E) : ℤ) : ℚ) = u * eval₂ (Int.castRingHom ℚ) (normalizedPoint ζ) E := by
  have e₁ : ((ζ (den true) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₁
  have e₂ : scaleByCoord (isCopyCoord true) (den true) (fun l => (ζ l : ℚ)) (den false) =
      ζ (den false) := by simp [scaleByCoord, isCopyCoord, den]
  have e₃ : scaleByCoord (isCopyCoord false) (den false)
      (scaleByCoord (isCopyCoord true) (den true) fun l => (ζ l : ℚ)) sharedDen = ζ sharedDen := by
    simp [scaleByCoord, isCopyCoord, sharedDen]
  have e₂' : ((ζ (den false) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₂
  have hCastNe3 : ((ζ sharedDen : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₃
  unfold homogenizeAll
  rw [rat_cast_eval_eq_eval_map, eval_homogenization_of_ne_zero _ _ _ _ ?h1, eval_homogenization_of_ne_zero _ _ _ _ ?h2,
    eval_homogenization_of_ne_zero _ _ _ _ ?h3, (scale_composition_eq_normalized ζ).1, e₂, e₃, ← mul_assoc, ← mul_assoc]
  · refine ⟨_, ?_, rfl⟩
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ e₁) (pow_ne_zero _ e₂')) (pow_ne_zero _ hCastNe3)
  case h1 => exact e₁
  case h2 => rw [e₂]; exact e₂'
  case h3 => rw [e₃]; exact hCastNe3

theorem eval_homogenizeJointly (ζ : AtlasAssembly 𝒞 d₀ d' → ℤ) (h₁ : ζ (den true) ≠ 0)
    (h₂ : ζ (den false) ≠ 0) (h₃ : ζ sharedDen ≠ 0) (E E' : CoordPoly 𝒞 d₀ d') :
    ((eval ζ (homogenizeJointly E E') : ℤ) : ℚ) =
      (ζ (den true) : ℚ) ^ max (maxMarkedDegree (isCopyCoord true) E)
          (maxMarkedDegree (isCopyCoord true) E') *
        (ζ (den false) : ℚ) ^ max (maxMarkedDegree (isCopyCoord false) E)
          (maxMarkedDegree (isCopyCoord false) E') *
        (ζ sharedDen : ℚ) ^ max (maxMarkedDegree isTransitionCoord E)
          (maxMarkedDegree isTransitionCoord E') *
        eval₂ (Int.castRingHom ℚ) (normalizedPoint ζ) E := by
  have e₁ : ((ζ sharedDen : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₃
  have e₂ : scaleByCoord isTransitionCoord sharedDen (fun l => (ζ l : ℚ)) (den false) =
      ζ (den false) := by simp [scaleByCoord, isTransitionCoord, den]
  have e₃ : scaleByCoord (isCopyCoord false) (den false)
      (scaleByCoord isTransitionCoord sharedDen fun l => (ζ l : ℚ)) (den true) = ζ (den true) := by
    simp [scaleByCoord, isCopyCoord, isTransitionCoord, den]
  have e₂' : ((ζ (den false) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₂
  have e₁' : ((ζ (den true) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₁
  have hnot : ¬ isTransitionCoord (den false : AtlasAssembly 𝒞 d₀ d') ∧
      ¬ isTransitionCoord (den true : AtlasAssembly 𝒞 d₀ d') ∧
      ¬ isCopyCoord false (den true : AtlasAssembly 𝒞 d₀ d') := by
    simp [isTransitionCoord, isCopyCoord, den]
  unfold homogenizeJointly
  rw [rat_cast_eval_eq_eval_map, eval_homogenizeTo _ _ _ _ _ ?v1 ?d1, eval_homogenizeTo _ _ _ _ _ ?v2 ?d2,
    eval_homogenizeTo _ _ _ _ _ ?v3 ?d3, (scale_composition_eq_normalized ζ).2, e₂, e₃]
  · ring
  case v1 => exact e₁
  case v2 => rw [e₂]; exact e₂'
  case v3 => rw [e₃]; exact e₁'
  case d3 =>
    intro m hm
    exact le_max_of_le_left (Finset.le_sup (f := markedDegree _) hm)
  case d2 =>
    intro m hm
    obtain ⟨m₀, hm₀, hd⟩ := marked_degree_preserved_homogenizeTo _ _ _ _ _ hnot.2.2 m hm
    rw [hd]
    exact le_max_of_le_left (Finset.le_sup (f := markedDegree _) hm₀)
  case d1 =>
    intro m hm
    obtain ⟨m₁, hm₁, hd₁⟩ := marked_degree_preserved_homogenizeTo _ _ _ _ _ hnot.1 m hm
    obtain ⟨m₀, hm₀, hd₀⟩ := marked_degree_preserved_homogenizeTo _ _ _ _ _ hnot.2.1 m₁ hm₁
    rw [hd₁, hd₀]
    exact le_max_of_le_left (Finset.le_sup (f := markedDegree _) hm₀)

end Values

section Norms

open Polynomial

theorem map_remainderCoeff {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {c : R[X]}
    (hc : c.Monic) (d : ℕ) (h : R[X]) (i : Fin d) :
    f (remCoeffs c d h i) = remCoeffs (c.map f) d (h.map f) i := by
  simp only [remCoeffs]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic f hc]

theorem map_remainder_coeff3 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {c : R[X]}
    (hc : c.Monic) (d : ℕ) (h : R[X]) :
    f (resultantDet c d h) = resultantDet (c.map f) d (h.map f) := by
  simp only [resultantDet]
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [quotientMulMatrix, map_remainderCoeff f hc]

theorem remainder_coeff_eq_zero_of_aeval {K L : Type*} [Field K] [Field L] [Algebra K L] {θ : L}
    (d : ℕ) (h : K[X]) (hh : aeval θ h = 0) (i : Fin d) : remCoeffs (minpoly K θ) d h i = 0 := by
  simp only [remCoeffs]
  by_cases hi : IsIntegral K θ
  · rw [(Polynomial.modByMonic_eq_zero_iff_dvd (minpoly.monic hi)).2 (minpoly.dvd K θ hh)]
    simp
  · have h0 : h = 0 := by
      have := minpoly.dvd K θ hh
      rwa [minpoly.eq_zero hi, zero_dvd_iff] at this
    simp [h0]

private theorem power_basis_repr_aeval_eq_coeff_mod {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {θ : L} (b : Module.Basis (Fin (minpoly K θ).natDegree) K L)
    (hb : ∀ i, b i = θ ^ (i : ℕ)) (p : K[X]) (i : Fin (minpoly K θ).natDegree) :
    b.repr (aeval θ p) i = (p %ₘ minpoly K θ).coeff i := by
  have hi : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  have hm := minpoly.monic hi
  rw [← aeval_modByMonic_eq_self_of_root (minpoly.aeval K θ)]
  have hModDegLt : (p %ₘ minpoly K θ).natDegree < (minpoly K θ).natDegree :=
    natDegree_modByMonic_lt p hm (minpoly.ne_one K θ)
  rw [aeval_eq_sum_range' hModDegLt, ← Fin.sum_univ_eq_sum_range
    (fun k => (p %ₘ minpoly K θ).coeff k • θ ^ k)]
  simp_rw [← hb]
  rw [b.repr_sum_self]

theorem norm_det_eq_algebra_norm {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    {θ : L} (hθ : IntermediateField.adjoin K {θ} = ⊤) (h : K[X]) :
    resultantDet (minpoly K θ) (Module.finrank K L) h = Algebra.norm K (aeval θ h) := by
  have hi : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  have hn : Module.finrank K L = (minpoly K θ).natDegree := by
    have := IntermediateField.adjoin.finrank hi
    rwa [hθ, IntermediateField.finrank_top'] at this
  let b : Module.Basis (Fin (minpoly K θ).natDegree) K L :=
    basisOfLinearIndependentOfCardEqFinrank' _ (linearIndependent_pow θ) (by simp [hn])
  have hb : ∀ i, b i = θ ^ (i : ℕ) := fun i => by
    simp [b]
  rw [hn, Algebra.norm_eq_matrix_det b]
  simp only [resultantDet]
  congr 1
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, hb, ← aeval_X_pow (R := K), ← map_mul,
    power_basis_repr_aeval_eq_coeff_mod b hb]
  simp [quotientMulMatrix, remCoeffs, mul_comm]

end Norms

section Homogeneous

theorem aeval_weighted_scale4 {σ A : Type*} [CommRing A] (w : σ → ℕ) (s : A) (z : σ → A) {m : ℕ}
    (H : MvPolynomial σ ℤ) (hH : H.IsWeightedHomogeneous w m) :
    aeval (fun v => s ^ w v * z v) H = s ^ m * aeval z H := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = m := hH (mem_support_iff.mp hd)
  have hp : ∏ i ∈ d.support, (s ^ w i * z i) ^ d i =
      s ^ Finsupp.weight w d * ∏ i ∈ d.support, z i ^ d i := by
    simp only [mul_pow, ← pow_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 2
    rw [Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  rw [hp, hw]
  ring

theorem aeval_weighted_scale_eq_zero2 {σ A : Type*} [CommRing A] (w : σ → ℕ) (s : A) (z : σ → A)
    (I : Ideal (MvPolynomial σ ℤ))
    (hI : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent w m G ∈ I) (hz : ∀ G ∈ I, aeval z G = 0)
    (G : MvPolynomial σ ℤ) (hG : G ∈ I) : aeval (fun v => s ^ w v * z v) G = 0 := by
  have hfin := weightedHomogeneousComponent_finsupp (w := w) G
  rw [← sum_weightedHomogeneousComponent w G, finsum_eq_sum _ hfin, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [aeval_weighted_scale4 w s z _ (weightedHomogeneousComponent_isWeightedHomogeneous m G),
    hz _ (hI G hG m), mul_zero]

end Homogeneous

section Main

def rationalSpecialization {𝒞 : Cone} {d₀ d' : ℕ} (ζ : AtlasAssembly 𝒞 d₀ d' → ℤ) : CoordPoly 𝒞 d₀ d' →+* ℚ :=
  eval₂Hom (Int.castRingHom ℚ) (normalizedPoint ζ)

def specializeEval {𝒞 : Cone} {d₀ d' : ℕ} {L' : Type} [Field L'] [Algebra ℚ L']
    (ζ : AtlasAssembly 𝒞 d₀ d' → ℤ) (θ : L') : Polynomial (CoordPoly 𝒞 d₀ d') →+* L' :=
  (Polynomial.aeval θ).toRingHom.comp (Polynomial.mapRingHom (rationalSpecialization ζ))

variable {𝒞 : Cone} {d₀ d' : ℕ} {L L' : Type} [Field L] [Field L'] [Algebra ℚ L']
  [Algebra L L']

theorem specialize_eval_apply (ζ : AtlasAssembly 𝒞 d₀ d' → ℤ) (θ : L')
    (h : Polynomial (CoordPoly 𝒞 d₀ d')) :
    specializeEval ζ θ h = Polynomial.aeval θ (h.map (rationalSpecialization ζ)) := rfl

@[simp] theorem specialize_eval_C (ζ : AtlasAssembly 𝒞 d₀ d' → ℤ) (θ : L') (p : CoordPoly 𝒞 d₀ d') :
    specializeEval ζ θ (Polynomial.C p) = algebraMap ℚ L' (rationalSpecialization ζ p) := by
  simp [specialize_eval_apply]

@[simp] theorem specialize_eval_X (ζ : AtlasAssembly 𝒞 d₀ d' → ℤ) (θ : L') :
    specializeEval ζ θ (Polynomial.X) = θ := by
  simp [specialize_eval_apply]

@[simp] theorem tower_eval_hom_X (ζ : AtlasAssembly 𝒞 d₀ d' → ℤ) (l : AtlasAssembly 𝒞 d₀ d') :
    rationalSpecialization ζ (X l) = normalizedPoint ζ l := by
  simp [rationalSpecialization]

theorem normalized_point_copy (ζ : AtlasAssembly 𝒞 d₀ d' → ℤ) {c : Bool} {l : AtlasAssembly 𝒞 d₀ d'}
    (hl : isCopyCoord c l) : normalizedPoint ζ l = ζ l / ζ (den c) := by
  rcases l with ⟨c', _ | _⟩ | _ <;> simp only [isCopyCoord] at hl
  subst hl
  cases c' <;> simp [normalizedPoint, isCopyCoord, den]

theorem normalized_point_transition (ζ : AtlasAssembly 𝒞 d₀ d' → ℤ) {l : AtlasAssembly 𝒞 d₀ d'}
    (hl : isTransitionCoord l) : normalizedPoint ζ l = ζ l / ζ sharedDen := by
  rcases l with _ | (_ | _) | _ <;> simp [isTransitionCoord] at hl
  simp [normalizedPoint, isCopyCoord, isTransitionCoord]

@[simp] theorem normalized_point_den (ζ : AtlasAssembly 𝒞 d₀ d' → ℤ) (c : Bool) :
    normalizedPoint ζ (den c) = ζ (den c) := by
  simp [normalizedPoint, isCopyCoord, isTransitionCoord, den]

theorem specialize_eval_poly_of_coeffs (ζ : AtlasAssembly 𝒞 d₀ d' → ℤ) (θ α : L') (n : ℤ) (N : Fin d' → ℤ)
    (w : Fin d' → CoordPoly 𝒞 d₀ d') (hw : ∀ k, rationalSpecialization ζ (w k) = (N k : ℚ) / n)
    (hα : hasPowerBasisExpansion θ n N α) : specializeEval ζ θ (polyOfCoeffs12 w) = α := by
  rw [hα, polyOfCoeffs12]
  simp [map_sum, hw]

theorem specialize_eval_base_element_poly (ζ : AtlasAssembly 𝒞 d₀ d' → ℤ) (c : Bool) (θ' : L') (θ α : L) (n : ℤ)
    (N : Fin d₀ → ℤ) (w : Fin d₀ → CoordPoly 𝒞 d₀ d')
    (hprim : specializeEval ζ θ' (embeddingPoly c) = algebraMap L L' θ)
    (hw : ∀ k, rationalSpecialization ζ (w k) = (N k : ℚ) / n) (hα : hasPowerBasisExpansion θ n N α) :
    specializeEval ζ θ' (baseElementPoly c w) = algebraMap L L' α := by
  rw [hα, baseElementPoly]
  simp [map_sum, hw, hprim]

theorem specialize_eval_comp (ζ : AtlasAssembly 𝒞 d₀ d' → ℤ) (θ : L')
    (p q : Polynomial (CoordPoly 𝒞 d₀ d')) :
    specializeEval ζ θ (p.comp q) = Polynomial.aeval (specializeEval ζ θ q) (p.map (rationalSpecialization ζ)) := by
  simp [specialize_eval_apply, Polynomial.map_comp, Polynomial.aeval_comp]

theorem specialize_eval_aeval (ζ : AtlasAssembly 𝒞 d₀ d' → ℤ) (θ : L')
    (x : 𝒞.θ ⊕ 𝒞.η → Polynomial (CoordPoly 𝒞 d₀ d')) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    specializeEval ζ θ (aeval x G) = aeval (fun v => specializeEval ζ θ (x v)) G := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem map_defining_polynomial_eq_minpoly (ζ : AtlasAssembly 𝒞 d₀ d' → ℤ) (c : Bool) (θ : L')
    (h : minpoly ℚ θ = monicPolynomialOfRatios d' (ζ (den c)) (fun k => ζ (extMinpolyCoeffCoord c k))) :
    (extMinpoly c).map (rationalSpecialization ζ) = minpoly ℚ θ := by
  rw [h, extMinpoly, monicPolynomialOfRatios]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, tower_eval_hom_X]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [normalized_point_copy ζ (c := c) (l := extMinpolyCoeffCoord c k) (by simp [isCopyCoord, extMinpolyCoeffCoord])]

theorem base_minpoly_map_eq_minpoly [Algebra ℚ L] (ζ : AtlasAssembly 𝒞 d₀ d' → ℤ) (c : Bool) (θ : L)
    (h : minpoly ℚ θ = monicPolynomialOfRatios d₀ (ζ (den c)) (fun k => ζ (baseIndex6 c k))) :
    (baseMinpoly c).map (rationalSpecialization ζ) = minpoly ℚ θ := by
  rw [h, baseMinpoly, monicPolynomialOfRatios]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, tower_eval_hom_X]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [normalized_point_copy ζ (c := c) (l := baseIndex6 c k) (by simp [isCopyCoord, baseIndex6])]

theorem defining_polynomial_monic2 (c : Bool) : (extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic := by
  rw [extMinpoly]
  exact Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

end Main

end ArithmeticCore.AbelianHeights2.CoordinateSpecialization
