/- Reading edition
Defines slice coefficients, homogenization to a fixed degree, idempotent polynomials
reduced modulo the curve, and the resulting relation vectors, proving their compatibility
with base change along ring homomorphisms.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework
import P.GeometricBounds.G.GenusIndexCount
import P.GeometricBounds.H.HomogeneousLowDegreeVanishing
import P.GeometricBounds.H.HomogeneousDivisionByMonicForm
import P.GeometricBounds.A.ArtinianIdempotentLift

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.Descent10.RegularFunctionBasisExists.RelationVectorConstruction

open ArithmeticCore.MilnorWood2.PlaneCurveHeights

variable {R : Type} [CommRing R]

def sliceCoeff (F : CoordDual R) (i k : ℕ) : R :=
  ∑ m ∈ F.support.filter (fun m => m 0 = i ∧ m 2 = k), F.coeff m

lemma slice_coeff_map {R' : Type} [CommRing R'] (φ : R →+* R') (F : CoordDual R) (i k : ℕ) :
    sliceCoeff (map φ F) i k = φ (sliceCoeff F i k) := by
  unfold sliceCoeff
  rw [map_sum]
  have hsub : (map φ F).support.filter (fun m => m 0 = i ∧ m 2 = k) ⊆
      F.support.filter (fun m => m 0 = i ∧ m 2 = k) :=
    Finset.filter_subset_filter _ (support_map_subset φ F)
  rw [Finset.sum_subset hsub]
  · exact Finset.sum_congr rfl fun m _ => coeff_map φ F m
  · intro m hMCond hm
    by_contra h
    exact hm (Finset.mem_filter.mpr ⟨mem_support_iff.mpr h, (Finset.mem_filter.mp hMCond).2⟩)

def genusIndexEquiv (δ : ℕ) : Fin (genus2 δ) ≃ ((Finset.range δ).sigma fun k => Finset.Ioo 0 k) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, Descent10.RegularFunctionBasisExists.GenusIndexCount.card_sigma_ioo_eq_genus])).symm



def homogenizeExponent4 (D : ℕ) (m : Fin 3 →₀ ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (m 0) + Finsupp.single 1 (D - m 0 - m 2) + Finsupp.single 2 (m 2)

lemma homogenize_exponent_apply (D : ℕ) (m : Fin 3 →₀ ℕ) :
    homogenizeExponent4 D m 0 = m 0 ∧ homogenizeExponent4 D m 1 = D - m 0 - m 2 ∧ homogenizeExponent4 D m 2 = m 2 := by
  simp [homogenizeExponent4]

def homogenize11 (D : ℕ) (F : CoordDual R) : CoordDual R :=
  ∑ m ∈ F.support, monomial (homogenizeExponent4 D m) (F.coeff m)

lemma homogenize_exponent_degree2 {D : ℕ} {m : Fin 3 →₀ ℕ} (h : m 0 + m 2 ≤ D) : (homogenizeExponent4 D m).degree = D := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
  obtain ⟨h0, h1, h2⟩ := homogenize_exponent_apply D m
  rw [h0, h1, h2]
  omega

lemma first_add_last_le_totalDegree {F : CoordDual R} {m : Fin 3 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 2 ≤ F.totalDegree := by
  have := le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at this
  omega

lemma homogenize_isHomogeneous3 {F : CoordDual R} {D : ℕ} (hD : F.totalDegree ≤ D) :
    (homogenize11 D F).IsHomogeneous D := by
  apply IsHomogeneous.sum
  intro m hm
  apply isHomogeneous_monomial
  exact homogenize_exponent_degree2 ((first_add_last_le_totalDegree hm).trans hD)

lemma aeval_homogenize {X : Fin 3 → R⸨X⸩} (h1 : X 1 = 1) (D : ℕ) (F : CoordDual R) :
    aeval X (homogenize11 D F) = aeval X F := by
  conv_rhs => rw [F.as_sum]
  simp only [homogenize11, map_sum, aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_three]
  refine Finset.sum_congr rfl fun m _ => ?_
  obtain ⟨h0, hCoeffEq, h2⟩ := homogenize_exponent_apply D m
  rw [h0, hCoeffEq, h2, h1]
  simp

lemma homogenize_exponent_eq_iff (D : ℕ) (m t : Fin 3 →₀ ℕ) : homogenizeExponent4 D m = homogenizeExponent4 D t ↔ m 0 = t 0 ∧ m 2 = t 2 := by
  constructor
  · intro h
    exact ⟨by simpa [(homogenize_exponent_apply D m).1, (homogenize_exponent_apply D t).1] using congrArg (· 0) h,
      by simpa [(homogenize_exponent_apply D m).2.2, (homogenize_exponent_apply D t).2.2] using congrArg (· 2) h⟩
  · rintro ⟨h0, h2⟩
    simp only [homogenizeExponent4, h0, h2]

lemma degree_of_z_homogenize_lt {F : CoordDual R} {δ D : ℕ} (hF : degreeOf 2 F < δ) :
    degreeOf 2 (homogenize11 D F) < δ := by
  have hδ : 0 < δ := lt_of_le_of_lt (Nat.zero_le _) hF
  rw [degreeOf_lt_iff hδ] at hF ⊢
  intro b hb
  obtain ⟨m, hm, hb'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hb)
  rw [Finset.mem_singleton.mp (support_monomial_subset hb'), (homogenize_exponent_apply D m).2.2]
  exact hF m hm

lemma coeff_homogenize_exponent2 (D : ℕ) (F : CoordDual R) (t : Fin 3 →₀ ℕ) :
    (homogenize11 D F).coeff (homogenizeExponent4 D t) = sliceCoeff F (t 0) (t 2) := by
  simp only [homogenize11, coeff_sum, coeff_monomial, homogenize_exponent_eq_iff, sliceCoeff]
  rw [Finset.sum_filter]

lemma slice_coeff_eq_zero_of_aeval_zero {D' : Type} [CommRing D'] [IsDomain D'] (hK : DivisibilityOfBranchVanishing) {δ : ℕ} {G : CoordDual D'}
    {X : Fin 3 → D'⸨X⸩} (hP : IsNormalizedPlaneBranch δ G X) {F : CoordDual D'} (hF : degreeOf 2 F < δ)
    (h0 : aeval X F = 0) (i k : ℕ) : sliceCoeff F i k = 0 := by
  set D := F.totalDegree + i + k
  have hH := homogenize_isHomogeneous3 (F := F) (D := D) (by omega)
  have hz := Descent10.RegularFunctionBasisExists.HomogeneousLowDegreeVanishing.eq_zero_of_aeval_eq_zero_of_degreeOf_lt hK hP hH (degree_of_z_homogenize_lt hF)
    (by rw [aeval_homogenize hP.2.2.2.2.1, h0])
  have := coeff_homogenize_exponent2 D F (Finsupp.single 0 i + Finsupp.single 2 k)
  rw [hz, AddMonoidAlgebra.coeff_zero] at this
  simpa using this.symm




def idempotentPoly {δ : ℕ} {G : CoordDual R} {X : Fin 3 → R⸨X⸩} (hP : IsNormalizedPlaneBranch δ G X) (M : ℕ) : CoordDual R :=
  if hM : 1 ≤ M then Classical.choose ((Classical.choose_spec (Descent10.RegularFunctionBasisExists.ArtinianIdempotentLift.exists_mem_aeval_range hP hM)).1 :
    ∃ F : CoordDual R, aeval X F = _) else 1

def reducedIdempotentPoly {δ : ℕ} {G : CoordDual R} {X : Fin 3 → R⸨X⸩} (hP : IsNormalizedPlaneBranch δ G X) (M : ℕ) : CoordDual R :=
  if hδ : 0 < δ then Classical.choose (Classical.choose_spec (Descent10.RegularFunctionBasisExists.HomogeneousDivisionByMonic.exists_linear_form_decomposition hδ hP.1
    hP.2.2.1 (homogenize_isHomogeneous3 (F := idempotentPoly hP M) le_rfl))) else 0


lemma map_param_property (hB : LaurentBranchProperties) {δ : ℕ} {G : CoordDual R} {X : Fin 3 → R⸨X⸩} (hP : IsNormalizedPlaneBranch δ G X)
    {R' : Type} [CommRing R'] (φ : R →+* R') :
    IsNormalizedPlaneBranch δ (map φ G) (fun i => (X i).map φ) := by
  obtain ⟨hG, hS, h1, hPProp, hX1, ρ, hρ⟩ := hP
  refine ⟨hG.map φ, ?_, ?_, ?_, ?_, ρ.map φ, ?_⟩
  · intro L _ ψ x hx hd
    apply hS L (ψ.comp φ) x
    · simpa [eval₂_map] using hx
    · intro i
      simpa [eval₂_map, pderiv_map] using hd i
  · simp [coeff_map, h1]
  · show (X 0).map φ = _
    rw [hPProp]
    exact (HahnSeries.map_single (f := (φ : R →+* R').toMonoidWithZeroHom.toZeroHom)).trans (by simp)
  · show (X 1).map φ = _
    rw [hX1]
    exact HahnSeries.map_one (φ : R →+* R').toMonoidWithZeroHom
  · have := (hB δ R G hG).2 _ _ _ hρ |>.2.1 R' φ
    convert this using 2
    funext i
    fin_cases i <;> simp


section Domain

variable {D : Type} [CommRing D] [IsDomain D]

def IsIdempotentFamily (δ : ℕ) (X : Fin 3 → D⸨X⸩) (E : ℕ → CoordDual D) : Prop := ∀ n, degreeOf 2 (E n) < δ ∧
  (∃ u ∈ (aeval X : CoordDual D →ₐ[D] D⸨X⸩).range, 1 - aeval X (E n) = X 2 ^ (n + 1) * u) ∧
  (∃ w ∈ (aeval X : CoordDual D →ₐ[D] D⸨X⸩).range, X 2 ^ (n + 1) * aeval X (E n) = X 0 ^ (n + 1) * w) ∧
  (∃ t ∈ (aeval X : CoordDual D →ₐ[D] D⸨X⸩).range, aeval X (E n) * X 2 = X 0 * t)

def relationVector {S : Type} [CommRing S] (δ : ℕ) (E : ℕ → CoordDual S) (n : ℕ) : Fin (genus2 δ) → S :=
  fun ι => if (genusIndexEquiv δ ι).1.2 ≤ n + 1 then sliceCoeff (E n) (n + 1 - (genusIndexEquiv δ ι).1.2) (genusIndexEquiv δ ι).1.1 else 0

end Domain

def laurentMap5 {R' : Type} [CommRing R'] (φ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun x := x.map φ
  map_one' := by ext n; simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul (φ : R →ₙ+* R')
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

lemma map_series_hom_apply {R' : Type} [CommRing R'] (φ : R →+* R') (x : R⸨X⸩) : laurentMap5 φ x = x.map φ := rfl

lemma aeval_map_eq_map_series {R' : Type} [CommRing R'] (φ : R →+* R') (X : Fin 3 → R⸨X⸩) (F : CoordDual R) :
    aeval (fun i => (X i).map φ) (map φ F) = laurentMap5 φ (aeval X F) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp only [map_C, aeval_C]
    ext n
    rw [map_series_hom_apply]
    simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [HahnSeries.map_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul (map φ), map_X, map_mul, hp, aeval_X, map_mul (aeval X), aeval_X, map_mul]
    rfl

lemma map_series_mem_range {R' : Type} [CommRing R'] (φ : R →+* R') {X : Fin 3 → R⸨X⸩} {u : R⸨X⸩}
    (hu : u ∈ (aeval X : CoordDual R →ₐ[R] R⸨X⸩).range) :
    laurentMap5 φ u ∈ (aeval (fun i => (X i).map φ) : CoordDual R' →ₐ[R'] R'⸨X⸩).range := by
  obtain ⟨U, rfl⟩ := hu
  exact ⟨map φ U, aeval_map_eq_map_series φ X U⟩

lemma degree_of_map_le2 {R' : Type} [CommRing R'] (φ : R →+* R') (F : CoordDual R) :
    degreeOf 2 (map φ F) ≤ degreeOf 2 F := by
  rw [degreeOf_def, degreeOf_def]
  exact Multiset.count_le_of_le _ (by
    simp only [degrees_def]
    exact Finset.sup_mono (support_map_subset φ F))

lemma idempotent_poly_spec {δ : ℕ} {G : CoordDual R} {X : Fin 3 → R⸨X⸩} (hP : IsNormalizedPlaneBranch δ G X) {M : ℕ} (hM : 1 ≤ M) :
    (∃ u ∈ (aeval X : CoordDual R →ₐ[R] R⸨X⸩).range, 1 - aeval X (idempotentPoly hP M) = X 2 ^ M * u) ∧
    (∃ w ∈ (aeval X : CoordDual R →ₐ[R] R⸨X⸩).range, X 2 ^ M * aeval X (idempotentPoly hP M) = X 0 ^ M * w) ∧
    (∃ t ∈ (aeval X : CoordDual R →ₐ[R] R⸨X⸩).range, aeval X (idempotentPoly hP M) * X 2 = X 0 * t) := by
  have hspec := Classical.choose_spec (Descent10.RegularFunctionBasisExists.ArtinianIdempotentLift.exists_mem_aeval_range hP hM)
  have hValEq14 : aeval X (idempotentPoly hP M) = Classical.choose
      (Descent10.RegularFunctionBasisExists.ArtinianIdempotentLift.exists_mem_aeval_range hP hM) := by
    unfold idempotentPoly
    rw [dif_pos hM]
    exact Classical.choose_spec (hspec.1 : ∃ F : CoordDual R, aeval X F = _)
  rw [hValEq14]
  exact hspec.2

lemma reduced_idempotent_spec {δ : ℕ} {G : CoordDual R} {X : Fin 3 → R⸨X⸩} (hP : IsNormalizedPlaneBranch δ G X) (hδ : 0 < δ) (M : ℕ) :
    degreeOf 2 (reducedIdempotentPoly hP M) < δ ∧ ∃ Q, homogenize11 (idempotentPoly hP M).totalDegree (idempotentPoly hP M) =
      G * Q + reducedIdempotentPoly hP M := by
  unfold reducedIdempotentPoly
  rw [dif_pos hδ]
  have hspec := Classical.choose_spec (Classical.choose_spec (Descent10.RegularFunctionBasisExists.HomogeneousDivisionByMonic.exists_linear_form_decomposition hδ hP.1
    hP.2.2.1 (homogenize_isHomogeneous3 (F := idempotentPoly hP M) le_rfl)))
  exact ⟨hspec.2.1, _, hspec.2.2⟩

lemma reduced_idempotent_degree_lt {δ : ℕ} {G : CoordDual R} {X : Fin 3 → R⸨X⸩} (hP : IsNormalizedPlaneBranch δ G X) (hδ : 0 < δ)
    (M : ℕ) : degreeOf 2 (reducedIdempotentPoly hP M) < δ := (reduced_idempotent_spec hP hδ M).1

lemma aeval_reduced_idempotent {δ : ℕ} {G : CoordDual R} {X : Fin 3 → R⸨X⸩} (hP : IsNormalizedPlaneBranch δ G X) (hδ : 0 < δ) (M : ℕ) :
    aeval X (reducedIdempotentPoly hP M) = aeval X (idempotentPoly hP M) := by
  obtain ⟨Q, hQ⟩ := (reduced_idempotent_spec hP hδ M).2
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  have := congrArg (aeval X) hQ
  rw [aeval_homogenize hP.2.2.2.2.1, map_add, map_mul, hρ.1, zero_mul, zero_add] at this
  exact this.symm

lemma map_reduced_idempotent_family (hB : LaurentBranchProperties) {δ : ℕ} {G : CoordDual R} {X : Fin 3 → R⸨X⸩} (hP : IsNormalizedPlaneBranch δ G X)
    {R' : Type} [CommRing R'] [IsDomain R'] (φ : R →+* R') :
    IsIdempotentFamily δ (fun i => (X i).map φ) (fun n => map φ (reducedIdempotentPoly hP (n + 1))) := by
  have hδ : 0 < δ := by
    by_contra hDeltaNonneg
    obtain rfl : δ = 0 := by omega
    have hOneEqZero : (1 : R) = 0 := by
      have hc : G.coeff 0 = 1 := by simpa using hP.2.2.1
      rcases eq_or_ne G 0 with hG2 | hG2
      · simp [hG2] at hc
        exact hc.symm
      · have ht := hP.1.totalDegree hG2
        have hGConst : G = C 1 := by
          rw [totalDegree_eq_zero_iff_eq_C] at ht
          rw [ht, hc]
        obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
        have h0 := hρ.1
        rw [hGConst, aeval_C, map_one] at h0
        simpa using congrArg (fun x : R⸨X⸩ => x.coeff 0) h0
    have := φ.map_one
    rw [hOneEqZero, map_zero] at this
    exact zero_ne_one this
  intro n
  have hM : 1 ≤ n + 1 := by omega
  obtain ⟨hu, hw, ht⟩ := idempotent_poly_spec hP hM
  have hValEq14 : aeval (fun i => (X i).map φ) (map φ (reducedIdempotentPoly hP (n + 1))) =
      laurentMap5 φ (aeval X (idempotentPoly hP (n + 1))) := by
    rw [aeval_map_eq_map_series, aeval_reduced_idempotent hP hδ]
  have hX : ∀ i, (X i).map φ = laurentMap5 φ (X i) := fun i => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt (degree_of_map_le2 φ _) (reduced_idempotent_degree_lt hP hδ _)
  · obtain ⟨u, hu, he⟩ := hu
    refine ⟨laurentMap5 φ u, map_series_mem_range φ hu, ?_⟩
    beta_reduce
    rw [hValEq14, hX, ← map_one (laurentMap5 φ), ← map_sub, he, map_mul, map_pow]
  · obtain ⟨w, hw, he⟩ := hw
    refine ⟨laurentMap5 φ w, map_series_mem_range φ hw, ?_⟩
    beta_reduce
    rw [hValEq14, hX, hX, ← map_pow, ← map_mul, he, map_mul, map_pow]
  · obtain ⟨t, ht, he⟩ := ht
    refine ⟨laurentMap5 φ t, map_series_mem_range φ ht, ?_⟩
    beta_reduce
    rw [hValEq14, hX, hX, ← map_mul, he, map_mul]

lemma relation_vector_map {δ : ℕ} {G : CoordDual R} {X : Fin 3 → R⸨X⸩} (hP : IsNormalizedPlaneBranch δ G X)
    {R' : Type} [CommRing R'] (φ : R →+* R') (n : ℕ) :
    relationVector δ (fun n => map φ (reducedIdempotentPoly hP (n + 1))) n = φ ∘ relationVector δ (fun n => reducedIdempotentPoly hP (n + 1)) n := by
  funext ι
  simp only [relationVector, Function.comp_apply]
  split_ifs
  · exact slice_coeff_map φ _ _ _
  · exact (map_zero φ).symm

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.Descent10.RegularFunctionBasisExists.RelationVectorConstruction
