/- Reading edition
Proves that bounded homogeneous numerators for cone values can be combined, via Bézout
identities from resultants and weighted homogeneous slicing in T, into one bounded
homogeneous clearing for a triple product.
-/

module

public import P.AbelianHeights.C.ConeModelInterfaceStatements
public import P.Arithmetic.S.SizeBoundsForModelGenerators
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.RationalRoot

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ModelFromCone.TripleProductClearing

open ArithmeticCore.V.Vojta Specialization12.ModelDiscriminant

section Bezout
open Polynomial

variable {R : Type} [CommRing R]

theorem exists_bezout_resultant_adjugate (f g : R[X]) {m n : ℕ} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (hm : 0 < m) :
    ∃ p q : R[X], f * p + g * q = C (f.resultant g m n) ∧ q.natDegree < m ∧
      ∀ k, ∃ c : Fin (m + n) → R, (∀ i, c i = 0 ∨ c i = 1) ∧
        q.coeff k = ∑ i, (sylvester f g m n).adjugate i ⟨0, by omega⟩ * c i := by
  classical
  let one : R[X]_(m + n) := degreeLT.basis R (m + n) ⟨0, by omega⟩
  have hOne : (one : R[X]) = 1 := by simp [one]
  let V := adjSylvester (m := m) (n := n) f g one
  have hV : V = ∑ i, (sylvester f g m n).adjugate i ⟨0, by omega⟩ • degreeLT.basisProd R m n i := by
    simp only [V, adjSylvester, one, Matrix.toLin_self]
    rfl
  have hBezout8 : f * (V.2 : R[X]) + g * (V.1 : R[X]) = C (f.resultant g m n) := by
    have h := congr(($(sylveserMap_comp_adjSylvester f g hf hg) one).1)
    simpa [V, hOne, Algebra.smul_def] using h
  refine ⟨V.2, V.1, hBezout8, ?_, fun k => ⟨fun i => ((degreeLT.basisProd R m n i).1 : R[X]).coeff k, fun i => ?_, ?_⟩⟩
  · have h1 := V.1.2
    rw [mem_degreeLT] at h1
    by_cases h0 : (V.1 : R[X]) = 0
    · rw [h0, natDegree_zero]; exact hm
    · exact (natDegree_lt_iff_degree_lt h0).2 h1
  · induction i using Fin.addCases with
    | left j =>
      simp only [degreeLT.basisProd_castAdd, degreeLT.basis_val, coeff_X_pow]
      split_ifs <;> simp
    | right j => simp [degreeLT.basisProd_natAdd]
  · rw [hV]
    simp only [Prod.fst_sum, Prod.smul_fst, Submodule.coe_sum, Submodule.coe_smul, finset_sum_coeff, coeff_smul,
      smul_eq_mul]

end Bezout

open MvPolynomial

section TranscendenceBasisAlgSize
variable {σ : Type}

theorem bounded_sum23 {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (g + s.card) (∑ i ∈ s, f i) :=
  ((polynomial_bound_properties2 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

theorem univariateCoefficientBound_mono13 {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)} (hq : UnivariateCoefficientBound g q) :
    UnivariateCoefficientBound g' q :=
  ⟨hq.1.trans h, fun k => bounded_mono h (hq.2 k)⟩

theorem univariateCoefficientBound_mul2 {g g' : ℕ} {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : UnivariateCoefficientBound g P)
    (hQ : UnivariateCoefficientBound g' Q) : UnivariateCoefficientBound (2 * (g + g') + 1) (P * Q) := by
  classical
  have hDegMul : (P * Q).natDegree ≤ g + g' := Polynomial.natDegree_mul_le.trans (add_le_add hP.1 hQ.1)
  refine ⟨hDegMul.trans (by omega), fun k => ?_⟩
  by_cases hk : k ≤ g + g'
  · rw [Polynomial.coeff_mul]
    refine bounded_mono ?_ (bounded_sum23 _ _ fun x _ => bounded_mul46 (hP.2 x.1) (hQ.2 x.2))
    rw [Finset.Nat.card_antidiagonal]
    omega
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    exact bounded_zero _

theorem bounded_homogeneousComponent {g : ℕ} {φ : MvPolynomial σ ℤ} (h : Bounded2 g φ) (j : ℕ) :
    Bounded2 g (homogeneousComponent j φ) := by
  classical
  have hs : (homogeneousComponent j φ).support ⊆ φ.support := by
    rw [support_homogeneousComponent]; exact Finset.filter_subset _ _
  refine ⟨le_trans ?_ h.1, le_trans ?_ h.2⟩
  · unfold totalDegree; exact Finset.sup_mono hs
  · calc ∑ a ∈ (homogeneousComponent j φ).support, ((homogeneousComponent j φ).coeff a).natAbs
        ≤ ∑ a ∈ (homogeneousComponent j φ).support, (φ.coeff a).natAbs :=
          Finset.sum_le_sum fun a _ => by rw [coeff_homogeneousComponent]; split_ifs <;> simp
      _ ≤ _ := Finset.sum_le_sum_of_subset hs

theorem bounded_adjugate {τ : Type} [Fintype τ] [DecidableEq τ] {b : ℕ} (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, Bounded2 b (M i j)) (i j : τ) :
    Bounded2 (Fintype.card τ * (b + Fintype.card τ)) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine bounded_det _ fun k l => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using bounded_const4 (σ := σ) (g := b) 1 (by simpa using Nat.one_le_two_pow)
    · exact bounded_zero _
  · exact h _ _

end TranscendenceBasisAlgSize

section Expansion
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]

theorem aeval_mul_of_isHomogeneous5 {A : Type} [CommRing A] {P : MvPolynomial σ ℤ} {d : ℕ}
    (hP : P.IsHomogeneous d) (a : A) (z : σ → A) : aeval (fun j => a * z j) P = a ^ d * aeval z P := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at hw
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hw]
  ring

theorem aeval_mul_algebraMap_of_isHomogeneous {P : MvPolynomial σ ℤ} {d : ℕ} (hP : P.IsHomogeneous d) (T : L)
    (κ : σ → K) : aeval (fun j => T * algebraMap K L (κ j)) P = T ^ d * algebraMap K L (aeval κ P) := by
  rw [aeval_mul_of_isHomogeneous5 hP, show (fun j => algebraMap K L (κ j)) = algebraMap K L ∘ κ from rfl,
    aeval_algebraMap_apply]

def gradedEvalPolynomial (κ : σ → K) (N : MvPolynomial σ ℤ) : Polynomial K :=
  ∑ m ∈ Finset.range (N.totalDegree + 1), Polynomial.C (aeval κ (homogeneousComponent m N)) * Polynomial.X ^ m

theorem degree_profile_coeff (κ : σ → K) (N : MvPolynomial σ ℤ) (k : ℕ) :
    (gradedEvalPolynomial κ N).coeff k = aeval κ (homogeneousComponent k N) := by
  classical
  simp only [gradedEvalPolynomial, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]

theorem aeval_degree_profile (T : L) (κ : σ → K) (N : MvPolynomial σ ℤ) :
    Polynomial.aeval T (gradedEvalPolynomial κ N) = aeval (fun j => T * algebraMap K L (κ j)) N := by
  conv_rhs => rw [← sum_homogeneousComponent N]
  simp only [gradedEvalPolynomial, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aeval_mul_algebraMap_of_isHomogeneous (homogeneousComponent_isHomogeneous m N)]
  ring

def weightedProfile (κ : σ → K) (c : K) (wt : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) : Polynomial K :=
  ∑ i ∈ Finset.range (Q.natDegree + 1), gradedEvalPolynomial κ (Q.coeff i) * Polynomial.C (c ^ i) * Polynomial.X ^ (wt * i)

theorem aeval_weighted_profile (T : L) (κ : σ → K) (c : K) (wt : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) :
    Polynomial.aeval T (weightedProfile κ c wt Q) =
      Q.eval₂ (aeval (fun j => T * algebraMap K L (κ j))).toRingHom (algebraMap K L c * T ^ wt) := by
  rw [Polynomial.eval₂_eq_sum_range, weightedProfile, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, aeval_degree_profile, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, mul_pow, ← pow_mul]
  ring

def weightedHomogeneousComponent3 (wt j : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) : Polynomial (MvPolynomial σ ℤ) :=
  ∑ i ∈ (Finset.range (Q.natDegree + 1)).filter (fun i => wt * i ≤ j),
    Polynomial.monomial i (homogeneousComponent (j - wt * i) (Q.coeff i))

theorem coeff_weighted_slice (wt j : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) (i : ℕ) :
    (weightedHomogeneousComponent3 wt j Q).coeff i = if wt * i ≤ j then homogeneousComponent (j - wt * i) (Q.coeff i) else 0 := by
  classical
  simp only [weightedHomogeneousComponent3, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_range]
  by_cases h : i < Q.natDegree + 1
  · simp [h]
  · simp [h, Polynomial.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < i by omega)]

theorem eval2_weightedHomogeneousComponent (T : L) (κ : σ → K) (c : K) (wt j : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) :
    (weightedHomogeneousComponent3 wt j Q).eval₂ (aeval (fun k => T * algebraMap K L (κ k))).toRingHom (algebraMap K L c * T ^ wt) =
      T ^ j * algebraMap K L ((weightedProfile κ c wt Q).coeff j) := by
  classical
  have hcoeff : (weightedProfile κ c wt Q).coeff j = ∑ i ∈ (Finset.range (Q.natDegree + 1)).filter (fun i => wt * i ≤ j),
      aeval κ (homogeneousComponent (j - wt * i) (Q.coeff i)) * c ^ i := by
    rw [Finset.sum_filter, weightedProfile, Polynomial.finset_sum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C, degree_profile_coeff]
  rw [hcoeff, weightedHomogeneousComponent3, Polynomial.eval₂_finset_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : wt * i ≤ j := (Finset.mem_filter.1 hi).2
  have hT : T ^ j = T ^ (j - wt * i) * T ^ (wt * i) := by rw [← pow_add, Nat.sub_add_cancel hle]
  rw [Polynomial.eval₂_monomial]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [aeval_mul_algebraMap_of_isHomogeneous (homogeneousComponent_isHomogeneous _ _), map_mul, map_pow, mul_pow, ← pow_mul,
    hT]
  ring

end Expansion

section Cone
variable {ι α β : Type} [Fintype α] [Fintype β] {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L]
  {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {T : L}

open ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.primalityImpliesLift

theorem map_forms {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') {m : ℕ} (ℓ : Fin m → β × α × α → ℤ)
    (ρ : ℕ) (θ : α → ι) (u : β → ι) (x : Option ι → S) (j : Fin m) :
    φ (forms2 ℓ ρ θ u x j) = forms2 ℓ ρ θ u (φ ∘ x) j := by
  simp [forms2, weightedTripleMonomial, map_sum, map_mul, map_pow, map_intCast]

theorem cone_coordinates_eq_mul (C : primalityImpliesLift.Cone s ρ w θ u T n) (j : Fin (n + 2)) :
    coneCoordinates C j = T * algebraMap K L (forms2 C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j) := by
  have h := map_forms (algebraMap K L) C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j
  rw [h, coneCoordinates, forms2, forms2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [weightedTripleMonomial, transcendentalExtension, Function.comp, Option.elim, map_one]
  ring

theorem aeval_cone_coordinates_ne_zero (C : primalityImpliesLift.Cone s ρ w θ u T n) {Δ : MvPolynomial (Fin (n + 2)) ℤ}
    (hΔ : Δ ≠ 0) : aeval (coneCoordinates C) Δ ≠ 0 := by
  have h : aeval (coneCoordinates C) Δ = aeval (R := ℚ) (coneCoordinates C) (map (Int.castRingHom ℚ) Δ) := by
    rw [show (Int.castRingHom ℚ) = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap]
  rw [h]
  intro h0
  apply hΔ
  have h1 : map (Int.castRingHom ℚ) Δ = 0 := C.indep.eq_zero_of_aeval_eq_zero _ h0
  exact MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int (by rw [h1, map_zero])

theorem evaluationHom_mul (C : primalityImpliesLift.Cone s ρ w θ u T n) (P Q : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) :
    evaluationHom2 C (P * Q) = evaluationHom2 C P * evaluationHom2 C Q := Polynomial.eval₂_mul _ _

theorem chart_eval_add2 (C : primalityImpliesLift.Cone s ρ w θ u T n) (P Q : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) :
    evaluationHom2 C (P + Q) = evaluationHom2 C P + evaluationHom2 C Q := Polynomial.eval₂_add _ _

theorem evaluationHom_C (C : primalityImpliesLift.Cone s ρ w θ u T n) (a : MvPolynomial (Fin (n + 2)) ℤ) :
    evaluationHom2 C (Polynomial.C a) = aeval (coneCoordinates C) a := by simp [evaluationHom2]

theorem cone_minimal_prime (C : primalityImpliesLift.Cone s ρ w θ u T n) : Prime C.F := by
  refine ⟨C.monic.ne_zero, fun hu => ?_, fun a b hab => ?_⟩
  · have h1 := (C.minimal 1).2 hu.dvd
    simp at h1
  · have h := (C.minimal (a * b)).2 hab
    rw [Polynomial.eval₂_mul, mul_eq_zero] at h
    exact h.imp (C.minimal a).1 (C.minimal b).1

theorem cone_minimal_nat_degree_pos (C : primalityImpliesLift.Cone s ρ w θ u T n) : 0 < C.F.natDegree := by
  by_contra h
  have hF : C.F = 1 := Polynomial.eq_one_of_monic_natDegree_zero C.monic (by omega)
  exact (cone_minimal_prime C).not_unit (by rw [hF]; exact isUnit_one)

theorem resultant_ne_zero_of_eval_ne_zero2 (C : primalityImpliesLift.Cone s ρ w θ u T n) (P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ))
    (hP : evaluationHom2 C P ≠ 0) : C.F.resultant P C.F.natDegree P.natDegree ≠ 0 := by
  classical
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin (n + 2)) ℤ)
      (FractionRing (MvPolynomial (Fin (n + 2)) ℤ))) := IsFractionRing.injective _ _
  have hirr : Irreducible (C.F.map (algebraMap (MvPolynomial (Fin (n + 2)) ℤ)
      (FractionRing (MvPolynomial (Fin (n + 2)) ℤ)))) :=
    (C.monic.irreducible_iff_irreducible_map_fraction_map).1 (cone_minimal_prime C).irreducible
  have hnd : ¬ C.F ∣ P := fun h => hP ((C.minimal P).2 h)
  have hcop := hirr.coprime_iff_not_dvd.2 fun h => hnd ((Polynomial.map_dvd_map _ hinj C.monic).1 h)
  have h := Polynomial.resultant_ne_zero _ _ hcop
  rw [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.natDegree_map_eq_of_injective hinj,
    Polynomial.resultant_map_map] at h
  exact fun h0 => h (by rw [h0, map_zero])

def bound (g : ℕ) : ℕ := (11 * g + 3) * (21 * g + 6) + 14 * g + 3

theorem bound_le_iterate {G : ℕ → ℕ} (hG : Good G) (g : ℕ) : bound g ≤ G^[2000] g := by
  have h2 : g + 2 ≤ G^[2] g := hG.up (i := 1) (by simpa using hG.add_two_le_growth g) (by norm_num)
  have h3 : 1000 * (g + 2) ≤ G^[3] g := hG.val_prod_le_add (hG.thousand_le_iterate g) h2
  have h4 : 1000 * (g + 2) * (g + 2) ≤ G^[4] g := hG.val_prod_le_add h3 (hG.up h2 (by norm_num))
  refine le_trans ?_ (hG.up h4 (by norm_num))
  unfold bound
  nlinarith

theorem exists_homogeneous_numerator (hT : Transcendental K T) (C : primalityImpliesLift.Cone s ρ w θ u T n) (c0 : K)
    (hy : C.y = algebraMap K L c0 * T ^ C.wt) {g : ℕ} (hF : UnivariateCoefficientBound g C.F)
    (D : MvPolynomial (Fin (n + 2)) ℤ) (num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ))
    (hNumerator2 : Bounded2 g D) (hnum : ∀ o, UnivariateCoefficientBound g (num o)) (hD0 : D ≠ 0)
    (hHomogeneous17 : D.IsHomogeneous D.totalDegree) (heval : ∀ o, evaluationHom2 C (num o) = aeval (coneCoordinates C) D * transcendentalExtension T w o)
    (a b : ι) (ha : w a ≠ 0) (hb : w b ≠ 0) :
    ∃ (D' : MvPolynomial (Fin (n + 2)) ℤ) (p : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
      Bounded2 (bound g) D' ∧ UnivariateCoefficientBound (bound g) p ∧ D' ≠ 0 ∧ D'.IsHomogeneous D'.totalDegree ∧
      evaluationHom2 C p * (transcendentalExtension T w none * transcendentalExtension T w (some a) * transcendentalExtension T w (some b)) = aeval (coneCoordinates C) D' := by
  classical
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin (n + 2) → K, ∀ j, coneCoordinates C j = T * algebraMap K L (κ j) := ⟨_, cone_coordinates_eq_mul C⟩
  have ht : coneCoordinates C = fun j => T * algebraMap K L (κ j) := funext hκ
  have hEvalParams : ∀ Q, evaluationHom2 C Q =
      Q.eval₂ (aeval (fun j => T * algebraMap K L (κ j))).toRingHom (algebraMap K L c0 * T ^ C.wt) := fun Q => by
    rw [evaluationHom2, ht, hy]
  have hIndProd : transcendentalExtension T w none * transcendentalExtension T w (some a) * transcendentalExtension T w (some b) = T * algebraMap K L (w a * w b) := by
    simp only [transcendentalExtension, Option.elim, map_mul]; ring
  have hD : aeval (coneCoordinates C) D = T ^ D.totalDegree * algebraMap K L (aeval κ D) := by
    rw [ht, aeval_mul_algebraMap_of_isHomogeneous hHomogeneous17]
  let P := num none * num (some a) * num (some b)
  have hEvalP : evaluationHom2 C P = aeval (coneCoordinates C) D ^ 3 * (T * algebraMap K L (w a * w b)) := by
    rw [← hIndProd]; simp only [P, evaluationHom_mul, heval]; ring
  have hEvalPNe : evaluationHom2 C P ≠ 0 := by
    rw [hEvalP]
    exact mul_ne_zero (pow_ne_zero _ (aeval_cone_coordinates_ne_zero C hD0))
      (mul_ne_zero hT.ne_zero ((map_ne_zero _).2 (mul_ne_zero ha hb)))
  have hN := resultant_ne_zero_of_eval_ne_zero2 C P hEvalPNe
  obtain ⟨p1, q, hBezout8, hqDvd, hqc⟩ := exists_bezout_resultant_adjugate C.F P le_rfl le_rfl (cone_minimal_nat_degree_pos C)
  have hEvalF : evaluationHom2 C C.F = 0 := (C.minimal C.F).2 dvd_rfl
  have hResultant : aeval (coneCoordinates C) (C.F.resultant P C.F.natDegree P.natDegree) = evaluationHom2 C q * evaluationHom2 C P := by
    have h := congrArg (evaluationHom2 C) hBezout8
    rw [chart_eval_add2, evaluationHom_mul, evaluationHom_mul, hEvalF, evaluationHom_C] at h
    rw [← h]; ring
  have hResultantEval : gradedEvalPolynomial κ (C.F.resultant P C.F.natDegree P.natDegree) = weightedProfile κ c0 C.wt q *
      Polynomial.C (aeval κ D ^ 3 * (w a * w b)) * Polynomial.X ^ (3 * D.totalDegree + 1) := by
    refine sub_eq_zero.1 (transcendental_iff.1 hT _ ?_)
    rw [map_sub, aeval_degree_profile, ← ht, hResultant, map_mul, map_mul, aeval_weighted_profile, ← hEvalParams, hEvalP, hD]
    simp only [Polynomial.aeval_C, map_pow, Polynomial.aeval_X, map_mul]
    ring
  obtain ⟨k, hk⟩ : ∃ k, homogeneousComponent k (C.F.resultant P C.F.natDegree P.natDegree) ≠ 0 := by
    by_contra h
    push_neg at h
    apply hN
    rw [← sum_homogeneousComponent (C.F.resultant P C.F.natDegree P.natDegree)]
    exact Finset.sum_eq_zero fun i _ => h i
  have hCompNe : aeval κ (homogeneousComponent k (C.F.resultant P C.F.natDegree P.natDegree)) ≠ 0 := by
    intro h0
    apply aeval_cone_coordinates_ne_zero C hk
    rw [ht, aeval_mul_algebraMap_of_isHomogeneous (homogeneousComponent_isHomogeneous _ _), h0, map_zero, mul_zero]
  have hCoeff := congrArg (fun f => Polynomial.coeff f k) hResultantEval
  simp only [degree_profile_coeff, Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C] at hCoeff
  have hDegLe : 3 * D.totalDegree + 1 ≤ k := by
    by_contra h
    rw [if_neg h] at hCoeff
    exact hCompNe hCoeff
  obtain ⟨j, rfl⟩ : ∃ j, k = j + (3 * D.totalDegree + 1) := ⟨k - (3 * D.totalDegree + 1), by omega⟩
  rw [if_pos hDegLe, Nat.add_sub_cancel] at hCoeff
  have hP : UnivariateCoefficientBound (10 * g + 3) P :=
    univariateCoefficientBound_mono13 (by omega) (univariateCoefficientBound_mul2 (univariateCoefficientBound_mul2 (hnum none) (hnum (some a))) (hnum (some b)))
  have hS : C.F.natDegree + P.natDegree ≤ 11 * g + 3 := by have := hF.1; have := hP.1; omega
  have hEntryBound : ∀ i i', Bounded2 (10 * g + 3) (Polynomial.sylvester C.F P C.F.natDegree P.natDegree i i') := by
    intro i i'
    rcases sylvester_entry_cases C.F P C.F.natDegree P.natDegree i i' with h | ⟨k', h⟩ | ⟨k', h⟩ <;> rw [h]
    · exact bounded_zero _
    · exact bounded_mono (by omega) (hF.2 k')
    · exact hP.2 k'
  have hDegBound : (C.F.natDegree + P.natDegree) * (10 * g + 3 + (C.F.natDegree + P.natDegree)) ≤
      (11 * g + 3) * (21 * g + 6) := Nat.mul_le_mul hS (by omega)
  have hResBound : Bounded2 ((11 * g + 3) * (21 * g + 6)) (C.F.resultant P C.F.natDegree P.natDegree) := by
    have h1 := bounded_det _ hEntryBound
    rw [Fintype.card_fin] at h1
    exact bounded_mono hDegBound h1
  have hqb : ∀ i, Bounded2 ((11 * g + 3) * (21 * g + 6) + (11 * g + 3)) (q.coeff i) := by
    intro i
    obtain ⟨c, hcMem, hc⟩ := hqc i
    rw [hc]
    have h0 : 0 < C.F.natDegree + P.natDegree := by have := cone_minimal_nat_degree_pos C; omega
    have h1 := bounded_sum23 (g := (C.F.natDegree + P.natDegree) * (10 * g + 3 + (C.F.natDegree + P.natDegree)))
      (Finset.univ : Finset (Fin (C.F.natDegree + P.natDegree)))
      (fun i' => (Polynomial.sylvester C.F P C.F.natDegree P.natDegree).adjugate i' ⟨0, h0⟩ * c i') fun i' _ => by
        have h2 := bounded_adjugate _ hEntryBound i' ⟨0, h0⟩
        rw [Fintype.card_fin] at h2
        rcases hcMem i' with h3 | h3 <;> simp only [h3, mul_zero, mul_one]
        · exact bounded_zero _
        · exact h2
    rw [Finset.card_univ, Fintype.card_fin] at h1
    exact bounded_mono (by linarith) h1
  refine ⟨homogeneousComponent (j + (3 * D.totalDegree + 1)) (C.F.resultant P C.F.natDegree P.natDegree),
    weightedHomogeneousComponent3 C.wt j q * Polynomial.C (D ^ 3), ?_, ?_, hk, ?_, ?_⟩
  · exact bounded_mono (by unfold bound; linarith) (bounded_homogeneousComponent hResBound _)
  · refine ⟨?_, fun i => ?_⟩
    · refine (Polynomial.natDegree_mul_C_le _ _).trans ?_
      refine (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_).trans ((hqDvd.le.trans hF.1).trans
        (by unfold bound; nlinarith))
      rw [coeff_weighted_slice, Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi), map_zero, ite_self]
    · rw [Polynomial.coeff_mul_C, coeff_weighted_slice]
      have hAux := bounded_pow hNumerator2 3
      split_ifs
      · exact bounded_mono (by unfold bound; linarith) (bounded_mul46 (bounded_homogeneousComponent (hqb i) _) hAux)
      · rw [zero_mul]; exact bounded_zero _
  · rw [(homogeneousComponent_isHomogeneous _ _).totalDegree hk]
    exact homogeneousComponent_isHomogeneous _ _
  · rw [evaluationHom_mul, evaluationHom_C, map_pow, hD, hEvalParams, eval2_weightedHomogeneousComponent, hIndProd, ht,
      aeval_mul_algebraMap_of_isHomogeneous (homogeneousComponent_isHomogeneous _ _), hCoeff, pow_add]
    simp only [map_mul, map_pow]
    ring

end Cone

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ModelFromCone.TripleProductClearing

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ModelFromCone

open ArithmeticCore.V.Vojta Specialization12.ModelDiscriminant TripleProductClearing

public theorem inverse : TripleProductClearing := by
  intro hW G hG _ E s g ρ n ι α β L _ _ _ _ _ _ w θ u T _ _ hsg hT C D num hNumerator2 hnum hD0 hHomogeneous17 _ heval a b ha hb
  obtain ⟨c0, hy⟩ := hW E.K L s ρ n ι α β w θ u T hT C
  have hF : UnivariateCoefficientBound g C.F := ⟨C.size.2.1.1.trans hsg, fun k => bounded_mono hsg (C.size.2.1.2 k)⟩
  obtain ⟨D', p, h1, h2, h3, h4, h5⟩ := exists_homogeneous_numerator hT C c0 hy hF D num hNumerator2 hnum hD0 hHomogeneous17 heval a b ha hb
  exact ⟨D', p, bounded_mono (bound_le_iterate hG g) h1, univariateCoefficientBound_mono13 (bound_le_iterate hG g) h2, h3, h4, h5⟩

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ModelFromCone
