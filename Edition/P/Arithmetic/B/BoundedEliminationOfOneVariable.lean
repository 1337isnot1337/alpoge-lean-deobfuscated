/- Reading edition
Combines univariate coefficient bounds, a nonzero remainder criterion and simple root
lifting to eliminate one variable while preserving the extension of admissible Witt
solutions.
-/

module
public import P.Arithmetic.E.EffectiveEliminationStatements
import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
open MvPolynomial ArithmeticCore.V.Vojta

private theorem aeval_eq_option_univariate_eval {μ R : Type} [CommRing R] (x : Option μ → R)
    (q : MvPolynomial (Option μ) ℤ) :
    aeval x q = evalNested (x ∘ some) (x none) (optionEquivLeft ℤ μ q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp only [evalNested, optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_C]
  | add p q hp hq => simp only [map_add, hp, hq, evalNested, Polynomial.eval₂_add]
  | mul_X p o hp =>
    cases o <;> simp [hp, evalNested, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem map_aeval_eq_option_poly_eval {μ R K : Type} [CommRing R] [CommRing K] (π : R →+* K)
    (x : Option μ → R) (q : MvPolynomial (Option μ) ℤ) :
    π (aeval x q) =
      ((optionEquivLeft ℤ μ q).map (π.comp (aeval (x ∘ some)).toRingHom)).eval (π (x none)) := by
  rw [aeval_eq_option_univariate_eval, evalNested, Polynomial.hom_eval₂, Polynomial.eval_map]

private theorem specialized_eval_eq_sum_range {τ R : Type} [CommRing R] (w : τ → R) (x : R)
    (ν : Polynomial (MvPolynomial τ ℤ)) :
    evalNested w x ν = ∑ k ∈ Finset.range (ν.natDegree + 1), aeval w (ν.coeff k) * x ^ k :=
  Polynomial.eval₂_eq_sum_range _ _

private theorem exists_coeff_ne_zero_of_eval_ne_zero {τ R : Type} [CommRing R] {w : τ → R} {x : R}
    {ν : Polynomial (MvPolynomial τ ℤ)} (h : evalNested w x ν ≠ 0) :
    ∃ k, aeval w (ν.coeff k) ≠ 0 := by
  by_contra! h'
  exact h (by simp [specialized_eval_eq_sum_range, h'])

open Polynomial in
private theorem exists_root_avoiding_of_remainder {K : Type} [Field K] [IsAlgClosed K] {ν P q r c : K[X]}
    (hν : ν ≠ 0) (hr : r ≠ 0) (hDegLt16 : r.natDegree < ν.natDegree)
    (h : c * P ^ ν.natDegree = q * ν + r) : ∃ a, ν.eval a = 0 ∧ P.eval a ≠ 0 := by
  classical
  by_contra! hEvalZero83
  have hdvd : ν ∣ P ^ ν.natDegree := by
    rcases eq_or_ne P 0 with hP | hP
    · rw [hP, zero_pow (by omega)]
      exact dvd_zero _
    conv_lhs =>
      rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := ν) IsAlgClosed.card_roots_eq_natDegree]
    rw [(isUnit_C.mpr (leadingCoeff_ne_zero.mpr hν).isUnit).mul_left_dvd,
      Multiset.prod_X_sub_C_dvd_iff_le_roots (pow_ne_zero _ hP), roots_pow, Multiset.le_iff_count]
    intro a
    rcases Nat.eq_zero_or_pos (ν.roots.count a) with h0 | hpos
    · simp [h0]
    have hRootEval11 : P.eval a = 0 := hEvalZero83 a (Multiset.count_pos.mp hpos |> (mem_roots hν).mp)
    have : 1 ≤ P.roots.count a := Multiset.count_pos.mpr ((mem_roots hP).mpr hRootEval11)
    calc ν.roots.count a ≤ ν.roots.card := Multiset.count_le_card _ _
      _ = ν.natDegree := IsAlgClosed.card_roots_eq_natDegree
      _ ≤ (ν.natDegree • P.roots).count a := by rw [Multiset.count_nsmul]; nlinarith
  have hNuDvdR : ν ∣ r := by
    rw [show r = c * P ^ ν.natDegree - q * ν by rw [h]; ring]
    exact dvd_sub (dvd_mul_of_dvd_right hdvd c) (dvd_mul_left ν q)
  exact hr (eq_zero_of_dvd_of_natDegree_lt hNuDvdR hDegLt16)

section VariableIndex
variable {σ : Type}

private theorem bounded_mono167 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (polynomial_bound_properties2 σ σ g g' P P).1 h hP

private theorem univariate_coefficient_bound_mono {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : g ≤ g')
    (hq : UnivariateCoefficientBound g q) : UnivariateCoefficientBound g' q :=
  ⟨hq.1.trans h, fun k => bounded_mono167 h (hq.2 k)⟩

private theorem bounded_zero (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ g g 0 0).2.1

private theorem bounded_one (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  simpa using (polynomial_bound_properties2 σ σ g g 0 0).2.2.2.1 1 (Nat.one_le_two_pow)

private theorem bounded_neg2 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) : Bounded2 g (-P) :=
  (polynomial_bound_properties2 σ σ g g P P).2.2.2.2.1 hP

private theorem bounded_mul40 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) :=
  (polynomial_bound_properties2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded_pow {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (k : ℕ) :
    Bounded2 (k * g) (P ^ k) :=
  (polynomial_bound_properties2 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem bounded_rename40 {τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (f : σ → τ) : Bounded2 g (rename f P) :=
  (polynomial_bound_properties2 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem bounded_sum_and_prod {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (g + s.card) (∑ i ∈ s, f i) ∧ Bounded2 (s.card * g) (∏ i ∈ s, f i) :=
  (polynomial_bound_properties2 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf

private theorem univariate_bound_option_equiv_left4 {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : Bounded2 g R) : UnivariateCoefficientBound g (optionEquivLeft ℤ σ R) :=
  (polynomial_bound_properties2 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R hR

private theorem bounded_of_univariate_bound {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : UnivariateCoefficientBound g q) : Bounded2 (2 * g + 1) ((optionEquivLeft ℤ σ).symm q) :=
  (polynomial_bound_properties2 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (by simpa using hq)

private theorem univariate_coefficient_bound_derivative8 {g : ℕ} {ν : Polynomial (MvPolynomial σ ℤ)}
    (hν : UnivariateCoefficientBound g ν) : UnivariateCoefficientBound (g + g) (Polynomial.derivative ν) := by
  refine ⟨(Polynomial.natDegree_derivative_le ν).trans (by have := hν.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ g
  · have hc : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by simp
    rw [hc]
    exact bounded_mul40 (hν.2 _) ((polynomial_bound_properties2 σ σ g g 0 0).2.2.2.1 _
      (by rw [Int.natAbs_natCast]; exact hk.trans Nat.lt_two_pow_self.le))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hν.1; omega), zero_mul]
    exact bounded_zero _

end VariableIndex

section Elimination8
variable {μ F : Type} [Field F]

private def BoundedOptionElimination (b : ℕ) (S : Set (MvPolynomial (Option μ) ℤ)) (D : MvPolynomial (Option μ) ℤ)
    (t : Option μ → F) : Prop :=
  ∃ (S' : Set (MvPolynomial μ ℤ)) (D' : MvPolynomial μ ℤ), allBounded b S' ∧ Bounded2 b D' ∧
    IsCommonZero2 S' (t ∘ some) ∧ aeval (t ∘ some) D' ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
      [IsAlgClosed K] [CharP K p] (y : μ → WittVector p K), isNondegenerateWittPoint S' D' y →
        ∃ x, isNondegenerateWittPoint S D x ∧ x ∘ some = y

private theorem BoundedOptionElimination.mono {b b' : ℕ} {S : Set (MvPolynomial (Option μ) ℤ)}
    {D : MvPolynomial (Option μ) ℤ} {t : Option μ → F} (h : b ≤ b') :
    BoundedOptionElimination b S D t → BoundedOptionElimination b' S D t := by
  rintro ⟨S', D', hS', hD', hRest⟩
  exact ⟨S', D', fun q hq => bounded_mono167 h (hS' q hq), bounded_mono167 h hD', hRest⟩

private theorem eliminate_of_all_coeffs_vanish {g : ℕ} {S : Set (MvPolynomial (Option μ) ℤ)}
    {D : MvPolynomial (Option μ) ℤ} {t : Option μ → F} (hS : allBounded g S) (hD : Bounded2 g D)
    (hDNeZero10 : aeval t D ≠ 0)
    (hCoeffVanish8 : ∀ q ∈ S, ∀ k, aeval (t ∘ some) ((optionEquivLeft ℤ μ q).coeff k) = 0) :
    BoundedOptionElimination g S D t := by
  obtain ⟨k₀, hk₀⟩ := exists_coeff_ne_zero_of_eval_ne_zero (w := t ∘ some) (x := t none)
    (ν := optionEquivLeft ℤ μ D) (by rwa [← aeval_eq_option_univariate_eval])
  refine ⟨{c | ∃ q ∈ S, ∃ k, c = (optionEquivLeft ℤ μ q).coeff k},
    (optionEquivLeft ℤ μ D).coeff k₀, ?_, (univariate_bound_option_equiv_left4 hD).2 k₀, ?_, hk₀, ?_⟩
  · rintro _ ⟨q, hq, k, rfl⟩
    exact (univariate_bound_option_equiv_left4 (hS q hq)).2 k
  · rintro _ ⟨q, hq, k, rfl⟩
    exact hCoeffVanish8 q hq k
  intro p _ K _ _ _ y ⟨hy0, hNonvanish20⟩
  set φ : MvPolynomial μ ℤ →+* K := WittVector.constantCoeff.comp (aeval y).toRingHom
  have hP : (optionEquivLeft ℤ μ D).map φ ≠ 0 := fun h0 => hNonvanish20 <| by
    have h1 := congrArg (Polynomial.coeff · k₀) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h1
    rw [← WittVector.constantCoeff_apply]
    exact h1
  obtain ⟨a, ha⟩ := Polynomial.exists_eval_ne_zero_of_natDegree_lt_card _ hP
    (Cardinal.natCast_lt_aleph0.trans_le (Cardinal.aleph0_le_mk K))
  refine ⟨fun o => o.elim (WittVector.teichmuller p a) y, ⟨fun q hq => ?_, ?_⟩, rfl⟩
  · rw [aeval_eq_option_univariate_eval, specialized_eval_eq_sum_range]
    exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_left (hy0 _ ⟨q, hq, k, rfl⟩) _
  · rw [← WittVector.constantCoeff_apply, map_aeval_eq_option_poly_eval]
    convert ha using 2 <;> rfl

end Elimination8

private theorem exists_elimination_conditions_for_vanishing {μ F : Type} [Field F] {G : ℕ → ℕ} (hG : Good G)
    (hGood28 : BoundedMonicElimination G) {g : ℕ} {t : Option μ → F} {ν : Polynomial (MvPolynomial μ ℤ)}
    (hν : UnivariateCoefficientBound (G g) ν) (hDegLt16 : 0 < ν.natDegree) (hlc : aeval (t ∘ some) ν.leadingCoeff ≠ 0)
    {f : MvPolynomial (Option μ) ℤ} (hf : Bounded2 g f) (hft : aeval t f = 0) :
    ∃ (E : MvPolynomial (Option μ) ℤ) (L : Set (MvPolynomial μ ℤ)), Bounded2 (G^[5] g) E ∧
      allBounded (G^[2] g) L ∧ IsCommonZero2 L (t ∘ some) ∧ aeval t E ≠ 0 ∧
      ∀ (R : Type) [CommRing R] [IsDomain R] (x : Option μ → R), IsCommonZero2 L (x ∘ some) →
        evalNested (x ∘ some) (x none) ν = 0 → aeval x E ≠ 0 → aeval x f = 0 := by
  classical
  obtain ⟨hlt, -, -, hmono, hSuperadd, -⟩ := growth_closure_properties_hold G hG
  have hle : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j h => hmono i j g g h le_rfl
  set e : Option μ → Unit ⊕ μ := fun o => o.elim (Sum.inl ()) Sum.inr
  set h : Polynomial (MvPolynomial (Unit ⊕ μ) ℤ) := Polynomial.X - Polynomial.C (rename e f)
  have hh : UnivariateCoefficientBound (G g) h := by
    refine ⟨(Polynomial.natDegree_X_sub_C_le _).trans (by have := hlt g; omega), fun k => ?_⟩
    rcases k with _ | _ | k
    · simpa [h] using bounded_neg2 (bounded_rename40 (bounded_mono167 (hlt g).le hf) e)
    · simpa [h] using bounded_one (G g)
    · simpa [h, Polynomial.coeff_X, Polynomial.coeff_C] using bounded_zero (G g)
  obtain ⟨χ, n, hχ, hDetProp, hRootEval11⟩ := hGood28 μ Unit (G g) (fun _ => ν) h
    (by simp only [Fintype.card_unit]; have := hlt g; omega) (fun _ => ⟨hν, hDegLt16⟩) hh
    (Polynomial.monic_X_sub_C _)
  have hex : ∃ r, aeval (t ∘ some) (χ.coeff r) ≠ 0 := ⟨χ.natDegree, by simp [hDetProp, hlc]⟩
  obtain ⟨r, hr, hrSpec⟩ : ∃ r, aeval (t ∘ some) (χ.coeff r) ≠ 0 ∧
      ∀ k < r, aeval (t ∘ some) (χ.coeff k) = 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => not_not.mp (Nat.find_min hex hk)⟩
  have hRLeDeg : r ≤ χ.natDegree :=
    Polynomial.le_natDegree_of_ne_zero fun h0 => hr (by rw [h0, map_zero])
  obtain ⟨m, hm⟩ : ∃ m, χ.natDegree + 1 = r + m := ⟨_, (Nat.add_sub_cancel' (by omega)).symm⟩
  set E := ∑ k ∈ Finset.range m, rename some (χ.coeff (r + k)) * f ^ k
  have hAevalE : ∀ (R : Type) [CommRing R] (x : Option μ → R), aeval x E =
      ∑ k ∈ Finset.range m, aeval (x ∘ some) (χ.coeff (r + k)) * aeval x f ^ k := by
    intro R _ x
    simp [E, aeval_rename]
  refine ⟨E, χ.coeff '' Set.Iio r, ?_, fun _ ⟨k, _, hk⟩ => hk ▸ hχ.2 k,
    fun _ ⟨k, hk, hk'⟩ => hk' ▸ hrSpec k hk, ?_, ?_⟩
  · have hChiDegLe : χ.natDegree ≤ G^[2] g := hχ.1
    have hTermBounded : ∀ k ∈ Finset.range m,
        Bounded2 (G^[4] g) (rename some (χ.coeff (r + k)) * f ^ k) := by
      intro k hk
      have hk' : k ≤ G^[2] g := by have := Finset.mem_range.mp hk; omega
      refine bounded_mono167 ?_ (bounded_mul40 (bounded_rename40 (hχ.2 _) some) (bounded_pow hf k))
      exact (hSuperadd 3 g _ _ (hle 2 3 (by omega)) (hSuperadd 2 g k g hk' (hle 0 2 (by omega))).2.1).1
    refine bounded_mono167 ?_ (bounded_sum_and_prod _ _ hTermBounded).1
    have h23 : G^[2] g < G^[3] g := by
      rw [Function.iterate_succ_apply' G 2]
      exact hlt _
    have hIterLt2 := hle 3 4 (by omega)
    exact (hSuperadd 4 g _ _ le_rfl (by rw [Finset.card_range]; omega)).1
  · rw [hAevalE]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simpa [hft] using hr
  · intro R _ _ x hL hX hE
    have hx : Sum.elim (fun _ : Unit => x none) (x ∘ some) ∘ e = x :=
      funext fun o => by cases o <;> rfl
    have h0 := hRootEval11 R (x ∘ some) (fun _ => x none) (aeval x f) (fun _ => hX)
      (by simp [evalNested, h, aeval_rename, hx])
    have hsplit : evalNested (x ∘ some) (aeval x f) χ = ∑ k ∈ Finset.range r,
        aeval (x ∘ some) (χ.coeff k) * aeval x f ^ k + aeval x f ^ r * aeval x E := by
      rw [specialized_eval_eq_sum_range, hm, Finset.sum_range_add, hAevalE, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
    rw [hsplit, Finset.sum_eq_zero fun k hk => by
      rw [hL _ ⟨k, Finset.mem_range.mp hk, rfl⟩, zero_mul], zero_add] at h0
    by_contra hNonzero
    exact mul_ne_zero (pow_ne_zero _ hNonzero) hE h0

theorem elimination_from_filtration_bounds : OptionProjectionLiftsOfHensel := by
  intro hRootLift G G' hLift hPD hGood28 hGSize hFewOpt μ _ F _ _ g S D t hcard hS hD hHouseZero hDNeZero10
  obtain ⟨hG, hG'⟩ := hLift
  obtain ⟨hlt, -, -, hmono, hSuperadd, -⟩ := growth_closure_properties_hold G hG
  have hle : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j h => hmono i j g g h le_rfl
  have hsucc : ∀ i, G^[i] g < G^[i + 1] g := fun i => by
    rw [Function.iterate_succ_apply']
    exact hlt _
  suffices hP : BoundedOptionElimination (G^[99] g) S D t from hP.mono (hG' g)
  by_cases hCoeffVanish8 : ∀ q ∈ S, ∀ k, aeval (t ∘ some) ((optionEquivLeft ℤ μ q).coeff k) = 0
  · exact (eliminate_of_all_coeffs_vanish hS hD hDNeZero10 hCoeffVanish8).mono (hle 0 99 (by omega))
  push Not at hCoeffVanish8
  obtain ⟨q, hq, k, hk⟩ := hCoeffVanish8
  obtain ⟨ν, hν, hDegLt16, hlc, hEval, hSimple⟩ := hGSize μ F g (t ∘ some) (t none)
    ⟨optionEquivLeft ℤ μ q, univariate_bound_option_equiv_left4 (hS q hq), ⟨k, hk⟩,
      by rw [← aeval_eq_option_univariate_eval]; exact hHouseZero q hq⟩
  have hExistsE : ∀ f, ∃ (E : MvPolynomial (Option μ) ℤ) (L : Set (MvPolynomial μ ℤ)), f ∈ S →
      Bounded2 (G^[5] g) E ∧ allBounded (G^[2] g) L ∧ IsCommonZero2 L (t ∘ some) ∧ aeval t E ≠ 0 ∧
      ∀ (R : Type) [CommRing R] [IsDomain R] (x : Option μ → R), IsCommonZero2 L (x ∘ some) →
        evalNested (x ∘ some) (x none) ν = 0 → aeval x E ≠ 0 → aeval x f = 0 := fun f => by
    by_cases hf : f ∈ S
    · obtain ⟨E, L, hE⟩ := exists_elimination_conditions_for_vanishing hG hGood28 hν hDegLt16 hlc (hS f hf) (hHouseZero f hf)
      exact ⟨E, L, fun _ => hE⟩
    · exact ⟨0, ∅, fun h => (hf h).elim⟩
  choose E L hFactors5 using hExistsE
  classical
  obtain ⟨s, hscard, hsSpec⟩ := hFewOpt (Option μ) g (by omega)
  set s' := s.filter (· ∈ S)
  set dehomProd := D * (optionEquivLeft ℤ μ).symm (Polynomial.derivative ν) * ∏ f ∈ s', E f
  have hDehomBounded : Bounded2 (G^[8] g) dehomProd := by
    have hProdBounded := (bounded_sum_and_prod s' E fun f hf => (hFactors5 f (Finset.mem_filter.mp hf).2).1).2
    refine bounded_mono167 ?_ (bounded_mul40 (bounded_mul40 hD
      (bounded_of_univariate_bound (univariate_coefficient_bound_derivative8 hν))) hProdBounded)
    have h2 : G g + G g ≤ G^[2] g := (hSuperadd 1 g (G g) (G g) le_rfl le_rfl).1
    have h3 : G g + G g + (G g + G g) ≤ G^[3] g := (hSuperadd 2 g _ _ h2 h2).1
    have hIterLt2 : G^[3] g < G^[4] g := hsucc 3
    have hCardLe : s'.card ≤ G^[5] g :=
      (Finset.card_filter_le _ _).trans (hscard.trans (hle 1 5 (by omega)))
    have hCardMulLe : s'.card * G^[5] g ≤ G^[6] g := (hSuperadd 5 g _ _ hCardLe le_rfl).2.1
    have h7 : g + (2 * (G g + G g) + 1) ≤ G^[7] g :=
      (hSuperadd 6 g g _ (hle 0 6 (by omega)) (by have := hle 4 6 (by omega); omega)).1
    exact (hSuperadd 7 g _ _ h7 (hCardMulLe.trans (hle 6 7 (by omega)))).1
  obtain ⟨qq, rem, hDivEq, hRemDegree, hRemBound⟩ :=
    hPD μ (G^[9] g) ν (optionEquivLeft ℤ μ (dehomProd ^ ν.natDegree))
    (univariate_coefficient_bound_mono (hle 1 9 (by omega)) hν)
    (univariate_bound_option_equiv_left4 (bounded_mono167
      (hSuperadd 8 g _ _ (hν.1.trans (hle 1 8 (by omega))) le_rfl).2.1 (bounded_pow hDehomBounded _))) hDegLt16
  have hAevalNe2 : aeval t dehomProd ≠ 0 := by
    simp only [dehomProd, map_mul, map_prod]
    refine mul_ne_zero (mul_ne_zero hDNeZero10 ?_)
      (Finset.prod_ne_zero_iff.mpr fun f hf => (hFactors5 f (Finset.mem_filter.mp hf).2).2.2.2.1)
    rw [aeval_eq_option_univariate_eval, AlgEquiv.apply_symm_apply]
    exact hSimple
  have hRemEvalNe : evalNested (t ∘ some) (t none) rem ≠ 0 := by
    have h1 := congrArg (evalNested (t ∘ some) (t none)) hDivEq
    have h2 := (aeval_eq_option_univariate_eval t (dehomProd ^ ν.natDegree)).symm
    simp only [evalNested, Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_C] at h1 h2 hEval
    rw [hEval, mul_zero, zero_add, h2] at h1
    rw [evalNested, ← h1]
    exact mul_ne_zero (pow_ne_zero _ hlc) (by rw [map_pow]; exact pow_ne_zero _ hAevalNe2)
  obtain ⟨j, hj⟩ := exists_coeff_ne_zero_of_eval_ne_zero hRemEvalNe
  refine ⟨{c | ∃ f ∈ S, c ∈ L f}, ν.leadingCoeff * rem.coeff j, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨f, hf, hc⟩
    exact bounded_mono167 (hle 2 99 (by omega)) ((hFactors5 f hf).2.1 _ hc)
  · refine bounded_mono167 ?_ (bounded_mul40 (hν.2 _) (hRemBound.2 j))
    have hIterSucc : G (G^[9] g) = G^[10] g := (Function.iterate_succ_apply' G 9 g).symm
    rw [hIterSucc]
    exact ((hSuperadd 10 g _ _ (hle 1 10 (by omega)) le_rfl).1).trans (hle 11 99 (by omega))
  · rintro _ ⟨f, hf, hc⟩
    exact (hFactors5 f hf).2.2.1 _ hc
  · rw [map_mul]
    exact mul_ne_zero hlc hj
  intro p _ K _ _ _ y ⟨hy0, hNonvanish20⟩
  set ψ : MvPolynomial μ ℤ →+* WittVector p K := (aeval y).toRingHom
  set φ : MvPolynomial μ ℤ →+* K := WittVector.constantCoeff.comp ψ
  have hφ : φ ν.leadingCoeff * φ (rem.coeff j) ≠ 0 := by
    rw [← map_mul, RingHom.comp_apply, WittVector.constantCoeff_apply]
    exact hNonvanish20
  have hLeftNe := left_ne_zero_of_mul hφ
  have hNatDegreeMap3 : (ν.map φ).natDegree = ν.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ hLeftNe
  have hMapEq := congrArg (Polynomial.map φ) hDivEq
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C,
    map_pow] at hMapEq
  rw [← hNatDegreeMap3] at hMapEq
  obtain ⟨a, ha0, haRoot⟩ := exists_root_avoiding_of_remainder
    (fun h0 => by rw [h0, Polynomial.natDegree_zero] at hNatDegreeMap3; omega)
    (fun h0 => right_ne_zero_of_mul hφ (by simpa using congrArg (Polynomial.coeff · j) h0))
    ((Polynomial.natDegree_map_le).trans_lt (hNatDegreeMap3 ▸ hRemDegree)) hMapEq
  simp only [dehomProd, map_mul, map_prod, AlgEquiv.apply_symm_apply, Polynomial.map_mul,
    Polynomial.map_prod, Polynomial.eval_mul, Polynomial.eval_prod, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff] at haRoot
  obtain ⟨⟨haBound, hRelation⟩, hAMem⟩ := haRoot
  have hLeadingCoeffNe2 : ψ ν.leadingCoeff ≠ 0 := fun h0 => hLeftNe (by rw [RingHom.comp_apply, h0, map_zero])
  obtain ⟨z, hz, hza⟩ := hRootLift p K (ν.map ψ) a
    (by rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ψ hLeadingCoeffNe2,
      ← WittVector.constantCoeff_apply]; exact hLeftNe)
    (by rw [Polynomial.eval₂_map]; rwa [Polynomial.eval_map] at ha0)
    (by rw [Polynomial.derivative_map, Polynomial.eval₂_map]; rwa [Polynomial.eval_map] at hRelation)
  have hConstCoeff : WittVector.constantCoeff z = a := by rw [WittVector.constantCoeff_apply, hza]
  have hEvalZero : evalNested y z ν = 0 := by rw [← hz, Polynomial.eval_map]; rfl
  refine ⟨fun o => o.elim z y, ⟨fun f hf => ?_, ?_⟩, rfl⟩
  · have hfMem : f ∈ s' := Finset.mem_filter.mpr ⟨hsSpec f (hS f hf), hf⟩
    refine (hFactors5 f hf).2.2.2.2 (WittVector p K) _ (fun c hc => hy0 c ⟨f, hf, hc⟩) hEvalZero
      fun h0 => hAMem f hfMem ?_
    have h1 := map_aeval_eq_option_poly_eval WittVector.constantCoeff (fun o => o.elim z y) (E f)
    rw [h0, map_zero] at h1
    exact hConstCoeff ▸ h1.symm
  · rw [← WittVector.constantCoeff_apply, map_aeval_eq_option_poly_eval]
    exact hConstCoeff ▸ haBound

end ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
