/- Reading edition
Shows Witt evaluation depends only on truncations, defines a Teichmüller torus rescaling
of points, and proves homogenized polynomials scale by a fixed power, transferring
vanishing across the lifted substitution.
-/

import P.ExplicitBounds.W.WeightedWittHomogenizationData
import P.ExplicitBounds.W.WittVerschiebungTruncation
import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt

noncomputable section
namespace ArithBounds.WeightedHomogenization
open AuxiliaryTheory ArithmeticCore ArithmeticCore.E AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

variable {ι φ : Type} {s : ℕ}

section importedLogarithmicGeneralBound

variable {p : ℕ} [Fact p.Prime]

private theorem ev_eq_of_truncate_eq2 {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    {n : ℕ} {z w : CoordinateFamily p ι S} (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (w l))
    (P : CoordPolynomial K (fun _ : ι => n)) : ev K (fun _ : ι => n) z P = ev K (fun _ : ι => n) w P := by
  unfold ev
  congr 2
  funext v
  simpa [WittVector.coeff_truncate] using
    congrArg (TruncatedWittVector.coeff ⟨v.1.2, v.2⟩) (h v.1.1)

private theorem ev_ev_comp {ι ι' K : Type} [CommRing K] {dep : ι → ℕ} {depPrime : ι' → ℕ}
    (z : CoordinateFamily p ι' K) (R : CoordinateFamily p ι (CoordPolynomial K depPrime)) (P : CoordPolynomial K dep) :
    ev K depPrime z (ev K dep R P) = ev K dep (CoordinateFamily.map (ev K depPrime z).toRingHom R) P := by
  change (ev K depPrime z).comp (aeval fun v : CoordIndex dep => (R v.1.1).coeff v.1.2) P = _
  rw [MvPolynomial.comp_aeval]
  simp only [ev, CoordinateFamily.map, WittVector.map_coeff]
  rfl

end importedLogarithmicGeneralBound

section scale

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private def torusRescale (n k : ℕ) (τ : ι → ℝ) (c : K) (x : CoordinateFamily p (LiftedVar ι φ s) K) :
    CoordinateFamily p (LiftedVar ι φ s) K :=
  fun v => WittVector.teichmuller p (c⁻¹ ^ tupleSlotWeight n k τ v) * x v

private theorem torusRescale_coeff (n k : ℕ) (τ : ι → ℝ) (c : K) (x : CoordinateFamily p (LiftedVar ι φ s) K)
    (v : LiftedVar ι φ s) (j : ℕ) :
    (torusRescale n k τ c x v).coeff j = c⁻¹ ^ (tupleSlotWeight n k τ v * p ^ j) * (x v).coeff j := by
  rw [torusRescale, WittAuxiliary.teichmuller_mul_coeff2, ← pow_mul]

private theorem ev_torusRescale_monomial {n : ℕ} (k : ℕ) (τ : ι → ℝ) (c : K)
    (x : CoordinateFamily p (LiftedVar ι φ s) K) (b : WittMultiIndex (fun _ : LiftedVar ι φ s => n)) (r : K) :
    ev K _ (torusRescale n k τ c x) (monomial b r) =
      c⁻¹ ^ tupleWeight p n k τ b * ev K _ x (monomial b r) := by
  simp only [ev, aeval_monomial, torusRescale_coeff, mul_pow, Finsupp.prod_mul]
  have hw : (b.prod fun v e => (c⁻¹ ^ (tupleSlotWeight n k τ v.1.1 * p ^ v.1.2)) ^ e) =
      c⁻¹ ^ tupleWeight p n k τ b := by
    simp only [tupleWeight, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, smul_eq_mul,
      ← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hw]
  ring

private theorem ev_torusRescale_homogenized {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ)
    (c : K) (x : CoordinateFamily p (LiftedVar ι φ s) K) (F : CoordPolynomial K (fun _ : LiftedVar ι φ s => n))
    (hF : ∀ a ∈ F.support, tupleWeight p n k τ a ≤ N) :
    ev K _ (torusRescale n k τ c x) (homogenizeToWeight p K n k hn τ N F) =
      c⁻¹ ^ N * ev K _ x (homogenizeToWeight p K n k hn τ N F) := by
  rw [homogenizeToWeight, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hw : tupleWeight p n k τ (a + Finsupp.single (homogenizingCoord n hn) (N -
      tupleWeight p n k τ a)) = N := by
    rw [tupleWeight, map_add, ← tupleWeight, Finsupp.weight_single, smul_eq_mul]
    change _ + _ * (1 * p ^ 0) = N
    rw [pow_zero, mul_one, mul_one, Nat.add_sub_cancel' (hF a ha)]
  rw [ev_torusRescale_monomial, hw]

omit [Fact p.Prime] in
private theorem ev_homogenized_of_unit {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ)
    (x : CoordinateFamily p (LiftedVar ι φ s) K) (hx : (x homogVar).coeff 0 = 1)
    (F : CoordPolynomial K (fun _ : LiftedVar ι φ s => n)) :
    ev K _ x (homogenizeToWeight p K n k hn τ N F) = ev K _ x F := by
  conv_rhs => rw [F.as_sum]
  rw [homogenizeToWeight, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_one (F.coeff a), ← monomial_mul_monomial, map_mul, mul_one]
  simp only [ev, aeval_monomial, map_one, one_mul, Finsupp.prod_single_index, pow_zero]
  change _ * (x homogVar).coeff 0 ^ _ = _
  rw [hx, one_pow, mul_one]

end scale

section Estimates7

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem truncate_homogenizer_eval {n : ℕ} (x : CoordinateFamily p (LiftedVar ι φ s) K)
    (hx : (x homogVar).coeff 0 = 1) :
    1 + WittVector.truncate n (WittVector.map (ev K _ x).toRingHom
        (homogenizingTail (ι := ι) (φ := φ) (s := s) p K n)) = WittVector.truncate n (x homogVar) ∧
      WittVector.truncate n (WittVector.map (ev K _ x).toRingHom
        (homogenizingTail (ι := ι) (φ := φ) (s := s) p K n)) ^ n = 0 := by
  set y : WittVector p K :=
    WittVector.mk p fun j => if j + 1 < n then (x homogVar).coeff (j + 1) else 0 with hy
  have hV : WittVector.map (ev K _ x).toRingHom (homogenizingTail (ι := ι) (φ := φ) (s := s) p K n) =
      WittVector.verschiebung y := by
    ext (_ | j)
    · simp [homogenizingTail, WittVector.verschiebung_coeff_zero]
    · rw [WittVector.map_coeff, WittVector.verschiebung_coeff_succ]
      by_cases h : j + 1 < n
      · simp only [homogenizingTail, hy, WittVector.coeff_mk, Nat.succ_pos, h, and_self, ↓reduceDIte,
          ↓reduceIte]
        exact aeval_X _ _
      · simp [homogenizingTail, hy, h]
  refine ⟨?_, by rw [hV, ← map_pow, truncate_verschiebung_pow]⟩
  rw [hV, ← map_one (WittVector.truncate n), ← map_add]
  refine TruncatedWittVector.ext fun i => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_add_of_disjoint]
  · rcases i with ⟨_ | i, hi⟩
    · simp [WittVector.verschiebung_coeff_zero, hx]
    · simp [WittVector.verschiebung_coeff_succ, hy, hi, WittVector.one_coeff_eq_of_pos]
  · rintro (_ | j)
    · exact Or.inr (WittVector.verschiebung_coeff_zero _)
    · exact Or.inl (WittVector.one_coeff_eq_of_pos p K _ (Nat.succ_pos _))

private theorem exists_truncate_scaled_eval {n : ℕ} (k : ℕ) (τ : ι → ℝ)
    (x : CoordinateFamily p (LiftedVar ι φ s) K) (hx : (x homogVar).coeff 0 = 1) (l : ι) :
    ∃ b, WittVector.truncate n (WittVector.map (ev K _ x).toRingHom
        (wittVariables p (fun _ : LiftedVar ι φ s => n) K (Sum.inl l) *
          truncatedInversePower (ι := ι) (φ := φ) (s := s) p K n (scaledWeight n k τ l))) =
      WittVector.truncate n (x (Sum.inl l)) * b ∧
      WittVector.truncate n (x homogVar) ^ scaledWeight n k τ l * b = 1 := by
  obtain ⟨h1, hmn⟩ := truncate_homogenizer_eval (n := n) x hx
  refine ⟨_, ?_, h1 ▸ one_add_nilpotent_inv_sum hmn _⟩
  rw [map_mul, map_mul]
  congr 1
  · refine TruncatedWittVector.ext fun i => ?_
    simp only [WittVector.coeff_truncate, WittVector.map_coeff, wittVariables, WittVector.coeff_mk,
      i.2, ↓reduceDIte]
    exact aeval_X _ _
  · simp only [truncatedInversePower, map_sum, map_mul, map_intCast, map_pow]

end Estimates7

private theorem totalWeight_le_of_indexWeight {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n) (k : ℕ)
    (τ : ι → ℝ) (E : ℕ) (a : WittMultiIndex (fun _ : LiftedVar ι φ s => n))
    (h : indexWeight p (tupleExpWeight n k τ) a ≤ E) : tupleWeight p n k τ a ≤ p ^ (n - 1) * E := by
  have hp : (p : ℝ) ≠ 0 := mod_cast (Fact.out : p.Prime).ne_zero
  have key : (tupleWeight p n k τ a : ℝ) = (p : ℝ) ^ (n - 1) * indexWeight p (tupleExpWeight n k τ) a := by
    simp only [tupleWeight, indexWeight, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    obtain ⟨⟨l | _ | _, j⟩, hj⟩ := v <;>
    · simp only [tupleExpWeight, tupleSlotWeight, coordWeight]
      rw [show (p : ℝ) ^ n = p ^ (n - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hn]]
      field_simp
      push_cast
      ring
  exact_mod_cast key ▸ mul_le_mul_of_nonneg_left h (by positivity)

theorem lifted_vanishing_transfer {n : ℕ} (k : ℕ) (hn : 0 < n) (J : ℝ) (z : ι → ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (τ : ι → ℝ) {q p : ℕ} [Fact p.Prime] (hpq : ¬ (p : ℤ) ∣ q)
    (E : ℕ) {P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n)}
    (hP : witt_filtration_criterion (s := s) (φ := φ) p (PrimeCoordinates.PrimeFieldClosure p) n k τ P ∈
      weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) (tupleExpWeight (s := s) n k τ) E)
    {z' : LiftedVar ι φ s → ℤ}
    (hz' : scaledCongruence q ((p : ℤ) ^ n) (numeratorValue n k q J z u) (exponentValue n k q J τ z u) z')
    (h0 : ev (PrimeCoordinates.PrimeFieldClosure p) _ (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) z')
      (homogenizeToDegree (s := s) p (PrimeCoordinates.PrimeFieldClosure p) n k hn τ E (witt_filtration_criterion (s := s) p
        (PrimeCoordinates.PrimeFieldClosure p) n k τ P)) = 0) :
    ev (PrimeCoordinates.PrimeFieldClosure p) _ (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) z) P = 0 := by
  set K := PrimeCoordinates.PrimeFieldClosure p
  set I := denomExponent n k q J
  have ht : (q : ℤ) ^ I * z' homogVar ≡ 1 [ZMOD (p : ℤ) ^ n] := hz' homogVar
  set c : K := (z' homogVar : K)
  have hc : c ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff K p]
    intro hpz
    have h1 : (p : ℤ) ∣ 1 := by
      simpa using dvd_add ((dvd_pow_self (p : ℤ) hn.ne').trans ht.dvd)
        (dvd_mul_of_dvd_right hpz ((q : ℤ) ^ I))
    exact (Fact.out : p.Prime).not_dvd_one (mod_cast h1)
  set x := integerWittPoint p K z'
  set x' := torusRescale n k τ c x
  have hx' : (x' homogVar).coeff 0 = 1 := by
    have hx0 : (x homogVar).coeff 0 = c :=
      map_intCast (WittVector.constantCoeff (p := p) (R := K)) (z' homogVar)
    rw [torusRescale_coeff, hx0]
    simp [tupleSlotWeight, homogVar, hc]
  have hF0 : ev K _ x' (witt_filtration_criterion (s := s) (φ := φ) p K n k τ P) = 0 := by
    rw [← ev_homogenized_of_unit hn k τ (p ^ (n - 1) * E) x' hx',
      ev_torusRescale_homogenized hn k τ _ c x (witt_filtration_criterion p K n k τ P) fun a ha =>
        totalWeight_le_of_indexWeight hn k τ E a ((Finsupp.mem_supported K _).mp hP ha)]
    exact mul_eq_zero_of_right _ h0
  rw [witt_filtration_criterion, ev_ev_comp, ev_eq_of_truncate_eq2 (w := integerWittPoint p K z) ?_ P] at hF0
  · exact hF0
  intro l
  obtain ⟨b, hb1, hb2⟩ := exists_truncate_scaled_eval k τ x' hx' l
  have hCongr3 : z' (Sum.inl l) ≡ z l * z' homogVar ^ scaledWeight n k τ l [ZMOD (p : ℤ) ^ n] := by
    have h1 : (q : ℤ) ^ (I * scaledWeight n k τ l) * z' (Sum.inl l) ≡ z l [ZMOD (p : ℤ) ^ n] :=
      hz' (Sum.inl l)
    calc z' (Sum.inl l) = z' (Sum.inl l) * 1 ^ scaledWeight n k τ l := by ring
      _ ≡ z' (Sum.inl l) * ((q : ℤ) ^ I * z' homogVar) ^ scaledWeight n k   τ l [ZMOD _] :=
        ((ht.pow _).mul_left _).symm
      _ = (q : ℤ) ^ (I * scaledWeight n k τ l) * z' (Sum.inl l) *
          z' homogVar ^ scaledWeight n k τ l := by ring
      _ ≡ z l * z' homogVar ^ scaledWeight n k τ l [ZMOD _] := h1.mul_right _
  have hxl : WittVector.truncate n (x' (Sum.inl l)) =
      WittVector.truncate n (z l : WittVector p K) *
        WittVector.truncate n (x' homogVar) ^ scaledWeight n k τ l := by
    change WittVector.truncate n (WittVector.teichmuller p (c⁻¹ ^ scaledWeight n k τ l) *
        (z' (Sum.inl l) : WittVector p K)) = WittVector.truncate n (z l : WittVector p K) *
      WittVector.truncate n (WittVector.teichmuller p (c⁻¹ ^ 1) *
        (z' homogVar : WittVector p K)) ^ scaledWeight n k τ l
    rw [map_mul, map_mul, truncate_intCast_of_modEq n hCongr3, Int.cast_mul, Int.cast_pow, map_mul,
      pow_one]
    simp only [map_pow]
    ring
  change WittVector.truncate n (WittVector.map _ (_ * _)) = _
  rw [hb1, hxl, mul_assoc, hb2, mul_one]
  rfl

end ArithBounds.WeightedHomogenization
