/- Reading edition
Homogenizes polynomials and writes each subfield element as a ratio of homogeneous
expressions in model coordinates, then uses this to prove that image coordinates
specialize compatibly under places.
-/

import P.Arithmetic.L.LocalRingsOfAffineCharts
import P.Arithmetic.P.PluriformProofDependencyGraph

noncomputable section

namespace ArithmeticCore.PluriformRegularity

open ArithmeticCore.V.SchemeSetting2

namespace image_coordinates_specialize

open MvPolynomial

variable {L : Type} [Field L]

theorem exists_homogeneous_aeval_eq_of_coord_one {m : ℕ} (p : MvPolynomial (Fin (m + 1)) L) (N : ℕ) (hN : p.totalDegree ≤ N) :
    ∃ homogPoly : MvPolynomial (Fin (m + 1)) L, homogPoly.IsHomogeneous N ∧
      ∀ {S : Type} [CommRing S] [Algebra L S] (z : Fin (m + 1) → S), z 0 = 1 →
        aeval z homogPoly = aeval z p := by
  classical
  refine ⟨∑ k ∈ Finset.range (N + 1), X 0 ^ (N - k) * homogeneousComponent k p, ?_, ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun k hk => ?_
    have hk' : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have := (isHomogeneous_X_pow (R := L) (0 : Fin (m + 1)) (N - k)).mul
      (homogeneousComponent_isHomogeneous k p)
    rwa [Nat.sub_add_cancel hk'] at this
  · intro S _ _ z hz
    conv_rhs => rw [← sum_homogeneousComponent p]
    rw [map_sum, map_sum]
    simp only [map_mul, map_pow, aeval_X, hz, one_pow, one_mul]
    symm
    apply Finset.sum_subset
    · intro k hk
      simp only [Finset.mem_range] at hk ⊢
      omega
    · intro k _ hk
      simp only [Finset.mem_range, not_lt] at hk
      rw [homogeneousComponent_eq_zero (φ := p) (n := k) (by omega), map_zero]

theorem aeval_scale_of_is_homogeneous {S : Type} [CommRing S] [Algebra L S] {m N : ℕ} {P : MvPolynomial (Fin m) L}
    (hP : P.IsHomogeneous N) (c : S) (z : Fin m → S) :
    aeval (fun i => c * z i) P = c ^ N * aeval z P := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hSupp := hP (mem_support_iff.1 hd)
  simp only [aeval_monomial, mul_pow, Finsupp.prod_mul]
  rw [Finsupp.prod_pow, Finset.prod_pow_eq_pow_sum]
  have : ∑ i, d i = N := by
    rw [← hSupp]
    simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  rw [this]
  ring

theorem exists_homogeneous_fraction_representation2 {E : Type} [Field E] [Algebra L E] (Y : ImportedModel L E) (a : E) :
    ∃ (N : ℕ) (P D : MvPolynomial (Fin (Y.M + 1)) L), P.IsHomogeneous N ∧ D.IsHomogeneous N ∧
      aeval Y.x D ≠ 0 ∧ a * aeval Y.x D = aeval Y.x P := by
  have ha : a ∈ IntermediateField.adjoin L (Set.range Y.x) := Y.coordinatesGenerateField ▸ trivial
  obtain ⟨r, hr, s, hs, h⟩ := IntermediateField.mem_adjoin_iff_div.1 ha
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨p, rfl⟩ := hr
  obtain ⟨d, rfl⟩ := hs
  change a = aeval Y.x p / aeval Y.x d at h
  by_cases h0 : aeval Y.x d = 0
  · refine ⟨0, 0, 1, isHomogeneous_zero _ _ _, isHomogeneous_one _ _, by simp, ?_⟩
    rw [h, h0]
    simp
  obtain ⟨P, hP, hPe⟩ := exists_homogeneous_aeval_eq_of_coord_one p (max p.totalDegree d.totalDegree) (le_max_left _ _)
  obtain ⟨D, hD, hDSpec⟩ := exists_homogeneous_aeval_eq_of_coord_one d (max p.totalDegree d.totalDegree) (le_max_right _ _)
  refine ⟨_, P, D, hP, hD, ?_, ?_⟩
  · rwa [hDSpec _ Y.x_zero]
  · rw [hPe _ Y.x_zero, hDSpec _ Y.x_zero, h, div_mul_cancel₀ _ h0]

end image_coordinates_specialize

theorem image_coordinates_specialize : ImageCoordinatesSpecialize := by
  classical
  intro L K _ _ _ X E Y G₀
  choose N P D hP hD hD0 hPD using image_coordinates_specialize.exists_homogeneous_fraction_representation2 Y
  refine ⟨MvPolynomial.X 0 * ∏ a ∈ G₀, D a, 1 + ∑ a ∈ G₀, N a, ?_, ?_, ?_⟩
  · exact (MvPolynomial.isHomogeneous_X _ _).mul
      (MvPolynomial.IsHomogeneous.prod _ _ _ fun a _ => hD a)
  · rw [map_mul, map_prod, MvPolynomial.aeval_X, Y.x_zero, one_mul]
    exact Finset.prod_ne_zero_iff.2 fun a _ => hD0 a
  intro F _ _ A φ y Q hy hQSpec hQ hG
  rw [map_mul, map_prod, MvPolynomial.aeval_X] at hG
  have hQZeroNe : Q 0 ≠ 0 := left_ne_zero_of_mul hG
  have hDNe : ∀ a ∈ G₀, MvPolynomial.aeval Q (D a) ≠ 0 :=
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hG)
  obtain ⟨e, q, c, hq⟩ := hQ
  obtain ⟨-, hy2⟩ := hy
  obtain ⟨-, hcSpec⟩ := hQSpec
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hQZeroNe
    rw [← (hq 0).2.2]
    exact hy2 _ _ (hq 0).1 (by rw [(hq 0).2.1, zero_mul])
  have key : ∀ (k : ℕ) (R S : MvPolynomial (Fin (Y.M + 1)) L), R.IsHomogeneous k →
      S.IsHomogeneous k → MvPolynomial.aeval Y.x S ≠ 0 → MvPolynomial.aeval Q S ≠ 0 →
      ((MvPolynomial.aeval Y.x R / MvPolynomial.aeval Y.x S : E) : K) ∈ coordinateSubfield X F →
      ∃ h : ((MvPolynomial.aeval Y.x R / MvPolynomial.aeval Y.x S : E) : K) ∈ A,
        algebraMap F L (φ ⟨_, h⟩) = MvPolynomial.aeval Q R / MvPolynomial.aeval Q S := by
    intro k R S hR hS hRelHom hDeg hmem
    have hHomog : ∀ T : MvPolynomial (Fin (Y.M + 1)) L, T.IsHomogeneous k →
        MvPolynomial.aeval X.x (MvPolynomial.bind₁ q T) =
          c ^ k * ((MvPolynomial.aeval Y.x T : E) : K) := by
      intro T hT
      rw [MvPolynomial.aeval_bind₁]
      simp only [fun i => (hq i).2.1]
      rw [image_coordinates_specialize.aeval_scale_of_is_homogeneous hT]
      congr 1
      exact (MvPolynomial.comp_aeval_apply Y.x E.val T).symm
    have hPolynomialSpec : ∀ T : MvPolynomial (Fin (Y.M + 1)) L,
        MvPolynomial.aeval (algebraMap F L ∘ y) (MvPolynomial.bind₁ q T) =
          MvPolynomial.aeval Q T := by
      intro T
      rw [MvPolynomial.aeval_bind₁]
      simp only [fun i => (hq i).2.2]
    have hw : MvPolynomial.aeval X.x (MvPolynomial.bind₁ q R) /
        MvPolynomial.aeval X.x (MvPolynomial.bind₁ q S) =
        ((MvPolynomial.aeval Y.x R / MvPolynomial.aeval Y.x S : E) : K) := by
      rw [hHomog R hR, hHomog S hS, IntermediateField.coe_div,
        mul_div_mul_left _ _ (pow_ne_zero _ hc0)]
    have := hcSpec (MvPolynomial.bind₁ q R) (MvPolynomial.bind₁ q S) (e * k)
      (hR.aeval q fun i => (hq i).1) (hS.aeval q fun i => (hq i).1) (by rwa [hPolynomialSpec]) (hw ▸ hmem)
    rw [hw, hPolynomialSpec, hPolynomialSpec] at this
    exact this
  refine ⟨hQZeroNe, fun a ha hmem => ?_, fun i hmem => ?_⟩
  · have ha' : a = MvPolynomial.aeval Y.x (P a) / MvPolynomial.aeval Y.x (D a) :=
      eq_div_of_mul_eq (hD0 a) (hPD a)
    rw [ha'] at hmem ⊢
    obtain ⟨h, -⟩ := key (N a) (P a) (D a) (hP a) (hD a) (hD0 a) (hDNe a ha) hmem
    exact h
  · have hxi : Y.x i = MvPolynomial.aeval Y.x (MvPolynomial.X (R := L) i) /
        MvPolynomial.aeval Y.x (MvPolynomial.X (R := L) 0) := by simp [Y.x_zero]
    rw [hxi] at hmem ⊢
    obtain ⟨h, hh⟩ := key 1 (MvPolynomial.X i) (MvPolynomial.X 0)
      (MvPolynomial.isHomogeneous_X _ _) (MvPolynomial.isHomogeneous_X _ _)
      (by simp [Y.x_zero]) (by simpa using hQZeroNe) hmem
    refine ⟨h, ?_⟩
    rw [hh]
    simp only [MvPolynomial.aeval_X]
    field_simp

end ArithmeticCore.PluriformRegularity
