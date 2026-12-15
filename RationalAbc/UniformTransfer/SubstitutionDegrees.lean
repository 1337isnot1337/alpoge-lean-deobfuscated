import RationalAbc.Auxiliary.Divisibility
import RationalAbc.Membership.Weights
import RationalAbc.UniformTransfer.Descent

/-!
# Degrees after the substitution

The substitution multiplies each old variable by a truncated inverse
power series in the tail of the homogenizing variable, that is, its Witt
coordinates of positive level. Let p be prime and K a field. The image
has factor-coordinate weight zero (`substitution_aux_weight_zero`). Let
n > 0 and suppose P has unit weight at most d and weight at most e for the
rounded weights. Then its image has weight at most e + (n - 1) d for the
coordinate weights, and unit weight at most n d
(`substitution_degree_bound`). The substitution sends the lift of an
integer polynomial U to the lift of U in the old coordinates of the
extended system (`substitution_lift_map`).
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support RationalAbcReading.WeightedPoint
open RationalAbcReading.Membership

noncomputable section

namespace RationalAbcReading.UniformTransfer

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

-- Project 11 · P.M51915 · lines 12–25
private theorem indexWeight_mul_pow {σ : Type} (c : σ → ℕ) (a : WittMultiIndex (fun _ : σ => n)) :
    indexWeight p (fun l => (c l : ℝ)) a * (p : ℝ) ^ n =
      (Finsupp.weight (fun v : WittCoordIdx (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℝ) * p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [indexWeight]
  | add a b ha hb =>
    simp only [indexWeight, map_add, Nat.cast_add] at ha hb ⊢
    linear_combination ha + hb
  | single v k =>
    simp only [indexWeight, Finsupp.weight_single, coordWeight, nsmul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring

-- Project 11 · P.M51915 · lines 27–39
private theorem mem_weightAtMost_of_filtration {σ : Type} (c : σ → ℕ) {x : ℤ}
    {Q : WittCoordinatePolynomial K (fun _ : σ => n)}
    (h : Q ∈ (weightFiltration K fun v : WittCoordIdx (fun _ : σ => n) => ((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).F x) :
    Q ∈ weightAtMost p _ K (fun l => (c l : ℝ)) (x * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  have h1 := mem_weightFiltration.1 h a ha
  rw [weight_cast] at h1
  have h2 : ((Finsupp.weight (fun v : WittCoordIdx (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℕ) : ℝ)
      ≤ x := by
    exact_mod_cast h1
  rw [le_div_iff₀ (pow_pos hp n), indexWeight_mul_pow]
  exact mul_le_mul_of_nonneg_right h2 hp.le

-- Project 11 · P.M51915 · lines 41–44
private theorem weight_add_smul {σ : Type} (f g : σ → ℤ) (c : ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => f v + c * g v) a = Finsupp.weight f a + c * Finsupp.weight g a := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_add_distrib, Finset.mul_sum, mul_add,
    mul_left_comm]

-- Project 11 · P.M51915 · lines 46–51
private theorem weight_single_indicator {σ : Type} (w : σ) (a : σ →₀ ℕ) :
    Finsupp.weight (Finsupp.single w (1 : ℤ)) a = a w := by
  classical
  simp only [Finsupp.weight_apply, Finsupp.sum, Finsupp.single_apply, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finsupp.mem_support_iff]
  split_ifs with h <;> simp_all

variable {ι φ : Type} {s : ℕ}

-- Project 11 · P.M51915 · lines 55–57
private def auxIndicator : ExtendedVariables ι φ s → ℕ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0

-- Project 11 · P.M51915 · lines 59–66
private theorem degreeBound_intCast_coordinates (u : WittCoordIdx (fun _ : ExtendedVariables ι φ s => n) → ℤ) (m : ℕ) (c : ℤ) :
    DegreeBound (p := p) (weightFiltration K u) 0 m
      (c : WittVector p (WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n))) := fun j _ => by
  have e : (c : WittVector p (WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n))) =
      WittVector.map (Int.castRingHom _) (c : WittVector p ℤ) := (map_intCast _ c).symm
  rw [e, WittVector.map_coeff, zero_mul, eq_intCast,
    ← map_intCast (C : K →+* WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n))]
  exact constant_mem u _

-- Project 11 · P.M51915 · lines 68–76
omit [Fact p.Prime] in
private theorem degreeBound_variable (u : WittCoordIdx (fun _ : ExtendedVariables ι φ s => n) → ℤ) (γ : ℤ) (l : ι)
    (h : ∀ j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    DegreeBound (weightFiltration K u) γ m (wittVariables p (fun _ : ExtendedVariables ι φ s => n) K (Sum.inl l)) :=
  fun j _ => by
  simp only [wittVariables, WittVector.coeff_mk]
  split_ifs with hj
  · exact weightFiltration_mono u (h j hj) (variable_mem u _)
  · exact zero_mem _

-- Project 11 · P.M51915 · lines 78–85
omit [Fact p.Prime] in
private theorem degreeBound_homogenizer (u : WittCoordIdx (fun _ : ExtendedVariables ι φ s => n) → ℤ) (γ : ℤ)
    (h : ∀ j (hj : 0 < j ∧ j < n), u ⟨(homogenizingVariable, j), hj.2⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    DegreeBound (weightFiltration K u) γ m (homogenizingTail (ι := ι) (φ := φ) (s := s) p K n) := fun j _ => by
  simp only [homogenizingTail, WittVector.coeff_mk]
  split_ifs with hj
  · exact weightFiltration_mono u (h j hj) (variable_mem u _)
  · exact zero_mem _

-- Project 11 · P.M51915 · lines 87–95
private theorem degreeBound_inverseSeries (u : WittCoordIdx (fun _ : ExtendedVariables ι φ s => n) → ℤ) {γ : ℤ}
    (hγ : 0 ≤ γ) (m j : ℕ)
    (hν : DegreeBound (weightFiltration K u) γ j (homogenizingTail (ι := ι) (φ := φ) (s := s) p K n)) :
    DegreeBound (weightFiltration K u) (((n : ℤ) - 1) * γ) j
      (truncatedInversePower (ι := ι) (φ := φ) (s := s) p K n m) := by
  refine DegreeBound.sum fun i hi => ?_
  have hi' : (i : ℤ) ≤ (n : ℤ) - 1 := by have := Finset.mem_range.1 hi; omega
  exact (((degreeBound_intCast_coordinates u j _).mul (hν.pow i)).congr (zero_add _)).mono (weightFiltration_mono u)
    (mul_le_mul_of_nonneg_right hi' hγ)

-- Project 11 · P.M51915 · lines 97–103
private theorem degreeBound_scaled_variable
    (u : WittCoordIdx (fun _ : ExtendedVariables ι φ s => n) → ℤ) (baseWeight : ℤ) {γ : ℤ} (hγ : 0 ≤ γ) (l : ι) (m j : ℕ)
    (hx : DegreeBound (weightFiltration K u) baseWeight j (wittVariables p (fun _ : ExtendedVariables ι φ s => n) K (Sum.inl l)))
    (hν : DegreeBound (weightFiltration K u) γ j (homogenizingTail (ι := ι) (φ := φ) (s := s) p K n)) :
    (wittVariables p (fun _ : ExtendedVariables ι φ s => n) K (Sum.inl l) * truncatedInversePower p K n m).coeff j ∈
      (weightFiltration K u).F ((baseWeight + ((n : ℤ) - 1) * γ) * (p : ℤ) ^ j) :=
  (hx.mul (degreeBound_inverseSeries u hγ m j hν)) j le_rfl

-- Project 11 · P.M51915 · lines 105–117
private theorem substitution_monomial_mem (k : ℕ) (τ : ι → ℝ)
    (u : WittCoordIdx (fun _ : ExtendedVariables ι φ s => n) → ℤ) (G : WittCoordIdx (fun _ : ι => n) → ℤ)
    (hG : ∀ v : WittCoordIdx (fun _ : ι => n), (wittVariables p (fun _ : ExtendedVariables ι φ s => n) K (Sum.inl v.1.1) *
      truncatedInversePower p K n (roundedWeight n k τ v.1.1)).coeff v.1.2 ∈ (weightFiltration K u).F (G v))
    (a : WittMultiIndex (fun _ : ι => n)) (c : K) :
    extendedSubstitution (s := s) (φ := φ) p K n k τ (monomial a c) ∈
      (weightFiltration K u).F (Finsupp.weight G a) := by
  have hC : ∀ c : K, algebraMap K (WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n)) c ∈
      (weightFiltration K u).F 0 := fun c => by
    rw [MvPolynomial.algebraMap_eq]
    exact constant_mem u c
  exact aeval_of_le_weight (weightFiltration K u) (weightFiltration_mono u) hC G _ _ _ (fun v _ => hG v)
    fun b hb => le_of_eq (by rw [Finset.mem_singleton.1 (support_monomial_subset hb)])

-- Project 11 · P.M51915 · lines 119–132
private theorem substitution_mem_zero_filtration (k : ℕ) (τ : ι → ℝ)
    (u : WittCoordIdx (fun _ : ExtendedVariables ι φ s => n) → ℤ)
    (hx : ∀ l j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ 0)
    (hν : ∀ j (hj : 0 < j ∧ j < n), u ⟨(homogenizingVariable, j), hj.2⟩ ≤ 0) (P : WittCoordinatePolynomial K (fun _ : ι => n)) :
    extendedSubstitution (s := s) (φ := φ) p K n k τ P ∈ (weightFiltration K u).F 0 := by
  rw [P.as_sum, map_sum]
  refine sum_mem fun a _ => ?_
  have h := substitution_monomial_mem (p := p) (K := K) k τ u (fun _ => 0) (fun v =>
    weightFiltration_mono u (le_of_eq (by simp))
      (degreeBound_scaled_variable u 0 le_rfl v.1.1 _ v.1.2
        (degreeBound_variable u 0 v.1.1 (fun j hj => (hx _ j hj).trans (by simp)) _)
        (degreeBound_homogenizer u 0 (fun j hj => (hν j hj).trans (by simp)) _))) a (P.coeff a)
  rwa [show Finsupp.weight (fun _ : WittCoordIdx (fun _ : ι => n) => (0 : ℤ)) a = 0 by
    simp [Finsupp.weight_apply]] at h

-- Project 11 · P.M51915 · lines 134–161
private theorem substitution_monomial_weight (k : ℕ) (τ : ι → ℝ) (extendedDegrees : ExtendedVariables ι φ s → ℕ)
    (c : ι → ℕ) (g : ℕ) (hc : ∀ l, extendedDegrees (Sum.inl l) ≤ c l) (hg : extendedDegrees homogenizingVariable ≤ g)
    (a : WittMultiIndex (fun _ : ι => n)) (c₀ : K) :
    extendedSubstitution (s := s) (φ := φ) p K n k τ (monomial a c₀) ∈ weightAtMost p _ K (fun l => (extendedDegrees l : ℝ))
      (indexWeight p (fun l => (c l : ℝ)) a + ((n : ℝ) - 1) * indexWeight p (fun _ => (g : ℝ)) a) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  set u : WittCoordIdx (fun _ : ExtendedVariables ι φ s => n) → ℤ := fun v => ((extendedDegrees v.1.1 * p ^ v.1.2 : ℕ) : ℤ)
    with hu
  have hG : ∀ v : WittCoordIdx (fun _ : ι => n),
      (wittVariables p (fun _ : ExtendedVariables ι φ s => n) K (Sum.inl v.1.1) *
        truncatedInversePower p K n (roundedWeight n k τ v.1.1)).coeff v.1.2 ∈ (weightFiltration K u).F
        (((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ) + ((n : ℤ) - 1) * ((g * p ^ v.1.2 : ℕ) : ℤ)) := fun v =>
    weightFiltration_mono u (le_of_eq (by push_cast; ring))
      (degreeBound_scaled_variable u (c v.1.1) (Nat.cast_nonneg g) v.1.1 _ v.1.2
        (degreeBound_variable u _ v.1.1 (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc v.1.1) (by positivity)) _)
        (degreeBound_homogenizer u _ (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg) (by positivity)) _))
  have h := mem_weightAtMost_of_filtration extendedDegrees (substitution_monomial_mem k τ u _ hG a c₀)
  rw [weight_add_smul, weight_cast, weight_cast] at h
  refine mem_weightAtMost_iff.2 fun b hb => (mem_weightAtMost_iff.1 h b hb).trans (le_of_eq ?_)
  have hCAux := indexWeight_mul_pow (p := p) c a
  have hConstGAux := indexWeight_mul_pow (p := p) (fun _ : ι => g) a
  rw [div_eq_iff (pow_pos hp n).ne']
  push_cast
  linear_combination -hCAux - ((n : ℝ) - 1) * hConstGAux

-- Project 11 · P.M51915 · lines 163–169
private theorem inverseSeries_coeff_zero (hn : 0 < n) (m : ℕ) :
    (truncatedInversePower (ι := ι) (φ := φ) (s := s) p K n m).coeff 0 = 1 := by
  have hν : WittVector.constantCoeff (homogenizingTail (ι := ι) (φ := φ) (s := s) p K n) = 0 := by
    simp [homogenizingTail]
  obtain ⟨m', rfl⟩ : ∃ m', n = m' + 1 := ⟨n - 1, by omega⟩
  rw [← WittVector.constantCoeff_apply, truncatedInversePower, map_sum, Finset.sum_range_succ']
  simp [-WittVector.constantCoeff_apply, hν]

-- Project 11 · P.M51915 · lines 171–188
private theorem substitution_comp_lift (k : ℕ) (τ : ι → ℝ) :
    (extendedSubstitution (s := s) (φ := φ) p K n k τ).comp (liftForm p (fun _ : ι => n) K) =
      (liftForm p (fun _ : ExtendedVariables ι φ s => n) K).comp (rename Sum.inl) := by
  refine MvPolynomial.algHom_ext fun l => ?_
  have e : extendedSubstitution (s := s) (φ := φ) p K n k τ ((wittVariables p (fun _ : ι => n) K l).coeff 0) =
      (wittVariables p (fun _ : ExtendedVariables ι φ s => n) K (Sum.inl l)).coeff 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : ∀ (σ : Type) (l : σ), (wittVariables p (fun _ : σ => 0) K l).coeff 0 = 0 := by
        simp [wittVariables]
      rw [h0, h0, map_zero]
    · calc extendedSubstitution (s := s) (φ := φ) p K n k τ ((wittVariables p (fun _ : ι => n) K l).coeff 0)
          _ = extendedSubstitution (s := s) (φ := φ) p K n k τ (X ⟨(l, 0), hn⟩) := by
            rw [show (wittVariables p (fun _ : ι => n) K l).coeff 0 = X ⟨(l, 0), hn⟩ by simp [wittVariables, hn]]
          _ = (wittVariables p (fun _ : ExtendedVariables ι φ s => n) K (Sum.inl l) *
              truncatedInversePower p K n (roundedWeight n k τ l)).coeff 0 := by
            exact aeval_X _ _
          _ = _ := by rw [WittVector.mul_coeff_zero, inverseSeries_coeff_zero hn, mul_one]
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, liftForm, liftForm, aeval_X, aeval_X, map_pow, e]

end

section
variable {ι φ : Type} {s : ℕ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} (k : ℕ)
  (τ : ι → ℝ)

-- Project 11 · P.M51915 · lines 196–209
-- The inverse series sees only the positive levels of the homogenizing
-- variable. Test the head alone. Its exponent is nonnegative and at most zero.
theorem substitution_omits_homogenizing_head (hn : 0 < n) (P : WittCoordinatePolynomial K (fun _ : ι => n)) :
    extendedSubstitution (s := s) (φ := φ) p K n k τ P ∈
      restrictSupport K {a | a (homogenizingCoordinate n hn) = 0} := by
  have h := substitution_mem_zero_filtration (s := s) (φ := φ) (p := p) (K := K) k τ
    (Finsupp.single (homogenizingCoordinate n hn) 1)
    (fun l j hj => (Finsupp.single_apply_eq_zero.2 fun h =>
      absurd (congrArg (fun v : WittCoordIdx (fun _ : ExtendedVariables ι φ s => n) => v.1.1) h) Sum.inl_ne_inr).le)
    (fun j hj => (Finsupp.single_apply_eq_zero.2 fun h =>
      absurd (congrArg (fun v : WittCoordIdx (fun _ : ExtendedVariables ι φ s => n) => v.1.2) h) hj.1.ne').le) P
  refine (mem_restrictSupport_iff K).2 fun b hb => ?_
  have h1 := mem_weightFiltration.1 h b hb
  rw [weight_single_indicator] at h1
  change b (homogenizingCoordinate n hn) = 0
  omega

-- Project 11 · P.M51915 · lines 211–219
theorem substitution_aux_weight_zero (P : WittCoordinatePolynomial K (fun _ : ι => n)) :
    extendedSubstitution (s := s) (φ := φ) p K n k τ P ∈ weightAtMost p _ K factorCoordinateWeight 0 := by
  have h := mem_weightAtMost_of_filtration (p := p) auxIndicator
    (substitution_mem_zero_filtration (s := s) (φ := φ) (p := p) (K := K) k τ _
      (fun l j hj => by simp [auxIndicator])
      (fun j hj => by simp [auxIndicator, homogenizingVariable]) P)
  have hω : ∀ l, factorCoordinateWeight (ι := ι) (φ := φ) (s := s) l ≤ (auxIndicator l : ℝ) := by
    rintro (l | _ | _) <;> simp [factorCoordinateWeight, auxIndicator]
  exact mem_weightAtMost_iff.2 fun b hb => (indexWeight_mono hω b).trans ((mem_weightAtMost_iff.1 h b hb).trans (by simp))

-- Project 11 · P.M51915 · lines 221–244
theorem substitution_degree_bound {P : WittCoordinatePolynomial K (fun _ : ι => n)} {d e : ℝ} (hn : 0 < n)
    (hd : P ∈ weightAtMost p _ K 1 d) (he : P ∈ weightAtMost p _ K (fun l => (roundedWeight n k τ l : ℝ)) e) :
    extendedSubstitution (s := s) (φ := φ) p K n k τ P ∈ weightAtMost p _ K (coordinateWeights n k τ) (e + (n - 1) * d) ∧
      extendedSubstitution (s := s) (φ := φ) p K n k τ P ∈ weightAtMost p _ K 1 (n * d) := by
  rw [P.as_sum, map_sum]
  constructor
  · refine sum_mem fun a ha => ?_
    have h := substitution_monomial_weight (s := s) (φ := φ) (p := p) (K := K) k τ
      (coordinateDegrees n k τ) (roundedWeight n k τ) 1 (fun l => le_rfl)
      (by simp [coordinateDegrees, homogenizingVariable]) a (P.coeff a)
    rw [Nat.cast_one] at h
    have hn1 : (0 : ℝ) ≤ n - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hn)
    have hω : ∀ l, coordinateWeights (ι := ι) (φ := φ) (s := s) n k τ l ≤
        (coordinateDegrees n k τ l : ℝ) := by
      rintro (l | _ | _) <;> simp [coordinateWeights, coordinateDegrees]
    refine mem_weightAtMost_iff.2 fun b hb => (indexWeight_mono hω b).trans ((mem_weightAtMost_iff.1 h b hb).trans ?_)
    exact add_le_add (mem_weightAtMost_iff.1 he a ha) (mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 hd a ha) hn1)
  · refine sum_mem fun a ha => ?_
    have h := substitution_monomial_weight (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun _ => 1) (fun _ => 1) 1 (fun l => le_rfl) le_rfl a (P.coeff a)
    rw [Nat.cast_one] at h
    refine mem_weightAtMost_iff.2 fun b hb => (mem_weightAtMost_iff.1 h b hb).trans ?_
    calc indexWeight p 1 a + ((n : ℝ) - 1) * indexWeight p 1 a = n * indexWeight p 1 a := by ring
      _ ≤ n * d := mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 hd a ha) n.cast_nonneg

-- Project 11 · P.M51915 · lines 246–251
theorem substitution_lift_map (U : MvPolynomial ι ℤ) :
    extendedSubstitution (s := s) (φ := φ) p K n k τ (liftForm p _ K (MvPolynomial.map (Int.castRingHom K) U)) =
      liftForm p _ K (MvPolynomial.map (Int.castRingHom K)
        (rename (Sum.inl : ι → ExtendedVariables ι φ s) U)) := by
  rw [map_rename]
  exact AlgHom.congr_fun (substitution_comp_lift k τ) _

end

end RationalAbcReading.UniformTransfer
