/- Reading edition
Computes tangent coordinates for coordinate ratios and normalized polynomial values and
identifies a coordinate realizing the local tangent size under maximizing choices.
-/

import P.Arithmetic.P.ProjectiveQuotientTangentLifting

noncomputable section

namespace ArithmeticCore.TangentBounds.ProjectiveTangentHeight

open MvPolynomial ArithmeticCore.V.Vojta

namespace Data2

variable {ι κ μ ν F : Type} [Field F] (D : Data2 ι κ μ ν F)

def pair2 (a b : ι) (ha : D.y a ≠ 0) (hb : D.y b ≠ 0) : D.T := ⟨.inl (a, b), by simp [numerator5, den, ha, hb]⟩

def tripleForm (j : κ) (k : μ) (b : ι) (hk : aeval D.y (D.p j k) ≠ 0) (hb : D.y b ≠ 0) : D.T :=
  ⟨.inr (.inl ((j, k), b)), by simp [numerator5, den, hk, hb]⟩

theorem x_pair (a b : ι) (ha : D.y a ≠ 0) (hb : D.y b ≠ 0) : D.x (D.pair2 a b ha hb) = D.y a / D.y b := by
  simp [x, pair2, numerator5, den]

theorem x_tripleForm (j : κ) (k : μ) (b : ι) (hk : aeval D.y (D.p j k) ≠ 0) (hb : D.y b ≠ 0) :
    D.x (D.tripleForm j k b hk hb) = aeval D.y (D.p j k) / D.y b ^ D.e j := by
  simp [x, tripleForm, numerator5, den]

section Fin

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
  (hom : ∀ c, (D.numerator5 c).IsHomogeneous (D.indexWeight c) ∧ (D.den c).IsHomogeneous (D.indexWeight c)) {g : ℕ}
  (V : D.T → F) (hV : TangentToBoundedRelations g D.x V) (hrel : ∀ l, Bounded2 g (D.rel l))
include hom hV hrel

theorem tangent_pair (a b : ι) (ha : D.y a ≠ 0) (hb : D.y b ≠ 0) :
    V (D.pair2 a b ha hb) = (D.v V a * D.y b - D.y a * D.v V b) / D.y b ^ 2 := by
  have h := D.tangent_coordinate_eq_quotient_derivative hom V hV hrel (D.pair2 a b ha hb)
  rw [show (D.pair2 a b ha hb).1 = .inl (a, b) from rfl, show D.numerator5 (.inl (a, b)) = X a from rfl,
    show D.den (.inl (a, b)) = X b from rfl, weight_target_X, weight_target_X, aeval_X, aeval_X] at h
  exact h

theorem log_tangent_tripleForm (j : κ) (k : μ) (b : ι) (hk : aeval D.y (D.p j k) ≠ 0) (hb : D.y b ≠ 0) :
    V (D.tripleForm j k b hk hb) / D.x (D.tripleForm j k b hk hb) =
      weightTarget D.y (D.v V) (D.p j k) / aeval D.y (D.p j k) - D.e j * D.v V b / D.y b := by
  have h := D.tangent_coordinate_eq_quotient_derivative hom V hV hrel (D.tripleForm j k b hk hb)
  rw [show (D.tripleForm j k b hk hb).1 = .inr (.inl ((j, k), b)) from rfl,
    show D.numerator5 (.inr (.inl ((j, k), b))) = D.p j k from rfl,
    show D.den (.inr (.inl ((j, k), b))) = X b ^ D.e j from rfl, map_pow, aeval_X] at h
  have hd := weightTarget_X_pow_mul_coord D.y (D.v V) b (D.e j)
  rw [eq_div_of_mul_eq hb hd] at h
  rw [D.x_tripleForm, h]
  field_simp

theorem filtration_base_eq_zero : D.filtration V D.b₀ = 0 := by
  have h := D.tangent_pair hom V hV hrel D.b₀ D.b₀ D.hb₀ D.hb₀
  rw [D.filtration_of_ne_zero V _ D.hb₀]
  have e : D.ratio_const_of_sq_eq D.b₀ D.hb₀ = D.pair2 D.b₀ D.b₀ D.hb₀ D.hb₀ := rfl
  rw [e, h]
  ring

theorem representativeOrZero (hNonzero : ∃ a, D.filtration V a ≠ 0) (hD : ∀ j, ∃ k, aeval D.y (D.p j k) ≠ 0) (w : AbsoluteValue F ℝ)
    (b : ι) (k : κ → μ) (hb : ∀ a, w (D.y a) ≤ w (D.y b))
    (hk : ∀ j k', w (aeval D.y (D.p j k')) ≤ w (aeval D.y (D.p j (k j)))) :
    ∃ l : D.T, 0 < w (V l / D.x l) ∧
      ((localLogDerivativeSize w D.y (D.v V) b (fun j => D.p j (k j)) D.e = w (V l / D.x l) * w (D.x l) ∧ w (D.x l) ≤ 1) ∨
        (∃ j, l.1 = .inr (.inl ((j, k j), b)) ∧
          localLogDerivativeSize w D.y (D.v V) b (fun j => D.p j (k j)) D.e = w (V l / D.x l))) := by
  have hyb : D.y b ≠ 0 := fun h => by
    have h1 := hb D.b₀
    rw [h, map_zero] at h1
    exact absurd (w.pos D.hb₀) (not_lt.mpr h1)
  haveI : Nonempty ι := ⟨b⟩
  set S1 : ι → F := fun a => (D.v V a * D.y b - D.y a * D.v V b) / D.y b ^ 2 with hS1
  set WeightedMaximum : κ → F := fun j => weightTarget D.y (D.v V) (D.p j (k j)) / aeval D.y (D.p j (k j)) - D.e j * D.v V b / D.y b
    with hS2
  have hsize : localLogDerivativeSize w D.y (D.v V) b (fun j => D.p j (k j)) D.e = max (⨆ a, w (S1 a)) (⨆ j, w (WeightedMaximum j)) := rfl
  have hNz2 : D.v V D.b₀ = 0 := by
    show D.y D.b₀ * D.filtration V D.b₀ = 0
    rw [D.filtration_base_eq_zero hom V hV hrel, mul_zero]
  have hzAux2 : ∀ a, D.y a = 0 → D.v V a = 0 := fun a h => by
    show D.y D.b₀ * D.filtration V a = 0
    rw [D.filtration_of_eq_zero V a h, mul_zero]
  obtain ⟨a₁, ha₁⟩ : ∃ a, S1 a ≠ 0 := by
    by_contra imported_bound_spec
    push_neg at imported_bound_spec
    obtain ⟨a, ha⟩ := hNonzero
    have key : ∀ a, D.v V a * D.y b - D.y a * D.v V b = 0 := fun a => by
      have h := imported_bound_spec a
      simp only [hS1] at h
      exact (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero 2 hyb)
    have hFirstCoord2 := key D.b₀
    have hvb : D.y D.b₀ * D.v V b = 0 := by linear_combination -hFirstCoord2 + D.y b * hNz2
    have hvBound4 : D.v V b = 0 := (mul_eq_zero.mp hvb).resolve_left D.hb₀
    have haAux7 := key a
    have hva : D.v V a * D.y b = 0 := by linear_combination haAux7 + D.y a * hvBound4
    have hvaAux : D.y D.b₀ * D.filtration V a = 0 := (mul_eq_zero.mp hva).resolve_right hyb
    exact ha ((mul_eq_zero.mp hvaAux).resolve_left D.hb₀)
  have hA : 0 < ⨆ a, w (S1 a) :=
    (w.pos ha₁).trans_le (le_ciSup (f := fun a => w (S1 a)) (Finite.bddAbove_range _) a₁)
  rcases le_total (⨆ j, w (WeightedMaximum j)) (⨆ a, w (S1 a)) with hle | hle
  · obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := fun a => w (S1 a))
    have hSBound3 : S1 a ≠ 0 := fun h => by
      simp only [h, map_zero] at ha
      exact absurd hA (not_lt.mpr ha.ge)
    have hya : D.y a ≠ 0 := fun h => hSBound3 (by simp only [hS1, h, hzAux2 a h]; ring)
    have hVl : V (D.pair2 a b hya hyb) = S1 a := D.tangent_pair hom V hV hrel a b hya hyb
    have hVx : V (D.pair2 a b hya hyb) = V (D.pair2 a b hya hyb) / D.x (D.pair2 a b hya hyb) *
        D.x (D.pair2 a b hya hyb) := (div_mul_cancel₀ _ (D.x_ne_zero _)).symm
    have hV0 : V (D.pair2 a b hya hyb) ≠ 0 := by rw [hVl]; exact hSBound3
    refine ⟨D.pair2 a b hya hyb, w.pos (div_ne_zero hV0 (D.x_ne_zero _)), Or.inl ⟨?_, ?_⟩⟩
    · rw [hsize, max_eq_left hle, ← ha, ← map_mul, ← hVx, hVl]
    · rw [D.x_pair, map_div₀]
      exact (div_le_one (w.pos hyb)).mpr (hb a)
  · rcases isEmpty_or_nonempty κ with hκ | hκ
    · rw [Real.iSup_of_isEmpty (fun j => w (WeightedMaximum j))] at hle
      exact absurd hA (not_lt.mpr hle)
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => w (WeightedMaximum j))
    have hpj : aeval D.y (D.p j (k j)) ≠ 0 := by
      obtain ⟨k₀, hk₀⟩ := hD j
      intro h
      have h1 := hk j k₀
      rw [h, map_zero] at h1
      exact absurd (w.pos hk₀) (not_lt.mpr h1)
    have hr : V (D.tripleForm j (k j) b hpj hyb) / D.x (D.tripleForm j (k j) b hpj hyb) = WeightedMaximum j :=
      D.log_tangent_tripleForm hom V hV hrel j (k j) b hpj hyb
    have hB : 0 < ⨆ j, w (WeightedMaximum j) := hA.trans_le hle
    refine ⟨D.tripleForm j (k j) b hpj hyb, ?_, Or.inr ⟨j, rfl, ?_⟩⟩
    · rw [hr, hj]
      exact hB
    · rw [hsize, max_eq_right hle, ← hj, hr]

end Fin

end Data2

end ArithmeticCore.TangentBounds.ProjectiveTangentHeight
