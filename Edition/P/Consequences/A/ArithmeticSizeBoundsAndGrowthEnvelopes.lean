/- Reading edition
Defines arithmetic size bounds and normalized prime sums, proves rational height
arithmetic estimates and converts polynomial height and radical bounds into uniform growth
bounds.
-/

module
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Consequences.U.UniformPolynomialRadicalPredicates
public import P.Consequences.H.HeightInvarianceAndRootBound
public import P.Consequences.H.HeightBoundsAndRationalDistanceReductions

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open NumberField IsDedekindDomain Module Polynomial StatementData ArithmeticCore.V.Vojta

def RatHeightBound (g : ℕ) (q : ℚ) : Prop := q.num.natAbs ≤ g ∧ q.den ≤ g

def IntPolynomialBound (g : ℕ) (f : ℤ[X]) : Prop := f.natDegree ≤ g ∧ ∀ i, |f.coeff i| ≤ (g : ℤ)

def NumberFieldBound (g : ℕ) (F : Type) [Field F] [NumberField F] : Prop :=
  finrank ℚ F ≤ g ∧ (discr F).natAbs ≤ g

def BoundedRationalDistance {α : Type} [PseudoMetricSpace α] (g : ℕ) (p q : α) : Prop :=
  ∃ t : ℚ, RatHeightBound g t ∧ dist p q = t

section Field

variable {F : Type} [Field F] [NumberField F]

def PolynomialHeightBound (g : ℕ) (P : F[X]) : Prop := P.natDegree ≤ g ∧ ∀ k, ht (P.coeff k) ≤ g

def BivariatePolynomialBound (g : ℕ) (P : MvPolynomial (Fin 2) F) : Prop :=
  P.totalDegree ≤ g ∧ ∀ m, ht (P.coeff m) ≤ g

def polynomialPrimeSum (P : F[X]) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F x ∨ v.valuation F (P.eval x) < 1),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def rootSetPrimeSum (R : Finset F) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
      (_ : 1 < v.valuation F x ∨ ∃ ρ ∈ R, v.valuation F (x - ρ) < 1),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

theorem PolynomialHeightBound.mono {g g' : ℕ} {P : F[X]} (h : PolynomialHeightBound g P) (hg : g ≤ g') :
    PolynomialHeightBound g' P :=
  ⟨h.1.trans hg, fun k => (h.2 k).trans (by exact_mod_cast hg)⟩

theorem BivariatePolynomialBound.mono {g g' : ℕ} {P : MvPolynomial (Fin 2) F} (h : BivariatePolynomialBound g P)
    (hg : g ≤ g') : BivariatePolynomialBound g' P :=
  ⟨h.1.trans hg, fun k => (h.2 k).trans (by exact_mod_cast hg)⟩

theorem NumberFieldBound.mono {g g' : ℕ} (h : NumberFieldBound g F) (hg : g ≤ g') : NumberFieldBound g' F :=
  ⟨h.1.trans hg, h.2.trans hg⟩

end Field

theorem IntPolynomialBound.mono {g g' : ℕ} {f : ℤ[X]} (h : IntPolynomialBound g f) (hg : g ≤ g') :
    IntPolynomialBound g' f :=
  ⟨h.1.trans hg, fun k => (h.2 k).trans (by exact_mod_cast hg)⟩

namespace RatHeightBound

variable {g g' : ℕ} {a b : ℚ}

theorem mono (h : RatHeightBound g a) (hg : g ≤ g') : RatHeightBound g' a := ⟨h.1.trans hg, h.2.trans hg⟩

theorem iff_mul_height_le : RatHeightBound g a ↔ Height.mulHeight₁ a ≤ g := by
  rw [Rat.mulHeight₁_eq_max, Nat.cast_le, max_le_iff, RatHeightBound]

theorem one_le_bound (h : RatHeightBound g a) : 1 ≤ g := a.den_pos.trans_le h.2

theorem mul (ha : RatHeightBound g a) (hb : RatHeightBound g' b) : RatHeightBound (g * g') (a * b) := by
  rw [iff_mul_height_le] at *
  refine (Height.mulHeight₁_mul_le a b).trans ?_
  push_cast
  exact mul_le_mul ha hb (Height.mulHeight₁_nonneg b) (Nat.cast_nonneg _)

theorem add (ha : RatHeightBound g a) (hb : RatHeightBound g' b) : RatHeightBound (2 * g * g') (a + b) := by
  rw [iff_mul_height_le] at *
  refine (Height.mulHeight₁_add_le a b).trans ?_
  rw [NumberField.totalWeight_eq_finrank, finrank_self, pow_one]
  push_cast
  gcongr

theorem neg2 (ha : RatHeightBound g a) : RatHeightBound g (-a) := by
  rwa [iff_mul_height_le, Height.mulHeight₁_neg, ← iff_mul_height_le]

theorem sub2 (ha : RatHeightBound g a) (hb : RatHeightBound g' b) : RatHeightBound (2 * g * g') (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg2

theorem inv2 (ha : RatHeightBound g a) : RatHeightBound g a⁻¹ := by
  rwa [iff_mul_height_le, Height.mulHeight₁_inv, ← iff_mul_height_le]

theorem div3 (ha : RatHeightBound g a) (hb : RatHeightBound g' b) : RatHeightBound (g * g') (a / b) := by
  rw [div_eq_mul_inv]
  exact ha.mul hb.inv2

theorem pow (ha : RatHeightBound g a) (k : ℕ) : RatHeightBound (g ^ k) (a ^ k) := by
  rw [iff_mul_height_le] at *
  rw [Height.mulHeight₁_pow]
  push_cast
  exact pow_le_pow_left₀ (Height.mulHeight₁_nonneg a) ha k

theorem of_sq (ha : RatHeightBound g (a ^ 2)) : RatHeightBound g a := by
  rw [iff_mul_height_le] at *
  rw [Height.mulHeight₁_pow] at ha
  nlinarith [Height.one_le_mulHeight₁ a]

theorem natCast (n : ℕ) : RatHeightBound (n + 1) (n : ℚ) := by
  simp [RatHeightBound]

end RatHeightBound

theorem BoundedRationalDistance.mono {α : Type} [PseudoMetricSpace α] {g g' : ℕ} {p q : α}
    (h : BoundedRationalDistance g p q) (hg : g ≤ g') : BoundedRationalDistance g' p q :=
  h.imp fun _ ht => ⟨ht.1.mono hg, ht.2⟩

theorem BoundedRationalDistance.symm {α : Type} [PseudoMetricSpace α] {g : ℕ} {p q : α}
    (h : BoundedRationalDistance g p q) : BoundedRationalDistance g q p :=
  h.imp fun _ ht => ⟨ht.1, by rw [dist_comm, ht.2]⟩

def uniformParameterBound (A : ℕ → ℕ → ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  (b + 2) ^ (b + 2) + (b + 1) * ∑ e ∈ Finset.range (b + 1), ∑ H ∈ Finset.range (b + 1),
    ∑ d ∈ Finset.range (b + 1), ∑ n ∈ Finset.range (b + 1), A e H d n

def growthIterate (G : ℕ → ℕ) (k : ℕ) : ℕ → ℕ := G^[99 ^ k]

theorem envelope_is_growth_function (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Good (uniformParameterBound A) := by
  refine ⟨fun b b' h => ?_, fun b => Nat.le_add_right _ _⟩
  have hr : Finset.range (b + 1) ⊆ Finset.range (b' + 1) := Finset.range_mono (by omega)
  have key {u u' : ℕ → ℕ} (hu : ∀ i, u i ≤ u' i) :
      ∑ i ∈ Finset.range (b + 1), u i ≤ ∑ i ∈ Finset.range (b' + 1), u' i :=
    (Finset.sum_le_sum fun i _ => hu i).trans (Finset.sum_le_sum_of_subset hr)
  refine Nat.add_le_add ?_ (Nat.mul_le_mul (by omega)
    (key fun _ => key fun _ => key fun _ => key fun _ => le_rfl))
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem scaled_entry_le_envelope (A : ℕ → ℕ → ℕ → ℕ → ℕ) {b e H d n : ℕ} (he : e ≤ b) (hH : H ≤ b)
    (hd : d ≤ b) (hn : n ≤ b) : (b + 1) * A e H d n ≤ uniformParameterBound A b := by
  have key (u : ℕ → ℕ) {i : ℕ} (hi : i ≤ b) : u i ≤ ∑ j ∈ Finset.range (b + 1), u j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  refine le_trans (Nat.mul_le_mul_left _ ?_) (Nat.le_add_left _ _)
  exact ((key (A e H d) hn).trans (key (fun d => ∑ n ∈ _, A e H d n) hd)).trans
    ((key (fun H => ∑ d ∈ _, ∑ n ∈ _, A e H d n) hH).trans
      (key (fun e => ∑ H ∈ _, ∑ d ∈ _, ∑ n ∈ _, A e H d n) he))

theorem le_uniform_parameter_bound (A : ℕ → ℕ → ℕ → ℕ → ℕ) {b e H d n : ℕ} (he : e ≤ b) (hH : H ≤ b)
    (hd : d ≤ b) (hn : n ≤ b) : A e H d n ≤ uniformParameterBound A b :=
  le_trans (Nat.le_mul_of_pos_left _ b.succ_pos) (scaled_entry_le_envelope A he hH hd hn)

def UniformDiscriminantPolynomialBound (G : ℕ → ℕ) : Prop :=
  ∀ (g d : ℕ) (f : ℤ[X]), d ≤ g → IntPolynomialBound g f → (f.map (Int.castRingHom ℚ)).Separable →
    PolynomialHeightBoundInDegree (f.map (Int.castRingHom ℚ)) d (1 / ((g : ℝ) + 1)) fun L => L / d + (G g : ℝ)

def UniformFixedFieldGapBound (F : Type) [Field F] [NumberField F] (G : ℕ → ℕ) (g₀ : ℕ) : Prop :=
  ∀ (g : ℕ) (f : ℤ[X]), g₀ ≤ g → IntPolynomialBound g f → (f.map (Int.castRingHom ℚ)).Separable →
    PolynomialHeightBound2 F (f.map (Int.castRingHom ℚ)) (1 / ((g : ℝ) + 1)) (G g)

def UniformHomogeneousRadicalBound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (f : ℤ[X]), IntPolynomialBound g f → (f.map (Int.castRingHom ℚ)).Separable →
    ∀ a b : ℤ, IsCoprime a b → b * homogenizedEval2 f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((g : ℝ) + 1)) ≤
        (G g : ℝ) * (abcRadical (b * homogenizedEval2 f a b).natAbs : ℝ)

variable {G : ℕ → ℕ}

theorem uniform_bound_of_normalized_discr {C : ℕ → ℕ → ℕ → ℕ → ℕ} (h : NormalizedDiscriminantPolyBound C)
    (hG : ∀ b, uniformParameterBound C b ≤ G b) : UniformDiscriminantPolynomialBound G := by
  intro g d f hd hf hs F _ _ hF x hx
  have := (le_uniform_parameter_bound C hf.1 le_rfl hd le_rfl).trans (hG g)
  have h' : (C f.natDegree g d g : ℝ) ≤ G g := by exact_mod_cast this
  have h₁ := h f hs g d g hf.2 F hF x hx
  dsimp only at h₁ ⊢
  linarith

theorem uniform_gap_of_fixed_field_bound {F : Type} [Field F] [NumberField F] {C : ℕ → ℕ → ℕ → ℕ}
    (h : FixedFieldPolynomialHeightBound F C) (hG : ∀ b, uniformParameterBound (fun e H _ n => C e H n) b ≤ G b) (g₀ : ℕ) :
    UniformFixedFieldGapBound F G g₀ := by
  intro g f _ hf hs x hx
  have := (le_uniform_parameter_bound (fun e H _ n => C e H n) hf.1 le_rfl le_rfl le_rfl).trans (hG g)
  have h' : (C f.natDegree g g : ℝ) ≤ G g := by exact_mod_cast this
  linarith [h f hs g g hf.2 x hx]

theorem uniform_gap_of_linear_discr_bound {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : LinearDiscriminantPolynomialBound A)
    (hG : ∀ b, uniformParameterBound A b ≤ G b) {F : Type} [Field F] [NumberField F] {g₀ : ℕ}
    (hF : NumberFieldBound g₀ F) : UniformFixedFieldGapBound F G g₀ := by
  intro g f hg hf hs x hx
  have := (scaled_entry_le_envelope A hf.1 le_rfl (hF.1.trans hg) le_rfl).trans (hG g)
  have h' : ((g : ℝ) + 1) * A f.natDegree g (finrank ℚ F) g ≤ G g := by exact_mod_cast this
  have hD : |(discr F : ℝ)| ≤ g := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hF.2.trans hg
  have hL : Real.log |(discr F : ℝ)| ≤ g := (Real.log_le_self (abs_nonneg _)).trans hD
  have h₁ := h f hs g _ g hf.2 F rfl x hx
  dsimp only at h₁
  nlinarith [Nat.cast_nonneg (α := ℝ) (A f.natDegree g (finrank ℚ F) g)]

theorem uniform_radical_of_homogeneous_bound {K : ℕ → ℕ → ℕ → ℕ} (h : HomogeneousRadicalWithDenominator K)
    (hG : ∀ g e, e ≤ g → K e g g ≤ G g) : UniformHomogeneousRadicalBound G := by
  intro g f hf hs a b hab hNonzero
  refine (h f hs g g hf.2 a b hab hNonzero).trans ?_
  gcongr
  exact hG g _ hf.1

end ArithmeticResults.HomogeneousMap
