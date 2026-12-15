import Mathlib.RingTheory.MvPolynomial.Homogeneous
import RationalAbc.Auxiliary.Basic

/-!
# Lifting a homogeneous form to Witt coordinates

Replacing Xᵥ by X_{f(v)} raised to e(v) multiplies the exponent by
e(v) and moves it to f(v). The map on exponents is additive, even
when several variables have the same image.

For the lift of a form, choose the zeroth coordinate in every slot.
Its normalized weight is p^(1 − depth), so raising it to the power
p^(depth − 1) restores weight one. A homogeneous form of degree δ
therefore lifts to a polynomial of exact weight δ.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Certificates

-- Project 11 · P.M21827 · lines 10–52
variable {σ τ : Type} {f : σ → τ} {e : σ → ℕ}

-- Add contributions at a common image coordinate.
variable (f e) in
def raiseIndex : (σ →₀ ℕ) →+ (τ →₀ ℕ) :=
  Finsupp.liftAddHom fun v => (Finsupp.singleAddHom (f v)).comp (AddMonoidHom.mulLeft (e v))

theorem raiseIndex_single (v : σ) (k : ℕ) :
    raiseIndex f e (Finsupp.single v k) = Finsupp.single (f v) (e v * k) := by
  simp [raiseIndex]

theorem raiseIndex_apply (hf : Function.Injective f) (a : σ →₀ ℕ) (v : σ) : raiseIndex f e a (f v) = e v * a v := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, ha, hb, mul_add]
  | single u k =>
    rw [raiseIndex_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : u = v
    · subst h; simp
    · simp [h, hf.ne h]

theorem raiseIndex_outside (a : σ →₀ ℕ) {w : τ} (hw : w ∉ Set.range f) : raiseIndex f e a w = 0 := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, Finsupp.add_apply, ha, hb]
  | single u k => rw [raiseIndex_single, Finsupp.single_apply, ite_eq_right fun h => hw ⟨u, h⟩]

theorem raiseIndex_injective (hf : Function.Injective f) (he : ∀ v, e v ≠ 0) :
    Function.Injective (raiseIndex f e) := by
  intro a b h
  ext v
  have := DFunLike.congr_fun h (f v)
  rw [raiseIndex_apply hf, raiseIndex_apply hf] at this
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (he v)) this

-- When f is injective, the divisibility conditions suffice to recover an exponent.
theorem exists_raiseIndex [Finite σ] (hf : Function.Injective f) {b : τ →₀ ℕ} (h0 : ∀ w ∉ Set.range f, b w = 0)
    (hd : ∀ v, e v ∣ b (f v)) : ∃ a, raiseIndex f e a = b := by
  choose a ha using hd
  refine ⟨Finsupp.equivFunOnFinite.symm a, Finsupp.ext fun w => ?_⟩
  by_cases hw : w ∈ Set.range f
  · obtain ⟨v, rfl⟩ := hw
    rw [raiseIndex_apply hf, ha]
    rfl
  · rw [raiseIndex_outside _ hw, h0 w hw]

-- Project 11 · P.M21827 · lines 54–86
-- The weight of each target variable must compensate for its exponent multiplier.
theorem weight_raiseIndex {w : σ → ℝ} {w' : τ → ℝ} (h : ∀ v, e v * w' (f v) = w v) (a : σ →₀ ℕ) :
    Finsupp.weight w' (raiseIndex f e a) = Finsupp.weight w a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single u k =>
    rw [raiseIndex_single, Finsupp.weight_single, Finsupp.weight_single, ← h u,
      nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul]
    ring

variable {K : Type} [CommRing K]

theorem map_monomial_one {A : Type} [CommRing A] [Algebra K A] {φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ A}
    (hφ : ∀ v, φ (X v) = X (f v) ^ e v) (a : σ →₀ ℕ) : φ (monomial a 1) = monomial (raiseIndex f e a) 1 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, ← mul_one (1 : K), ← mul_one (1 : A), ← monomial_mul_monomial, ← monomial_mul_monomial, map_mul,
      ha, hb]
  | single u k => rw [raiseIndex_single, ← X_pow_eq_monomial, ← X_pow_eq_monomial, map_pow, hφ, pow_mul]

theorem map_monomial {φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K}
    (hφ : ∀ v, φ (X v) = X (f v) ^ e v) (a : σ →₀ ℕ) (c : K) : φ (monomial a c) = monomial (raiseIndex f e a) c := by
  have h1 : (monomial a c : MvPolynomial σ K) = c • monomial a 1 := by rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h1, map_smul, map_monomial_one hφ, smul_monomial, smul_eq_mul, mul_one]

-- Cancellation can only shrink the image of the support.
theorem support_image {φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K}
    (hφ : ∀ v, φ (X v) = X (f v) ^ e v) {Q : MvPolynomial σ K} {b : τ →₀ ℕ} (hb : b ∈ (φ Q).support) :
    ∃ a ∈ Q.support, raiseIndex f e a = b := by
  classical
  rw [Q.as_sum, map_sum] at hb
  obtain ⟨a, ha, hab⟩ := Finset.mem_biUnion.1 (support_sum hb)
  rw [map_monomial hφ] at hab
  exact ⟨a, ha, (Finset.mem_singleton.1 (support_monomial_subset hab)).symm⟩

-- Project 11 · P.M21827 · lines 88–99
-- Choose one preimage per term and keep its coefficient.
theorem exists_preimage {φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K}
    (hφ : ∀ v, φ (X v) = X (f v) ^ e v) {R : MvPolynomial τ K} (hR : ∀ b ∈ R.support, ∃ a, raiseIndex f e a = b) :
    ∃ Q, φ Q = R ∧ ∀ a ∈ Q.support, raiseIndex f e a ∈ R.support := by
  classical
  choose! g hg using hR
  refine ⟨∑ b ∈ R.support, monomial (g b) (R.coeff b), ?_, fun a ha => ?_⟩
  · rw [map_sum]
    conv_rhs => rw [R.as_sum]
    exact Finset.sum_congr rfl fun b hb => by rw [map_monomial hφ, hg b hb]
  · obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.1 (support_sum ha)
    rw [Finset.mem_singleton.1 (support_monomial_subset hab), hg b hb]
    exact hb

section LiftForm
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

-- Project 11 · P.M08473 · lines 34–45
def headIndex (h0 : ∀ l, 1 ≤ dep l) (l : ι) : WittCoordIdx dep := ⟨(l, 0), h0 l⟩

theorem weight_lift (h0 : ∀ l, 1 ≤ dep l) (a : ι →₀ ℕ) :
    indexWeight p 1 (raiseIndex (headIndex h0) (fun l => p ^ (dep l - 1)) a) =
      (Finsupp.weight (1 : ι → ℕ) a : ℕ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine (weight_raiseIndex (w := 1) (fun l => ?_) a).trans ?_
  · have hd : (p : ℝ) ^ dep l = (p : ℝ) ^ (dep l - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel (h0 l)]
    simp only [Pi.one_apply, one_mul, coordWeight, headIndex, Nat.cast_pow]
    rw [hd, zero_add, pow_one]
    field_simp
  · simp [Finsupp.weight_apply, Finsupp.sum]

variable [Fintype ι] [DecidableEq ι]

-- Project 11 · P.M58801 · lines 17–18
variable (p K dep) in
def liftForm : MvPolynomial ι K →ₐ[K] WittCoordinatePolynomial K dep :=
  aeval fun l => (wittVariables p dep K l).coeff 0 ^ p ^ (dep l - 1)

-- Project 11 · P.M58801 · lines 34–38
omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem liftForm_X (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    liftForm p dep K (X l) = X (headIndex h0 l) ^ p ^ (dep l - 1) := by
  rw [liftForm, aeval_X, ← Coord.coeff_index (p := p) (headIndex h0 l)]
  rfl

-- Project 11 · P.M58801 · lines 56–61
theorem homogeneous_lift_exactWeight {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {dep : ι → ℕ} {K : Type} [Field K] (h0 : ∀ l, 1 ≤ dep l) {f : MvPolynomial ι K} {δ : ℕ}
    (hf : f.IsHomogeneous δ) :
    liftForm p dep K f ∈ exactWeight p dep K 1 δ := by
  refine mem_exactWeight_iff.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := support_image (liftForm_X h0) hb
  rw [weight_lift h0]
  exact congrArg Nat.cast (hf (mem_support_iff.1 ha))

end LiftForm

end RationalAbcReading.Certificates
