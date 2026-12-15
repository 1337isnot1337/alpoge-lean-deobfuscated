import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Data.Int.GCD
import RationalAbc.Auxiliary.Frames

/-!
# Two ways to read the order of vanishing

Project 11, P.M84377. The support hypothesis bounds the signed weight
degree₀ − (e + 1) times the exponent of the first head. We want a power
of the head variable U₀ to divide Q(Uᵉ V, A).

Lift a monomial by adding the weighted tail degrees of U and V to their
respective head exponents. No two terms then collide. A second signed
weight, the tail degree of U minus the new exponent of U₀, reads off
exactly the negative of the original U₀ exponent. For example, the lift
sends U₀² U₁³ to U₀^(2+3p) U₁³, of weight 3p − (2 + 3p) = −2.

For e prime to p, choose f with ef ≡ 1 modulo pᵐ. The lifted evaluation
can now be factored through the substitution from the support hypothesis.
This transfers the weight bound and gives the required factor U₀^g.
-/

open MvPolynomial
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Auxiliary

namespace UnitPower
variable {p : ℕ} [Fact p.Prime]

-- Project 11 · Q.M43683 · lines 16–27
theorem pow_coeff_zero {S : Type*} [CommRing S] (a : WittVector p S) (r : ℕ) :
    (a ^ r).coeff 0 = a.coeff 0 ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

-- A Witt vector with head 1 has pᵐ-th power 1 after truncation at length m + 1.
theorem truncate_pow_mod {S : Type*} [CommRing S] [CharP S p] {m : ℕ} {v : WittVector p S}
    (hUnit : v.coeff 0 = 1) (a : ℕ) :
    WittVector.truncate (m + 1) (v ^ a) = WittVector.truncate (m + 1) (v ^ (a % p ^ m)) := by
  conv_lhs => rw [← Nat.mod_add_div a (p ^ m)]
  rw [pow_add, pow_mul, map_mul, map_pow (WittVector.truncate (m + 1)) (v ^ p ^ m),
    truncate_unit_pow hUnit, one_pow, mul_one]

end UnitPower

section Evaluation
variable {σ R : Type*} [CommRing R]

-- Project 11 · Q.M18194 · lines 317–323
theorem aeval_of_le_weight {S : Type*} [CommRing S] [Algebra R S] (Φ : Filtration S) (hm : Monotone Φ.F)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (x : ℤ) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (hP : ∀ a ∈ P.support, Finsupp.weight u a ≤ x) :
    aeval g P ∈ Φ.F x := by
  rw [aeval_def, eval₂_eq]
  refine sum_mem fun a ha => ?_
  exact hm (hP a ha) (Monomial.Filtration.term Φ hR u g P hg a ha)

end Evaluation

namespace Reindex
variable {K : Type} [CommRing K]

-- Project 11 · P.M81211 · lines 90–94
theorem pow_dvd_of_support {σ : Type} {A : MvPolynomial σ K} {v : σ} {k : ℕ} (hA : ∀ a ∈ A.support, k ≤ a v) :
    X v ^ k ∣ A := by
  rw [A.as_sum, X_pow_eq_monomial]
  refine Finset.dvd_sum fun a ha => monomial_dvd_monomial.2 ⟨Or.inr ?_, one_dvd _⟩
  exact Finsupp.single_le_iff.2 (hA a ha)

end Reindex

-- Project 11 · P.M84377 · lines 9–47
namespace Lift

section Lift
variable (p m : ℕ)

def thirdHead : WittCoordIdx (constantDepth 3 (m + 1)) := ⟨(2, 0), Nat.succ_pos m⟩

-- Only positive levels contribute. Altering a head exponent leaves both tail weights unchanged.
def tailWeight (l : Fin 3) (v : WittCoordIdx (constantDepth 3 (m + 1))) : ℕ :=
  if v.1.1 = l ∧ v.1.2 ≠ 0 then p ^ v.1.2 else 0

def lift : WittMultiIndex (constantDepth 3 (m + 1)) →+ WittMultiIndex (constantDepth 3 (m + 1)) :=
  AddMonoidHom.id _ + (Finsupp.singleAddHom (vanishingCoord m)).comp (Finsupp.weight (tailWeight p m 1)) +
    (Finsupp.singleAddHom (thirdHead m)).comp (Finsupp.weight (tailWeight p m 2))

theorem lift_apply (a : WittMultiIndex (constantDepth 3 (m + 1))) :
    lift p m a = a + Finsupp.single (vanishingCoord m) (Finsupp.weight (tailWeight p m 1) a) +
      Finsupp.single (thirdHead m) (Finsupp.weight (tailWeight p m 2) a) := rfl

theorem tailWeight_vanishingCoord (l : Fin 3) : tailWeight p m l (vanishingCoord m) = 0 := by
  simp [tailWeight, vanishingCoord]

theorem tailWeight_thirdHead (l : Fin 3) : tailWeight p m l (thirdHead m) = 0 := by
  simp [tailWeight, thirdHead]

theorem heads_ne : vanishingCoord m ≠ thirdHead m := by
  intro h
  have := congrArg (fun v : WittCoordIdx (constantDepth 3 (m + 1)) => v.1.1) h
  simp [vanishingCoord, thirdHead] at this

theorem tailWeight_lift (l : Fin 3) (a : WittMultiIndex (constantDepth 3 (m + 1))) :
    Finsupp.weight (tailWeight p m l) (lift p m a) = Finsupp.weight (tailWeight p m l) a := by
  simp [lift_apply, Finsupp.weight_single, tailWeight_vanishingCoord, tailWeight_thirdHead]

-- Recover the old exponents by subtracting precisely the two recorded weights.
theorem lift_injective : Function.Injective (lift p m) := by
  refine Function.LeftInverse.injective (g := fun b => b -
    Finsupp.single (thirdHead m) (Finsupp.weight (tailWeight p m 2) b) -
      Finsupp.single (vanishingCoord m) (Finsupp.weight (tailWeight p m 1) b)) ?_
  intro a
  simp only [tailWeight_lift]
  rw [lift_apply, add_tsub_cancel_right, add_tsub_cancel_right]

-- Project 11 · P.M84377 · lines 49–75
variable (K : Type) [Field K]

def liftPolynomial : WittCoordinatePolynomial K (constantDepth 3 (m + 1)) →ₐ[K]
    WittCoordinatePolynomial K (constantDepth 3 (m + 1)) :=
  AddMonoidAlgebra.mapDomainAlgHom K K (lift p m)

theorem liftPolynomial_monomial (a : WittMultiIndex (constantDepth 3 (m + 1))) (c : K) :
    liftPolynomial p m K (monomial a c) = monomial (lift p m a) c :=
  AddMonoidAlgebra.mapDomain_single

-- Injectivity prevents cancellation at a lifted monomial.
theorem coeff_liftPolynomial (F : WittCoordinatePolynomial K (constantDepth 3 (m + 1)))
    (a : WittMultiIndex (constantDepth 3 (m + 1))) :
    (liftPolynomial p m K F).coeff (lift p m a) = F.coeff a := by
  induction F using MvPolynomial.induction_on' with
  | monomial b r =>
    rw [liftPolynomial_monomial, coeff_monomial, coeff_monomial]
    simp only [(lift_injective p m).eq_iff]
  | add F G hF hG => simp [hF, hG]

theorem liftPolynomial_X (v : WittCoordIdx (constantDepth 3 (m + 1))) : liftPolynomial p m K (X v) =
    X v * X (vanishingCoord m) ^ tailWeight p m 1 v * X (thirdHead m) ^ tailWeight p m 2 v := by
  rw [X, liftPolynomial_monomial, lift_apply, Finsupp.weight_single, Finsupp.weight_single]
  simp only [smul_eq_mul, one_mul, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

theorem wittVariables_coeff {ι : Type} (dep : ι → ℕ) (l : ι) (j : ℕ) :
    (wittVariables p dep K l).coeff j =
      (if h : j < dep l then X (σ := WittCoordIdx dep) ⟨(l, j), h⟩ else 0 : WittCoordinatePolynomial K dep) := rfl

end Lift

-- Project 11 · P.M84377 · lines 77–124
section Weight
variable (p m : ℕ)

theorem weight_sub_at {σ : Type} [Fintype σ] [DecidableEq σ] (w : σ → ℕ) (v0 : σ) (c : ℤ)
    (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => (w v : ℤ) - if v = v0 then c else 0) a =
      (Finsupp.weight w a : ℤ) - a v0 * c := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by simp)]
  simp [mul_sub, Finset.sum_sub_distrib, Nat.cast_sum]

-- Assign weight −1 to U₀ and pʲ to Uⱼ for j positive.
def outputWeight : WittCoordIdx (constantDepth 3 (m + 1)) → ℤ := fun v =>
  (tailWeight p m 1 v : ℤ) - if v = vanishingCoord m then 1 else 0

theorem outputWeight_apply (v : WittCoordIdx (constantDepth 3 (m + 1))) :
    outputWeight p m v =
      if v.1.1 = 1 then (if v.1.2 = 0 then -1 else (p : ℤ) ^ v.1.2) else 0 := by
  have hHead : v = vanishingCoord m ↔ v.1.1 = 1 ∧ v.1.2 = 0 :=
    ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => Subtype.ext (Prod.ext h.1 h.2)⟩
  simp only [outputWeight, tailWeight, hHead]
  split_ifs <;> simp_all

-- The increase in the head exponent cancels the entire tail contribution.
theorem outputWeight_lift (a : WittMultiIndex (constantDepth 3 (m + 1))) :
    Finsupp.weight (outputWeight p m) (lift p m a) = -(a (vanishingCoord m) : ℤ) := by
  unfold outputWeight
  rw [weight_sub_at, tailWeight_lift, lift_apply]
  simp [(heads_ne m).symm]

def firstHead : WittCoordIdx (constantDepth 2 (m + 1)) := ⟨(0, 0), Nat.succ_pos m⟩

-- The original support gap g says that every input weight is at most −g.
def inputWeight (e : ℕ) : WittCoordIdx (constantDepth 2 (m + 1)) → ℤ := fun v =>
  ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ) - if v = firstHead m then (e + 1 : ℤ) else 0

theorem inputWeight_apply (e : ℕ) (v : WittCoordIdx (constantDepth 2 (m + 1))) :
    inputWeight p m e v =
      if v.1.1 = 0 then (if v.1.2 = 0 then -(e : ℤ) else (p : ℤ) ^ v.1.2) else 0 := by
  have hHead : v = firstHead m ↔ v.1.1 = 0 ∧ v.1.2 = 0 :=
    ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => Subtype.ext (Prod.ext h.1 h.2)⟩
  simp only [inputWeight, hHead]
  split_ifs <;> simp_all

theorem inputWeight_eq (e : ℕ) (a : WittMultiIndex (constantDepth 2 (m + 1))) :
    Finsupp.weight (inputWeight p m e) a = (slotDegree p a 0 : ℤ) - a (firstHead m) * (e + 1) := by
  unfold inputWeight
  rw [weight_sub_at]
  rfl

end Weight

-- Project 11 · P.M84377 · lines 126–163
section Locus
variable (p m : ℕ) [Fact p.Prime] (K : Type) [Field K]

-- Lifting a slot factors it into its Teichmüller head and a vector with head 1.
private theorem map_lift_of_slot (l : Fin 3) (v : WittCoordIdx (constantDepth 3 (m + 1)))
    (hHead : v = ⟨(l, 0), Nat.succ_pos m⟩)
    (hX : ∀ j (hj : j < m + 1), liftPolynomial p m K (X (Coord.index l j hj)) =
      X v ^ (if j = 0 then 0 else p ^ j) * X (Coord.index l j hj)) :
    WittVector.map (liftPolynomial p m K : WittCoordinatePolynomial K (constantDepth 3 (m + 1)) →+*
        WittCoordinatePolynomial K (constantDepth 3 (m + 1)))
      (wittVariables p (constantDepth 3 (m + 1)) K l) =
      WittVector.teichmuller p (X v) * unitVector p (wittVariables p (constantDepth 3 (m + 1)) K l).coeff := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, teichmuller_mul_coeff]
  simp only [wittVariables_coeff, unitVector, WittVector.coeff_mk]
  by_cases h : j < m + 1
  · simp only [h, dite_true, RingHom.coe_coe]
    refine (hX j h).trans ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · subst hHead
      simp [Coord.index]
    · simp [Coord.index, hj.ne']
  · simp [h, show j ≠ 0 by omega]

theorem map_lift_second :
    WittVector.map (liftPolynomial p m K : WittCoordinatePolynomial K (constantDepth 3 (m + 1)) →+*
        WittCoordinatePolynomial K (constantDepth 3 (m + 1)))
      (wittVariables p (constantDepth 3 (m + 1)) K 1) =
      WittVector.teichmuller p (X (vanishingCoord m)) *
        unitVector p (wittVariables p (constantDepth 3 (m + 1)) K 1).coeff :=
  map_lift_of_slot p m K 1 (vanishingCoord m) rfl fun j hj => by
    rw [liftPolynomial_X]
    split_ifs with h0 <;> simp [tailWeight, Coord.index, h0, vanishingCoord, mul_comm]

theorem map_lift_third :
    WittVector.map (liftPolynomial p m K : WittCoordinatePolynomial K (constantDepth 3 (m + 1)) →+*
        WittCoordinatePolynomial K (constantDepth 3 (m + 1)))
      (wittVariables p (constantDepth 3 (m + 1)) K 2) =
      WittVector.teichmuller p (X (thirdHead m)) *
        unitVector p (wittVariables p (constantDepth 3 (m + 1)) K 2).coeff :=
  map_lift_of_slot p m K 2 (thirdHead m) rfl fun j hj => by
    rw [liftPolynomial_X]
    split_ifs with h0 <;> simp [tailWeight, Coord.index, h0, thirdHead, mul_comm]

-- Project 11 · P.M84377 · lines 165–208
-- The two unit parts enter as u vᶠ. Raising this to e restores uᵉ v after truncation.
def unitProduct (f : ℕ) : WittVector p (WittCoordinatePolynomial K (constantDepth 3 (m + 1))) :=
  unitVector p (wittVariables p (constantDepth 3 (m + 1)) K 1).coeff *
    unitVector p (wittVariables p (constantDepth 3 (m + 1)) K 2).coeff ^ f

-- The first head becomes U₀ᵉ V₀. Positive levels come from the unit product.
def evaluateVariable (e f : ℕ) (v : WittCoordIdx (constantDepth 2 (m + 1))) :
    WittCoordinatePolynomial K (constantDepth 3 (m + 1)) :=
  if v.1.1 = 0 then
    (if v.1.2 = 0 then X (vanishingCoord m) ^ e * X (thirdHead m) else (unitProduct p m K f).coeff v.1.2)
  else X ⟨(0, v.1.2), v.2⟩

theorem unitProduct_coeff_zero (f : ℕ) : (unitProduct p m K f).coeff 0 = 1 := by
  simp [unitProduct, WittVector.mul_coeff_zero, UnitPower.pow_coeff_zero, unitVector]

theorem truncate_evaluated_unit (e f : ℕ) :
    WittVector.truncate (m + 1) (unitVector p fun i =>
      aeval (evaluateVariable p m K e f) ((wittVariables p (constantDepth 2 (m + 1)) K 0).coeff i)) =
      WittVector.truncate (m + 1) (unitProduct p m K f) := by
  refine truncate_eq_iff_lt.2 fun i hi => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hiPos
  · simp [unitVector, unitProduct_coeff_zero]
  · simp only [unitVector, WittVector.coeff_mk, hiPos.ne', ite_false, wittVariables_coeff, hi, dite_true]
    refine (aeval_X _ _).trans ?_
    simp [evaluateVariable, hiPos.ne']

theorem truncate_power_product [CharP K p] (e f : ℕ) (hef : e * f % p ^ m = 1 % p ^ m) :
    WittVector.truncate (m + 1) ((WittVector.teichmuller p (X (vanishingCoord m)) *
      unitVector p (wittVariables p (constantDepth 3 (m + 1)) K 1).coeff) ^ e *
        (WittVector.teichmuller p (X (thirdHead m)) *
          unitVector p (wittVariables p (constantDepth 3 (m + 1)) K 2).coeff)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p (X (vanishingCoord m) ^ e * X (thirdHead m)) *
        unitProduct p m K f ^ e) := by
  set a := WittVector.truncate (m + 1)
    (WittVector.teichmuller p (X (vanishingCoord m) : WittCoordinatePolynomial K (constantDepth 3 (m + 1))))
  set b := WittVector.truncate (m + 1)
    (WittVector.teichmuller p (X (thirdHead m) : WittCoordinatePolynomial K (constantDepth 3 (m + 1))))
  set c := WittVector.truncate (m + 1) (unitVector p (wittVariables p (constantDepth 3 (m + 1)) K 1).coeff)
  set d := WittVector.truncate (m + 1) (unitVector p (wittVariables p (constantDepth 3 (m + 1)) K 2).coeff)
  have hcoeff : (unitVector p (wittVariables p (constantDepth 3 (m + 1)) K 2).coeff).coeff 0 = 1 := by
    simp [unitVector]
  -- Reduction of the exponent is valid even for m = 0.
  have hUnitPower : d ^ (e * f) = d := by
    simp only [d, ← map_pow]
    rw [UnitPower.truncate_pow_mod hcoeff, hef, ← UnitPower.truncate_pow_mod hcoeff 1, pow_one]
  calc _ = a ^ e * b * c ^ e * d := by simp only [a, b, c, d, map_mul, map_pow]; ring
    _ = a ^ e * b * c ^ e * d ^ (e * f) := by rw [hUnitPower]
    _ = _ := by simp only [a, b, c, d, unitProduct, map_mul, map_pow]; ring

-- Project 11 · P.M84377 · lines 210–238
private theorem map_coeff_eq {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (φ : R →ₐ[K] S) (x : WittVector p R) (j : ℕ) :
    φ (x.coeff j) = (WittVector.map (φ : R →+* S) x).coeff j :=
  (WittVector.map_coeff _ _ _).symm

-- Check the factorization of the two evaluation maps on the coordinate variables.
theorem lift_eval_eq [CharP K p] (e f : ℕ) (hef : e * f % p ^ m = 1 % p ^ m) :
    (liftPolynomial p m K).comp (evalWitt K _ (powerPair p K m e)) =
      (aeval (evaluateVariable p m K e f)).comp (substitutePower p K m e) := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [AlgHom.comp_apply, evalWitt, substitutePower, powerPair, aeval_X]
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hjm : j < m + 1 := hj
  fin_cases l
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    have hFirstHead : aeval (evaluateVariable p m K e f)
        ((wittVariables p (constantDepth 2 (m + 1)) K 0).coeff 0) =
        X (vanishingCoord m) ^ e * X (thirdHead m) := by
      simp only [wittVariables_coeff, show 0 < constantDepth 2 (m + 1) 0 from Nat.succ_pos m, dite_true]
      refine (aeval_X _ _).trans ?_
      simp [evaluateVariable]
    rw [map_coeff_eq, map_coeff_eq, map_mul, map_pow, map_lift_second, map_lift_third, map_mul, map_pow,
      WittVector.map_teichmuller, map_unitVector]
    -- Only equality through level m is needed at the current coordinate.
    refine truncate_eq_iff_lt.1 ?_ j hjm
    rw [truncate_power_product p m K e f hef]
    simp only [RingHom.coe_coe, hFirstHead, map_mul, map_pow, truncate_evaluated_unit]
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, wittVariables_coeff,
      show j < constantDepth 3 (m + 1) 0 from hjm, dite_true]
    refine (liftPolynomial_X p m K _).trans (Eq.trans ?_ (aeval_X _ _).symm)
    simp [tailWeight, evaluateVariable]

-- Project 11 · P.M84377 · lines 240–286
-- The unit from U has degree bound 1. The unit from V has bound zero, even after taking a power.
theorem unitProduct_bound (f : ℕ) :
    DegreeBound (weightFiltration K (outputWeight p m)) 1 m (unitProduct p m K f) := by
  have hu : DegreeBound (weightFiltration K (outputWeight p m)) 1 m
      (unitVector p (wittVariables p (constantDepth 3 (m + 1)) K 1).coeff) := fun j _ =>
    unitVector_coeff_mem (dep := constantDepth 3 (m + 1)) 1 (c := fun j => 1 * (p : ℤ) ^ j) (by norm_num)
      (fun j hj hj0 => by rw [outputWeight_apply p m ⟨(1, j), hj⟩]; simp [hj0.ne']) j
  have hu' : DegreeBound (weightFiltration K (outputWeight p m)) 0 m
      (unitVector p (wittVariables p (constantDepth 3 (m + 1)) K 2).coeff) := fun j _ =>
    unitVector_coeff_mem (dep := constantDepth 3 (m + 1)) 2 (c := fun j => 0 * (p : ℤ) ^ j) (by norm_num)
      (fun j hj _ => by rw [outputWeight_apply p m ⟨(2, j), hj⟩]; simp) j
  exact (hu.mul (hu'.pow f)).congr (by ring)

-- The image of each variable lies in the filtration piece indexed by its input weight.
theorem evaluateVariable_mem (e f : ℕ) (v : WittCoordIdx (constantDepth 2 (m + 1))) :
    evaluateVariable p m K e f v ∈ (weightFiltration K (outputWeight p m)).F (inputWeight p m e v) := by
  rw [inputWeight_apply]
  by_cases h0 : v.1.1 = 0
  · by_cases hj : v.1.2 = 0
    · have h := (weightFiltration K (outputWeight p m)).mul
        (Filtration.pow _ (variable_mem (R := K) (outputWeight p m) (vanishingCoord m)) e)
        (variable_mem (R := K) (outputWeight p m) (thirdHead m))
      convert h using 2
      · rw [outputWeight_apply p m (vanishingCoord m), outputWeight_apply p m (thirdHead m)]
        simp [h0, hj, vanishingCoord, thirdHead]
      · simp [evaluateVariable, h0, hj]
    · convert unitProduct_bound p m K f v.1.2 (Nat.lt_succ_iff.mp v.2) using 2
      · simp [h0, hj]
      · simp [evaluateVariable, h0, hj]
  · convert variable_mem (R := K) (outputWeight p m)
      (⟨(0, v.1.2), v.2⟩ : WittCoordIdx (constantDepth 3 (m + 1))) using 2
    · rw [outputWeight_apply p m ⟨(0, v.1.2), v.2⟩]
      simp [h0]
    · simp [evaluateVariable, h0]

-- The support condition bounds each input monomial, hence also the full evaluation.
theorem eval_mem_of_support (e f g : ℕ) (Q : WittCoordinatePolynomial K (constantDepth 2 (m + 1)))
    (hQ : SupportCondition p K m e g Q) :
    aeval (evaluateVariable p m K e f) (substitutePower p K m e Q) ∈
      (weightFiltration K (outputWeight p m)).F (-(g : ℤ)) := by
  refine aeval_of_le_weight _ (weightFiltration_mono _) (fun c => ?_) (inputWeight p m e) _ _ _
    (fun v _ => evaluateVariable_mem p m K e f v) (fun a ha => ?_)
  · simpa [MvPolynomial.algebraMap_eq] using constant_mem (R := K) (outputWeight p m) c
  · have h := hQ a ha
    rw [inputWeight_eq, firstHead]
    zify at h
    linarith

end Locus

end Lift

-- Project 11 · P.M84377 · lines 288–306
open Lift in
theorem support_to_divisibility : SupportDivisibility := by
  intro p _ K _ _ m e g Q hpe hQ
  have hp : p.Prime := Fact.out
  have hcop : Nat.Coprime e (p ^ m) :=
    Nat.Coprime.pow_right m ((Nat.Prime.coprime_iff_not_dvd hp).2 hpe).symm
  -- This modular inverse is where the assumption that p does not divide e enters.
  obtain ⟨f, -, hef⟩ := Nat.exists_mul_mod_eq_of_coprime 1 hcop (pow_ne_zero _ hp.ne_zero)
  set F := evalWitt K _ (powerPair p K m e) Q
  have hmem : liftPolynomial p m K F ∈ (weightFiltration K (outputWeight p m)).F (-(g : ℤ)) := by
    have h := AlgHom.congr_fun (lift_eval_eq p m K e f hef) Q
    simp only [AlgHom.comp_apply] at h
    rw [h]
    exact eval_mem_of_support p m K e f g Q hQ
  -- For each surviving term, read the exponent of U₀ from its lifted weight.
  refine Reindex.pow_dvd_of_support fun a ha => ?_
  have hlift : lift p m a ∈ (liftPolynomial p m K F).support := by
    rwa [mem_support_iff, coeff_liftPolynomial, ← mem_support_iff]
  have hWeight := mem_weightFiltration.1 hmem _ hlift
  rw [outputWeight_lift] at hWeight
  omega

end RationalAbcReading.Auxiliary
