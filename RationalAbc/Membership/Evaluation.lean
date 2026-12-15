import RationalAbc.Auxiliary.Divisibility
import RationalAbc.Membership.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# Weight bounds under evaluation in Witt coordinates

For a slot of depth d, digit j has normalized weight p^(j+1)/p^d.
Fix a common depth bound n. Multiplying by p^n/p turns these into the
integer weights p^(j+n−d) required by the Witt degree filtration.

If each input has degree bound c, a monomial of normalized weight γ
has image of weight at most cγ. The floor in the proof is taken in the
integer filtration and disappears on returning to normalized weights.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support RationalAbcReading.WeightedPoint

noncomputable section

namespace RationalAbcReading.Membership

section Digits

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  [Fintype ι] [DecidableEq ι]

private theorem prime_cast_pos : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos

-- Project 11 · P.M28137 · lines 244–265
variable (p) in
def digitWeight (n : ℕ) (T : Finset ι) (v : WittCoordIdx dep) : ℕ := if v.1.1 ∈ T then p ^ (v.1.2 + (n - dep v.1.1)) else 0

omit [Fintype ι] in
theorem scaled_weight_eq {n : ℕ} (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : WittMultiIndex dep) :
    (Finsupp.weight (digitWeight p n T) a : ℝ) * p = indexWeight p (indicatorWeight T) a * (p : ℝ) ^ n := by
  induction a using Finsupp.induction_linear with
  | zero => simp [Auxiliary.indexWeight_zero]
  | add a b ha hb => rw [map_add, indexWeight_add, Nat.cast_add, add_mul, add_mul, ha, hb]
  | single v k =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hn v.1.1)
    have hp : (p : ℝ) ≠ 0 := prime_cast_pos.ne'
    rw [Finsupp.weight_single, Auxiliary.indexWeight_single, digitWeight, indicatorWeight, coordWeight, hd, Nat.add_sub_cancel_left]
    split_ifs
    · simp only [smul_eq_mul]
      push_cast
      field_simp
      ring
    · simp

variable (p dep K) in
def digitFiltration (n : ℕ) (T : Finset ι) : Filtration (WittCoordinatePolynomial K dep) := weightFiltration K fun v => (digitWeight p n T v : ℤ)

-- Project 11 · P.M28137 · lines 279–294
omit [Fact p.Prime] [Fintype ι] in
private theorem digitWeight_eq (n : ℕ) (T : Finset ι) (l : ι) {j : ℕ} (hj : j < dep l) :
    (digitWeight p n T (⟨(l, j), hj⟩ : WittCoordIdx dep) : ℤ) = (if l ∈ T then (p : ℤ) ^ (n - dep l) else 0) * (p : ℤ) ^ j := by
  by_cases hl : l ∈ T
  · simp [digitWeight, hl, pow_add, mul_comm]
  · simp [digitWeight, hl]

omit [Fact p.Prime] [Fintype ι] in
theorem variableWeight {n : ℕ} (T : Finset ι) (l : ι) (m : ℕ) :
    DegreeBound (digitFiltration p dep K n T) (if l ∈ T then (p : ℤ) ^ (n - dep l) else 0) m (wittVariables p dep K l) := by
  intro j _
  by_cases hj : j < dep l
  · rw [Coord.coeff_lt_depth hj, ← digitWeight_eq n T l hj]
    exact variable_mem (fun v => (digitWeight p n T v : ℤ)) _
  · have h0 : (wittVariables p dep K l).coeff j = 0 := by simp [wittVariables, hj]
    rw [h0]
    exact zero_mem _

-- Project 11 · P.M28137 · lines 329–343
omit [Fact p.Prime] in
private theorem weight_by_slots (g : ι → ℤ) (a : WittMultiIndex dep) :
    Finsupp.weight (fun v : WittCoordIdx dep => g v.1.1 * (p : ℤ) ^ v.1.2) a = ∑ l, g l * (slotDegree p a l : ℤ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [Auxiliary.slotDegree_zero]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Auxiliary.slotDegree_add]; push_cast; ring
  | single v k =>
    rw [Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · rw [Auxiliary.slotDegree_single, ite_eq_left rfl, nsmul_eq_mul]; push_cast; ring
    · intro l _ hl
      rw [Auxiliary.slotDegree_single, ite_eq_right hl.symm]; simp
    · simp

variable {Q : WittCoordinatePolynomial K dep}

-- Project 11 · P.M28137 · lines 345–351
omit [Fact p.Prime] in
theorem evalWitt_mem_filtration {S : Type} [CommRing S] [Algebra K S] (Φ : Filtration S) (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : WittFamily p ι S} {g : ι → ℤ}
    (hz : ∀ l, ∀ j < dep l, (z l).coeff j ∈ Φ.F (g l * (p : ℤ) ^ j)) {x : ℤ}
    (hQ : ∀ a ∈ Q.support, ∑ l, g l * (slotDegree p a l : ℤ) ≤ x) : evalWitt K dep z Q ∈ Φ.F x := by
  refine aeval_of_le_weight Φ hm hK (fun v : WittCoordIdx dep => g v.1.1 * (p : ℤ) ^ v.1.2) _ x Q (fun v _ => hz _ _ v.2) fun a ha => ?_
  rw [weight_by_slots]
  exact hQ a ha

end Digits

section Conversion
variable {p : ℕ} [Fact p.Prime] {ι κ : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {γ : ℝ} {Q : WittCoordinatePolynomial K dep}

-- Project 11 · P.M81211 · lines 99–108
theorem indicator_univ [Fintype ι] [DecidableEq ι] : indicatorWeight (Finset.univ : Finset ι) = 1 := by
  funext l; simp [indicatorWeight]

variable [DecidableEq ι] {n : ℕ} {T : Finset ι}

omit [Fact p.Prime] in
theorem filtration_mono : Monotone (digitFiltration p dep K n T).F := weightFiltration_mono _

omit [Fact p.Prime] in
theorem filtration_constant (c : K) : algebraMap K (WittCoordinatePolynomial K dep) c ∈ (digitFiltration p dep K n T).F 0 := constant_mem _ c

-- Project 11 · P.M81211 · lines 118–126
theorem weightAtMost_of_filtration (hn : ∀ l, dep l ≤ n) {x : ℤ} (hQ : Q ∈ (digitFiltration p dep K n T).F x) :
    Q ∈ weightAtMost p dep K (indicatorWeight T) (x * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  have h1 := mem_weightFiltration.1 hQ a ha
  rw [weight_cast] at h1
  have h2 : ((Finsupp.weight (digitWeight p n T) a : ℕ) : ℝ) ≤ x := by exact_mod_cast h1
  rw [le_div_iff₀ (by positivity), ← scaled_weight_eq hn]
  gcongr

-- Project 11 · P.M81211 · lines 137–142
variable [Fintype ι] [Fintype κ] [DecidableEq κ] {m : ℕ}

theorem weight_eq_slotDegree_sum (a : WittMultiIndex fun _ : κ => m + 1) :
    indexWeight p 1 a = (∑ l, slotDegree p a l : ℕ) * p / (p : ℝ) ^ (m + 1) := by
  rw [indexWeight_eq_sum, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
  simp

-- Each coefficient of a Witt vector has an integer degree bound.
-- Sum over the source slots, then convert back at the target depth.
-- Project 11 · P.M81211 · lines 144–161
theorem weight_of_substitution (hn : ∀ l, dep l ≤ m + 1) {c : ℕ} {z : WittFamily p κ (WittCoordinatePolynomial K dep)}
    (hz : ∀ l, DegreeBound (digitFiltration p dep K (m + 1) Finset.univ) c m (z l)) {A : WittCoordinatePolynomial K fun _ : κ => m + 1}
    (hA : A ∈ weightAtMost p _ K 1 γ) : evalWitt K _ z A ∈ weightAtMost p dep K 1 (c * γ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := evalWitt_mem_filtration (Q := A) (digitFiltration p dep K (m + 1) Finset.univ) filtration_mono filtration_constant (z := z)
    (g := fun _ => (c : ℤ)) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊c * γ * (p : ℝ) ^ (m + 1) / p⌋) fun a ha => by
      have h2 := mem_weightAtMost_iff.1 hA a ha
      rw [weight_eq_slotDegree_sum, div_le_iff₀ (by positivity)] at h2
      rw [Int.le_floor, le_div_iff₀ hp, ← Finset.mul_sum]
      push_cast at h2 ⊢
      rw [mul_assoc, mul_assoc]
      gcongr
  have h3 := weightAtMost_of_filtration hn h1
  rw [indicator_univ] at h3
  refine mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h3 a ha).trans ?_
  rw [div_le_iff₀ (by positivity), ← le_div_iff₀ hp]
  exact Int.floor_le _

end Conversion

section IntegerPolynomials
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : Filtration S} {m : ℕ} {σ : Type}

-- Constants have degree zero. A monomial of total degree e multiplies
-- the common degree bound by at most e.
-- Project 11 · P.M04901 · lines 15–34
theorem intCast_degreeBound (c : ℤ) : DegreeBound Φ 0 m (c : WittVector p S) := fun j _ => by
  rw [← map_intCast (WittVector.map (p := p) (Int.castRingHom S)), WittVector.map_coeff, zero_mul]
  exact Φ.intCast _

theorem weight_of_totalDegree (hm : Monotone Φ.F) {u : σ → WittVector p S} {γ : ℤ} (hγ : 0 ≤ γ) (hu : ∀ i, DegreeBound Φ γ m (u i))
    {P : MvPolynomial σ ℤ} {e₀ : ℕ} (hP : P.totalDegree ≤ e₀) : DegreeBound Φ (e₀ * γ) m (aeval u P) := by
  rw [aeval_def, eval₂_eq]
  refine DegreeBound.sum fun a ha => ?_
  have hProduct : ∀ s : Finset σ, DegreeBound Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using DegreeBound.one
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).congr (by push_cast; ring)
  refine ((intCast_degreeBound _).mul (hProduct a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

end IntegerPolynomials

end RationalAbcReading.Membership
