import RationalAbc.ProductExtension

/-!
# Lower bounds by translation and negative weights

After translating by a grid point, a lower bound on the digit weight is
an upper bound on its negative. This puts vanishing estimates into the
same degree calculus as the upper bounds. Subtracting the centre before
translation leaves precisely the variable in each retained digit.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.LocalEstimate RationalAbcReading.WeightedPoint
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Preliminary

section
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  [Fintype ι] [DecidableEq ι]

-- Project 11 · P.M28137 · lines 267–284
variable (dep K) in
def translatedFiltration (n : ℕ) (T : Finset ι) (y : WittFamily p ι K) : Filtration (WittCoordinatePolynomial K dep) where
  F x := ((weightFiltration K fun v : WittCoordIdx dep => -(Membership.digitWeight p n T v : ℤ)).F x).comap (translateWitt dep K y : WittCoordinatePolynomial K dep →+* WittCoordinatePolynomial K dep).toAddMonoidHom
  one := by simpa using (weightFiltration K fun v : WittCoordIdx dep => -(Membership.digitWeight p n T v : ℤ)).one
  mul := fun ha hb => by
    simpa using (weightFiltration K fun v : WittCoordIdx dep => -(Membership.digitWeight p n T v : ℤ)).mul ha hb

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem variable_coeff_lt (l : ι) {j : ℕ} (hj : j < dep l) :
    (wittVariables p dep K l).coeff j = X (⟨(l, j), hj⟩ : WittCoordIdx dep) :=
  dite_eq_left hj

omit [Fact p.Prime] [Fintype ι] in
private theorem centered_digit_weight (n : ℕ) (T : Finset ι) (l : ι) {j : ℕ} (hj : j < dep l) :
    (Membership.digitWeight p n T (⟨(l, j), hj⟩ : WittCoordIdx dep) : ℤ) = (if l ∈ T then (p : ℤ) ^ (n - dep l) else 0) * (p : ℤ) ^ j := by
  by_cases hl : l ∈ T
  · simp [Membership.digitWeight, hl, pow_add, mul_comm]
  · simp [Membership.digitWeight, hl]

-- Project 11 · P.M28137 · lines 296–327
omit [Fintype ι] [DecidableEq ι] in
private theorem centered_variable_coeff (y : WittFamily p ι K) (l : ι) {j : ℕ} (hj : j < dep l) :
    translateWitt dep K y ((wittVariables p dep K l - mapFamily (C : K →+* WittCoordinatePolynomial K dep) y l).coeff j) = X (⟨(l, j), hj⟩ : WittCoordIdx dep) := by
  have hC : WittVector.map (translateWitt dep K y : WittCoordinatePolynomial K dep →+* WittCoordinatePolynomial K dep) (mapFamily (C : K →+* WittCoordinatePolynomial K dep) y l) =
      mapFamily (C : K →+* WittCoordinatePolynomial K dep) y l := by
    ext1 i
    simp only [mapFamily, WittVector.map_coeff]
    exact (translateWitt dep K y).commutes _
  have hu : WittVector.truncate (dep l) (WittVector.map (translateWitt dep K y : WittCoordinatePolynomial K dep →+* WittCoordinatePolynomial K dep) (wittVariables p dep K l)) =
      WittVector.truncate (dep l) (mapFamily (C : K →+* WittCoordinatePolynomial K dep) y l + wittVariables p dep K l) :=
    truncate_eval_variables (mapFamily (C : K →+* WittCoordinatePolynomial K dep) y + wittVariables p dep K) l
  have hshift : WittVector.truncate (dep l) (WittVector.map (translateWitt dep K y : WittCoordinatePolynomial K dep →+* WittCoordinatePolynomial K dep)
      (wittVariables p dep K l - mapFamily (C : K →+* WittCoordinatePolynomial K dep) y l)) = WittVector.truncate (dep l) (wittVariables p dep K l) := by
    rw [map_sub, map_sub, hC, hu, map_add, add_sub_cancel_left]
  have hj' := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) hshift
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, variable_coeff_lt l hj] at hj'
  exact hj'

omit [Fintype ι] in
theorem centered_variable_bound {n : ℕ} (T : Finset ι) (y : WittFamily p ι K) (l : ι) {m : ℕ} (hm : m < dep l) :
    DegreeBound (translatedFiltration dep K n T y) (if l ∈ T then -(p : ℤ) ^ (n - dep l) else 0) m
      (wittVariables p dep K l - mapFamily (C : K →+* WittCoordinatePolynomial K dep) y l) := by
  intro j hjm
  have hj : j < dep l := hjm.trans_lt hm
  have hw : (if l ∈ T then -(p : ℤ) ^ (n - dep l) else 0) * (p : ℤ) ^ j =
      -(Membership.digitWeight p n T (⟨(l, j), hj⟩ : WittCoordIdx dep) : ℤ) := by
    rw [centered_digit_weight]
    split_ifs <;> ring
  have hX := variable_mem (R := K) (fun v : WittCoordIdx dep => -(Membership.digitWeight p n T v : ℤ)) ⟨(l, j), hj⟩
  rw [hw]
  change translateWitt dep K y _ ∈ (weightFiltration K fun v : WittCoordIdx dep => -(Membership.digitWeight p n T v : ℤ)).F _
  rw [centered_variable_coeff y l hj]
  exact hX

end

section
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  [DecidableEq ι] {Q : WittCoordinatePolynomial K dep}

-- Project 11 · P.M67784 · lines 62–65
omit [Fact p.Prime] in
private theorem neg_weight_cast (n : ℕ) (T : Finset ι) (a : WittMultiIndex dep) :
    Finsupp.weight (fun v => -(Membership.digitWeight p n T v : ℤ)) a = -(Finsupp.weight (Membership.digitWeight p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

-- Project 11 · P.M67784 · lines 76–84
theorem translated_lower_of_filtration {n : ℕ} (hn : ∀ l, dep l ≤ n) {T : Finset ι} {y : WittFamily p ι K} {k : ℤ}
    (h : Q ∈ (translatedFiltration dep K n T y).F (-k)) :
    translateWitt dep K y Q ∈ weightAtLeast p dep K (indicatorWeight T) (k * p / (p : ℝ) ^ n) := mem_weightAtLeast_iff.2 fun a ha => by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 := mem_weightFiltration.1 h a ha
  rw [neg_weight_cast, neg_le_neg_iff] at h1
  have h2 : (k : ℝ) ≤ ((Finsupp.weight (Membership.digitWeight p n T) a : ℕ) : ℝ) := by exact_mod_cast h1
  rw [div_le_iff₀ (pow_pos hp n), ← Membership.scaled_weight_eq hn]
  exact mul_le_mul_of_nonneg_right h2 hp.le

end

section
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : Filtration S} {m : ℕ} {σ : Type}

-- With γ ≤ 0 both inputs have degree at most zero. In a product
-- difference one factor then supplies γ and the other supplies zero.
-- Project 11 · P.M04901 · lines 36–67
theorem degreeBound_aeval_difference (hm : Monotone Φ.F) {u c : σ → WittVector p S} {γ : ℤ} (hγ : γ ≤ 0)
    (hc : ∀ i, DegreeBound Φ 0 m (c i)) (hu : ∀ i, DegreeBound Φ γ m (u i - c i)) (P : MvPolynomial σ ℤ) :
    DegreeBound Φ γ m (aeval u P - aeval c P) := by
  have hu0 : ∀ i, DegreeBound Φ 0 m (u i) := fun i => by
    simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using DegreeBound.zero
  | add P Q hP hQ =>
    have e : aeval u (P + Q) - aeval c (P + Q) = (aeval u P - aeval c P) + (aeval u Q - aeval c Q) := by
      rw [map_add, map_add]; ring
    rw [e]
    exact hP.add hQ
  | mul_X P i hP =>
    have e : aeval u (P * X i) - aeval c (P * X i) =
        (aeval u P - aeval c P) * u i + aeval c P * (u i - c i) := by
      rw [map_mul, map_mul, aeval_X, aeval_X]; ring
    have hconstant : DegreeBound Φ 0 m (aeval c P) := by simpa using Membership.weight_of_totalDegree hm le_rfl hc (le_refl P.totalDegree)
    rw [e]
    exact ((hP.mul (hu0 i)).congr (add_zero γ)).add ((hconstant.mul (hu i)).congr (zero_add γ))

theorem map_integer_aeval {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (u : σ → A) (P : MvPolynomial σ ℤ) :
    f (aeval u P) = aeval (fun i => f (u i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP => simp only [map_mul, hP, aeval_X]

theorem eval_integerWittPoint (z : σ → ℤ) (P : MvPolynomial σ ℤ) :
    aeval (integerWittPoint p S z) P = ((eval z P : ℤ) : WittVector p S) := by
  have := map_integer_aeval (Int.castRingHom (WittVector p S)) z P
  rw [aeval_eq_eval] at this
  exact this.symm

end

section
variable {ι κ φ : Type} {n s : ℕ}

-- Project 11 · P.M33131 · lines 26–27
theorem depth_le (hn : 0 < n) (l : Slot ι κ φ s) : slotDepth ι κ φ n s l ≤ n := by
  unfold slotDepth; split <;> omega

end

end RationalAbcReading.Preliminary
