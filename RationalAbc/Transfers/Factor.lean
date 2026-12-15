import RationalAbc.ProductExtension

/-!
# Powers of a lifted factor on the full grid

Let π be the first digit of the slot reserved for a selected factor.
At the origin π has weight one in that slot. At a grid point the
embedded lift U agrees with π to order one in the active slots.
Expanding U^E as (π + (U − π))^E puts each term in one of the two
test spaces, according to which power is large.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.LocalEstimate RationalAbcReading.WeightedPoint
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Preliminary

attribute [local instance] slotDecidableEq

section
variable {p : ℕ} [Fact p.Prime] {ι : Type} {S S' : Type} [CommRing S] [CommRing S']
  {K : Type} [CommRing K] {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : WittCoordinatePolynomial K dep}

-- Project 11 · P.M44118 · lines 37–39
theorem mapFamily_integerWittPoint (f : S →+* S') (z : ι → ℤ) : mapFamily f (integerWittPoint p S z) = integerWittPoint p S' z := by
  funext l
  exact map_intCast (WittVector.map f) (z l)

-- Project 11 · P.M81211 · lines 68–72
omit [Fact p.Prime] in
theorem lower_of_exact (hQ : Q ∈ exactWeight p dep K ω γ) : Q ∈ weightAtLeast p dep K ω γ :=
  mem_weightAtLeast_iff.2 fun a ha => (mem_exactWeight_iff.1 hQ a ha).ge

omit [Fact p.Prime] in
theorem weightAbove_of_lower (hQ : Q ∈ weightAtLeast p dep K ω γ) (hγ : γ' < γ) : Q ∈ weightAbove p dep K ω γ' :=
  mem_weightAbove_iff.2 fun a ha => hγ.trans_le (mem_weightAtLeast_iff.1 hQ a ha)

-- Project 11 · P.M81211 · lines 77–78
theorem weightAbove_mul (hω : ∀ l, 0 ≤ ω l) (hQ : Q ∈ weightAbove p dep K ω γ) (R : WittCoordinatePolynomial K dep) : Q * R ∈ weightAbove p dep K ω γ := by
  simpa using mul_mem_weightAbove hQ (mem_weightAtLeast_iff.2 fun a _ => indexWeight_nonneg hω a : R ∈ weightAtLeast p dep K ω 0)

-- Project 11 · P.M81211 · lines 96–97
theorem indicatorWeight_nonneg [DecidableEq ι] (T : Finset ι) (l : ι) : 0 ≤ indicatorWeight T l := by
  unfold indicatorWeight; split_ifs <;> norm_num

end

-- Project 11 · P.M28573 · lines 13–159
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ}

def firstDigit (l : L) (h : 0 < dep l) : WittCoordIdx dep := ⟨(l, 0), h⟩

omit [Fact p.Prime] in
private theorem coeff_zero_firstDigit (l : L) (h : 0 < dep l) :
    (wittVariables p dep K l).coeff 0 = X (firstDigit l h) := by
  simp [wittVariables, WittVector.coeff_mk, h, firstDigit]

theorem translate_firstDigit (y : L → ℤ) (l : L) (h : 0 < dep l) :
    translateWitt dep K (integerWittPoint p K y) (X (firstDigit l h)) = (y l : WittCoordinatePolynomial K dep) + X (firstDigit l h) := by
  rw [translateWitt, mapFamily_integerWittPoint, evalWitt_X]
  change ((integerWittPoint p (WittCoordinatePolynomial K dep) y + wittVariables p dep K) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, integerWittPoint_coeff_zero, coeff_zero_firstDigit l h]

-- Control an integer polynomial by controlling its generators.
private theorem polynomial_difference_weight {ι : Type} (hω : ∀ l, 0 ≤ ω l)
    (ψ : MvPolynomial ι ℤ →+* WittCoordinatePolynomial K dep) (g : ι → ℤ)
    (h : ∀ l, ψ (X l) - (g l : WittCoordinatePolynomial K dep) ∈ weightAtLeast p dep K ω 1) (F : MvPolynomial ι ℤ) :
    ψ F - ((eval g F : ℤ) : WittCoordinatePolynomial K dep) ∈ weightAtLeast p dep K ω 1 := by
  have mul {Q : WittCoordinatePolynomial K dep} (R : WittCoordinatePolynomial K dep) (hQ : Q ∈ weightAtLeast p dep K ω 1) : Q * R ∈ weightAtLeast p dep K ω 1 := by
    simpa using mul_mem_weightAtLeast hQ (mem_weightAtLeast_iff.2 fun a _ => indexWeight_nonneg hω a : R ∈ weightAtLeast p dep K ω 0)
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG =>
    rw [map_add, map_add, Int.cast_add, add_sub_add_comm]
    exact add_mem hF hG
  | mul_X F l hF =>
    have e : ψ (F * X l) - ((eval g (F * X l) : ℤ) : WittCoordinatePolynomial K dep) =
        (ψ F - ((eval g F : ℤ) : WittCoordinatePolynomial K dep)) * ψ (X l) +
          (ψ (X l) - (g l : WittCoordinatePolynomial K dep)) * ((eval g F : ℤ) : WittCoordinatePolynomial K dep) := by
      rw [map_mul, map_mul, eval_X, Int.cast_mul]
      ring
    rw [e]
    exact add_mem (mul _ hF) (mul _ (h l))

-- In a slot of depth m + 1 the zeroth digit has normalized weight p⁻ᵐ.
theorem firstDigit_power_weight {l : L} {m : ℕ} (h : 0 < dep l) (hl : dep l = m + 1)
    (j : ℕ) : ((X (firstDigit l h) ^ p ^ m) ^ j : WittCoordinatePolynomial K dep) ∈ exactWeight p dep K ω (j * ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : ((p ^ m : ℕ) : ℝ) * (ω l * coordWeight p (firstDigit l h)) = ω l := by
    change ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep l)) = ω l
    rw [hl]
    push_cast
    field_simp
    ring
  exact Membership.exactWeight_pow (e ▸ Membership.X_pow_exactWeight (p := p) (K := K) (ω := ω) (firstDigit l h) (p ^ m)) j

theorem vanishing_from_power [Finite L] (hω : ∀ l, 0 ≤ ω l)
    {y : WittFamily p L K} {Q : WittCoordinatePolynomial K dep} (h : translateWitt dep K y Q ∈ weightAtLeast p dep K ω 1) {a : ℕ} {θ : ℝ}
    (hθ : θ < a) (R R' : WittCoordinatePolynomial K dep) : R * Q ^ a * R' ∈ translatedWeightAbove dep K y ω θ := by
  classical
  rw [mul_comm R, mul_assoc]
  refine mul_mem_translatedWeightAbove hω ?_ _
  rw [translatedWeightAbove, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow]
  exact weightAbove_of_lower (pow_mem_weightAtLeast h a) (by rwa [mul_one])

variable {ι κ φ : Type} {m s : ℕ}

-- The lift raises that digit to p^m. Frobenius fixes each integer value.
theorem translate_lift_difference {T : Finset (Slot ι κ φ s)}
    (hT : ∀ l, Sum.inl l ∈ T) (y : Slot ι κ φ s → ℤ) (F : MvPolynomial ι ℤ) :
    translateWitt (slotDepth ι κ φ (m + 1) s) _ (integerWittPoint p _ y) (embedPolynomial p (m + 1)
             (liftForm p _ _ (MvPolynomial.map (Int.castRingHom _) F))) -
      ((eval (fun l => y (.inl l)) F : ℤ) : WittCoordinatePolynomial (PrimeFieldClosure p) (slotDepth ι κ φ (m + 1) s)) ∈
        weightAtLeast p _ _ (indicatorWeight T) 1 := by
  refine polynomial_difference_weight (indicatorWeight_nonneg T)
    ((((translateWitt (slotDepth ι κ φ (m + 1) s) _ (integerWittPoint p _ y)).comp ((embedPolynomial p (m + 1)).comp
      (liftForm p (fun _ : ι => m + 1) (PrimeFieldClosure p)))).toRingHom).comp
        (MvPolynomial.map (Int.castRingHom _))) _ (fun l => ?_) F
  have h0 : 0 < slotDepth ι κ φ (m + 1) s (.inl l) := Nat.succ_pos m
  have e2 : embedPolynomial (κ := κ) (φ := φ) (s := s) p (m + 1)
      ((wittVariables p (fun _ : ι => m + 1) (PrimeFieldClosure p) l).coeff 0) = X (firstDigit _ h0) := by
    rw [coeff_zero_firstDigit l (Nat.succ_pos m)]
    exact rename_X _ _
  have hfrob : ((y (.inl l) : ℤ) : WittCoordinatePolynomial (PrimeFieldClosure p) (slotDepth ι κ φ (m + 1) s)) ^ p ^ m =
      y (.inl l) :=
    map_intCast (iterateFrobenius (WittCoordinatePolynomial (PrimeFieldClosure p) (slotDepth ι κ φ (m + 1) s)) p m) _
  change translateWitt (slotDepth ι κ φ (m + 1) s) _ (integerWittPoint p _ y) (embedPolynomial p (m + 1)
    (liftForm p (fun _ : ι => m + 1) (PrimeFieldClosure p)
      (MvPolynomial.map (Int.castRingHom _) (X l)))) - _ ∈ _
  rw [map_X, liftForm, aeval_X, map_pow, map_pow, e2, translate_firstDigit, Nat.add_sub_cancel,
    add_pow_char_pow, hfrob, add_sub_cancel_left]
  have := lower_of_exact
    (firstDigit_power_weight (p := p) (K := PrimeFieldClosure p) (ω := indicatorWeight T) h0 rfl 1)
  simpa [indicatorWeight, hT l] using this

theorem factor_transfer : FactorTransfer fullTests := by
  intro hmono ι κ φ _ _ _ n s k _ _ _ hn hnk _ z ρ u p _ N y' hu hy i f gg E A weightA _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have hcongr : ∀ v l, expandedPoint (s := s) (k := k) (m + 1) z ρ u v l ≡ y' v l
      [ZMOD (p : ℤ) ^ slotDepth ι κ φ (m + 1) s l] :=
    fun v l => (hy v l).symm.of_dvd (pow_dvd_pow _ (by unfold slotDepth; split <;> omega))
  -- The degree bound includes the chosen lift even if the relation family is empty.
  have hlifted := (product_weights ι κ φ (m + 1) s k (fun _ => 0) u p hn (fun _ => by simp)
    hu).1 i i.2 f
  have iU := fun y : Slot ι κ φ s → ℤ => translate_lift_difference (p := p) (m := m)
    (T := activeSlots (ι := ι) (φ := φ) κ i) (fun l => by simp [activeSlots]) y (u i f)
  generalize embedPolynomial (κ := κ) (φ := φ) (s := s) p (m + 1)
    (liftForm p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) = U at hlifted iU ⊢
  have h0 : 0 < slotDepth ι κ φ (m + 1) s (.inr (.inr (.inl (i, f)))) := Nat.one_pos
  have htranslate := fun y => translate_firstDigit (p := p) (K := PrimeFieldClosure p) y _ h0
  have hweight := fun ω j => firstDigit_power_weight (p := p) (K := PrimeFieldClosure p) (ω := ω) (m := 0)
    h0 rfl j
  simp only [pow_zero, pow_one] at hweight
  generalize (X (firstDigit _ h0) : WittCoordinatePolynomial (PrimeFieldClosure p) (slotDepth ι κ φ (m + 1) s)) = π at htranslate hweight
  have hπ : π ∈ weightAtMost p _ _ 1 k := by
    have := Membership.exactWeight_implies_upper_bound (hweight 1 1)
    rw [pow_one] at this
    exact raise_weight_limit (by simpa using hk) this
  -- Expand U around the factor slot. Every term still has weight below N.
  refine mem_ambientConstraints.1 ?_
  rw [ambientConstraints_inf, ← add_sub_cancel π U, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hjE : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have htruncated : π ^ j * (U - π) ^ (E - j) * A ∈ truncatedSpace p (slotDepth ι κ φ (m + 1) s) (PrimeFieldClosure p) N :=
    weightBelow_of_le (Membership.mul_mem_weightAtMost (Membership.mul_mem_weightAtMost (pow_mem_weightAtMost hπ j) (pow_mem_weightAtMost (sub_mem hlifted hπ) _)) hA) (by
      rw [Nat.cast_sub hjE]
      linarith)
  by_cases hj' : (gg + slack k s) * N < j
  -- Many copies of π give the singleton test at the origin.
  · refine Submodule.mem_sup_right (mem_ambientConstraints.2 ⟨htruncated, hmono p _ _ _ _ _ _
      (fun l _ => hcongr (.inl ()) l) subset_rfl ?_⟩)
    have e : integerWittPoint p (PrimeFieldClosure p)
        (expandedPoint (κ := κ) (s := s) (k := k) (m + 1) z ρ u (.inl ())) = 0 :=
      funext fun _ => Int.cast_zero
    change π ^ j * (U - π) ^ (E - j) * A ∈ _
    rw [e, translatedWeightAbove_zero, mul_assoc]
    refine weightAbove_mul (indicatorWeight_nonneg _)
      (weightAbove_of_lower (lower_of_exact (hweight _ j)) ?_) _
    simpa [indicatorWeight] using hj'
  -- Otherwise enough copies of U − π remain for the whole grid.
  · have idx (y : Slot ι κ φ s → ℤ)
        (e : y (.inr (.inr (.inl (i, f)))) = eval (fun l => y (.inl l)) (u i f)) :
        π ^ j * (U - π) ^ (E - j) * A ∈ translatedWeightAbove (slotDepth ι κ φ (m + 1) s) (PrimeFieldClosure p)
          (integerWittPoint p (PrimeFieldClosure p) y) (indicatorWeight (activeSlots κ i)) (2 * slack k s * N) := by
      have h1 : π ∈ weightAtLeast p _ _ (indicatorWeight (activeSlots κ i)) 1 := by
        simpa [indicatorWeight, activeSlots] using lower_of_exact (hweight (indicatorWeight (activeSlots κ i)) 1)
      refine vanishing_from_power (indicatorWeight_nonneg _) ?_ ?_ _ _
      · rw [map_sub, htranslate, ← sub_sub, e]
        exact sub_mem (iU y) h1
      · rw [Nat.cast_sub hjE]
        linarith
    have hgrid (g) : π ^ j * (U - π) ^ (E - j) * A ∈ ambientConstraints p (slotDepth ι κ φ (m + 1) s) N y'
        (.atom (.atPoint (.inr (.inr (i, g))) (activeSlots κ i) (2 * slack k s))) :=
      mem_ambientConstraints.2 ⟨htruncated, hmono p _ _ _ _ _ _ (fun l _ => hcongr (.inr (.inr (i, g))) l)
        subset_rfl (idx _ (by simp only [expandedPoint]))⟩
    refine Submodule.mem_sup_left (mem_ambient_joinList (hgrid _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact hgrid g

end RationalAbcReading.Preliminary
