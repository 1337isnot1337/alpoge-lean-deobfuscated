import RationalAbc.Certificates.Construction

/-!
# A second certificate family at dyadic depths

Project 11, P.M55483. Here the parameter l determines the depth
m = 2^(l − 3) and the weight N. The required vanishing threshold
is scaled by 8(m + 1)². This differs from the certificate space
used for the rational abc cutoff.

For l < 3 the constant form 1 works. Above that range, the second
harmonic estimate supplies an auxiliary polynomial. Elimination
again gives a form in the derivative ideal. The final inequalities
check that the same derivative budget fits these scaled bounds.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Certificates

section FamilySpaces

-- Project 11 · P.M01690 · lines 13–13
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

-- Project 11 · P.M01690 · lines 26–31
-- Use T for the common scale of the slot and vanishing bounds.
def familySpace (r : ℕ) (l T s : ℝ) : Submodule K (WittCoordinatePolynomial K (constantDepth 2 (m + 1))) :=
  (⨅ i : Fin 2, weightAtMost p _ K (indicatorWeight {i}) (T * (l + s))) ⊓
    ⨅ (v : Fin 3) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r), vanishingConditions p K m v e (T * ((e - 1) * l - s * e))

-- A lift must be a linear combination of products with bounded multipliers.
def familyProducts (r : ℕ) (l T s δ : ℝ) : Submodule K (WittCoordinatePolynomial K (constantDepth 2 (m + 1))) :=
  Submodule.span K {x | ∃ P ∈ familySpace p K m r l T s, ∃ A ∈ weightAtMost p _ K 1 δ, x = P * A}

-- Project 11 · P.M01690 · lines 33–33
variable {p K m} {r : ℕ} {l T T' s s' δ δ' : ℝ} {P P' : WittCoordinatePolynomial K (constantDepth 2 (m + 1))}

-- Project 11 · P.M01690 · lines 39–41
theorem mem_familySpace_iff : P ∈ familySpace p K m r l T s ↔
    (∀ i : Fin 2, P ∈ weightAtMost p _ K (indicatorWeight {i}) (T * (l + s))) ∧
    ∀ (v : Fin 3) (e : ℕ), 1 ≤ e → e ≤ r → P ∈ vanishingConditions p K m v e (T * ((e - 1) * l - s * e)) := by
  simp [familySpace, Submodule.mem_iInf]

end FamilySpaces

-- Project 11 · P.M95527 · lines 57–60
-- At fixed parameters, ask for a form over each infinite field of characteristic p.
def FamilyAt (s l m κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r : ℕ), r < p → κ < p →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      liftForm p _ K h ∈ familyProducts p K m r l (8 * (m + 1) ^ 2 : ℕ) s δ

-- Project 11 · P.M98778 · lines 14–14
def CertificateFamily (s : ℕ) (depth kf : ℕ → ℕ) : Prop := ∀ l, FamilyAt s l (depth l) (kf l)

-- Project 11 · P.M53904 · lines 9–11
def familyDepth (l : ℕ) : ℕ := 2 ^ (l - 3)

def familyWeight (l : ℕ) : ℕ := (16 * l + 34) * (familyDepth l + 1) ^ 2

def familyDegreeBound (l : ℕ) : ℕ := certificateDegreeBound 2 (familyDepth l) (familyWeight l)

-- Project 11 · P.M53904 · lines 63–63
def FamilyFromElimination : Prop :=
  CertificateScaleBalance → AuxiliaryPolynomialExists →
    Elimination → CertificateFamily 4 familyDepth familyDegreeBound

-- Project 11 · P.M55483 · lines 7–25
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

private theorem weaken_threshold {P : WittCoordinatePolynomial K (constantDepth 2 (m + 1))}
    {v : Fin 3} {e : ℕ} {g g' : ℝ}
    (hP : P ∈ vanishingConditions p K m v e g) (hg : g' ≤ g) : P ∈ vanishingConditions p K m v e g' :=
  mem_vanishingConditions_iff.2 fun I => (mem_restrictSupport_iff _).2 fun _ ha =>
    (sub_le_sub_right hg _).trans ((mem_restrictSupport_iff _).1 (mem_vanishingConditions_iff.1 hP I) ha)

-- A nonpositive threshold places no restriction on the support.
private theorem vanishing_of_nonpos (P : WittCoordinatePolynomial K (constantDepth 2 (m + 1)))
    {v : Fin 3} {e : ℕ} {g : ℝ}
    (hg : g ≤ 0) : P ∈ vanishingConditions p K m v e g :=
  mem_vanishingConditions_iff.2 fun I => (mem_restrictSupport_iff _).2 fun _ _ =>
    (sub_nonpos.2 (hg.trans (mul_nonneg (by positivity)
      (indexWeight_nonneg (fun _ => zero_le_one) I)))).trans (by positivity)

private theorem one_weightAtMost {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}
    {ω : Fin 2 → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) :
    (1 : WittCoordinatePolynomial K (constantDepth 2 (m + 1))) ∈ weightAtMost p _ K ω γ := by
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [support_one, Finset.mem_singleton] at ha
  subst ha
  simpa [indexWeight] using hγ

-- Project 11 · P.M55483 · lines 27–38
-- If l ≤ 2 then (e − 1)l − 4e ≤ 0. The constant polynomial meets every test.
private theorem small_parameter {l : ℕ} (hl : l < 3) (k : ℕ) :
    FamilyAt 4 l k (familyDegreeBound l) := by
  intro p _ K _ _ _ r _ _
  refine ⟨1, 0, one_ne_zero, isHomogeneous_one _ _, Nat.zero_le _, ?_⟩
  rw [map_one]
  refine Submodule.subset_span ⟨1, mem_familySpace_iff.2 ⟨fun i => one_weightAtMost (by positivity),
    fun v e he _ => vanishing_of_nonpos _ ?_⟩, 1, one_weightAtMost (by simp), (mul_one 1).symm⟩
  have hl' : (l : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ hl
  have heReal : (1 : ℝ) ≤ e := by exact_mod_cast he
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  push_cast
  nlinarith

-- Project 11 · P.M55483 · lines 40–65
theorem family_from_elimination : FamilyFromElimination := by
  intro hScale aux elim l
  by_cases hl : l < 3
  · exact small_parameter hl _
  -- Write l = h + 3 so the depth becomes 2ʰ.
  obtain ⟨h, rfl⟩ : ∃ h, l = h + 3 := ⟨l - 3, by omega⟩
  have hDepth : familyDepth (h + 3) = 2 ^ h := by simp [familyDepth]
  intro p _ K _ _ _ r hr hκ
  unfold familyDegreeBound at hκ
  rw [hDepth] at hκ ⊢
  -- The harmonic inequality uses t = 2(m + 1)² and the family scale is 4t.
  generalize ht : 2 * (2 ^ h + 1) ^ 2 = t
  have hDepthPos : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  have htMin : 5 ≤ t := by rw [← ht]; nlinarith
  have hBalance := hScale h t htMin
  have hT : (0 : ℝ) < 4 * t / Real.log 2 := by
    have : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    exact div_pos (by positivity) (Real.log_pos one_lt_two)
  obtain ⟨P, hP0, hPN, hPdeg, hVanish⟩ := aux p K (2 ^ h) _ _ _ _ hT hDepthPos (by omega) hBalance
  -- Identify the exact weight supplied by the harmonic estimate.
  have hN : 8 * t * (h + 3) + 17 * t = familyWeight (h + 3) := by
    rw [familyWeight, hDepth, ← ht]; ring
  rw [hN] at hPN
  obtain ⟨f, δ, hf0, hf, hδ, hIdeal⟩ := elim p K 2 (2 ^ h) (familyWeight (h + 3)) P _
    (Nat.succ_le_of_lt (by unfold familyWeight; positivity)) hκ hP0 hPN le_rfl
  -- Project onto weight δ before checking each product in the span.
  refine ⟨f, δ, hf0, hf, hδ, Submodule.span_mono ?_
    (mem_span_derivative_products hPN (homogeneous_lift_exactWeight (fun _ => Nat.succ_pos _) hf) hIdeal)⟩
  rintro _ ⟨I, hBudget, A, hA, rfl⟩
  refine ⟨_, mem_familySpace_iff.2 ⟨fun j => ?_, fun v e he her => ?_⟩, A, hA, rfl⟩
  -- Project 11 · P.M55483 · lines 66–93
  -- The original slot bound is exactly 4t(l + 4).
  · have hSlot := derivative_weightAtMost I (hPdeg j)
    have hI0 : 0 ≤ indexWeight p (indicatorWeight {j}) I :=
      indexWeight_nonneg (fun l => by unfold indicatorWeight; split_ifs <;> norm_num) I
    refine mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hSlot a ha).trans ?_
    have hsub : ((8 * t * (h + 3) + 17 * t : ℕ) : ℝ) - ((4 * t * (h + 3) : ℕ) : ℝ) - (t : ℝ) =
        ((8 * (2 ^ h + 1) ^ 2 : ℕ) : ℝ) * (((h + 3 : ℕ) : ℝ) + ((4 : ℕ) : ℝ)) := by
      subst ht; push_cast; ring
    linarith
  · have hp : ¬ p ∣ e := Nat.not_dvd_of_pos_of_lt he (her.trans_lt hr)
    refine weaken_threshold (derivative_vanishingConditions (hVanish v e hp) I) ?_
    have hD : ((4 * t * (h + 3) : ℕ) : ℝ) =
        ((8 * (2 ^ h + 1) ^ 2 : ℕ) : ℝ) * ((h + 3 : ℕ) : ℝ) := by
      subst ht; push_cast; ring
    have hScaleCast : ((8 * (2 ^ h + 1) ^ 2 : ℕ) : ℝ) = 8 * (((2 ^ h : ℕ) : ℝ) + 1) ^ 2 := by
      push_cast; ring
    have hx : (1 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := by exact_mod_cast hDepthPos
    have hI0 : 0 ≤ indexWeight p 1 I := indexWeight_nonneg (fun _ => zero_le_one) I
    -- Each surviving derivative costs at most 4m + 3 in normalized weight.
    have hLoss : indexWeight p 1 I ≤ 4 * ((2 ^ h : ℕ) : ℝ) + 3 := by
      push_cast at hBudget ⊢
      linarith
    have heReal : (1 : ℝ) ≤ e := by exact_mod_cast he
    rw [hD, hScaleCast, Nat.cast_ofNat]
    set x : ℝ := ((2 ^ h : ℕ) : ℝ)
    -- Bound the loss by 4e(m + 2)(m + 1), which the allowance of 4e times the scale covers.
    have hCost : ((e : ℝ) + x + 1) * indexWeight p 1 I ≤ ((e : ℝ) * (x + 2)) * (4 * (x + 1)) :=
      mul_le_mul (by nlinarith) (by linarith) hI0 (by positivity)
    have hSlack : 0 ≤ (e : ℝ) * ((x + 1) * (7 * x + 6)) := by positivity
    linarith

end RationalAbcReading.Certificates
