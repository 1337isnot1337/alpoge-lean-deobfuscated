import RationalAbc.Elimination.ClosedSupportDerivative
import RationalAbc.Elimination.Support
import RationalAbc.Elimination.EliminateVariable
import RationalAbc.Elimination.IrreducibleFactor
import RationalAbc.Elimination.LevelZeroStrict
import RationalAbc.Elimination.OneSlotCriterion

/-!
# Eliminating a positive Witt coordinate

Project 11, P.M00775 and P.M81542. Original mathematics by Alpöge–Anonymous–Claude.
Suppose no nonzero polynomial in the enlarged derivative ideal avoids y
while staying in S. Enlarge the ideal to a prime still disjoint from the
multiplicative set of these polynomials. Extract an irreducible F in this
prime. It must use y. A nonzero derivative G at level zero belongs to the
same prime because the differentiation index weighs at most one p-th of the weight of y.
Its weight drop prevents F from dividing it. Eliminating y from the pair
then contradicts disjointness.

The power bound is a separate input. This argument removes an arbitrary
positive-level coordinate. Choosing a maximal level to preserve closure
for the next step is the job of the induction.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates
noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M00775 · lines 12–13
def HasSupportedElement {K : Type} [Field K] {r n : ℕ} (J : Ideal (WittCoordinatePolynomial K (constantDepth r n))) (S : Set (WittCoordIdx (constantDepth r n))) : Prop :=
  ∃ R ∈ J, R ≠ 0 ∧ R ∈ supported K S

-- Project 11 · P.M00775 · lines 28–32
def ClosedSupportPowerBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] (r m : ℕ) (S : Set (WittCoordIdx (constantDepth r (m + 1))))
    (Q : WittCoordinatePolynomial K (constantDepth r (m + 1))) (c : ℝ) (γ δ e : ℕ), ClosedCoordinateSupport S → Q ∈ weightAtMost p _ K 1 γ → 0 < δ → δ ≤ γ → γ + 1 ≤ e * δ →
    HasSupportedElement (derivativeIdeal p c Q) S → ∃ (ρ : ℕ) (R : WittCoordinatePolynomial K (constantDepth r (m + 1))), 0 < ρ ∧ R ≠ 0 ∧ R ∈ supported K S ∧
      R ∈ derivativeIdeal p (c + δ) Q ^ ρ ∧ R ∈ weightAtMost p _ K 1 (γ * Sᶜ.ncard.factorial * e ^ Sᶜ.ncard * ρ : ℕ)

-- Project 11 · P.M00775 · lines 52–56
def CoordinateRemoval : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (r m : ℕ)
    (S : Set (WittCoordIdx (constantDepth r (m + 1)))) (y : WittCoordIdx (constantDepth r (m + 1))) (Q : WittCoordinatePolynomial K (constantDepth r (m + 1))) (c : ℝ) (γ δ e : ℕ),
    ClosedCoordinateSupport S → y.1.2 ≠ 0 → Q ∈ weightAtMost p _ K 1 γ → 0 < δ → δ ≤ γ → γ + 1 ≤ e * δ →
    Sᶜ.ncard.factorial * e ^ (Sᶜ.ncard + 1) ≤ p → HasSupportedElement (derivativeIdeal p c Q) S → HasSupportedElement (derivativeIdeal p (c + 2 * δ) Q) (S \ {y})

-- Project 11 · P.M00775 · lines 87–88
def CoordinateRemovalReduction : Prop := DerivativePreservesClosedSupport → DivisorPreservesSupport → EliminateVariableFromPair → ProductWeightExtremes → ClosedSupportPowerBound →
  IdealPowerDerivativeBound → IrreducibleFactorCriterion → NonzeroLevelZeroDerivative → CoordinateRemoval

-- Project 11 · P.M81542 · lines 9–18
private theorem supported_erase_unused {σ K : Type} [Field K] {S : Set σ} {y : σ} {F : MvPolynomial σ K}
    (hF : F ∈ supported K S) (h : ∀ a ∈ F.support, a y = 0) : F ∈ supported K (S \ {y}) := by
  classical
  rw [MvPolynomial.mem_supported] at hF ⊢
  intro x hx
  refine ⟨hF hx, fun hxy => ?_⟩
  rw [Set.mem_singleton_iff] at hxy
  subst hxy
  obtain ⟨a, ha, hxa⟩ := (mem_vars_iff_mem_support x).1 hx
  exact (Finsupp.mem_support_iff.1 hxa) (h a ha)

-- Project 11 · P.M81542 · lines 20–26
private theorem level_weight_gap {p : ℕ} [Fact p.Prime] {r n : ℕ} {v y : WittCoordIdx (constantDepth r n)} (hv : v.1.2 = 0)
    (hy : y.1.2 ≠ 0) : (p : ℝ) * coordWeight p v ≤ coordWeight p y := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  simp only [coordWeight, constantDepth, hv, zero_add, pow_one]
  rw [← mul_div_assoc, ← pow_two]
  gcongr
  all_goals first | exact hp | omega

-- Project 11 · P.M81542 · lines 28–35
private theorem weight_le_of_exponent_ne_zero {p : ℕ} [Fact p.Prime] {r n : ℕ} {y : WittCoordIdx (constantDepth r n)} {a : WittMultiIndex (constantDepth r n)}
    (ha : a y ≠ 0) : coordWeight p y ≤ indexWeight p 1 a := by
  have h := indexWeight_add (p := p) 1 (Finsupp.single y (a y)) (a.erase y)
  rw [Finsupp.single_add_erase, unitWeight_single] at h
  have h1 : (1 : ℝ) ≤ a y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ha
  have h2 := unitWeight_nonneg (p := p) (a.erase y)
  have h3 := coordWeight_pos (p := p) y
  nlinarith

-- Project 11 · P.M81542 · lines 37–116
theorem remove_higher_coordinate : CoordinateRemovalReduction := by
  intro derivStable dvd two ext pow idealBound chooseFactor levelZero p _ K _ _ _ r m S y Q c γ δ e hS hy hQ hδ hstep he hp hfound
  classical
  by_contra hnot
  let M : Submonoid (WittCoordinatePolynomial K (constantDepth r (m + 1))) :=
    { carrier := {x | x ∈ supported K (S \ {y}) ∧ x ≠ 0}
      mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2 hb.2⟩
      one_mem' := ⟨one_mem _, one_ne_zero⟩ }
  have hdisj : Disjoint (derivativeIdeal p (c + 2 * δ) Q : Set (WittCoordinatePolynomial K (constantDepth r (m + 1)))) M :=
    Set.disjoint_left.2 fun x hx hxM => hnot ⟨x, hx, hxM.2, hxM.1⟩
  obtain ⟨q, hq, hsub, havoid⟩ := Ideal.exists_le_prime_disjoint _ M hdisj
  have hout : ∀ x ∈ q, x ∈ supported K (S \ {y}) → x = 0 := fun x hx hxS => by
    by_contra h0
    exact Set.disjoint_left.1 havoid hx ⟨hxS, h0⟩
  obtain ⟨ρ, R, hρ, hR, hRS, hpower, hbudget⟩ := pow p K r m S Q c γ δ e hS hQ hδ hstep he hfound
  have hDerivs : DerivativesInIdeal p q (ρ * δ) R := by
    refine idealBound p K r (m + 1) q Q R (c + δ) δ ρ hρ ?_ hpower
    have hc : (c + δ + δ : ℝ) = c + 2 * δ := by ring
    rw [hc]
    exact hsub
  have hweight : R ∈ weightAtMost p _ K 1 (p * (ρ * δ)) := by
    set N := Sᶜ.ncard
    have key : γ * N.factorial * e ^ N ≤ p * δ :=
      calc γ * N.factorial * e ^ N ≤ (e * δ) * (N.factorial * e ^ N) := by
            rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
        _ = δ * (N.factorial * e ^ (N + 1)) := by ring
        _ ≤ δ * p := Nat.mul_le_mul_left _ hp
        _ = p * δ := by ring
    have hnat : γ * N.factorial * e ^ N * ρ ≤ p * (ρ * δ) :=
      calc γ * N.factorial * e ^ N * ρ ≤ p * δ * ρ := Nat.mul_le_mul_right _ key
        _ = p * (ρ * δ) := by ring
    have hreal : ((γ * N.factorial * e ^ N * ρ : ℕ) : ℝ) ≤ p * (ρ * δ) := by exact_mod_cast hnat
    exact mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hbudget a ha).trans hreal
  obtain ⟨F, hirr, hdvd, hfactor⟩ := chooseFactor p K r (m + 1) q R (ρ * δ) hq hR hweight hDerivs
  have hF0 : F ≠ 0 := hirr.ne_zero
  have hFS : F ∈ supported K S := dvd _ K S F R hR hRS hdvd
  have hne : F.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hF0)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hFq : F ∈ q := by
    obtain ⟨a, ha⟩ := hne
    have h := hfactor a ha 0 (by
      rw [Certificates.indexWeight_zero]
      exact div_nonneg (unitWeight_nonneg a) hp0.le)
    rwa [derivative_zero, Module.End.one_apply] at h
  obtain ⟨a, ha, hay⟩ : ∃ a ∈ F.support, a y ≠ 0 := by
    by_contra h
    push Not at h
    exact hF0 (hout F hFq (supported_erase_unused hFS h))
  obtain ⟨v, hv0, hneG⟩ := levelZero p K r (m + 1) F hirr
  set G := wittDerivative p K (Finsupp.single v 1) F with hG
  have hsingle : indexWeight p 1 (Finsupp.single v 1) = coordWeight p v := by
    rw [unitWeight_single, Nat.cast_one, one_mul]
  have hGq : G ∈ q := by
    refine hfactor a ha _ ?_
    rw [hsingle, le_div_iff₀ hp0, mul_comm]
    exact (level_weight_gap hv0 hy).trans (weight_le_of_exponent_ne_zero hay)
  have hGS : G ∈ supported K S := derivStable p K r (m + 1) S hS _ F hFS
  have hnodiv : ¬ F ∣ G := by
    rintro ⟨H, hH⟩
    obtain ⟨a₁, ha₁, ht⟩ := Finset.exists_mem_eq_sup' hne (indexWeight p 1)
    have hmaxF : F ∈ weightAtMost p _ K 1 (F.support.sup' hne (indexWeight p 1)) :=
      mem_weightAtMost_iff.2 fun b hb => Finset.le_sup' (indexWeight p 1) hb
    have hmaxG := derivative_weightAtMost (Finsupp.single v 1) hmaxF
    have hneH : H ≠ 0 := by
      rintro rfl
      exact hneG (by rw [hH, mul_zero])
    obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hneH)
    obtain ⟨d, hd, hle⟩ := (ext _ K (fun u => (1 : Fin r → ℝ) u.1.1 * coordWeight p u) F H a₁ ha₁ b hb).2
    change indexWeight p 1 a₁ + indexWeight p 1 b ≤ indexWeight p 1 d at hle
    rw [← hH] at hd
    have hdBound := mem_weightAtMost_iff.1 hmaxG d hd
    rw [hsingle, ht] at hdBound
    have := unitWeight_nonneg (p := p) b
    have := coordWeight_pos (p := p) v
    linarith
  obtain ⟨H, hspan, hneH, hHS⟩ := two _ K S y F G hirr hFS hGS hnodiv
  have hHq : H ∈ q := (Ideal.span_le.2 (by
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hFq, hGq⟩)) hspan
  exact hneH (hout H hHq hHS)

end RationalAbcReading.Elimination
