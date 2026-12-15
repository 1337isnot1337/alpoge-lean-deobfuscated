import RationalAbc.BoxRenaming
import RationalAbc.LiftRecurrence

/-!
# Transfer a lift from one integer sample to all box samples

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M50577 and
P.M71891. The distinguished intermediate residue E₀ is more accurate
than the arbitrary E in the conclusion. This extra margin permits two
different uses of the union bound without changing the excluded primes.
-/

open MeasureTheory
noncomputable section
namespace RationalAbcReading.Preliminary
namespace ResidueSampling

-- P.M72875:20–22.
theorem Experiment.union_bound {X : Experiment} (h : X = Coordinates.experiment)
    {B C F : X.Ω → Prop} {b c : ℝ} (hb : X.probability B ≤ b) (hc : X.probability C ≤ c)
    (avoid : ∀ ω, ¬B ω → ¬C ω → ¬F ω) : X.probability F ≤ b + c := by
  subst X
  have sub : {ω | F ω} ⊆ {ω | B ω} ∪ {ω | C ω} := by
    intro ω hf
    by_contra hn
    exact avoid ω (fun x => hn (Or.inl x)) (fun x => hn (Or.inr x)) hf
  exact (measureReal_mono (μ := Coordinates.measure) sub).trans
    ((measureReal_union_le _ _).trans (add_le_add hb hc))

-- P.M50577:30–37. Transport both maps by the same change of coordinates.
theorem Reindexes.residue {X : Experiment} {h : X = Coordinates.experiment}
    {r : X.Ω → X.Ω} {q : ℕ} [NeZero q] {L : X.Ω → ℤ} {E : X.Ω → ZMod q} {δ : ℝ}
    (hr : Reindexes h r) (hl : X.localMap L) (he : X.uniform E)
    (close : X.probability (fun ω => E ω ≠ (L ω : ZMod q)) ≤ δ) :
    X.uniform (E ∘ r) ∧ X.probability (fun ω => E (r ω) ≠ (L (r ω) : ZMod q)) ≤ δ := by
  subst X
  obtain ⟨g, I, hg, hr⟩ := hr
  change r = ⇑g at hr
  subst r
  change Coordinates.Uniform E at he
  obtain ⟨J, a, b⟩ := Coordinates.common_support he.1 hl
  have bad : Coordinates.IsLocal (fun ω => E ω ≠ (L ω : ZMod q)) :=
    ⟨J, fun _ _ eq => by simp only [a eq, b eq]⟩
  exact ⟨he.rename hg, (Coordinates.probability_rename bad hg).le.trans close⟩

end ResidueSampling
namespace Levels
open ResidueSampling

variable {A : ArithmeticData} {G : Geometry A} {K : Cutoffs G} {n j : ℕ} {J t l : ℝ} {T : Target A n J}

/-- P.M50577:21–24 with the candidate included. Separate the excluded
fraction ς from the distance e, since only e changes during transfer. -/
def AtSample (K : Cutoffs G) (T : Target A n J) (t : ℝ) (j : ℕ) (ς e D : ℝ)
    (L : A.Ω → ℤ) : Prop :=
  ∃ (y : A.Global) (bad : Finset ℕ), Candidate K y (t + 1) D ∧
    (bad.card : ℝ) ≤ ς * primeCount J ∧ ∀ (P : Nat.Primes) h₁ h₂, P.1 ∉ bad →
      ∀ E : A.Ω → ZMod ((P : ℕ) ^ n), A.uniform E →
      A.probability (fun ω => E ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4 →
      A.distance P (A.reduce P y) (T P h₁ h₂ j E) ≤ e

/-- Geometric inputs for transfer at a fixed order. The first is the
isometric action on reductions and targets, projected to distances.
The second is the local continuity estimate used in P.M50577:82–91. -/
structure TransportLaws (X : fromArithmetic A = Coordinates.experiment)
    (K : Cutoffs G) (T : Target A n J) (t l : ℝ) (j : ℕ) : Prop where
  action : ∀ (r : Equiv.Perm A.Ω), Reindexes X r → Reindexes X r.symm →
    ∀ {y D}, Candidate K y (t + 1) D → ∃ y', Candidate K y' (t + 1) D ∧
      ∀ (P : Nat.Primes) h₁ h₂ (E : A.Ω → ZMod ((P : ℕ) ^ n)), A.uniform E →
        A.distance P (A.reduce P y') (T P h₁ h₂ j E) =
          A.distance P (A.reduce P y) (T P h₁ h₂ j (E ∘ r.symm))
  continuity : ∀ (P : Nat.Primes) h₁ h₂ (E₀ E : A.Ω → ZMod ((P : ℕ) ^ n)),
    A.uniform E₀ → A.uniform E → A.probability (fun ω => E₀ ω ≠ E ω) ≤ J⁻¹ ^ 3 →
      A.distance P (T P h₁ h₂ j E₀) (T P h₁ h₂ j E) ≤ l⁻¹

-- P.M71891:22–31 with the two probability estimates of P.M50577:56–91.
theorem AtSample.transfer {X : fromArithmetic A = Coordinates.experiment}
    {ς e ε z D : ℝ} {L : A.Ω → ℤ} (a : AtSample K T t j ς e D L)
    (laws : TransportLaws X K T t l j) (hJ : 4 ≤ J)
    (test : (fromArithmetic A).BoxTest J z L) (samples : SamplesAt A n J z)
    (fraction : ς ≤ ε) (dist : e + l⁻¹ ≤ ε) : Fits K T t j z ε D := by
  intro L' test'
  obtain ⟨r, hr, hi, moved⟩ := Experiment.align_box X test test'
  obtain ⟨y, bad, cand, card, near⟩ := a
  obtain ⟨y', cand', action⟩ := laws.action r hr hi cand
  refine ⟨y', bad, cand', card.trans (mul_le_mul_of_nonneg_right fraction (by positivity)), ?_⟩
  intro P h₁ h₂ hgood E he close
  obtain ⟨E₀, he₀, tight⟩ := (samples L' test').2 P h₁ h₂
  have pos : 0 ≤ J⁻¹ := by positivity
  have small : J⁻¹ ≤ 1 / 4 := by rw [one_div]; gcongr
  have back : A.probability (fun ω => E₀ ω ≠ (L (r ω) : ZMod _)) ≤ J⁻¹ ^ 4 := by
    refine (Experiment.union_bound X (F := fun ω => E₀ ω ≠ (L (r ω) : ZMod _)) tight moved fun ω h k => ?_).trans ?_
    · rw [not_not] at h k ⊢
      rw [h, k]
    · nlinarith [mul_le_mul_of_nonneg_left small (pow_nonneg pos 4)]
  obtain ⟨hu, hb⟩ := hi.residue (hr.local_map test.1) he₀ back
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hb
  have pair : A.probability (fun ω => E₀ ω ≠ E ω) ≤ J⁻¹ ^ 3 := by
    refine (Experiment.union_bound X (F := fun ω => E₀ ω ≠ E ω) tight close fun ω h k => ?_).trans ?_
    · rw [not_not] at h k ⊢
      rw [h, k]
    · nlinarith [mul_le_mul_of_nonneg_left small (pow_nonneg pos 4),
        mul_le_mul_of_nonneg_left small (pow_nonneg pos 3), pow_nonneg pos 3]
  have first := near P h₁ h₂ hgood (E₀ ∘ r.symm) hu hb
  rw [← action P h₁ h₂ E₀ he₀] at first
  exact (G.local_triangle P _ _ _).trans
    ((add_le_add first (laws.continuity P h₁ h₂ E₀ E he₀ he pair)).trans dist)

end Levels
end RationalAbcReading.Preliminary
