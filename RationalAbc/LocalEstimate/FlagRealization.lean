import RationalAbc.LocalEstimate.BinomialShifts
import RationalAbc.LocalEstimate.ShearRepresentation
import RationalAbc.LocalEstimate.ReferenceFlags

/-!
# Constructing the third flag action

The two complementary cuts allow the same construction twice, first
on the resolution and then on its reflection. Reflection changes the
weight i to −i−1, so the two required binomial coefficients have
arguments −i and i+1. At parameter one both shears produce P. Their
agreement yields a representation with the required torus weights.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.LocalGeometry.LinearSystems
open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open SubmoduleModel Coordinates.GaussianGrid ValuedSpace LatticeFiltration
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

-- Project 11 · P.M33961 · line 32, before assembling the representation
def ShearPair.Admissible {G : IntegerResolution M} (S : ShearPair G) (T : M.Sub Unit) : Prop :=
  (∀ i, Stabilizes (G.π i) T) ∧ ∀ l, Stabilizes (S.down l) T ∧ Stabilizes (S.up l) T

-- Project 11 · P.M74278 · lines 17–39
theorem exists_shear_pair (G : IntegerResolution M) (P : ℤ → M.Sub Unit)
    (anti : Antitone P) (c₁ : ∀ i, IsCompl (P i) (G.below i))
    (c₂ : ∀ i, IsCompl (P i) (G.atLeast (-i)))
    (k₁ : ∀ (n : ℕ) j, (P j).mapEnd (G.diagonal (chooseWeight K (-1) 0 n)) ≤ P (j - n))
    (k₂ : ∀ (n : ℕ) j, (P j).mapEnd (G.diagonal (chooseWeight K 1 1 n)) ≤ P (j - n)) :
    ∃ S : ShearPair G, (∀ i, (G.atLeast i).mapEnd (S.u 1) = P i) ∧
      ∀ T, (∀ i, Stabilizes (G.π i) T) → (∀ i, T = T ⊓ P i ⊔ T ⊓ G.below i) →
        (∀ i, T = T ⊓ P i ⊔ T ⊓ G.atLeast (-i)) → S.Admissible T := by
  obtain ⟨U, u, hu⟩ := exists_adapted_shear G anti c₁ k₁
  obtain ⟨V, v, hv⟩ := exists_adapted_shear G.reflected anti
    (fun i => by rw [G.below_reflected]; exact c₂ i) fun n j => by
      have eq : (fun i => chooseWeight K (-1) 0 n (-i - 1)) = chooseWeight K 1 1 n := by
        funext i
        simp only [chooseWeight]
        congr 2
        ring
      rw [G.reflected_diagonal, eq]
      exact k₂ n j
  have lo : SignedShear G 1 U u := by
    refine ⟨Or.inl rfl, hu.zero, ?_, ?_, ?_, hu.add⟩
    · simpa only [one_mul] using hu.degree
    · simpa only [one_mul] using hu.block
    exact fun α i j hij => hu.triangular α i j (by omega)
  have hi : SignedShear G (-1) V v := by
    have shift (i : ℤ) (l : ℕ) :
        G.reflected.π (-i - 1 + l) = G.π (i + -1 * l) := congrArg G.π (by ring)
    refine ⟨Or.inr rfl, hv.zero, ?_, ?_, ?_, hv.add⟩
    · intro i l
      simpa only [G.reflected_proj, shift] using hv.degree (-i - 1) l
    · intro β i l
      simpa only [G.reflected_proj, shift] using hv.block β (-i - 1) l
    intro β i j hij
    simpa only [G.reflected_proj] using hv.triangular β (-i - 1) (-j - 1) (by omega)
  have join (i : ℤ) : (G.atLeast i).mapEnd (u 1) = (G.below (-i)).mapEnd (v 1) := by
    rw [hu.flag, ← G.atLeast_reflected, hv.flag]
  refine ⟨⟨U, V, u, v, lo, hi, join⟩, hu.flag, fun T hT h₁ h₂ => ⟨hT, fun l => ⟨hu.stable T hT h₁ l, ?_⟩⟩⟩
  exact hv.stable T (fun i => hT _) (fun i => by rw [G.below_reflected]; exact h₂ i) l

-- Project 11 · P.M93192 · lines 53–63
theorem realizes_of_shift (G : IntegerResolution M) (P : ℤ → M.Sub Unit)
    (anti : Antitone P) (c₁ : ∀ i, IsCompl (P i) (G.below i))
    (c₂ : ∀ i, IsCompl (P i) (G.atLeast (-i)))
    (shift : ∀ (n : ℕ) j, (P j).mapEnd (G.diagonal (chooseWeight K (-1) (-1) n)) ≤ P (j - n)) :
    RealizesThirdFlag G P := by
  obtain ⟨k₁, k₂⟩ := shifts_both G P anti shift
  obtain ⟨S, flag, _⟩ := exists_shear_pair G P anti c₁ c₂ k₁ k₂
  obtain ⟨ρ, act, hu⟩ := S.action
  exact ⟨ρ, act, fun i => by rw [hu, flag]⟩

-- Project 11 · P.M93192 · lines 47–63
/-- Supply the action required by sampled_flags from the continuous shift
estimate of P.M81604 lines 18–21. Only sampled values of β are used. -/
theorem sampled_third_flag {p : ℕ} [Fact p.Prime] (D : OnePoint (ZMod p) → M.UnitFiltration)
    (opp : ∀ v w, v ≠ w → D v ⊞₂ D w = 0)
    (one : ∀ a, (D (1 : ZMod p)).distribution {a} = 0)
    (shift : ∀ (j : ℕ) (G : IntegerResolution M),
      (∀ i : ℤ, G.atLeast i = (D (0 : ZMod p)).step (i / (p : ℝ) ^ j) ∧
        G.below i = (D OnePoint.infty).step (-(i / (p : ℝ) ^ j))) →
      ∀ (n : ℕ) (β : ℝ), ((D (1 : ZMod p)).step β).mapEnd (G.diagonal (chooseWeight K (-1) (-1) n)) ≤
        (D (1 : ZMod p)).step (β - n / (p : ℝ) ^ j))
    (j : ℕ) (G : IntegerResolution M)
    (hi : ∀ i : ℤ, G.atLeast i = (D (0 : ZMod p)).step (i / (p : ℝ) ^ j))
    (lo : ∀ i : ℤ, G.below i = (D OnePoint.infty).step (-(i / (p : ℝ) ^ j))) :
    RealizesThirdFlag G (fun i => (D (1 : ZMod p)).step (i / (p : ℝ) ^ j)) := by
  have pos : (0 : ℝ) < p ^ j := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j
  have left : IsOpposite (D (1 : ZMod p)) (D OnePoint.infty) := opp _ _ (by simp)
  have right : IsOpposite (D (1 : ZMod p)) (D (0 : ZMod p)) := opp _ _ (by simp)
  refine realizes_of_shift G _ (fun i i' h =>
    (D (1 : ZMod p)).anti (div_le_div_of_nonneg_right (Int.cast_le.2 h) pos.le)) ?_ ?_ ?_
  · intro i
    rw [lo]
    exact left.isCompl_of_no_atom (one _)
  · intro i
    rw [hi, Int.cast_neg, neg_div]
    exact right.isCompl_of_no_atom (one _)
  intro n i
  simpa only [Int.cast_sub, Int.cast_natCast, sub_div] using
    shift j G (fun i => ⟨hi i, lo i⟩) n (i / (p : ℝ) ^ j)

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
