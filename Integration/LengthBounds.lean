import Integration.LocalWords
import RationalAbc.RuleRescaling
import P.M67108

/-!
# Transport the five length bounds to the reading edition

The upper estimate evaluates a finite join of point tests. The lower
estimate quantifies over all bounded constraint words of a given size.
The conversion must therefore respect both the join and the restrictions
on each word, as well as its truncated polynomial subspace.
-/

noncomputable section

namespace RationalAbcReading.Original

open w439130 w439130.w873140
open w357961.w560388 (w689164)
open LocalEstimate Preliminary

variable {ι V : Type}

-- Project 11 · P.M67108 · lines 27–31 · adapted
theorem write_jointTest (w : V) (ws : List V) (T : Finset ι) (c : ℝ) :
    writeConstraints (jointTest w ws T c) = w213154 w ws T c := by
  induction ws with
  | nil => rfl
  | cons v ws ih => exact congrArg (w689164.sup (.atom (.t v T c))) ih

theorem write_rescaleConstraint (e : ℝ) (K : LatticeExpression (Constraint ι V)) :
    writeConstraints (K.map (rescaleConstraint e)) = (writeConstraints K).map (w300223 e) := by
  induction K with
  | atom a => cases a <;> rfl
  | sup x y hx hy => exact congrArg₂ w689164.sup hx hy
  | inf x y hx hy => exact congrArg₂ w689164.inf hx hy

-- Project 11 · P.M52671 · lines 14–17 · adapted
theorem write_leafCount (K : LatticeExpression (Constraint ι V)) :
    w357961.w560388.w779380.w756867 (writeConstraints K) = leafCount K := by
  induction K with
  | atom a => cases a <;> rfl
  | sup x y hx hy => exact congrArg₂ (· + ·) hx hy
  | inf x y hx hy => exact congrArg₂ (· + ·) hx hy

-- Project 11 · P.M56484 · lines 18–22 · adapted
theorem write_bounded (k : ℕ) (K : LatticeExpression (Constraint ι V)) :
    (writeConstraints K).v783589 (w667447.v364617 k) ↔ K.All (Constraint.Bounded k) := by
  induction K with
  | atom a => cases a <;> rfl
  | sup x y hx hy => exact and_congr hx hy
  | inf x y hx hy => exact and_congr hx hy

-- Project 11 · P.M67108 · lines 37–51 · adapted
theorem read_lengthBounds [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) (N e : ℝ) (k : ℕ) (y : V → ι → ℤ)
    (len : w689164 (w667447 ι V) → w689164 (w667447 ι V) → ℝ)
    (h : w877795 p dep N e k y len) :
    LengthBounds p dep N e k y fun x x' => len (writeConstraints x) (writeConstraints x') := by
  refine ⟨fun _ _ => h.nonneg _ _, fun _ _ _ => h.triangle _ _ _,
    fun _ _ _ => h.inf_le _ _ _, ?_, ?_⟩
  · intro z w ws T T' a c hT hTT hyp
    rw [write_jointTest]
    exact h.upper z w ws T T' a c hT hTT hyp
  · intro z T a K F hT ha hK hk hF hyp
    refine h.lower z T a (writeConstraints K) F hT ha ((write_bounded k K).2 hK)
      ((write_leafCount K).trans_le hk) hF ?_
    intro G hG
    obtain ⟨hFG, hmem⟩ := hyp G hG
    refine ⟨hFG, ?_⟩
    rw [read_truncated, read_writeConstraints]
    exact hmem

-- Project 11 · P.M67108 · lines 54–61 · adapted
-- The same scale is used for both arguments of the length. Move the
-- change of cutoff through the conversion before applying the bounds.
theorem read_scaled_lengthBounds [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) (N e : ℝ) (k : ℕ) (y : V → ι → ℤ) (F : ℝ)
    (len : w689164 (w667447 ι V) → w689164 (w667447 ι V) → ℝ)
    (h : w877795 p dep N e k y fun x x' => F * len (x.map (w300223 e)) (x'.map (w300223 e))) :
    LengthBounds p dep N e k y fun x x' =>
      F * len (writeConstraints (x.map (rescaleConstraint e))) (writeConstraints (x'.map (rescaleConstraint e))) := by
  simp only [write_rescaleConstraint]
  exact read_lengthBounds p dep N e k y _ h

-- Project 11 · P.M67108 · lines 54–61 · adapted
-- The estimate must hold for every witness and every y. The witness
-- type depends on p, n, dep and σ. The length function receives the
-- representatives y separately, after the witness.
structure WordLengthModel where
  Witness : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] [NeZero p],
    ℕ → (ι → ℕ) → ℝ → Type 1
  length : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [NeZero p]
    {n : ℕ} {dep : ι → ℕ} {σ : ℝ}, w357961.w560388.w816080 → Witness p n dep σ →
    ∀ {V : Type}, (V → ι → ℤ) → w689164 (w667447 ι V) → w689164 (w667447 ι V) → ℝ

namespace WordLengthModel

variable (D : WordLengthModel)

def toReading : LocalLengthModel where
  Witness := @D.Witness
  length := by
    intro ι _ _ p _ _ n dep σ s w V y x x'
    exact D.length ⟨s.A, s.ε, s.A_pos, s.ε_pos⟩ w y (writeConstraints x) (writeConstraints x')

def Estimate : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n c E : ℕ), Nonempty ι →
    (∀ l, 0 < dep l ∧ dep l ≤ n) → Fintype.card ι ≤ c → 4 ≤ E →
    ∃ s : w357961.w560388.w816080, s.A ≤ auxiliaryHeight c n E ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧
      1 ≤ auxiliaryHeight c n E * s.N ∧
      ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (σ : ℝ) (w : D.Witness p n dep σ)
        {V : Type} (y : V → ι → ℤ) (k : ℕ), 0 < k →
        ((k + 1) * auxiliaryHeight c n E ^ 2 : ℕ) ≤ σ → σ ^ 3 ≤ p →
        w877795 p dep ((1 - 1 / E) * (s.N * σ)) (1 / E) k y fun x x' =>
          auxiliaryHeight c n E * D.length s w y (x.map (w300223 (1 / E))) (x'.map (w300223 (1 / E)))

theorem read_estimate (h : D.Estimate) : LocalLengthEstimate D.toReading := by
  intro ι _ _ dep n c E hι hdep hc hE
  obtain ⟨s, hA, hε, hN, hFN, bounds⟩ := h dep n c E hι hdep hc hE
  refine ⟨⟨s.A, s.ε, s.w722946, s.ε_pos⟩, hA, hε, hN, hFN, ?_⟩
  intro p _ _ σ w V y k hk hσ hp
  exact read_scaled_lengthBounds p dep _ _ k y (auxiliaryHeight c n E) (D.length s w y)
    (bounds p σ w y k hk hσ hp)

end WordLengthModel

end RationalAbcReading.Original
