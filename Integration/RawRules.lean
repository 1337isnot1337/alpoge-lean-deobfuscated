import Integration.LengthBounds

/-!
# Reading a system of local rules

Write the rules in the language of project 11 to apply its estimate.
Each factor keeps its slot and coefficient. Only the word on which its
length is measured changes. The comparison of the two sides of a rule
is independent of how the lengths were obtained.
-/

noncomputable section

namespace RationalAbcReading.Original

open w439130 w439130.w873140 w439130.E
open w357961.w560388 (w689164 w816080)
open LocalEstimate Preliminary
open w439130.E.w541061 renaming v724991 → OriginalRuleSize
open w439130.E renaming w077423 → OriginalAdmissibleData
open w439130.w873140 renaming w903476 → OriginalRuleInequalities

variable {ι V : Type}

-- Project 11 · P.M56484 · lines 37–63 · adapted
def writeFactor (f : Factor ι V) : w793557 ι V :=
  ⟨f.ϖ, f.g, writeConstraints f.P⟩

def writeRule (r : Rule ι V) : v922959 ι V :=
  ⟨r.z, r.T, r.θ, r.ω, r.γ, r.pl.map writeFactor⟩

abbrev writeSystem (T : RuleSystem) : w673368 where
  ι := T.ι
  V := T.V
  fin := T.fin
  dec := T.dec
  k := T.k
  n := T.n
  dep := T.dep
  τ := T.τ
  o := T.o
  small := T.small
  rules := T.rules.map writeRule

-- Project 11 · P.M56484 · lines 49–50 · adapted
theorem write_target (o : V) (r : Rule ι V) :
    (writeRule r).K o = writeConstraints (r.K o) := by
  obtain ⟨z, T, θ, ω, γ, pl⟩ := r
  induction pl with
  | nil => rfl
  | cons f fs ih =>
    exact congrArg (w689164.sup (.inf (writeConstraints f.P) (.atom (.t o {f.ϖ} (f.g + θ))))) ih

-- Project 11 · P.M56484 · lines 18–26 · adapted
theorem write_supported (k : ℕ) (A : Set V) (x : LatticeExpression (Constraint ι V)) :
    (writeConstraints x).v783589 (fun a => a.v364617 k ∧ a.w231743 A) ↔
      x.All (fun a => a.Bounded k ∧ a.Supported A) := by
  induction x with
  | atom a => cases a <;> rfl
  | sup x y hx hy => exact and_congr hx hy
  | inf x y hx hy => exact and_congr hx hy

-- Project 11 · P.M56484 · lines 66–76 · adapted
theorem write_wellFormed {T : RuleSystem} (h : T.WellFormed) : (writeSystem T).v855993 := by
  refine ⟨h.card, h.ne, h.dep, h.tau, h.zero, ?_, ?_⟩
  · simpa only [writeSystem, List.map_map, Function.comp_def, write_target, write_leafCount] using h.size
  · intro r hmem
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨hS, hK, hf⟩ := h.rule r hr
    refine ⟨(write_bounded T.k r.S).mpr hS, ?_, ?_⟩
    · rw [write_target]
      exact (write_supported T.k T.small _).mpr hK
    · intro f hfmem
      obtain ⟨f, hmem, rfl⟩ := List.mem_map.mp hfmem
      exact hf f hmem

-- Project 11 · P.M64596 · lines 59–66 · adapted
theorem write_size {T : RuleSystem} {s : LocalParameters} {m : ℕ} (h : RuleSize T s m) :
    OriginalRuleSize (writeSystem T) ⟨s.A, s.ε, s.A_pos, s.ε_pos⟩ m :=
  ⟨write_wellFormed h.wf, h.tau, h.k, h.A, h.e, h.N, h.N_lower⟩

-- Project 11 · P.M44363 · lines 14–21 · adapted
theorem write_admissible {T : RuleSystem} {Q : ℕ} {J : ℝ} {q : ℕ}
    {y : T.V → T.ι → ℤ} {e : T.V → T.ι → ℕ} (h : AdmissibleData T Q J q y e) :
    OriginalAdmissibleData (writeSystem T) Q J q y e := by
  refine ⟨h.zero, h.adm, h.small, ?_, ?_⟩
  · intro r hmem
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmem
    exact h.wt r hr
  · intro r hmem
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨hpos, hcop⟩ := h.factors r hr
    constructor
    · intro f hfmem
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hfmem
      exact hpos f hf
    · exact List.pairwise_map.mpr hcop

-- Project 11 · P.M67108 · lines 63–68 · adapted
theorem read_ruleInequalities (T : RuleSystem) (threshold : T.V → ℝ)
    (len : w689164 (w667447 T.ι T.V) → w689164 (w667447 T.ι T.V) → ℝ)
    (dp : T.V → T.ι → ℝ) (u η : ℝ)
    (h : OriginalRuleInequalities (writeSystem T) threshold len dp u η) :
    RuleInequalities T threshold (fun x y => len (writeConstraints x) (writeConstraints y)) dp u η := by
  intro r hr
  have hrule := h (writeRule r) (List.mem_map.mpr ⟨r, hr, rfl⟩)
  rw [write_target] at hrule
  simp only [writeRule, List.map_map, Function.comp_def] at hrule
  exact hrule

namespace WordLengthModel

variable (D : WordLengthModel)

-- Project 11 · P.M67108 · lines 69–76 and 86–87 · adapted
-- Keep the quantifiers over q, the data, p, the witness and the
-- representatives in that order. Only bundle the geometric data.
def RuleEstimate (L : ℕ → ℕ → ℕ) : Prop :=
  ∀ (T : w673368) (t : T.V → ℝ) (s : w816080) (m : ℕ) (J : ℝ),
    OriginalRuleSize T s m → (∀ r ∈ T.rules, 0 ≤ t r.z ∧ t r.z ≤ T.k) →
    L T.n m ≤ J → ∀ M : ℤ, M ≠ 0 → v023688 M ≤ m * J →
    ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, OriginalAdmissibleData T (L T.n m) J q y e →
      ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (σ : ℝ) (w : D.Witness p T.n T.dep σ),
        ¬ (p : ℤ) ∣ q * M ∧ m ≤ σ ∧ σ ^ 3 ≤ p ∧
        ∀ y', (∀ v, w093809 q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
          OriginalRuleInequalities T t (D.length s w y') (fun v l => v023688 (y v l) / J) 0 (1 / m)

theorem read_ruleEstimate {L : ℕ → ℕ → ℕ} (h : D.RuleEstimate L) : RawRuleEstimate D.toReading L := by
  intro T t s m J hsize ht hJ M hM hMJ
  have ht' : ∀ r ∈ (writeSystem T).rules, 0 ≤ t r.z ∧ t r.z ≤ T.k := by
    intro r hmem
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmem
    exact ht r hr
  obtain ⟨q, hq, hqM, hqJ, choose⟩ := h (writeSystem T) t _ m J (write_size hsize) ht' hJ M hM hMJ
  refine ⟨q, hq, hqM, hqJ, ?_⟩
  intro y e hy
  obtain ⟨p, hp, hp0, σ, w, hpM, hm, hσ, rules⟩ := choose y e (write_admissible hy)
  refine ⟨p, hp, hp0, σ, w, hpM, hm, hσ, ?_⟩
  intro y' hy'
  exact read_ruleInequalities T t _ _ _ _ (rules y' hy')

end WordLengthModel

end RationalAbcReading.Original
