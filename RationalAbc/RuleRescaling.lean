import RationalAbc.PreliminaryRules
import RationalAbc.LocalEstimate.Choice

/-!
# Rescaling the rules before selecting the two primes

Fix e = 1/E and F = auxiliaryHeight c n E. At the larger parameter
m = (k + 1) F² the raw rule inequality has error 1/m. Rescale the
point thresholds and the weight cuts in opposite directions. This
turns the raw inequality into the one at scale k, with a loss of 2e
in its coefficient and error at most 1/k.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer

noncomputable section

namespace RationalAbcReading.Preliminary

section
variable {α β : Type}
open LatticeExpression

-- Project 11 · P.M41727 · lines 93–97
theorem bind_joinList (g : α → LatticeExpression β) (x₀ : LatticeExpression α) (l : List (LatticeExpression α)) :
    (joinList x₀ l).bind g = joinList (x₀.bind g) (l.map (LatticeExpression.bind g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (LatticeExpression.sup _) ih

end

-- Project 11 · P.M52671 · lines 18–22
theorem leafCount_map {α β : Type} (f : α → β) (x : LatticeExpression α) : leafCount (x.map f) = leafCount x := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => exact congrArg₂ (· + ·) ih ih'
  | inf x y ih ih' => exact congrArg₂ (· + ·) ih ih'

-- Project 11 · P.M56765 · lines 10–102
section RuleRescaling
variable {ι V : Type} {e : ℝ}

def rescaleRule (e : ℝ) (r : Rule ι V) : Rule ι V :=
  { r with
    θ := (1 - e) * r.θ - e
    γ := (1 - e) * r.γ + e
    pl := r.pl.map fun f => ⟨f.ϖ, (1 - e) * f.g, f.P.map (rescaleConstraint e)⟩ }

-- At a factor the new g and θ combine to exactly the mapped threshold.
theorem rescaleRule_target (o : V) (r : Rule ι V) : (rescaleRule e r).K o = (r.K o).map (rescaleConstraint e) := by
  unfold Rule.K LatticeExpression.map
  rw [bind_joinList, List.map_map]
  refine congrArg _ ((List.map_map ..).trans (List.map_congr_left fun f _ => ?_))
  show _ ⊓ LatticeExpression.atom (Constraint.atPoint o {f.ϖ} ((1 - e) * f.g + ((1 - e) * r.θ - e))) =
    _ ⊓ LatticeExpression.atom (Constraint.atPoint o {f.ϖ} ((1 - e) * (f.g + r.θ) - e))
  rw [mul_add, add_sub_assoc]
  rfl

theorem rescale_threshold_bounds {θ k : ℝ} (he : 0 ≤ e) (he_quarter : e ≤ 1 / 4) (h : 2 * e ≤ θ) (h' : θ ≤ k) :
    0 ≤ (1 - e) * θ - e ∧ (1 - e) * θ - e ≤ k := ⟨by nlinarith, by nlinarith⟩

theorem rescale_bounded {k : ℕ} {A : Set V} (he : 0 ≤ e) (he_quarter : e ≤ 1 / 4) (hk : 1 ≤ k) {x : LatticeExpression (Constraint ι V)}
    (h : x.All fun a => a.Bounded k ∧ a.Supported A) (h' : x.All (ThresholdAtLeast (2 * e))) :
    (x.map (rescaleConstraint e)).All fun a => a.Bounded k ∧ a.Supported A := by
  induction x with
  | atom a =>
    cases a with
    | atPoint z T θ => exact ⟨⟨h.1.1, rescale_threshold_bounds he he_quarter h' h.1.2.2⟩, h.2⟩
    | weightCut ω γ =>
      have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
      obtain ⟨⟨h₁, h₂, h₃, h₄⟩, -⟩ := h
      exact ⟨⟨h₁, h₂, by nlinarith, by nlinarith⟩, trivial⟩
  | sup x y ih ih' => exact ⟨ih h.1 h'.1, ih' h.2 h'.2⟩
  | inf x y ih ih' => exact ⟨ih h.1 h'.1, ih' h.2 h'.2⟩
end RuleRescaling

@[reducible] def rescaleSystem (e : ℝ) (T : RuleSystem) : RuleSystem := { T with rules := T.rules.map (rescaleRule e) }

variable {T : RuleSystem} {threshold : T.V → ℝ} {e : ℝ}

theorem rescale_wellFormed (wf : T.WellFormed) (he : 0 ≤ e) (he_quarter : e ≤ 1 / 4) (sp : Separated T threshold e) : (rescaleSystem e T).WellFormed := by
  refine ⟨wf.card, wf.ne, wf.dep, wf.tau, wf.zero, ?_, fun r' hr' => ?_⟩
  · refine le_trans (le_of_eq (congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun r _ => ?_)))) wf.size
    exact (congrArg leafCount (rescaleRule_target T.o r)).trans (leafCount_map _ _)
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    obtain ⟨h₁, h₂, h₃⟩ := wf.rule r hr
    obtain ⟨-, -, s₁, s₂⟩ := sp r hr
    refine ⟨⟨h₁.1, rescale_threshold_bounds he he_quarter s₁ h₁.2.2⟩, ?_, fun f' hf' => ?_⟩
    · rw [rescaleRule_target]
      exact rescale_bounded he he_quarter wf.card.2.2 h₂ s₂
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
      exact ⟨(h₃ f hf).1, mul_nonneg (by linarith) (h₃ f hf).2⟩

-- Rescaling keeps the same slots and the same integer data.
theorem rescale_admissible {Q q : ℕ} {J : ℝ} {y : T.V → T.ι → ℤ} {a : T.V → T.ι → ℕ} (h : AdmissibleData T Q J q y a) :
    AdmissibleData (rescaleSystem e T) Q J q y a := by
  refine ⟨h.zero, h.adm, h.small, fun r' hr' => ?_, fun r' hr' => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    exact h.wt r hr
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    refine ⟨fun f' hf' => ?_, List.pairwise_map.2 (h.factors r hr).2⟩
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
    exact (h.factors r hr).1 f hf

-- Divide by the positive factor 1 − e only after bounding the additive error.
theorem rescale_rule_inequalities {len : LatticeExpression (Constraint T.ι T.V) → LatticeExpression (Constraint T.ι T.V) → ℝ} {dp : T.V → T.ι → ℝ} {F η η' : ℝ}
    (he : 0 ≤ e) (he_quarter : e ≤ 1 / 4) (hF : 0 ≤ F) (hη : F * η ≤ (1 - e) * η')
    (pos : ∀ x x', 0 ≤ F * len (LatticeExpression.map (rescaleConstraint e) x) (LatticeExpression.map (rescaleConstraint e) x'))
    (h : RuleInequalities (rescaleSystem e T) (fun v => (1 - e) * threshold v - e) len dp 0 η) :
    RuleInequalities T threshold (fun x x' => F * len (x.map (rescaleConstraint e)) (x'.map (rescaleConstraint e))) dp (2 * e) η' := by
  intro r hr
  have h₀ := h _ (List.mem_map.2 ⟨r, hr, rfl⟩)
  rw [rescaleRule_target] at h₀
  have h₁ : ((rescaleRule e r).pl.map fun f => dp r.z f.ϖ * f.g).sum =
      (1 - e) * (r.pl.map fun f => dp r.z f.ϖ * f.g).sum := by
    rw [← List.sum_map_mul_left]
    exact congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun f _ => mul_left_comm _ _ _))
  have h₂ : F * ((rescaleRule e r).pl.map fun f => dp r.z f.ϖ * f.g * (len ((sourceTest threshold r).map (rescaleConstraint e)) f.P +
      len ((sourceTest threshold r).map (rescaleConstraint e)) (.atom (.atPoint r.z {f.ϖ} ((1 - e) * r.θ - e))))).sum =
      (1 - e) * (r.pl.map fun f => dp r.z f.ϖ * f.g * (F * len ((sourceTest threshold r).map (rescaleConstraint e)) (f.P.map (rescaleConstraint e)) +
        F * len ((sourceTest threshold r).map (rescaleConstraint e)) (.atom (.atPoint r.z {f.ϖ} ((1 - e) * r.θ - e))))).sum := by
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    refine congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun f _ => ?_))
    simp only [Function.comp]
    ring
  have h₃ := mul_le_mul_of_nonneg_left h₀ hF
  have h₄ := pos (sourceTest threshold r) (r.K T.o)
  change F * ((((rescaleRule e r).pl.map fun f => dp r.z f.ϖ * f.g).sum - ((1 - e) * r.γ + e) - 0) *
    len ((sourceTest threshold r).map (rescaleConstraint e)) ((r.K T.o).map (rescaleConstraint e))) ≤ _ at h₃
  rw [mul_add, h₁, mul_left_comm] at h₃
  refine le_of_mul_le_mul_left (a := 1 - e) ?_ (by linarith)
  rw [mul_add]
  refine le_trans ?_ (h₃.trans (add_le_add h₂.le hη))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) h₄

-- Project 11 · P.M64596 · lines 59–66
structure RuleSize (T : RuleSystem) (s : LocalParameters) (m : ℕ) : Prop where
  wf : T.WellFormed
  tau : ∀ l, T.τ l ≤ 1
  k : T.k ≤ m
  A : s.A ≤ m
  e : s.ε ≤ 1
  N : s.N ≤ 1
  N_lower : 1 ≤ m * s.N

-- P.M67108 packages (W, ζ, X) with the two conditions on ζ and X.
-- These data choose a family of lengths before the representatives y′
-- are known. The proof below only needs that one family in both laws.
structure LocalLengthModel where
  Witness : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] [NeZero p],
    ℕ → (ι → ℕ) → ℝ → Type 1
  length : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [NeZero p]
    {n : ℕ} {dep : ι → ℕ} {σ : ℝ}, LocalParameters → Witness p n dep σ →
    ∀ {V : Type}, (V → ι → ℤ) → LatticeExpression (Constraint ι V) → LatticeExpression (Constraint ι V) → ℝ

-- Project 11 · P.M67108 · lines 54–61 · model data bundled
def LocalLengthEstimate (D : LocalLengthModel) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n c E : ℕ), Nonempty ι →
    (∀ l, 0 < dep l ∧ dep l ≤ n) → Fintype.card ι ≤ c → 4 ≤ E →
    ∃ s : LocalParameters, s.A ≤ auxiliaryHeight c n E ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧
      1 ≤ auxiliaryHeight c n E * s.N ∧
      ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (σ : ℝ) (w : D.Witness p n dep σ)
        {V : Type} (y : V → ι → ℤ) (k : ℕ), 0 < k →
        ((k + 1) * auxiliaryHeight c n E ^ 2 : ℕ) ≤ σ → σ ^ 3 ≤ p →
        LengthBounds p dep ((1 - 1 / E) * (s.N * σ)) (1 / E) k y fun x x' =>
          auxiliaryHeight c n E * D.length s w y (x.map (rescaleConstraint (1 / E))) (x'.map (rescaleConstraint (1 / E)))

-- Project 11 · P.M67108 · lines 69–76 · model data bundled
def RawSelection (D : LocalLengthModel) (T : RuleSystem) (threshold : T.V → ℝ) (s : LocalParameters)
    (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → integerLogHeight M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y a, AdmissibleData T Q J q y a →
      ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (σ : ℝ) (w : D.Witness p T.n T.dep σ),
        ¬ (p : ℤ) ∣ q * M ∧ m ≤ σ ∧ σ ^ 3 ≤ p ∧
        ∀ y', (∀ v, CompatibleRepresentative q ((p : ℤ) ^ T.n) (y v) (a v) (y' v)) →
          RuleInequalities T threshold (D.length s w y') (fun v l => integerLogHeight (y v l) / J) 0 (1 / m)

-- Project 11 · P.M67108 · lines 86–87
def RawRuleEstimate (D : LocalLengthModel) (L : ℕ → ℕ → ℕ) : Prop :=
  ∀ (T : RuleSystem) (threshold : T.V → ℝ) (s : LocalParameters) (m : ℕ) (J : ℝ),
    RuleSize T s m → (∀ r ∈ T.rules, 0 ≤ threshold r.z ∧ threshold r.z ≤ T.k) →
    L T.n m ≤ J → RawSelection D T threshold s m (L T.n m) J

-- Project 11 · P.M67108 · line 92
def LocalSelectionReduction (D : LocalLengthModel) : Prop :=
  LocalLengthEstimate D → ∀ L, RawRuleEstimate D L → UniformLocalSelection (scaledGrowth L)

-- Project 11 · P.M56765 · lines 104–147
theorem uniform_local_selection (D : LocalLengthModel) : LocalSelectionReduction D := by
  intro hD L hL T threshold c E wf hτ hc hE sp J hJ M hM hheight
  obtain ⟨s, hA, hε, hN, sF, hlaw⟩ := hD T.dep T.n c E wf.ne wf.dep hc hE
  have hF_four : 4 ≤ auxiliaryHeight c T.n E := by
    have pos : 0 < auxiliaryHeight c T.n E := Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.cast_zero, zero_mul] at sF
      exact absurd sF (by norm_num)
    exact Nat.le_of_dvd pos ((Dvd.intro _ rfl).mul_right _)
  unfold scaledGrowth at hJ ⊢
  generalize auxiliaryHeight c T.n E = F at *
  have hE_real : (4 : ℝ) ≤ E := by exact_mod_cast hE
  have he : (0 : ℝ) ≤ 1 / E := by positivity
  have he_quarter : (1 : ℝ) / E ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hE_real
  generalize (1 : ℝ) / E = e at *
  have hk_pos : (0 : ℝ) < T.k := Nat.cast_pos.2 wf.card.2.2
  have hF_real : (4 : ℝ) ≤ F := by exact_mod_cast hF_four
  -- m = (k + 1)F² dominates both the original k and F.
  have hm : (((T.k + 1) * F ^ 2 : ℕ) : ℝ) = (T.k + 1) * F * F := by push_cast; ring
  have hscale : 4 * ((T.k : ℝ) + 1) ≤ (T.k + 1) * F := by nlinarith
  have hF_le : (F : ℝ) ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have km : (T.k : ℝ) + 1 ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have hJ_nonneg : 0 ≤ J := (Nat.cast_nonneg _).trans hJ
  -- Apply the prime-selection input to the rescaled system.
  obtain ⟨q, hq, hq_avoid, hq_le, hy⟩ := hL (rescaleSystem e T) (fun v => (1 - e) * threshold v - e) s ((T.k + 1) * F ^ 2) J
    ⟨rescale_wellFormed wf he he_quarter sp, hτ, Nat.cast_le.1 ((le_add_of_nonneg_right zero_le_one).trans km), hA.trans hF_le, hε, hN,
      sF.trans (mul_le_mul_of_nonneg_right hF_le s.N_pos.le)⟩
    (fun r' hr' => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      exact rescale_threshold_bounds he he_quarter (sp r hr).1 (sp r hr).2.1)
    hJ M hM (hheight.trans (mul_le_mul_of_nonneg_right (by linarith) hJ_nonneg))
  refine ⟨q, hq, hq_avoid, hq_le, fun y a hV => ?_⟩
  obtain ⟨p, hp, hp0, σ, w, hp_avoid, hσ, hcube, rules⟩ := hy y a (rescale_admissible hV)
  have σ1 : 1 ≤ σ := by linarith
  -- The chosen scale lies between k and the cube root of p after rescaling.
  have hN_pos := s.N_pos
  have low : ((T.k : ℝ) + 1) * F ≤ s.N * σ :=
    calc ((T.k : ℝ) + 1) * F ≤ (T.k + 1) * F * (F * s.N) := le_mul_of_one_le_right (by positivity) sF
      _ = s.N * ((T.k + 1) * F * F) := by ring
      _ ≤ s.N * σ := mul_le_mul_of_nonneg_left (hm ▸ hσ) hN_pos.le
  have high : s.N * σ ≤ σ := mul_le_of_le_one_left (by linarith) hN
  refine ⟨p, hp, (1 - e) * (s.N * σ), hp_avoid, ?_, by nlinarith, ?_, fun y' hy' => ?_⟩
  · exact_mod_cast (km.trans hσ).trans ((le_self_pow₀ σ1 (by norm_num)).trans hcube)
  · exact (pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) (by nlinarith) 3).trans hcube
  -- Combine the two bounds for the very same witness and representative.
  · have law := hlaw p σ w y' T.k wf.card.2.2 hσ hcube
    refine ⟨_, law, rescale_rule_inequalities he he_quarter (by linarith) ?_ law.nonneg (rules y' hy')⟩
    rw [hm, mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) hk_pos, ← mul_assoc, mul_comm (F : ℝ)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)

end RationalAbcReading.Preliminary
