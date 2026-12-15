import RationalAbc.Terminal.Upper

/-!
# How a nonzero terminal value would force a long rule

A nonzero value on the final sum supplies a polynomial G in a single
stage. Embed G into the original slots of the larger polynomial ring,
then take the specified number of copies. Their product still evaluates
to a nonzero value. ProductExtension puts every sufficiently small
multiple of that product in the rule space. The resulting lower bound
on length contradicts the strict upper bound.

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

-- Project 11 · P.M09895 · lines 27–29
def cumulativeWeight (k s j : ℕ) : ℝ := slack k s + stageCost k * ∑ i ∈ Finset.Ioc j s, stageScale k s i

def stageMultiplicity (k s j : ℕ) (N : ℝ) : ℕ := ⌊stageScale k s j * N⌋₊

-- Project 11 · P.M09895 · lines 86–87
section Expanded
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

-- Project 11 · P.M09895 · lines 105–113
-- Retain the Witt digit and insert the old variable in the left summand.
def originalCoordinate (n : ℕ) (v : WittCoordIdx (fun _ : ι => n)) : WittCoordIdx (slotDepth ι κ φ n s) :=
    ⟨(.inl v.1.1, v.1.2), v.2⟩

def embedPolynomial (p : ℕ) [Fact p.Prime] (n : ℕ) :
    WittCoordinatePolynomial (PrimeFieldClosure p) (fun _ : ι => n) →ₐ[PrimeFieldClosure p] WittCoordinatePolynomial (PrimeFieldClosure p)
    (slotDepth ι κ φ n s) :=
  rename (originalCoordinate (κ := κ) (φ := φ) (s := s) n)

end Expanded

-- Project 11 · P.M87160 · lines 27–28
section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

-- Project 11 · P.M87160 · lines 32–40
-- This is the summand added in passing from level j to j + 1.
def newStage (p : ℕ) [Fact p.Prime] (n k : ℕ) (r : WittFamily p κ (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι => n))
    (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι => n) (j : ℕ) :
        Submodule (PrimeFieldClosure p) (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι => n) :=
  weightAtMost p _ _ 1 k ⊓ weightAtMost p _ _ τ (γ j) ⊓
    ⨅ f, (Submodule.span _ {U j f} ⊔ relationSpace p _ n k r ⊔ nullFiltration p _ n k r τ γ U j) * weightAtMost p
        _ _ 1 k

end

-- Project 11 · P.M43231 · lines 16–100
section chain
variable {ι κ φ : Type} {n s k : ℕ}

private theorem nullFiltration_succ (p : ℕ) [Fact p.Prime] (r : WittFamily p κ (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι => n) (j : ℕ) :
    nullFiltration p (PrimeFieldClosure p) n k r τ γ U (j + 1) = nullFiltration p
        (PrimeFieldClosure p) n k r τ γ U j ⊔ newStage p n k r τ γ U j :=
  rfl

-- A nonzero value on a sum must come from at least one summand.
theorem exists_nonzero_stage (p : ℕ) [Fact p.Prime] (r : WittFamily p κ (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι => n) (w : WittFamily p ι (PrimeFieldClosure p)) :
    ∀ (j : ℕ) (F : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι => n), F ∈ nullFiltration p (PrimeFieldClosure p) n k r τ γ U j →
      evalWitt (PrimeFieldClosure p) (fun _ : ι => n) w F ≠ 0 →
      ∃ i < j, ∃ G ∈ newStage p n k r τ γ U i, evalWitt (PrimeFieldClosure p) (fun _ : ι => n) w G ≠ 0
  | 0, F, hF, hF_ne => by
    have h0 : F = 0 := (Submodule.mem_bot _).1 hF
    exact (hF_ne (by rw [h0, map_zero])).elim
  | j + 1, F, hF, hF_ne => by
    rw [nullFiltration_succ] at hF
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
    by_cases hb_zero : evalWitt (PrimeFieldClosure p) (fun _ : ι => n) w b = 0
    · have ha0 : evalWitt (PrimeFieldClosure p) (fun _ : ι => n) w a ≠ 0 := by
        intro h; exact hF_ne (by rw [map_add, h, hb_zero, add_zero])
      obtain ⟨i, hi, G, hG, hG_ne⟩ := exists_nonzero_stage p r τ γ U w j a ha ha0
      exact ⟨i, Nat.lt_succ_of_lt hi, G, hG, hG_ne⟩
    · exact ⟨j, Nat.lt_succ_self j, b, hb, hb_zero⟩

-- Congruence on the original slots controls evaluation after embedding.
theorem eval_embedPolynomial (p : ℕ) [Fact p.Prime] (y : Slot ι κ φ s → ℤ) (z : ι → ℤ)
    (h : ∀ m, y (.inl m) ≡ z m [ZMOD (p : ℤ) ^ n]) (F : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι => n) :
    evalWitt (PrimeFieldClosure p) (slotDepth ι κ φ n s) (integerWittPoint p (PrimeFieldClosure p) y)
        (embedPolynomial (κ := κ) (φ := φ) (s := s) p n F) =
      evalWitt (PrimeFieldClosure p) (fun _ : ι => n) (integerWittPoint p (PrimeFieldClosure p) z) F := by
  unfold embedPolynomial evalWitt
  rw [MvPolynomial.aeval_rename]
  congr 1
  congr 1
  funext v
  have ht := truncate_integerWittPoint_eq (p := p) (S := PrimeFieldClosure p) (ι := Unit) (z := fun _ => y (.inl v.1.1))
    (z' := fun _ => z v.1.1) (l := ()) (n := n) (h v.1.1)
  exact truncate_eq_iff_lt.1 ht v.1.2 v.2

end chain

section constants
private theorem stageScale_nonneg_all (k s j : ℕ) : 0 ≤ stageScale k s j := by
  unfold stageScale stageCost lossRate
  split_ifs
  · exact le_rfl
  · positivity

theorem slack_le_stageSlack {k s : ℕ} (hθ : 0 < slack k s) (j : ℕ) : slack k s ≤
    stageSlack k s j := by
  unfold stageSlack
  have : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  exact le_mul_of_one_le_left hθ.le (by linarith)

theorem slack_le_cumulativeWeight (k s j : ℕ) : slack k s ≤ cumulativeWeight k s j := by
  unfold cumulativeWeight
  refine le_add_of_nonneg_right (mul_nonneg ?_ (Finset.sum_nonneg fun i _ => stageScale_nonneg_all k s i))
  unfold stageCost; positivity

end constants

section count
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

-- The indicator of T is bounded by the constant weight one.
theorem multiplier_weights {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {K : Type}
    [CommRing K]
    {θ N μ : ℝ} (T : Finset ι) (hN : 0 ≤ N) (hμ : θ ≤ μ) {R : WittCoordinatePolynomial K dep} (hR : R ∈ weightBelow p dep K 1
        (θ * N)) :
    R ∈ weightAtMost p dep K (indicatorWeight T) (μ * N) ∧ R ∈ weightAtMost p dep K 1 (μ * N) := by
  have hscale : θ * N ≤ μ * N := mul_le_mul_of_nonneg_right hμ hN
  constructor
  · rw [mem_weightAtMost_iff]
    intro a ha
    have h1 : indexWeight p (indicatorWeight T) a ≤ indexWeight p 1 a :=
      Membership.indexWeight_mono (fun l => by unfold indicatorWeight; split_ifs <;> simp) a
    linarith [(mem_weightBelow_iff.1 hR) a ha]
  · rw [mem_weightAtMost_iff]
    intro a ha
    linarith [(mem_weightBelow_iff.1 hR) a ha]
end count

-- Project 11 · P.M65210 · lines 126–149
-- The remaining algebraic input. All choices of P are allowed, although
-- terminal_reduction only uses a constant family.
def ProductExtension [Parameters] : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k →
      LocalBounds ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : Choices ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : Vertex ι s (fullGrid ι n s k) → Slot ι κ φ s → ℤ),
    Approximates x g τ γ → (∀ i, (ρ i).totalDegree ≤ k) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    Parameters.sz k < p → (Parameters.sz k : ℝ) ≤ N → N ^ 3 ≤ p → CongruentPoints p n y'
        (expandedPoint (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (P : Fin (stageMultiplicity k s (i + 1) N) → WittCoordinatePolynomial (PrimeFieldClosure p)
        (fun _ : ι => n)),
      (∀ a, P a ∈ newStage p n k
          (fun c => aeval (wittVariables p (fun _ : ι => n) (PrimeFieldClosure p)) (ρ c)) τ γ
          (fun j f => liftForm p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) i) →
      ∀ R : WittCoordinatePolynomial (PrimeFieldClosure p) (slotDepth ι κ φ n s), R ∈ weightAtMost p _ _ (indicatorWeight
          (activeSlots κ i)) (stageSlack k s
          (i + 1) * N) →
        R ∈ weightAtMost p _ _ 1 (cumulativeWeight k s (i + 1) * N) →
        ∃ h : (∏ a, embedPolynomial (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ truncatedSpace p
            (slotDepth ι κ φ n s)
            (PrimeFieldClosure p) N,
          (⟨_, h⟩ : truncatedSpace p (slotDepth ι κ φ n s) (PrimeFieldClosure p) N) ∈ truncatedConstraints p
              (slotDepth ι κ φ n s) N y'
              (ruleTest κ n x i)

-- Project 11 · P.M41727 · lines 58–62
private theorem weaken_tests {α : Type} {q q' : α → Prop} (h : ∀ a, q a → q' a)
    {x : LatticeExpression α} (hx : x.All q) : x.All q' := by
  induction x with
  | atom a => exact h a hx
  | sup x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
  | inf x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩

-- Project 11 · P.M43649 · lines 31–37 · adapted
-- Only the atom and leaf bounds of the rule are needed here.
private theorem rule_bounds (T : RuleSystem) (hT : T.WellFormed) (r : Rule T.ι T.V)
    (hr : r ∈ T.rules) :
    (r.K T.o).All (Constraint.Bounded T.k) ∧ leafCount (r.K T.o) ≤ T.k := by
  obtain ⟨_, hK, _⟩ := hT.rule r hr
  exact ⟨weaken_tests (q := fun a : Constraint T.ι T.V => a.Bounded T.k ∧ a.Supported T.small) (fun _ ha => ha.1) hK,
    (List.le_sum_of_mem (List.mem_map_of_mem hr)).trans hT.size⟩

-- Project 11 · P.M86123 · lines 67–119 · adapted
-- Lines 97–100 use the product theorem from P.M13230. Supply it explicitly.
theorem terminal_reduction (products : ∀ [Parameters], ProductExtension) : TerminalReduction := by
  intro _ ι κ φ _ _ _ n s k e span hι hκ hφ hn hnk hL p _ z ρ u N y' len
    hρ hu hp hN hcube hy he herror hcost hlen x dp dq hdp hsum hR g τ γ happrox
    F hF
  by_contra hF_ne
  obtain ⟨i, hi, G, hG, hG_ne⟩ := exists_nonzero_stage p _ τ γ _ _ s F hF hF_ne
  have hk : 1 ≤ k := hn.trans_le hnk
  have hN_pos : 0 < N :=
      lt_of_lt_of_le (by exact_mod_cast (show 0 < Parameters.sz k by have := Parameters.size_lower k; omega)) hN
  have three : 3 * e ≤ slack k s :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) s]) he) herror
  let i' : Fin s := ⟨i, hi⟩
  -- Use identical copies. Multiplicativity carries nonvanishing through the product.
  have hproduct := products ι κ φ n s k hι hκ hφ hn hnk hL z ρ u g τ γ x p N y' happrox
    (fun c => (hρ c).1) hu hp hN hcube hy i' (fun _ => G) (fun _ => hG)
  have heval : evalWitt (PrimeFieldClosure p) (slotDepth ι κ φ n s) (integerWittPoint p (PrimeFieldClosure p) (y' (.inr (.inl i'))))
      (∏ _a : Fin (stageMultiplicity k s (i' + 1) N), embedPolynomial (κ := κ) (φ := φ) (s := s) p n G)
          ≠ 0 := by
    rw [map_prod]
    simp only [eval_embedPolynomial p (y' (.inr (.inl i'))) z (fun m => hy (.inr (.inl i')) (.inl m)) G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ hG_ne
  obtain ⟨ok, short⟩ := rule_bounds _
    ((stage_systems_well_formed ι κ φ n s k hι hκ hφ hn hnk hL).2 x) _
    (List.mem_map.2 ⟨i', List.mem_finRange i', rfl⟩)
  -- The multiplier allowed by the lower bound has weight below 3eN.
  -- Both product budgets dominate this cutoff.
  have low := hlen.lower (.inr (.inl i')) (activeSlots κ i') _ (ruleTest κ n x i') _
      ⟨_, extra_mem_active i'⟩
    (vertex_threshold_bounds (ι := ι) (B := fullGrid ι n s k) he i').1 ok short heval fun R hR => hproduct R
      (multiplier_weights p _ (activeSlots (ι := ι) (φ := φ) κ i') hN_pos.le
          (three.trans (slack_le_stageSlack hL.pos _)) hR).1
      (multiplier_weights p _ (activeSlots (ι := ι) (φ := φ) κ i') hN_pos.le
          (three.trans (slack_le_cumulativeWeight k s _)) hR).2
  exact low.not_gt (rule_length_lt_one span hL hk hn hρ hu hp hN_pos hy he herror hcost hlen hdp hsum hR i')

end RationalAbcReading.Preliminary
