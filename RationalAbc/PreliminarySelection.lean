import RationalAbc.PreliminaryBounds
import RationalAbc.PreliminaryRules

/-!
# From local selection to a uniform preliminary prime

Choose the auxiliary size to be amplificationFactor, the error to be
1 / inputScale, and the grid to be the smaller of two sufficient bounds.
The local theorem can then be applied to any of the concrete systems below.
The same number works as a lower bound on J and as a coefficient penalty.

Two inputs proved elsewhere in the source remain explicit here. One extends
vanishing from the recursively sized grid. The other is the fixed-system
reduction of P.M86123 lines 121–166, stated as LocalReduction below.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open RationalAbcReading.LocalEstimate (LatticeExpression Constraint)
open RationalAbcReading.UniformTransfer

noncomputable section

namespace RationalAbcReading.Preliminary

-- Project 11 · P.M09895 · line 25
def stageSlack (k s j : ℕ) : ℝ := (1 + 2 * ((s - j : ℕ) : ℝ)) * slack k s

-- Project 11 · P.M09895 · lines 31–36
def rawExponent (k s j G : ℕ) : ℝ := G *
    (stageScale k s j - 2 * stageScale k s (j - 1) - 4 * slack k s) - 4 * slack k s

def factorExponent (k s j G : ℕ) : ℝ := max 0 (rawExponent k s j G)

def stageThreshold (k s j : ℕ) (γ' : ℝ) : ℝ := stageScale k s j * γ' + stageSlack k s j + slack k s

-- Project 11 · P.M09895 · line 46
def fullGrid (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := recursiveGridSize (Fintype.card ι) n k s

-- Project 11 · P.M09895 · lines 50–53
local instance (priority := high) slotDecidableEq (ι κ φ : Type) (s : ℕ) :
    DecidableEq (Slot ι κ φ s) := Classical.decEq _

-- Vertices consist of the origin, the stages, and one copy of the full
-- grid at each stage.
abbrev Vertex (ι : Type) (s B : ℕ) : Type := Unit ⊕ Fin s ⊕ (Fin s × (ι → Fin (B + 1)))

section
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)

-- Project 11 · P.M09895 · lines 61–74
variable {ι κ φ s k}
variable (κ)

-- At stage i include the variable copies through i, together with
-- all slots outside that block.
open Classical in
def activeSlots (i : Fin s) : Finset (Slot ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inr (.inr (.inl (j, _)))) => j ≤ i
    | _ => True

open Classical in
def baseSlots : Finset (Slot ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inl _) => True
    | .inr (.inr (.inr (.inr _))) => True
    | _ => False

-- Project 11 · P.M09895 · lines 82–83
def baseTest : LatticeExpression (Constraint (Slot ι κ φ s) (Vertex ι s (fullGrid ι n s k))) :=
    .atom (.atPoint (.inl ()) (baseSlots κ) (slack k s))
end

section
variable [Parameters]

-- Project 11 · P.M71072 · lines 18–20
-- These finite choices discretize weights, stage targets, exponents
-- and the subset of factors used at each stage.
abbrev Choices (ι φ : Type) (s k : ℕ) : Type :=
  (ι → Fin (Parameters.sz k)) × (Fin s → Fin (k * k * Parameters.sz k + 1)) × (Fin s → φ → Fin (k + 1)) ×
      (Fin s → φ → Bool)

-- Project 11 · P.M71072 · lines 24–26
def embedGrid {ι : Type} [Fintype ι] {n s k : ℕ} (g : ι → Fin (chosenGrid ι n s k + 1))
    (m : ι) : Fin (fullGrid ι n s k + 1) :=
  (g m).castLE (Nat.succ_le_succ (Parameters.grid_le _ _ _))

-- Project 11 · P.M71072 · line 29
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)

-- Project 11 · P.M71072 · lines 42–83
variable {ι κ φ s k}
def variableWeight (x : Choices ι φ s k) (l : ι) : ℝ≥0 := ((max 2 (x.1 l : ℕ) : ℕ) : ℝ≥0) /
    (Parameters.sz k : ℝ≥0)
def slotWeight (x : Choices ι φ s k) : Slot ι κ φ s → ℝ≥0
  | .inl l => variableWeight x l
  | .inr (.inr (.inr (.inl (_, l)))) => variableWeight x l
  | _ => 1
def stageTarget (x : Choices ι φ s k) (i : Fin s) : ℝ := (x.2.1 i : ℕ) / (Parameters.sz k : ℝ)

variable (κ)

-- Join the vanishing tests over the smaller grid, embedded into the full one.
open Classical in
def gridTest (i : Fin s) : LatticeExpression (Constraint (Slot ι κ φ s) (Vertex ι s (fullGrid ι n s k))) :=
  .joinList (.atom (.atPoint (.inr (.inr (i, fun _ => 0))) (activeSlots κ i) (2 * slack k s)))
    ((Finset.univ : Finset (ι → Fin (chosenGrid ι n s k + 1))).toList.map fun g =>
      .atom (.atPoint (.inr (.inr (i, embedGrid g))) (activeSlots κ i) (2 * slack k s)))

open Classical in
def restrictedWeight (x : Choices ι φ s k) (i : Fin s) : Slot ι κ φ s → ℝ≥0 := fun l =>
    if l ∈ activeSlots κ i then slotWeight x l else 0

-- Every selected factor uses the previous test, the grid test and the base test.
open Classical in
def stageRule (x : Choices ι φ s k) (i : Fin s) (Pre : LatticeExpression (Constraint (Slot ι κ φ s)
    (Vertex ι s (fullGrid ι n s k)))) :
    Rule (Slot ι κ φ s) (Vertex ι s (fullGrid ι n s k)) where
  z := .inr (.inl i)
  T := activeSlots κ i
  θ := slack k s
  ω := restrictedWeight κ x i
  γ := stageThreshold k s (i + 1) (stageTarget x i)
  pl := ((Finset.univ : Finset φ).toList.filter fun f => x.2.2.2 i f).map fun f =>
    { ϖ := .inr (.inr (.inl (i, f))), g := factorExponent k s (i + 1) (x.2.2.1 i f), P :=
        Pre ⊓ gridTest κ n i ⊓ baseTest κ n }

-- At each stage meet the accumulated expression with the new rule's K.
def accumulatedTest (x : Choices ι φ s k) : ℕ → LatticeExpression (Constraint (Slot ι κ φ s)
    (Vertex ι s (fullGrid ι n s k)))
  | 0 => baseTest κ n
  | j + 1 => if h : j < s then
      accumulatedTest x j ⊓ (stageRule κ n x ⟨j, h⟩ (accumulatedTest x j)).K (.inl ())
    else accumulatedTest x j

-- Project 11 · P.M71072 · lines 90–103
variable (ι φ s k)
open Classical in
def stageSystem (x : Choices ι φ s k) : RuleSystem where
  ι := Slot ι κ φ s
  V := Vertex ι s (fullGrid ι n s k)
  fin := inferInstance
  dec := slotDecidableEq ι κ φ s
  k := Parameters.sz k
  n := n
  dep := slotDepth ι κ φ n s
  τ := slotWeight x
  o := .inl ()
  small := {v | ∀ i, v ≠ .inr (.inl i)}
  rules := (List.finRange s).map fun i => stageRule κ n x i (accumulatedTest κ n x i)
end

-- Project 11 · P.M67705 · lines 59–61
def vertexThreshold {ι : Type} {s B : ℕ} (e : ℝ) : Vertex ι s B → ℝ
  | .inr (.inl i) => (3 + 2 * ((s : ℝ) - (i : ℕ))) * e
  | _ => 0

-- Project 11 · P.M65210 · lines 14–22
-- Use the same extension property for the grid selected by the parameters.
def ChosenGridExtension [Parameters] : Prop := GridExtension Parameters.grid

-- Project 11 · P.M96034 · lines 199–205 · adapted
-- The recursive case is the theorem in P.M81580, line 111.
theorem minimum_grid_extension (hRec : GridExtension recursiveGridBound)
    (a s n : ℕ) (h : GridExtension factorialGridBound) :
    @ChosenGridExtension (explicitParameters a s n) := by
  intro d n M
  show ∀ (p : ℕ) [Fact p.Prime], min _ _ < p → _
  rcases le_total (factorialGridBound d n M) (recursiveGridBound d n M) with hle | hle
  · simpa only [Parameters.grid, min_eq_left hle] using h d n M
  · simpa only [Parameters.grid, min_eq_right hle] using hRec d n M

-- Project 11 · P.M86123 · lines 121–131 · statement
-- The local selection hypothesis is required only on the finite family
-- stageSystem x. The fixed-system proof is the next reduction upstream.
def LocalReduction : Prop :=
  ∀ [Parameters] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {e : ℝ}
    (_span : ChosenGridExtension) {J₀ J₁ Q : ℕ} (_h₀ : J₀ ≤ J₁)
    (_h₁ : (Q + 1) * Parameters.sz k ≤ J₁) (_hι : Fintype.card ι ≤ k)
    (_hκ : Fintype.card κ ≤ k)
    (_hφ : Fintype.card φ ≤ k) (_hn : 0 < n) (_hnk : n ≤ k) (_hL : LocalBounds ι κ φ n s k) (_he : 0 ≤ e)
    (_herror : (2 * s + 8) * e ≤ slack k s) (_hcost :
        (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / slack k s) ≤ Parameters.sz k)
    (_hF : ∀ x : Choices ι φ s k, (stageSystem ι κ φ n s k x).WellFormed →
        (∀ l, (stageSystem ι κ φ n s k x).τ l ≤ 1) →
      Separated (stageSystem ι κ φ n s k x) (vertexThreshold e) e →
          LocalSelection (stageSystem ι κ φ n s k x) (vertexThreshold e) e J₀ Q),
    PreliminarySelection ι κ φ n s k J₁ ((Q + 1) * Parameters.sz k)

-- Project 11 · P.M86123 · lines 220–244 · adapted
-- Supply both upstream lemmas explicitly. The local hypothesis uses
-- the exact size and depth of the constructed system.
theorem preliminary_selection (hRec : GridExtension recursiveGridBound) (hReduce : LocalReduction)
    (hS : GridExtension factorialGridBound) (ι κ φ : Type)
    [Fintype ι] [Fintype κ] [Fintype φ] {n s a k J₀ J₁ Q : ℕ} (hι : Fintype.card ι ≤ a)
    (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 0 < a) (hak : a ≤ k) (hn : 0 < n)
    (hnk : n ≤ k) (hs : s ≤ k) (h₀ : J₀ ≤ J₁)
    (h₁ : (Q + 1) * amplificationFactor a s n k ≤ J₁)
    (hF : ∀ (T : RuleSystem) (threshold : T.V → ℝ), T.n = n → T.k =
        amplificationFactor a s n k → T.WellFormed →
      (∀ l, T.τ l ≤ 1) → Fintype.card T.ι ≤ (2 * s + 3) * a → 4 ≤ inputScale s k →
      Separated T threshold (1 / inputScale s k) → LocalSelection T threshold (1 / inputScale s k) J₀ Q) :
    PreliminarySelection ι κ φ n s k J₁ ((Q + 1) * amplificationFactor a s n k) := by
  let _ := explicitParameters a s n
  have hk : 1 ≤ k := hn.trans_le hnk
  -- Check the seven local bounds at the exponent in amplificationFactor.
  have hbounds : LocalBounds ι κ φ n s k :=
    localBounds_of_exponent hι hκ hφ ha hak hn hnk hs
        (E := (4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2)) rfl
      le_rfl (min_le_left (factorialGridBound (Fintype.card ι) n (gridOrder k s))
          (recursiveGridBound (Fintype.card ι) n (gridOrder k s)))
  have four : 4 ≤ inputScale s k := le_trans (by omega) (Nat.le_self_pow (by omega) (2 * k + 2))
  -- The remaining two error estimates were proved in PreliminaryBounds.
  refine hReduce (minimum_grid_extension hRec a s n hS) h₀ h₁ (hι.trans hak) (hκ.trans hak)
      (hφ.trans hak) hn hnk hbounds
    (by positivity) (scaled_error_le_slack hk hs) (iteration_cost_le_amplification hk a s n)
    fun x wf hτ sp => hF _ _ rfl rfl wf hτ ?_ four sp
  show Fintype.card (Slot ι κ φ s) ≤ _
  exact slot_card_le hι hκ hφ ha

-- Project 11 · P.M67108 · lines 93–94
def PreliminaryTransfer : Prop :=
  GridExtension factorialGridBound → ∀ F, UniformLocalSelection F →
    UniformFiniteBound PreliminarySelection (amplifiedGrowth F)

-- Project 11 · P.M86123 · lines 246–249 · adapted
-- Take J₀ = Q = F c n E R and J₁ = (Q + 1) R. Positivity of R gives J₀ ≤ J₁.
theorem uniform_preliminary_selection (hRec : GridExtension recursiveGridBound)
    (hReduce : LocalReduction) : PreliminaryTransfer :=
  fun hS _ hF ι κ φ _ _ _ _ _ _ _ hι hκ hφ ha hak hn hnk hs =>
    preliminary_selection hRec hReduce hS ι κ φ hι hκ hφ ha hak hn hnk hs
      ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _))) le_rfl
      fun T threshold hn_eq hk_eq wf hτ hc hE sp => by
        simpa only [hn_eq, hk_eq] using hF T threshold _ _ wf hτ hc hE sp

-- Project 11 · P.M12451 · lines 25–28 · adapted
-- Compose the two uniform estimates with F specialized to rational abc.
-- The local theorem for this F and the pointwise bridge remain inputs.
theorem uniform_prime_selection_of_local (hRec : GridExtension recursiveGridBound)
    (hReduce : LocalReduction) (hGrid : GridExtension factorialGridBound)
    (hLocal : UniformLocalSelection (scaledGrowth explicitGrowth)) (bridge : PointwiseTransfer) :
    UniformFiniteBound (PrimeSelection WeightedPoint.terminalVanishing) (heightEnvelope explicitGrowth) :=
  uniform_prime_selection bridge (uniform_preliminary_selection hRec hReduce hGrid _ hLocal)

end RationalAbcReading.Preliminary
