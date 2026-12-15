import RationalAbc.Fixed.Data
import RationalAbc.Fixed.WellFormed

/-!
# Selecting a preliminary prime for fixed index sets

First choose a finite system from the requested factor exponents, variable
weights, targets and heights. The local selection hypothesis supplies q
before the numerator data are known. It supplies p and N afterwards.
At that point every compatible z gives the congruences and length estimates
needed by the final vanishing argument.

The one remaining input in this reduction concerns a prime that has already
been chosen. It makes no prime selection of its own.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open RationalAbcReading.LocalEstimate (LatticeExpression Constraint)
open MvPolynomial
open RationalAbcReading.UniformTransfer

noncomputable section

namespace RationalAbcReading.Preliminary

-- Use the same decidable equality on the slots as in stageSystem.
attribute [local instance] slotDecidableEq

-- Project 11 · P.M86123 · lines 67–87 · statement
-- The final vanishing predicate expands to P.M35199 lines 26–30.
def TerminalReduction : Prop :=
  ∀ [Parameters] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {e : ℝ}
    (_span : ChosenGridExtension) (_hι : Fintype.card ι ≤ k) (_hκ : Fintype.card κ ≤ k)
    (_hφ : Fintype.card φ ≤ k)
    (_hn : 0 < n) (_hnk : n ≤ k) (_hL : LocalBounds ι κ φ n s k) {p : ℕ} [Fact p.Prime] {z : ι → ℤ}
    {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {N : ℝ} {y' : Vertex ι s (fullGrid ι n s k) →
        Slot ι κ φ s → ℤ}
    {len : LatticeExpression (Constraint (Slot ι κ φ s) (Vertex ι s (fullGrid ι n s k))) →
        LatticeExpression (Constraint (Slot ι κ φ s) (Vertex ι s (fullGrid ι n s k))) → ℝ}
    (_hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c))
    (_hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k)
    (_hp : Parameters.sz k < p) (_hN : (Parameters.sz k : ℝ) ≤ N) (_hcube : N ^ 3 ≤ p)
    (_hy : CongruentPoints p n y' (expandedPoint (s := s) (k := k) n z ρ u))
    (_he : 0 ≤ e) (_herror : (2 * s + 8) * e ≤ slack k s)
    (_hcost : (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / slack k s) ≤ Parameters.sz k)
    (_hlen : LengthBounds p (slotDepth ι κ φ n s) N e (Parameters.sz k) y' len) {x : Choices ι φ s k}
    {dp : Vertex ι s (fullGrid ι n s k) → Slot ι κ φ s → ℝ} {dq : Fin s → φ → ℝ}
    (_hdp : ∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f)
    (_hsum : FactorBounds x dq)
    (_hR : RuleInequalities (stageSystem ι κ φ n s k x) (vertexThreshold e) len dp (2 * e) (1 / (Parameters.sz k : ℕ)))
    {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (_happrox : Approximates x g τ γ),
        WeightedPoint.terminalVanishing ι κ φ n s k z ρ u g τ γ p inferInstance

-- Project 11 · P.M86123 · lines 121–166 · adapted
-- LocalReduction states the header from lines 121–131. The preceding
-- terminal vanishing theorem is supplied explicitly.
theorem fixed_reduction (hvanish : TerminalReduction) : LocalReduction := by
  intro _ ι κ φ _ _ _ n s k e span J₀ J₁ Q h₀ h₁ hι hκ hφ hn hnk hL he herror hcost hF
    J pl w g τ γ M hJ₁ hτ hfactors hM hM_height
  have hcutoff : (J₀ : ℝ) ≤ J := (Nat.cast_le.2 h₀).trans hJ₁
  have hJ : (((Q + 1) * Parameters.sz k : ℕ) : ℝ) ≤ J := (Nat.cast_le.2 h₁).trans hJ₁
  have hs := hL.le
  have hk_one : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := stage_systems_well_formed ι κ φ n s k hι hκ hφ hn hnk hL
  have hsize_one : 1 ≤ Parameters.sz k := le_trans hk_one hk.le
  have hJ_pos : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) hsize_one) hJ
  -- Normalize by J. Its positivity follows from the common height cutoff.
  obtain ⟨x, hA, hG, -⟩ := discretize ι φ s k hι hφ hk_one hs g τ γ
      (fun j f => integerLogHeight (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((hfactors j hj).1 f).1,
        div_nonneg (Real.log_nonneg (le_max_left _ _)) hJ_pos.le, by
      rw [div_le_iff₀ hJ_pos]; linarith [((hfactors j hj).1 f).2.2.2]⟩, (hfactors j hj).2.2.1,
          (hfactors j hj).2.2.2⟩)
  have hM' : integerLogHeight M ≤ ((stageSystem ι κ φ n s k x).k : ℝ) * J :=
    hM_height.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hJ_pos.le)
  -- No numerator, denominator exponent or relation has entered the choice of q.
  obtain ⟨q, hq, hqM, hq_bound, hspecialize⟩ := hF x (hwf x) (slot_weight_le_one ι κ φ n s k x hk_one)
      (stage_separated hk_one he herror x) J hcutoff M hM hM'
  refine ⟨q, hq, hqM, hq_bound, ?_⟩
  -- The expanded data are admissible, so the same q now yields p and N.
  intro y ex ρ hy hρ hfactor
  obtain ⟨p, hp, N, hp_avoid, hkp, hN, hcube, hlength⟩ := hspecialize _ _
    (expanded_admissibility evaluation_bound ι κ φ n s k hι hκ hφ hn hnk hL Q J pl w g τ γ M q y ex
        ρ x hJ hτ
      (fun j hj => ⟨(hfactors j hj).1, (hfactors j hj).2.1⟩) hqM hy (fun i => (hρ i).1) hfactor hA)
  refine ⟨p, hp, hp_avoid, lt_trans hk hkp, ?_⟩
  -- Every representative gives compatible data at every vertex.
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => hp_avoid (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, hrelations⟩ := expanded_representative ι κ φ n s k pl w y ex ρ q p z
    hp.out hpq (fun i => (hρ i).2) hfactor hz
  obtain ⟨len, hlen, rules⟩ := hlength _ hrep
  -- In the factor slots, the expanded numerator equals the specified w.
  -- Thus the heights used for discretization agree with those in the rules.
  exact hvanish span hι hκ hφ hn hnk hL (fun c => ⟨(hρ c).1.1, hrelations c⟩)
    (fun j _ f => by rw [totalDegree_X]; exact hk_one) hkp hN hcube
        (fun _ _ => Int.ModEq.refl _) he herror hcost hlen
    (dq := fun i f => integerLogHeight (w i f) / J) (fun _ _ => rfl) hG rules hA

end RationalAbcReading.Preliminary
