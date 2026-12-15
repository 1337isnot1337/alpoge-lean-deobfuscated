/- Reading edition
Defines a weighted upper-tail functional, expands conditional event entropy over fibers,
and derives a decay estimate involving an independent additive noise tail.
-/

module
public import P.Consequences.C.ConditionalCopyDisagreement
public import P.Consequences.I.IndependentShiftCrossingBounds
public import P.Consequences.P.PairedEntropyGapEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.ConditionalTailDecay
open Finset Real IntegerTailDefinitions BinaryEntropyBounds EntropyGapBounds ShiftCrossings
open scoped Classical

variable {Ω α β γ : Type}

def tailFunctional (μ : FiniteDistribution Ω) (Z : Ω → ℤ) (lam : Ω → α) (t : ℝ) : ℝ :=
  ∑ l ∈ μ.supp.image lam, μ.hProb2 (fun ω => lam ω = l) *
    tailWeight (μ.hProb2 (fun ω => lam ω = l ∧ t < (Z ω : ℝ)) / μ.hProb2 (fun ω => lam ω = l))

private theorem prob_nonneg3 (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (E : Ω → Prop) : 0 ≤ μ.hProb2 E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

private theorem prob_mono3 (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.hProb2 E ≤ μ.hProb2 F := by
  unfold FiniteDistribution.hProb2
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private theorem prob_congr2 (μ : FiniteDistribution Ω) {E F : Ω → Prop} (h : ∀ ω, E ω ↔ F ω) : μ.hProb2 E = μ.hProb2 F := by
  have : E = F := funext fun ω => propext (h ω)
  subst this; rfl

private theorem prob_ratio_mem_unit_interval (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    0 ≤ μ.hProb2 E / μ.hProb2 F ∧ μ.hProb2 E / μ.hProb2 F ≤ 1 :=
  ⟨div_nonneg (prob_nonneg3 μ hμ E) (prob_nonneg3 μ hμ F), div_le_one_of_le₀ (prob_mono3 μ hμ h) (prob_nonneg3 μ hμ F)⟩

theorem tailFunctional_nonneg (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (Z : Ω → ℤ) (lam : Ω → α) (t : ℝ) :
    0 ≤ tailFunctional μ Z lam t := by
  refine Finset.sum_nonneg fun l _ => mul_nonneg (prob_nonneg3 μ hμ _) ?_
  obtain ⟨h0, h1⟩ := prob_ratio_mem_unit_interval μ hμ (E := fun ω => lam ω = l ∧ t < (Z ω : ℝ)) (F := fun ω => lam ω = l)
    (fun ω h => h.1)
  exact h0.trans (le_entropyGauge h0 h1)

theorem condEntropy_event_eq_sum (μ : FiniteDistribution Ω) (B : Ω → Prop) (Y : Ω → β) :
    μ.condEntropy B Y = ∑ y ∈ μ.supp.image Y,
      entropyGap (μ.hProb2 fun ω => B ω ∧ Y ω = y) (μ.hProb2 fun ω => ¬ B ω ∧ Y ω = y) := by
  unfold FiniteDistribution.condEntropy
  rw [entropy_event_pair_eq_sum]
  unfold FiniteDistribution.partitionEntropy
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h := prob_and_add_prob_not_and μ B (fun ω => Y ω = y)
  unfold entropyGap
  rw [h]

theorem condEntropy_event_pair_eq_sum (μ : FiniteDistribution Ω) (B g : Ω → Prop) (Y : Ω → β) :
    μ.condEntropy B (fun ω => (g ω, Y ω)) = ∑ y ∈ μ.supp.image Y,
      (entropyGap (μ.hProb2 fun ω => B ω ∧ g ω ∧ Y ω = y) (μ.hProb2 fun ω => ¬ B ω ∧ g ω ∧ Y ω = y) +
        entropyGap (μ.hProb2 fun ω => B ω ∧ ¬ g ω ∧ Y ω = y) (μ.hProb2 fun ω => ¬ B ω ∧ ¬ g ω ∧ Y ω = y)) := by
  rw [condEntropy_event_eq_sum]
  rw [Finset.sum_subset (s₂ := (Finset.univ : Finset Prop) ×ˢ μ.supp.image Y)]
  · rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_Prop]
    congr 1 <;> congr 1 <;> (apply prob_congr2; intro ω; simp [Prod.ext_iff])
  · intro p hp
    simp only [Finset.mem_image] at hp
    obtain ⟨ω, hω, rfl⟩ := hp
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨ω, hω, rfl⟩⟩
  · intro p _ hp
    have hz : ∀ E : Ω → Prop, (∀ ω, E ω → (g ω, Y ω) = p) → μ.hProb2 E = 0 := by
      intro E hE
      unfold FiniteDistribution.hProb2
      refine Finset.sum_eq_zero fun ω hω => ?_
      simp only [Finset.mem_filter] at hω
      refine absurd ?_ hp
      rw [← hE ω hω.2]
      convert Finset.mem_image_of_mem (fun ω => (g ω, Y ω)) hω.1
    rw [hz _ (fun ω h => h.2), hz _ (fun ω h => h.2)]
    simp [entropyGap]

theorem tailFunctional_decay_on_interval (hL : EntropyBasics) {ε θ : ℝ} (hε : 0 < ε) (hEpsLe15 : ε ≤ 1)
    (hθ : AdmissibleEntropyParameters ε θ) (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (Z V : Ω → ℤ) (lam : Ω → α) (W : Ω → γ)
    (hW : μ.IsDeterminedBy W (fun ω => (lam ω, Z ω + V ω)))
    (hind : ∀ (P : α → ℤ → Prop) (Q : ℤ → Prop), μ.hProb2 (fun ω => P (lam ω) (Z ω) ∧ Q (V ω)) =
      μ.hProb2 (fun ω => P (lam ω) (Z ω)) * μ.hProb2 (fun ω => Q (V ω)))
    (hTail10 : ∀ l, 2 * μ.hProb2 (fun ω => lam ω = l ∧ 0 < Z ω) ≤ μ.hProb2 fun ω => lam ω = l)
    (hEntropyGap : ∀ k : ℤ, 0 ≤ k → μ.condEntropy (fun ω => k < Z ω) lam = 0 ∨
      ε * μ.condEntropy (fun ω => k < Z ω) lam < μ.condEntropy (fun ω => k < Z ω) W)
    (R a n r : ℕ) (hRLeA2 : R ≤ a) (hn : 1 ≤ n) (hr : (r : ℝ) ≤ θ * n)
    (hV₁ : μ.hProb2 (fun ω => V ω < -(r : ℤ)) ≤ θ) (hV₂ : μ.hProb2 (fun ω => (r : ℤ) < V ω) ≤ θ)
    (hV₃ : μ.hProb2 (fun ω => (a : ℤ) - R < V ω) ≤ θ) :
    tailFunctional μ Z lam ((a + n - 1 : ℕ) : ℝ) ≤
      (tailFunctional μ Z lam R + μ.hProb2 (fun ω => (a : ℤ) - R < V ω)) / 64 := by
  set w := μ.hProb2 (fun ω => (a : ℤ) - R < V ω) with hwInv
  set weightA := tailFunctional μ Z lam ((a + n - 1 : ℕ) : ℝ) with hTailA
  set weightR := tailFunctional μ Z lam R with hTailR
  have hw0 : 0 ≤ w := prob_nonneg3 μ hμ _
  have hWNonneg : 0 ≤ weightR := tailFunctional_nonneg μ hμ Z lam _
  have hThetaPos : 0 < θ := hθ.1
  set s := Finset.Ico (a : ℤ) (a + n) with hsDef2
  have hs : s.card = n := by simp [hsDef2]
  have hmem : ∀ k ∈ s, (a : ℤ) ≤ k ∧ k < a + n := fun k hk => Finset.mem_Ico.mp hk
  have hLinBound : (n : ℝ) * θ + r ≤ 2 * n * θ := by linarith
  have hProbSum : ∑ l ∈ μ.supp.image lam, μ.hProb2 (fun ω => lam ω = l) = 1 := by
    have h := sum_prob_event_fibers μ (fun _ => True) lam
    simp only [true_and] at h
    rw [h]
    unfold FiniteDistribution.hProb2
    simpa using hμ.2
  have hTailSum : ∑ k ∈ s, μ.condEntropy (fun ω => k < Z ω) W ≤ ε / 128 * n * (weightR + w) := by
    calc ∑ k ∈ s, μ.condEntropy (fun ω => k < Z ω) W
        ≤ ∑ k ∈ s, ∑ l ∈ μ.supp.image lam,
            (entropyGap (μ.hProb2 fun ω => k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l)
                (μ.hProb2 fun ω => ¬ k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l) +
              entropyGap (μ.hProb2 fun ω => k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)
                (μ.hProb2 fun ω => ¬ k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hIndep : μ.IsDeterminedBy W (fun ω => (k < Z ω + V ω, lam ω)) := by
            intro ω hω ω' hOmegaMem h
            have h' := hW ω hω ω' hOmegaMem h
            simp only [Prod.mk.injEq] at h' ⊢
            exact ⟨by rw [h'.2], h'.1⟩
          have h1 := (hL μ (fun ω => k < Z ω) (fun ω => (k < Z ω + V ω, lam ω)) W hμ).2.2.2.1 hIndep
          rw [condEntropy_event_pair_eq_sum] at h1
          exact h1
      _ = ∑ l ∈ μ.supp.image lam, ∑ k ∈ s,
            (entropyGap (μ.hProb2 fun ω => k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l)
                (μ.hProb2 fun ω => ¬ k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l) +
              entropyGap (μ.hProb2 fun ω => k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)
                (μ.hProb2 fun ω => ¬ k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)) := Finset.sum_comm
      _ ≤ ∑ l ∈ μ.supp.image lam, ε / 128 * n * (μ.hProb2 (fun ω => lam ω = l) *
            tailWeight (μ.hProb2 (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) / μ.hProb2 (fun ω => lam ω = l)) +
            μ.hProb2 (fun ω => lam ω = l) * w) := by
          refine Finset.sum_le_sum fun l _ => ?_
          have hCondBound := sum_downward_crossing_prob_le μ hμ Z V lam hind l R a n r hRLeA2 θ hV₁
          have hTail13 := sum_upward_crossing_prob_le μ hμ Z V lam hind l R a n r θ hV₂
          have hp0 := prob_nonneg3 μ hμ (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ))
          refine sum_paired_entropy_gaps_le hε hEpsLe15 hθ s n hs _ _ _ _ _ _ w
            (fun k _ => prob_nonneg3 μ hμ _) (fun k _ => prob_nonneg3 μ hμ _)
            (fun k _ => prob_nonneg3 μ hμ _) (fun k _ => prob_nonneg3 μ hμ _) ?_ ?_ hp0
            (prob_mono3 μ hμ fun ω h => h.1) hw0 hV₃ ?_ ?_
          · intro k hk
            refine prob_mono3 μ hμ fun ω h => ⟨h.2.2, ?_⟩
            have : (R : ℤ) < Z ω := by have := (hmem k hk).1; omega
            exact_mod_cast this
          · intro k _
            exact prob_mono3 μ hμ fun ω h => h.2.2
          · calc ∑ k ∈ s, μ.hProb2 (fun ω => k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)
                = ∑ k ∈ s, μ.hProb2 (fun ω => (k < Z ω ∧ ¬ k < Z ω + V ω) ∧ lam ω = l) :=
                  Finset.sum_congr rfl fun k _ => prob_congr2 μ fun ω => and_assoc.symm
              _ ≤ _ := hCondBound
              _ ≤ _ := mul_le_mul_of_nonneg_right hLinBound hp0
          · calc ∑ k ∈ s, μ.hProb2 (fun ω => ¬ k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l)
                = ∑ k ∈ s, μ.hProb2 (fun ω => (¬ k < Z ω ∧ k < Z ω + V ω) ∧ lam ω = l) :=
                  Finset.sum_congr rfl fun k _ => prob_congr2 μ fun ω => and_assoc.symm
              _ ≤ _ := hTail13
              _ ≤ _ := by
                have := mul_le_mul_of_nonneg_right hLinBound hp0
                nlinarith
      _ = ε / 128 * n * (weightR + w) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hProbSum, one_mul]
          rfl
  have hLowerBound : ∀ k ∈ s, weightA / 2 ≤ μ.condEntropy (fun ω => k < Z ω) lam := by
    intro k hk
    have hkNonneg9 : 0 ≤ k := le_trans (Int.natCast_nonneg a) (hmem k hk).1
    have hkLe : k ≤ ((a + n - 1 : ℕ) : ℤ) := by have := (hmem k hk).2; omega
    refine le_trans ?_ (half_avg_gauge_le_condEntropy μ hμ (fun ω => k < Z ω) lam ?_)
    · apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
      refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (prob_nonneg3 μ hμ _)
      have himp : ∀ ω, (lam ω = l ∧ ((a + n - 1 : ℕ) : ℝ) < (Z ω : ℝ)) → (k < Z ω ∧ lam ω = l) := by
        intro ω h
        have : ((a + n - 1 : ℕ) : ℤ) < Z ω := by exact_mod_cast h.2
        exact ⟨by omega, h.1⟩
      obtain ⟨h0, -⟩ := prob_ratio_mem_unit_interval μ hμ (E := fun ω => lam ω = l ∧ ((a + n - 1 : ℕ) : ℝ) < (Z ω : ℝ))
        (F := fun ω => lam ω = l) (fun ω h => h.1)
      obtain ⟨-, h1⟩ := prob_ratio_mem_unit_interval μ hμ (E := fun ω => k < Z ω ∧ lam ω = l)
        (F := fun ω => lam ω = l) (fun ω h => h.2)
      exact entropyGauge_mono h0
        (div_le_div_of_nonneg_right (prob_mono3 μ hμ himp) (prob_nonneg3 μ hμ _)) h1
    · intro l
      refine le_trans ?_ (hTail10 l)
      have := prob_mono3 μ hμ (E := fun ω => k < Z ω ∧ lam ω = l) (F := fun ω => lam ω = l ∧ 0 < Z ω)
        (fun ω h => ⟨h.2, by omega⟩)
      linarith
  by_contra hCompatibility
  have hcon := not_le.mp hCompatibility
  have hEpsPos : 0 < weightA := lt_of_le_of_lt (by positivity) hcon
  have hsNonempty : s.Nonempty := by
    rw [← Finset.card_pos, hs]; omega
  have hstrict : ∀ k ∈ s, ε * (weightA / 2) < μ.condEntropy (fun ω => k < Z ω) W := by
    intro k hk
    have hl := hLowerBound k hk
    have hkNonneg9 : 0 ≤ k := le_trans (Int.natCast_nonneg a) (hmem k hk).1
    rcases hEntropyGap k hkNonneg9 with h0 | h1
    · linarith
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hl hε.le) h1
  have hsum := Finset.sum_lt_sum_of_nonempty hsNonempty hstrict
  rw [Finset.sum_const, hs, nsmul_eq_mul] at hsum
  have h2 := lt_of_lt_of_le hsum hTailSum
  have e1 : (n : ℝ) * (ε * (weightA / 2)) = (n * ε / 2) * weightA := by ring
  have e2 : ε / 128 * n * (weightR + w) = (n * ε / 2) * ((weightR + w) / 64) := by ring
  rw [e1, e2] at h2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := lt_of_mul_lt_mul_left h2 (by positivity)
  linarith

end ArithmeticResults.SumProduct2.ConditionalTailDecay
