/- Reading edition
Splits index sets into two summands, bounds box cardinalities logarithmically, shows
translations are bijective and commute with embedding, and assembles a frame-level
approximation transfer under a band hypothesis.
-/

module

public import P.Zeta.M.MixedModulusCoordinateMerge
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.B.BalancedPullbackActionBounds
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.S.StackBoxSplitPushforward
public import P.Zeta.A.AsympMonotoneUnderLift
public import P.Zeta.M.MergedStateComparisonPreservation

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.SieveParams.DigitMap

namespace SumSplitTransfer

variable {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀]

def extendRightCellFamily {w : Setup2} {sc : InfiniteDepthScaling} {a : σ₁ ⊕ σ₀ → ℕ → ℝ → ℝ≥0} {q : σ₁ ⊕ σ₀ → ℕ} {q' : σ₀ → ℕ}
    [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)] (ζ' : ∀ i, CellStableFamily w sc (q' i) (a (Sum.inr i))) :
    ∀ α, α ∈ rightSummands σ₁ σ₀ → CellStableFamily w sc (mixedModuli q q' α) (a α)
  | Sum.inl _, h => absurd h (by simp [rightSummands])
  | Sum.inr i, _ => ζ' i

theorem sum_rightSummands_eq (f : σ₁ ⊕ σ₀ → ℝ) : ∑ α ∈ rightSummands σ₁ σ₀, f α = ∑ i : σ₀, f (Sum.inr i) := by
  simp [rightSummands, Finset.sum_filter, Fintype.sum_sum_type]

theorem sum_rightSummand_grid_eq (N : ℕ) (f : σ₁ ⊕ σ₀ → ℝ) :
    ∑ k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∈ rightSummands σ₁ σ₀}, f k.1.1 = N * ∑ i : σ₀, f (Sum.inr i) := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun k : (σ₁ ⊕ σ₀) × Fin N => k.1 ∈ rightSummands σ₁ σ₀) (by simp)
    (fun k => f k.1)]
  rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp [rightSummands, Finset.mul_sum]

theorem log_card_box_le3 (N : ℕ) (q degreeVec : σ₁ ⊕ σ₀ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (degreeVec α)]
    (hle : ∀ i, (degreeVec (Sum.inr i) : ℝ) ≤ q (Sum.inr i)) :
    Real.log (Fintype.card (ChosenDigits N (rightSummands σ₁ σ₀) q degreeVec)) ≤
      2 * N * ∑ i : σ₀, Real.log (q (Sum.inr i)) := by
  have hpos : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hSizePos : ∀ α, (0 : ℝ) < degreeVec α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (degreeVec α))
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod (fun k _ => by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul]; exact (mul_pos (hpos _) (hSizePos _)).ne')]
  calc ∑ k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∈ rightSummands σ₁ σ₀},
        Real.log (Fintype.card (ZMod (q k.1.1) × ZMod (degreeVec k.1.1)) : ℝ)
      ≤ ∑ k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∈ rightSummands σ₁ σ₀}, 2 * Real.log (q k.1.1) := by
        refine Finset.sum_le_sum fun k _ => ?_
        obtain ⟨⟨α, l⟩, hα⟩ := k
        rcases α with i | i
        · simp [rightSummands] at hα
        · rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
            Real.log_mul (hpos _).ne' (hSizePos _).ne']
          have := Real.log_le_log (hSizePos _) (hle i)
          simp only
          linarith
    _ = 2 * N * ∑ i : σ₀, Real.log (q (Sum.inr i)) := by
        rw [sum_rightSummand_grid_eq N (fun α => 2 * Real.log (q α)), ← Finset.mul_sum]
        ring

variable {N : ℕ} {q : σ₁ ⊕ σ₀ → ℕ} {q' : σ₀ → ℕ} [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)]

theorem val_cast_left_eq (i : σ₁) (l : Fin N) (x : ZMod (q (Sum.inl i))) :
    (((x.val : ℕ) : ZMod (chosenModulus N (rightSummands σ₁ σ₀) q (mixedModuli q q') (Sum.inl i, l)))).val = x.val := by
  have hB : chosenModulus N (rightSummands σ₁ σ₀) q (mixedModuli q q') (Sum.inl i, l) = q (Sum.inl i) := by simp [chosenModulus, rightSummands]
  rw [ZMod.val_natCast, hB]
  exact Nat.mod_eq_of_lt (ZMod.val_lt x)

theorem translation_bijective {Δ : Type} {σ : Type} (t : Δ → σ × Fin N → ℤ) {Q : σ × Fin N → ℕ} (d : Δ) :
    Function.Bijective fun B : (∀ k, ZMod (Q k)) => shiftResidues t B d := by
  refine ⟨fun B B' h => ?_, fun B => ⟨fun k => B k - ((t d k : ℤ) : ZMod (Q k)), ?_⟩⟩
  · funext k
    have := congrFun h k
    simpa [shiftResidues] using this
  · funext k
    simp [shiftResidues]

theorem embed_translation_commute {Δ : Type} (t : Δ → σ₁ × Fin N → ℤ)
    (p : (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) × (∀ k : σ₀ × Fin N, ZMod (q' k.1))) (d : Δ) :
    mergeCoordinates N q q' (shiftResidues t p.1 d, p.2) = shiftResidues (extendByZero10 t) (mergeCoordinates N q q' p) d := by
  funext k
  rcases k with ⟨i | i, l⟩
  · have hB : chosenModulus N (rightSummands σ₁ σ₀) q (mixedModuli q q') (Sum.inl i, l) ∣ q (Sum.inl i) := by
      simp [chosenModulus, rightSummands]
    simp only [mergeCoordinates, shiftResidues, extendByZero10, ZMod.natCast_val]
    rw [ZMod.cast_add hB, ZMod.cast_intCast hB]
  · simp [mergeCoordinates, shiftResidues, extendByZero10]

end SumSplitTransfer

theorem frame_band_approximation_transfer (hH : BandApproximantExists) : ∃ c : ℕ, ∀ (w : Setup2), AdaptedPathDistanceIdentity w.A →
    ∀ (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (S z : ℝ), TowerSandwichBounds c sc g S z →
    ∀ (σ₁ σ₀ : Type) [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] (N : ℕ)
      (a : σ₁ ⊕ σ₀ → ℕ → ℝ → ℝ≥0) (q Ω : σ₁ ⊕ σ₀ → ℕ) [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.VanishingWeights sc (q α) (a α)) (M : σ₁ ⊕ σ₀ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.VanishingWeights sc Q (a α))) →
    ∀ (q' : σ₀ → ℕ) [∀ i, NeZero (q' i)],
      (∀ i, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' i) → (∀ i, (q' i : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q (Sum.inr i)) →
    ∀ (ζ' : ∀ i, CellStableFamily w sc (q' i) (a (Sum.inr i))),
      (∀ i (X : SampleDomain → ZMod (q' i)), Uniform2 X →
        |norm2 ((ζ' i).Y X) ^ 2 - crossEnergy sc.n (a (Sum.inr i)) (a (Sum.inr i))| ≤ 1 / sc.T) →
    ∀ (y : StructuralData w (∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1))) (R D o ε : ℝ),
      (∀ X : SampleDomain → ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1), Uniform2 X → w.PathApproximation (y.Y X) R D o ∧
        dist (y.Y X) (w.stackedOutput N J fun k ω => X ω k) ≤
          ε * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ)) →
      1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ → 0 ≤ ε → ε ≤ 1 →
    ∀ (budget4 S₁ deltaR : ℝ), ApproxRegime budget4 S₁ deltaR →
      2 * R + S ^ 11 * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * Real.log sc.T ≤ S₁ →
      1 ≤ g.β * sc.T →
      D - N * ∑ i : σ₀, totalProfileMass sc.n (a (Sum.inr i)) *
          (Real.log (q (Sum.inr i)) - Real.log (q' i) - (2 * c + 1) * Real.log (g.β * sc.T)) +
        ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z) ≤ budget4 / 10 ^ 9 →
    ∃ (degreeVec : σ₁ ⊕ σ₀ → ℕ) (_ : ∀ α, NeZero (degreeVec α)) (y' : StructuralData w (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1)))),
      y' = projectLeftFamily N q q' degreeVec y (S ^ 10).toNNReal ∧
      ControlledApprox y' (StructuralData.stack fun k : σ₁ × Fin N => (J (Sum.inl k.1)).toStructuralData)
        ((ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ)) ∧
      HasUniformPathApproximation y' (2 * R + S ^ 11 * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * Real.log sc.T + deltaR)
        (D - N * ∑ i : σ₀, totalProfileMass sc.n (a (Sum.inr i)) *
            (Real.log (q (Sum.inr i)) - Real.log (q' i) - (2 * c + 1) * Real.log (g.β * sc.T)) +
          ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z) +
          S₁ ^ 6 * Real.log budget4)
        (o + 2 / sc.T + 2 * deltaR) ∧
      (∀ Condition Λ em : ℝ, AsympMonotone y Condition Λ em → 2 * N * ∑ i : σ₀, Real.log (q (Sum.inr i)) ≤ Condition →
        AsympMonotone y' Condition (Λ + 2 * S ^ 10) em) ∧
      (∀ {Q : σ₁ × Fin N → ℕ} [∀ k, NeZero (Q k)] (ξ : StructuralData w (∀ k, ZMod (Q k))) (δ : ℝ),
        Le addLeftCoordinates ξ y δ → Le liftAdd ξ y' δ) ∧
      (∀ {Δ : Type} [Fintype Δ] (ζ : StructuralData w Δ) (t : Δ → σ₁ × Fin N → ℤ) (δ : ℝ),
        Le (shiftResidues (extendByZero10 t)) y ζ δ → Le (shiftResidues t) y' ζ δ) := by
  obtain ⟨c, hc⟩ := exists_modulus_change_entropy_bound hH
  refine ⟨c, ?_⟩
  intro w hw sc g S z hMid σ₁ σ₀ _ _ _ _ N a q Ω _ hF J M hMBound hLogM hAgreeUpper q' _ hqPrimeLower hqPrimeLe ζ' hζ' y R D o ε hy
    hR1 hRT hD0 hDT hONonneg hMAux10 hε0 hkAux4 budget4 S₁ deltaR hr hS₁ hOneLeBetaT6 hBudget3
  obtain ⟨degreeVec, hSizeSpec, -, hCeilAux, -, hCeilFinal⟩ := hc w hw sc g S z hMid (σ₁ ⊕ σ₀) N a q Ω hF J M hMBound hLogM hAgreeUpper
    (rightSummands σ₁ σ₀) (mixedModuli q q')
    (by
      rintro (i | i) hi
      · simp [rightSummands] at hi
      · simpa [mixedModuli] using hqPrimeLower i)
    (by
      rintro (i | i) hi
      · simp [rightSummands] at hi
      · simpa [mixedModuli] using hqPrimeLe i)
    (SumSplitTransfer.extendRightCellFamily ζ')
    (by
      rintro (i | i) hi X hX
      · simp [rightSummands] at hi
      · exact hζ' i X hX)
    y R D o ε hy hR1 hRT hD0 hDT hONonneg hMAux10 hε0 hkAux4
  have hS0 : 0 ≤ S := by linarith [hMid.logBound2, hMid.valLeOne]
  have hρ : (((S ^ 10).toNNReal : ℝ≥0) : ℝ) = S ^ 10 := Real.coe_toNNReal _ (pow_nonneg hS0 10)
  have hSumBound : ∑ α ∈ rightSummands σ₁ σ₀, totalProfileMass sc.n (a α) *
        (Real.log (q α) - Real.log (mixedModuli q q' α) - (2 * c + 1) * Real.log (g.β * sc.T)) =
      ∑ i : σ₀, totalProfileMass sc.n (a (Sum.inr i)) *
        (Real.log (q (Sum.inr i)) - Real.log (q' i) - (2 * c + 1) * Real.log (g.β * sc.T)) :=
    SumSplitTransfer.sum_rightSummands_eq _
  refine ⟨degreeVec, hSizeSpec, _, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro X hX
    have hApprox : ControlledApprox (mixedLift N (rightSummands σ₁ σ₀) q (mixedModuli q q') degreeVec y (S ^ 10).toNNReal) _ _ :=
      fun Z hDataZ => (hCeilFinal Z hDataZ).1
    have h1 := ControlledApprox.push (ControlledApprox.comap2 (isBalanced_mergeCoordinates N q q') hApprox) X hX
    have h2 := CoordinateMerge.push_comap_box_stack_controlled_zero N q q'
      (fun k => (SumSplitTransfer.extendRightCellFamily ζ' k.1.1 k.2).toStructuralData) (fun α => (J α).toStructuralData) X hX
    calc _ ≤ _ := dist_triangle _ _ _
      _ ≤ _ := add_le_add h1 h2
      _ = _ := add_zero _
  · have hCertificate : HasUniformPathApproximation (mixedLift N (rightSummands σ₁ σ₀) q (mixedModuli q q') degreeVec y (S ^ 10).toNNReal) _ _ _ :=
      fun Z hDataZ => (hCeilFinal Z hDataZ).2
    rw [hSumBound] at hCertificate
    exact pathApprox_push hr hS₁ hBudget3 (pathApprox_comap (isBalanced_mergeCoordinates N q q') hCertificate)
  · intro Condition Λ em hm hLambdaCond
    have hle : ∀ i, (degreeVec (Sum.inr i) : ℝ) ≤ q (Sum.inr i) := by
      intro i
      have h := hCeilAux (Sum.inr i) (by simp [rightSummands])
      have h1 : (1 : ℝ) ≤ ((mixedModuli q q' (Sum.inr i) : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
      have h2 : (1 : ℝ) ≤ (g.β * sc.T) ^ (2 * c) := one_le_pow₀ hOneLeBetaT6
      have h0 : (0 : ℝ) ≤ degreeVec (Sum.inr i) := Nat.cast_nonneg _
      nlinarith [mul_nonneg h0 (sub_nonneg.2 h1),
        mul_nonneg (mul_nonneg h0 (zero_le_one.trans h1)) (sub_nonneg.2 h2)]
    have hcard := (SumSplitTransfer.log_card_box_le3 N q degreeVec hle).trans hLambdaCond
    have h := asympMonotone_push (asympMonotone_comap (isBalanced_mergeCoordinates N q q')
      (CoordinateMerge.asympMonotone_lift_add_two_rho N (rightSummands σ₁ σ₀) q (mixedModuli q q') degreeVec y (S ^ 10).toNNReal hm hcard))
    rw [hρ] at h
    exact h
  · intro Q _ ξ δ h
    have h1 := le_comap_right
      (CoordinateMerge.le_merged_of_le N q q' degreeVec y (S ^ 10).toNNReal ξ δ h) (isBalanced_mergeCoordinates N q q')
    refine le_push_right (actPair := liftAdd) (fun B p => ?_) h1
    funext k
    simp only [addLeftCoordinates, liftAdd, mergeCoordinates]
    rw [SumSplitTransfer.val_cast_left_eq]
  · intro Δ _ ζ t δ h
    have h1 := mixedLift_translation_le N (rightSummands σ₁ σ₀) q (mixedModuli q q') degreeVec y (S ^ 10).toNNReal ζ (extendByZero10 t)
      (by
        rintro d ⟨i | i, l⟩ hk
        · simp [rightSummands] at hk
        · rfl) δ h
    have hb := SumSplitTransfer.translation_bijective (Q := fun k : σ₁ × Fin N => q (Sum.inl k.1)) t
    have h2 := BalancedActionPullback.le_comap_of_equivariant h1 (isBalanced_mergeCoordinates N q q')
      (act' := fun p d => (shiftResidues t p.1 d, p.2)) (fun d => (hb d).prodMap Function.bijective_id)
      (SumSplitTransfer.embed_translation_commute t)
    exact le_push_left (actPair := shiftResidues t) hb (fun p d => rfl) h2

end ZetaTheory.SieveParams
