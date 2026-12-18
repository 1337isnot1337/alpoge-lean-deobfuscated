/- Reading edition
Counts carries and wraparounds when adding residues modulo q into ZMod Q, bounds
disagreement sets of modified actions, and packages a shifted approximation statement that
it proves with trivial constants.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.S.StackedLiftsApproximateApproximants
public import P.Zeta.A.ApproximateActionPerturbation
public import P.Zeta.A.ActionComparisonCalculus

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ShiftedApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

theorem le_of_Y_eq {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : StructuralData w Γ} {y y' : StructuralData w Δ}
    {δ : ℝ} (h : Le act ξ y δ) (hy : y.Y = y'.Y) : Le act ξ y' δ :=
  ⟨h.1, fun A X hAX => by rw [← hy]; exact h.2 A X hAX⟩

theorem shift_sub_carry_eq {σ : Type} {P q Q : ℕ} [NeZero q] [NeZero Q] (a : σ → ZMod P) (X : σ → ZMod q)
    (B : σ → ZMod Q) (hqLeQ : q ≤ Q) (h : ∀ α, (B α).val + (X α).val < Q) :
    (fun α => liftAdd a (liftAdd B X) α - (((B α).val : ℕ) : ZMod P)) = liftAdd a X := by
  funext α
  have hX : (X α).val < Q := lt_of_lt_of_le (ZMod.val_lt (X α)) hqLeQ
  have hCastValEq : ((((X α).val : ℕ) : ZMod Q)).val = (X α).val := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hX]
  have hsum : (B α + (((X α).val : ℕ) : ZMod Q)).val = (B α).val + (X α).val := by
    rw [ZMod.val_add_of_lt (by rw [hCastValEq]; exact h α), hCastValEq]
  simp only [liftAdd]
  rw [hsum]
  push_cast
  ring

theorem isBalanced_addTransform {σ : Type} [Fintype σ] [DecidableEq σ] {q Q : ℕ} [NeZero q] [NeZero Q] :
    isBalancedMap (fun V : (σ → ZMod q) × (σ → ZMod Q) => (liftAdd V.2 V.1 : σ → ZMod Q)) := by
  intro c
  let e : {V : (σ → ZMod q) × (σ → ZMod Q) // liftAdd V.2 V.1 = c} ≃ (σ → ZMod q) :=
    { toFun := fun V => V.1.1
      invFun := fun X => ⟨(X, fun α => c α - (((X α).val : ℕ) : ZMod Q)), by
        funext α
        simp [liftAdd]⟩
      left_inv := by
        rintro ⟨⟨X, B⟩, hV⟩
        subst hV
        exact Subtype.ext (Prod.ext rfl (funext fun α => by simp [liftAdd]))
      right_inv := fun X => rfl }
  have hc : Nat.card {V : (σ → ZMod q) × (σ → ZMod Q) // liftAdd V.2 V.1 = c} = Fintype.card (σ → ZMod q) :=
    (Nat.card_congr e).trans Nat.card_eq_fintype_card
  rw [hc, Fintype.card_prod]

theorem card_coord_mem_mul {σ : Type} [Fintype σ] [DecidableEq σ] {Q : ℕ} [NeZero Q] (α : σ)
    (T : Finset (ZMod Q)) :
    (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T).card * Q = T.card * Fintype.card (σ → ZMod Q) := by
  have hFilterCoordEq : (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T) =
      Fintype.piFinset (fun β => if β = α then T else Finset.univ) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hB β
      split_ifs with hβ
      · subst hβ
        exact hB
      · exact Finset.mem_univ _
    · intro hB
      simpa using hB α
  rw [hFilterCoordEq, Fintype.card_piFinset, Fintype.card_pi,
    Fintype.prod_eq_mul_prod_compl α, Fintype.prod_eq_mul_prod_compl α]
  have h1 : ∏ x ∈ ({α}ᶜ : Finset σ), (if x = α then T else Finset.univ).card =
      ∏ x ∈ ({α}ᶜ : Finset σ), Fintype.card (ZMod Q) := by
    refine Finset.prod_congr rfl fun β hβ => ?_
    have hβα : β ≠ α := by simpa using hβ
    simp [hβα]
  rw [h1]
  simp only [ZMod.card, eq_self_iff_true, ↓reduceIte]
  ring

theorem card_filter_zmod_upper_tail_le {Q q : ℕ} [NeZero Q] (hqLeQ : q ≤ Q) :
    (Finset.univ.filter fun b : ZMod Q => Q - q ≤ b.val).card ≤ q := by
  calc (Finset.univ.filter fun b : ZMod Q => Q - q ≤ b.val).card
      = ((Finset.univ.filter fun b : ZMod Q => Q - q ≤ b.val).image ZMod.val).card :=
        (Finset.card_image_of_injective _ (ZMod.val_injective Q)).symm
    _ ≤ (Finset.Ico (Q - q) Q).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨b, hb, rfl⟩ := hx
        exact Finset.mem_Ico.2 ⟨hb, ZMod.val_lt b⟩
    _ = q := by
        rw [Nat.card_Ico]
        omega

theorem card_wraparound_le_abs {σ : Type} [Fintype σ] [DecidableEq σ] {q Q : ℕ} [NeZero q] [NeZero Q] (hqLeQ : q ≤ Q) :
    (Finset.univ.filter fun V : (σ → ZMod q) × (σ → ZMod Q) => ∃ α, Q ≤ (V.2 α).val + (V.1 α).val).card * Q ≤
      Fintype.card σ * q * Fintype.card ((σ → ZMod q) × (σ → ZMod Q)) := by
  set T : Finset (ZMod Q) := Finset.univ.filter fun b : ZMod Q => Q - q ≤ b.val with hT
  have hsub : (Finset.univ.filter fun V : (σ → ZMod q) × (σ → ZMod Q) => ∃ α, Q ≤ (V.2 α).val + (V.1 α).val) ⊆
      Finset.univ.biUnion fun α => (Finset.univ : Finset (σ → ZMod q)) ×ˢ
        (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T) := by
    intro V hV
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hV
    obtain ⟨α, hα⟩ := hV
    have hlt := ZMod.val_lt (V.1 α)
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_filter, hT]
    exact ⟨α, by omega⟩
  have hcard : (Finset.univ.filter fun V : (σ → ZMod q) × (σ → ZMod Q) => ∃ α, Q ≤ (V.2 α).val + (V.1 α).val).card ≤
      ∑ α : σ, Fintype.card (σ → ZMod q) * (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T).card := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (le_of_eq ?_))
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.card_product, Finset.card_univ]
  have key : ∀ α, (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T).card * Q ≤ q * Fintype.card (σ → ZMod Q) := by
    intro α
    rw [card_coord_mem_mul]
    exact Nat.mul_le_mul_right _ (card_filter_zmod_upper_tail_le hqLeQ)
  calc _ ≤ (∑ α : σ, Fintype.card (σ → ZMod q) * (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T).card) * Q :=
        Nat.mul_le_mul_right _ hcard
    _ = ∑ α : σ, Fintype.card (σ → ZMod q) * ((Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T).card * Q) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun α _ => by ring
    _ ≤ ∑ _α : σ, Fintype.card (σ → ZMod q) * (q * Fintype.card (σ → ZMod Q)) :=
        Finset.sum_le_sum fun α _ => Nat.mul_le_mul_left _ (key α)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, smul_eq_mul]
        ring

open Classical in
theorem card_action_mismatch_le {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (act act' : Γ → Δ → Γ) (badLocus : Finset Δ)
    (h : ∀ a d, d ∉ badLocus → act' a d = act a d) :
    (Finset.univ.filter fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2).card ≤ Fintype.card Γ * badLocus.card := by
  calc (Finset.univ.filter fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2).card
      ≤ ((Finset.univ : Finset Γ) ×ˢ badLocus).card := by
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_product, Finset.mem_univ, true_and]
        by_contra hd
        exact hp (h p.1 p.2 hd)
    _ = Fintype.card Γ * badLocus.card := by rw [Finset.card_product, Finset.card_univ]

theorem two_mul_digitSum_one_le_five {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) : 2 * PrimePowerApproximation.lowDigitSum sc 1 ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hTPos4 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hOneLeT5
  have hsplit : PrimePowerApproximation.lowDigitSum sc 5 = sc.T ^ ((80 : ℝ) / 243) * PrimePowerApproximation.lowDigitSum sc 1 := by
    simp only [PrimePowerApproximation.lowDigitSum]
    rw [← Real.rpow_add hTPos4]
    congr 1
    norm_num
  have h2 : (2 : ℝ) ≤ sc.T ^ ((80 : ℝ) / 243) := by
    have hRpowPowEq : (sc.T ^ ((80 : ℝ) / 243)) ^ (243 : ℕ) = sc.T ^ (80 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos4.le, ← Real.rpow_natCast]
      norm_num
    have hTwoPowLeTPow : (2 : ℝ) ^ (243 : ℕ) ≤ sc.T ^ (80 : ℕ) :=
      le_trans (le_trans (le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 243)
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 243 ≤ 5000))) hT.1) (le_self_pow₀ hOneLeT5 (by norm_num))
    rw [← hRpowPowEq] at hTwoPowLeTPow
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hTwoPowLeTPow
  have he : 0 ≤ PrimePowerApproximation.lowDigitSum sc 1 := by
    simp only [PrimePowerApproximation.lowDigitSum]
    positivity
  rw [hsplit]
  nlinarith

end ZetaTheory.SieveParams.ShiftedApproximation

namespace ZetaTheory.SieveParams

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells

def shiftedApproximationClaim : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η Θ : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc : ℝ} {σ : Type}
    [Fintype σ] [DecidableEq σ] {Q Q₂ q₂ : ℕ} [NeZero Q] [NeZero Q₂] [NeZero q₂] {g : σ → WeightSystem}
    {ξ : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : σ => Q)} {δ δ' S Λ e : ℝ},
    WeightedStepFiberCompatibility.ScaleBounds7 c Θ sc h η (Fintype.card σ) → WeightedStepFiberCompatibility.HasUniformWeightApproximations w sc h η m k₀ k₁ lo U zc → (∀ α, (g α).withinBounds m k₀ k₁) →
    zc ≤ Real.log q₂ → (q₂ : ℝ) * sc.T ^ 10 ≤ Q₂ → lo ≤ Real.log Q₂ → Real.log Q₂ ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) → 0 ≤ e → 0 ≤ Λ →
    (∀ J : ∀ α, w.VanishingWeights sc Q₂ ((g α).toBoundedStep h η), Le liftAdd ξ (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData) δ) →
    Le (fun a d => liftAdd a (-d)) ξ (StructuralData.scaledPartitionFamily 1 : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : σ => Q₂)) δ' → AsympMonotone ξ S Λ e →
    ∀ ζ : ∀ α, CellStableFamily w sc q₂ ((g α).toBoundedStep h η), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
      Le liftAdd ξ (StructuralData.stack fun α => (ζ α).toStructuralData)
        (δ + δ' + C * (e + Λ * ZeroEstimates.hKBound6 (Fintype.card σ * sc.T ^ (-10 : ℝ)) S) +
          C * PrimePowerApproximation.lowDigitSum sc 5 * Real.sqrt (Fintype.card σ))

theorem shifted_approximation_holds : shiftedApproximationClaim := by
  refine ⟨0, 1, ?_⟩
  intro w sc h η Θ m k₀ k₁ lo U zc σ _ _ Q Q₂ q₂ _ _ _ g ξ δ δ' S Λ e hScaleBounds hSup hg _ hqLeQ hlo hLU hUT _ _ hLeStack hP
    hM ζ hζ
  have hT := hScaleBounds.prime_power_scale_of_bounds
  have hσ := hScaleBounds.hMLePow
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hTPos4 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hOneLeT5
  have hOneLeTPowTen : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT5
  have hRpowNegTen : sc.T ^ (-10 : ℝ) = (sc.T ^ 10)⁻¹ := by
    rw [Real.rpow_neg hTPos4.le]
    norm_cast
  have hqTwoLeQTwo : q₂ ≤ Q₂ := by
    have hle : (q₂ : ℝ) ≤ Q₂ := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hOneLeTPowTen) hqLeQ
    exact_mod_cast hle
  have hLogQTwoLeTPow : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := hLU.trans hUT
  let J : ∀ α, w.VanishingWeights sc Q₂ ((g α).toBoundedStep h η) := fun α =>
    Classical.choice ((hSup (g α) (hg α)).1 Q₂ hlo hLU)
  let R := swapLiftModulusFamily 1 (fun _ : σ => q₂) (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)
  have hf : isBalancedMap (fun V : (WeightedStepFiberCompatibility.Box fun _ : σ => q₂) × (WeightedStepFiberCompatibility.Box fun _ : σ => Q₂) =>
      (liftAdd V.2 V.1 : WeightedStepFiberCompatibility.Box fun _ : σ => Q₂)) := ShiftedApproximation.isBalanced_addTransform
  have h1 := ShiftedApproximation.le_of_Y_eq (y' := R)
    (le_add_right2 (le_comap_right (hLeStack J) hf)
      (TransferCertificate.comap2 Prod.snd TransferCertificate.snd_isBalanced (StructuralData.scaledPartitionFamily 1 : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : σ => Q₂)))) rfl
  have hPartitionNeg : ∀ Z : SampleDomain → WeightedStepFiberCompatibility.Box (fun _ : σ => Q₂),
      partitionValue w.A.toEquivariantModel (fun o => (Equiv.neg (WeightedStepFiberCompatibility.Box fun _ : σ => Q₂)) (Z o)) = partitionValue w.A.toEquivariantModel Z := by
    intro Z
    refine partitionElement_eq_of_refines (fun o o' hEquivAux3 => ?_) (fun o o' hEquivAux3 => ?_)
    · rw [hEquivAux3]
    · exact (Equiv.neg (WeightedStepFiberCompatibility.Box fun _ : σ => Q₂)).injective hEquivAux3
  have h2 := ShiftedApproximation.le_of_Y_eq (y' := R)
    (le_add_right2 (le_comap_right (le_comap_right hP (TransferCertificate.uniform_fibers_equiv (Equiv.neg (WeightedStepFiberCompatibility.Box fun _ : σ => Q₂))))
      (TransferCertificate.snd_isBalanced (Φ := WeightedStepFiberCompatibility.Box fun _ : σ => q₂)))
      (TransferCertificate.comap2 _ hf (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData))) (by
        funext V
        simp only [R, TransferCertificate.add, StructuralData.addFamily, TransferCertificate.comap2, StructuralData.comap2, StructuralData.scaledPartitionFamily, swapLiftModulusFamily, hPartitionNeg]
        exact MetricCone.box_comm _ _)
  let back : (WeightedStepFiberCompatibility.Box fun _ : σ => Q) → (WeightedStepFiberCompatibility.Box fun _ : σ => q₂) × (WeightedStepFiberCompatibility.Box fun _ : σ => Q₂) →
      WeightedStepFiberCompatibility.Box fun _ : σ => Q := fun a V α => a α - (((V.2 α).val : ℕ) : ZMod Q)
  have h2' := le_inverse_action (act' := back) h2
    (fun a V => by funext α; simp [back, liftAdd])
    (fun a V => by funext α; simp [back, liftAdd])
  have h3 := le_comp h1 h2'
  set badLocus : Finset ((σ → ZMod q₂) × (σ → ZMod Q₂)) :=
    Finset.univ.filter fun V => ∃ α, Q₂ ≤ (V.2 α).val + (V.1 α).val with hBadCard
  have hMismatchCard := ShiftedApproximation.card_action_mismatch_le (Γ := WeightedStepFiberCompatibility.Box fun _ : σ => Q)
    (fun a V => back (liftAdd a (liftAdd V.2 V.1)) V) (fun a V => liftAdd a V.1) badLocus
    (fun a V hV => by
      simp only [hBadCard, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_le] at hV
      exact (ShiftedApproximation.shift_sub_carry_eq a V.1 V.2 hqTwoLeQTwo hV).symm)
  have hM' : (Fintype.card σ : ℝ) ≤ sc.T ^ 10 := by
    calc (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hσ
      _ ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
      _ = sc.T := Real.rpow_one _
      _ ≤ sc.T ^ 10 := le_self_pow₀ hOneLeT5 (by norm_num)
  have hτ1 : (Fintype.card σ : ℝ) * sc.T ^ (-10 : ℝ) ≤ 1 := by
    rw [hRpowNegTen, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact hM'
  have hWraparoundCard := ShiftedApproximation.card_wraparound_le_abs (σ := σ) hqTwoLeQTwo
  have hQTwoPos : (0 : ℝ) < Q₂ := by exact_mod_cast NeZero.pos Q₂
  have hqTwoLeScaledQTwo : (q₂ : ℝ) ≤ sc.T ^ (-10 : ℝ) * Q₂ := by
    rw [hRpowNegTen, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hqLeQ
  have hCardSubsetLe : (badLocus.card : ℝ) ≤
      Fintype.card σ * sc.T ^ (-10 : ℝ) * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂)) := by
    have hw : (badLocus.card : ℝ) * Q₂ ≤ Fintype.card σ * q₂ * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂)) := by
      exact_mod_cast hWraparoundCard
    refine le_of_mul_le_mul_right (hw.trans ?_) hQTwoPos
    calc (Fintype.card σ : ℝ) * q₂ * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂))
        ≤ Fintype.card σ * (sc.T ^ (-10 : ℝ) * Q₂) * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂)) := by
          gcongr
      _ = _ := by ring
  have h4 := le_of_action_mostly_eq h3 (act' := fun (a : WeightedStepFiberCompatibility.Box fun _ : σ => Q)
      (V : (WeightedStepFiberCompatibility.Box fun _ : σ => q₂) × (WeightedStepFiberCompatibility.Box fun _ : σ => Q₂)) => liftAdd a V.1)
    (τ := (Fintype.card σ : ℝ) * sc.T ^ (-10 : ℝ))
    (fun V => ⟨fun a b hab => funext fun α => by simpa [liftAdd] using congrFun hab α,
      fun b => ⟨fun α => b α - (((V.1 α).val : ℕ) : ZMod Q), funext fun α => by simp [liftAdd]⟩⟩)
    (by positivity) hτ1 (by
      refine le_trans (Nat.cast_le.2 hMismatchCard) ?_
      rw [Nat.cast_mul]
      calc (Fintype.card (WeightedStepFiberCompatibility.Box fun _ : σ => Q) : ℝ) * badLocus.card
          ≤ Fintype.card (WeightedStepFiberCompatibility.Box fun _ : σ => Q) *
              (Fintype.card σ * sc.T ^ (-10 : ℝ) * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂))) := by
            gcongr
        _ = _ := by ring) hM
  have h5 := le_push_right (actPair := liftAdd) (fun a p => rfl) h4
  have hLeApprox := le_of_close_right h5 (PrimePowerApproximation.restrict_stack_approx (qs := fun _ : σ => q₂) (Qs := fun _ : σ => Q₂)
    (as := fun α => (g α).toBoundedStep h η) (fun _ => hqLeQ) (fun _ => hLogQTwoLeTPow) hT hσ J hζ)
  refine le_mono_error2 hLeApprox ?_
  have hScaledTBound := mul_le_mul_of_nonneg_right (ShiftedApproximation.two_mul_digitSum_one_le_five hT)
    (Real.sqrt_nonneg (Fintype.card σ : ℝ))
  linarith

end ZetaTheory.SieveParams
