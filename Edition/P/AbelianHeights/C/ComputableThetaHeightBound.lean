/- Reading edition
Combines diagonal log-sum, frame-realizability and rational-function height estimates into
explicit levels and constants bounding theta-constant heights by discriminant terms, and
proves these levels and constants are computable functions.
-/

module
public import P.AbelianHeights.C.ComputableThetaHeightBounds
public import P.AbelianHeights.E.EffectiveThetaConeAndFrameBounds
public import P.AbelianHeights.T.ThetaHeightDiscriminantAssembly

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField Height Module

def diagonalIndex (g n : ℕ) : ℕ := 2 * (g + 1) * ((n + 1) * g + 1) - 1

def rationalIndex (g n : ℕ) : ℕ := 2 * ((n + 1) * g + 1) - 1

def combinedLevel4 (M₁ : ℕ → ℕ → ℕ) (M₂ modulus3 : ℕ → ℕ) (g n : ℕ) : ℕ :=
  M₁ g (diagonalIndex g n) * M₂ g * modulus3 g

def combinedConstant2 (C₁ C₈ : ℕ → ℕ → ℕ → ℕ → ℕ) (g n M d : ℕ) : ℕ :=
  2 * (C₈ g (rationalIndex g n) M d + g * C₁ g (diagonalIndex g n) M d)

def genusAdjustedLevel (M₁ : ℕ → ℕ → ℕ) (M₂ modulus3 : ℕ → ℕ) (g n : ℕ) : ℕ :=
  if g = 0 then 1 else if g = 1 then combinedLevel4 M₁ M₂ modulus3 2 n
  else combinedLevel4 M₁ M₂ modulus3 g n

def genusAdjustedConstant (C₁ C₈ : ℕ → ℕ → ℕ → ℕ → ℕ) (g n M d : ℕ) : ℕ :=
  if g = 0 then 0 else if g = 1 then combinedConstant2 C₁ C₈ 2 n M d
  else combinedConstant2 C₁ C₈ g n M d

private lemma diagonalIndex_cast_add_one (g n : ℕ) :
    ((diagonalIndex g n : ℕ) : ℝ) + 1 = 2 * (g + 1) * ((n + 1) * g + 1) := by
  unfold diagonalIndex
  have h : 1 ≤ 2 * (g + 1) * ((n + 1) * g + 1) := (by positivity : 0 < 2 * (g + 1) * ((n + 1) * g + 1))
  rw [Nat.cast_sub h]
  push_cast
  ring

private lemma rationalIndex_cast_add_one (g n : ℕ) :
    ((rationalIndex g n : ℕ) : ℝ) + 1 = 2 * ((n + 1) * g + 1) := by
  unfold rationalIndex
  have h : 1 ≤ 2 * ((n + 1) * g + 1) := (by positivity : 0 < 2 * ((n + 1) * g + 1))
  rw [Nat.cast_sub h]
  push_cast
  ring

theorem height_bound_of_genus_ge_two {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ modulus3 : ℕ → ℕ}
    {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ} (h₁ : diagonalLogSumBoundWith M₁ C₁) (h₂ : FrameRealizabilityWithLevelBound M₂)
    (h₈ : rationalFunctionHeightBoundWith modulus3 C₈) (g : ℕ) (hg2 : 2 ≤ g) (n : ℕ) :
    0 < combinedLevel4 M₁ M₂ modulus3 g n ∧ ∀ M : ℕ, 0 < M → combinedLevel4 M₁ M₂ modulus3 g n ∣ M →
      ∀ d : ℕ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
        finrank ℚ L = d → isScaledEmbedding i (thetaConstant M τ) y →
          2 * logHeight y ≤ (g + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| +
            combinedConstant2 C₁ C₈ g n M d := by
  obtain ⟨hM₁, hMOneSpec⟩ := h₁ g hg2 (diagonalIndex g n)
  obtain ⟨hM₂, halg⟩ := h₂ g hg2
  obtain ⟨hBoundFst, hBoundSnd⟩ := h₈ g hg2
  refine ⟨by unfold combinedLevel4; positivity, fun M hMPos hM d τ hτ L _ _ i y hd hy => ?_⟩
  unfold combinedLevel4 at hM
  have d₁ : M₁ g (diagonalIndex g n) ∣ M := Dvd.dvd.trans ⟨M₂ g * modulus3 g, by ring⟩ hM
  have d₂ : M₂ g ∣ M := Dvd.dvd.trans ⟨M₁ g (diagonalIndex g n) * modulus3 g, by ring⟩ hM
  have hBaseDvdM : modulus3 g ∣ M := Dvd.dvd.trans ⟨M₁ g (diagonalIndex g n) * M₂ g, by ring⟩ hM
  set q : ℝ := ((n : ℝ) + 1) * g + 1 with hq
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hOneLeQ : 1 ≤ q := by rw [hq]; nlinarith
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set ε : ℝ := 1 / ((n : ℝ) + 1) with hEpsEq3
  set η : ℝ := 1 / q with hEtaDef
  have hε : 0 < ε := by positivity
  have hEtaNonneg : 0 ≤ η := by positivity
  have hη : η * (g + ε) ≤ ε := by
    rw [hEtaDef, hEpsEq3, hq]
    apply le_of_eq
    field_simp
  obtain ⟨L', _, _, _, i', w, hi', hw⟩ := halg M hMPos d₂ τ hτ L i y hy
  have hy' : isScaledEmbedding i' (thetaConstant M τ) (algebraMap L L' ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi']
    rfl
  have a₁ := hMOneSpec M hMPos d₁ τ hτ L L' i' y w hy' hw
  have a₈ := hBoundSnd M hMPos hBaseDvdM (rationalIndex g n) τ hτ L L' i' y w hy' hw
  rw [hd] at a₁ a₈
  have e₁ : 1 / ((diagonalIndex g n : ℕ) + 1 : ℝ) = η / (2 * (g + 1)) := by
    rw [diagonalIndex_cast_add_one, hEtaDef, hq]
    field_simp
  have e₈ : 1 / ((rationalIndex g n : ℕ) + 1 : ℝ) = η / 2 := by
    rw [rationalIndex_cast_add_one, hEtaDef, hq]
    field_simp
  rw [e₁] at a₁
  rw [e₈] at a₈
  have ha₁ := mul_le_mul_of_nonneg_left a₁ hg
  have hε₁ : (g : ℝ) * (η / (2 * (g + 1))) ≤ η / 2 := by
    rw [mul_div_assoc']
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  set K : ℝ := (C₈ g (rationalIndex g n) M d : ℝ) + g * (C₁ g (diagonalIndex g n) M d : ℝ)
    with hK
  have hHeightBound : (2 - η) * logHeight y ≤ g * Real.log |(discr L : ℝ)| + K := by
    have h0 := logHeight_nonneg y
    nlinarith
  have key := absorb_height_coefficient_error (log_abs_discr_nonneg48 L) hg hε hEtaNonneg hη hHeightBound
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  rw [abs_of_nonneg hK0] at key
  have : (combinedConstant2 C₁ C₈ g n M d : ℝ) = 2 * K := by
    rw [hK]
    unfold combinedConstant2
    push_cast
    ring
  rw [this]
  exact key

theorem height_bound_of_cone_estimates {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ modulus3 : ℕ → ℕ}
    {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ} (h₁ : diagonalLogSumBoundWith M₁ C₁) (h₂ : FrameRealizabilityWithLevelBound M₂)
    (h₈ : rationalFunctionHeightBoundWith modulus3 C₈) (hd : diagonalThetaFactorization) :
    thetaHeightBoundWith (genusAdjustedLevel M₁ M₂ modulus3) (genusAdjustedConstant C₁ C₈) := by
  intro g n
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g
    · refine ⟨by simp [genusAdjustedLevel], fun M _ _ d τ _ L _ _ i y _ _ => ?_⟩
      rw [logHeight_eq_zero_of_subsingleton]
      have := log_abs_discr_nonneg48 L
      simp only [genusAdjustedConstant, ↓reduceIte]
      push_cast
      have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      nlinarith
    · obtain ⟨hpos, h2⟩ := height_bound_of_genus_ge_two h₁ h₂ h₈ 2 le_rfl n
      simp only [genusAdjustedLevel, genusAdjustedConstant, one_ne_zero, ↓reduceIte]
      refine ⟨hpos, fun M hM hdvd d τ hτ L _ _ i y hDegBound hy => ?_⟩
      have hD := log_abs_discr_nonneg48 L
      have hBoundNonneg : (0 : ℝ) ≤ (combinedConstant2 C₁ C₈ 2 n M d : ℝ) := Nat.cast_nonneg _
      by_cases hy0 : y = 0
      · rw [hy0, logHeight_zero]
        have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
        push_cast
        nlinarith
      obtain ⟨hs, hdBound⟩ := hd M τ hM hτ
      obtain ⟨κ, hκ⟩ := hy
      set Y : ThetaCharacteristic 2 M → L :=
        (fun q : ThetaCharacteristic 1 M × ThetaCharacteristic 1 M => y q.1 * y q.2) ∘
          splitGenusTwoCharacteristic M with hY
      have hY' : isScaledEmbedding i (thetaConstant M (doubleDiagonalPeriod τ)) Y := by
        refine ⟨κ ^ 2, funext fun c => ?_⟩
        rw [hdBound c, hκ]
        simp only [hY, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
        ring
      have hb := h2 M hM hdvd d (doubleDiagonalPeriod τ) hs L i Y hDegBound hY'
      have hh : logHeight Y = 2 * logHeight y := by
        rw [hY, logHeight_comp_equiv, logHeight_fun_mul_eq hy0 hy0]
        ring
      rw [hh] at hb
      have hε0 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      push_cast at hb ⊢
      nlinarith
  · have hg0 : g ≠ 0 := by omega
    have hg1 : g ≠ 1 := by omega
    simp only [genusAdjustedLevel,     genusAdjustedConstant, hg0, hg1, ↓reduceIte]
    exact height_bound_of_genus_ge_two           h₁ h₂ h₈ g hg n

private lemma primrec_diagonalIndex : Primrec₂ diagonalIndex := by
  have : Primrec fun p : ℕ × ℕ => 2 * (p.1 + 1) * ((p.2 + 1) * p.1 + 1) - 1 :=
    Primrec.nat_sub.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp Primrec.fst))
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.snd) Primrec.fst)))
      (Primrec.const 1)
  exact this.of_eq fun p => rfl

private lemma primrec_rationalIndex : Primrec₂ rationalIndex := by
  have : Primrec fun p : ℕ × ℕ => 2 * ((p.2 + 1) * p.1 + 1) - 1 :=
    Primrec.nat_sub.comp
      (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.snd) Primrec.fst)))
      (Primrec.const 1)
  exact this.of_eq fun p => rfl

private lemma computable_combinedLevel {M₁ : ℕ → ℕ → ℕ} {M₂ modulus3 : ℕ → ℕ} (h₁ : Computable₂ M₁)
    (h₂ : Computable M₂) (h₈ : Computable modulus3) : Computable₂ (combinedLevel4 M₁ M₂ modulus3) := by
  have a : Computable fun p : ℕ × ℕ => M₁ p.1 (diagonalIndex p.1 p.2) :=
    h₁.comp Computable.fst (primrec_diagonalIndex.to_comp)
  have b : Computable fun p : ℕ × ℕ => M₂ p.1 := h₂.comp Computable.fst
  have c : Computable fun p : ℕ × ℕ => modulus3 p.1 := h₈.comp Computable.fst
  exact (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp a b) c).of_eq fun p => rfl

private lemma computable_decide_fst_eq (k : ℕ) : Computable fun p : ℕ × ℕ => decide (p.1 = k) :=
  (PrimrecRel.decide (Primrec.eq (α := ℕ)) |>.comp Primrec.fst (Primrec.const k)).to_comp

theorem computable_genusAdjustedLevel {M₁ : ℕ → ℕ → ℕ} {M₂ modulus3 : ℕ → ℕ} (h₁ : Computable₂ M₁)
    (h₂ : Computable M₂) (h₈ : Computable modulus3) : Computable₂ (genusAdjustedLevel M₁ M₂ modulus3) := by
  have L := computable_combinedLevel h₁ h₂ h₈
  have L2 : Computable fun p : ℕ × ℕ => combinedLevel4 M₁ M₂ modulus3 2 p.2 :=
    L.comp (Computable.const 2) Computable.snd
  have e := Computable.cond (computable_decide_fst_eq 0) (Computable.const 1)
    (Computable.cond (computable_decide_fst_eq 1) L2 L)
  refine e.of_eq fun p => ?_
  unfold genusAdjustedLevel
  by_cases h0 : p.1 = 0 <;> by_cases h1 : p.1 = 1 <;> simp_all

theorem computable_genusAdjustedConstant {C₁ C₈ : ℕ → ℕ → ℕ → ℕ → ℕ}
    (h₁ : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (h₈ : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₈ x.1 x.2.1 x.2.2.1 x.2.2.2) :
    Computable fun x : ℕ × ℕ × ℕ × ℕ => genusAdjustedConstant C₁ C₈ x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have two : ∀ {g : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable g →
      Computable fun x : ℕ × ℕ × ℕ × ℕ => combinedConstant2 C₁ C₈ (g x) x.2.1 x.2.2.1 x.2.2.2 := by
    intro g hg
    have n := (Computable.fst.comp Computable.snd : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.1)
    have M := (Computable.fst.comp (Computable.snd.comp Computable.snd) :
      Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1)
    have d := (Computable.snd.comp (Computable.snd.comp Computable.snd) :
      Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2)
    have hComputableG : Computable fun x : ℕ × ℕ × ℕ × ℕ => rationalIndex (g x) x.2.1 :=
      primrec_rationalIndex.to_comp.comp hg n
    have i₁ : Computable fun x : ℕ × ℕ × ℕ × ℕ => diagonalIndex (g x) x.2.1 :=
      primrec_diagonalIndex.to_comp.comp hg n
    have hBoundComputable : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₈ (g x) (rationalIndex (g x) x.2.1) x.2.2.1 x.2.2.2 :=
      h₈.comp (hg.pair (hComputableG.pair (M.pair d)))
    have c₁ : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ (g x) (diagonalIndex (g x) x.2.1) x.2.2.1 x.2.2.2 :=
      h₁.comp (hg.pair (i₁.pair (M.pair d)))
    exact (Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (Primrec.nat_add.to_comp.comp hBoundComputable (Primrec.nat_mul.to_comp.comp hg c₁))).of_eq fun x => rfl
  have hIsZeroComputable : Computable fun x : ℕ × ℕ × ℕ × ℕ => decide (x.1 = 0) :=
    (PrimrecRel.decide (Primrec.eq (α := ℕ)) |>.comp Primrec.fst (Primrec.const 0)).to_comp
  have g1 : Computable fun x : ℕ × ℕ × ℕ × ℕ => decide (x.1 = 1) :=
    (PrimrecRel.decide (Primrec.eq (α := ℕ)) |>.comp Primrec.fst (Primrec.const 1)).to_comp
  have e := Computable.cond hIsZeroComputable (Computable.const 0)
    (Computable.cond g1 (two (Computable.const 2)) (two Computable.fst))
  refine e.of_eq fun x => ?_
  unfold genusAdjustedConstant
  by_cases h0 : x.1 = 0 <;> by_cases h1 : x.1 = 1 <;> simp_all

theorem computable_theta_height_bound {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ modulus3 : ℕ → ℕ}
    {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ} (hMOneComputable : Computable₂ M₁)
    (hCOneComputable : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (hMTwoComputable : Computable M₂) (hMEightComputable : Computable modulus3)
    (hCEightComputable : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₈ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (h₁ : diagonalLogSumBoundWith M₁ C₁) (h₂ : FrameRealizabilityWithLevelBound M₂) (h₈ : rationalFunctionHeightBoundWith modulus3 C₈)
    (hd : diagonalThetaFactorization) : computableThetaHeightBound :=
  ⟨_, _, computable_genusAdjustedLevel hMOneComputable hMTwoComputable hMEightComputable, computable_genusAdjustedConstant hCOneComputable hCEightComputable,
    height_bound_of_cone_estimates h₁ h₂ h₈ hd⟩

end ArithmeticCore.AbelianHeights2
