/- Reading edition
Shows that splitting ZMod vectors of modulus m0·M·v into two digit components is a
bijection, which supports an overflow capacity estimate for composite modulus data.
-/

module
public import P.AuxiliaryBounds.C.CompositeModulusScaleSetup
public import P.AuxiliaryBounds.D.DistanceBoundsFromPrimeReductions
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {targetModulus : κ → ℕ} [∀ α, NeZero (targetModulus α)] {commonModulus : ℕ} [NeZero commonModulus]

namespace CompositeModulusOverflow

theorem composite_digit_split_bijective (D : Type) [Fintype D] [DecidableEq D] {q : ℕ} (m0 M v : ℕ) [NeZero q] [NeZero m0]
    [NeZero M] [NeZero v] (hq : q = m0 * M * v) :
    Function.Bijective (fun x : ResidueVector D q => (midResidues m0 M x, outerResidues m0 M v x)) := by
  subst hq
  rw [Fintype.bijective_iff_injective_and_card]
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have hProdPos : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hb : ∀ a : ℕ, a % (m0 * M) / m0 < M := fun a => Nat.div_lt_of_lt_mul (Nat.mod_lt a hProdPos)
  have hc : ∀ z : ZMod (m0 * M * v), z.val / (m0 * M) < v := fun z => Nat.div_lt_of_lt_mul (ZMod.val_lt z)
  have key : ∀ a : ℕ, a = m0 * M * (a / (m0 * M)) + (m0 * (a % (m0 * M) / m0) + a % m0) := by
    intro a
    have h1 := Nat.div_add_mod a (m0 * M)
    have h2 := Nat.div_add_mod (a % (m0 * M)) m0
    rw [Nat.mod_mul_right_mod] at h2
    linarith
  refine ⟨fun x y h => ?_, ?_⟩
  · funext j
    have e1 := congrFun (congrArg Prod.fst h) j
    have e2 := congrFun (congrArg (fun r => r.2.1) h) j
    have hCompEq := congrFun (congrArg (fun r => r.2.2) h) j
    simp only [midResidues, outerResidues] at e1 e2 hCompEq
    rw [ZMod.natCast_eq_natCast_iff'] at e1 e2 hCompEq
    rw [Nat.mod_eq_of_lt (hb _), Nat.mod_eq_of_lt (hb _)] at e1
    rw [Nat.mod_eq_of_lt (hc _), Nat.mod_eq_of_lt (hc _)] at e2
    apply ZMod.val_injective
    rw [key (x j).val, key (y j).val, e1, e2, hCompEq]
  · simp only [ResidueVector, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    ring

end CompositeModulusOverflow

namespace CompositeModulusEstimates

open Classical in
theorem exists_threshold_local_error_bound (hAuxBound13 : TruncatedRectangleEstimate L) :
    ∃ exponent18 : ℕ, ∀ {w : Setup2 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {targetModulus : κ → ℕ}
      [∀ α, NeZero (targetModulus α)] {commonModulus : ℕ} [NeZero commonModulus] [NeZero w.m0] (D : CompositeModulusData w c c₁ k κ targetModulus commonModulus), exponent18 ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c → ∀ s : InfiniteDepthScaling, s.n = D.sc.n → s.Y = D.sc.Y → s.T = D.innerScale.T → w.HasBalancedWitness exponent18 s D.g →
    ∀ (J : ∀ α, w.VanishingWeightsFamily s (D.M α) (fun τ' => (twoConjugateRectangles D.σ (D.g.intervalRect (D.iA α) (D.tA α)) ((D.hConstants2 α).towerRect (D.iA α)) τ').toBoundedStep)) (X : κ × Fin D.N → SampleDomain → ResidueVector w.D commonModulus), Uniform2 (fun o i => X i o) →
    ∃ (targetType : Type) (_ : Fintype targetType) (Z : SampleDomain → targetType) (basePoint6 : w.W.M.F),
      Uniform2 (fun o => ((fun i => X i o), Z o)) ∧ Uniform2 (fun o i => (reduceToModulus D X i o, D.fineDigits X i o)) ∧
      Indep (fun o i => (reduceToModulus D X i o, D.fineDigits X i o)) Z ∧
      InFixedPolar basePoint6 ∧ basePoint6.mean2 = 0 ∧ Invariant2 Z basePoint6 ∧ norm2 basePoint6 ≤ D.innerScale.T ^ 4 ∧
      (∀ c', exponent18 ≤ c' → w.PathApproximation basePoint6 (D.innerScale.T ^ c') (D.g.β * D.innerScale.T ^ c') (D.innerScale.T ^ 20)⁻¹) ∧
      ∀ p ∈ D.Ps, (w.stageFactor p).b ((w.combinedConjugateBoxSum (fun i : κ × Fin D.N => J i.1) (reduceToModulus D X) ⊞₂ basePoint6) ⊞₂ partitionValue w.W (fun o i => D.fineDigits X i o)) ((D.ν X).n p) ≤
        ∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + Real.log (Nat.card (D.ResiduePair i.1)) + 3 * D.g.η) +
          200 * D.sc.n * Real.log (D.g.β * D.innerScale.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
        D.g.β / D.innerScale.T := by
  obtain ⟨cc, hcap⟩ := hAuxBound13
  refine ⟨cc, ?_⟩
  intro w c c₁ k κ _ _ targetModulus _ commonModulus _ _ D hDSpec hk hc s hsn hsY hSTEq hsAux J X hX
  have hTGe100 : 100 ≤ D.sc.T := D.sc.hundred_le_T
  have hTNonneg : 0 ≤ D.sc.T := by linarith
  have hOneLeT : 1 ≤ D.sc.T := by linarith
  have hKNe : k ≠ 0 := by omega
  have hStepTEqPow : s.T = D.sc.T ^ k := hSTEq.trans D.hInnerScale.2.2.2.2.1
  have hTs : D.sc.T ≤ s.T := by rw [hStepTEqPow]; exact le_self_pow₀ hOneLeT hKNe
  have hOneLeST : 1 ≤ s.T := hOneLeT.trans hTs
  have hBetaPos : 0 < D.g.β := D.g.beta_pos
  have hOneLeBeta : 1 ≤ D.g.β := (one_le_pow₀ hOneLeT).trans D.compat13.1.2.2.2.1
  have hη : s.T⁻¹ ≤ D.g.η := (inv_anti₀ (by linarith) hTs).trans D.inv_T_le_eta
  have hYNonneg : 0 ≤ D.sc.Y := by
    obtain ⟨P, hP⟩ : D.sc.ω.S.Nonempty :=
      Finset.nonempty_of_sum_ne_zero (by rw [D.sc.ω.weightSum3]; norm_num)
    exact (by positivity : (0 : ℝ) ≤ (P : ℝ)).trans (D.sc.bounded2 P hP).2
  have hcard : ((Fintype.card (κ × Fin D.N) : ℕ) : ℝ) ≤ s.T := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, hStepTEqPow]
    have h1 := D.card_le
    have h2 := D.count_le_pow_add_one
    rw [D.inner'.2.2.2.2.1, ← pow_mul] at h2
    have h3 : D.sc.T ^ (20 * c₁) + 1 ≤ D.sc.T * D.sc.T ^ (20 * c₁) := by
      have := one_le_pow₀ hOneLeT (n := 20 * c₁)
      nlinarith
    calc (Fintype.card κ : ℝ) * D.N ≤ D.sc.T * (D.sc.T * D.sc.T ^ (20 * c₁)) :=
          mul_le_mul h1 (h2.trans h3) (Nat.cast_nonneg _) hTNonneg
      _ = D.sc.T ^ (20 * c₁ + 2) := by ring
      _ ≤ D.sc.T ^ k := pow_le_pow_right₀ hOneLeT hk
  have hIndexBounds : ∀ a : κ × Fin D.N, D.iA a.1 ≤ D.tA a.1 ∧ D.tA a.1 ≤ D.g.K :=
    fun a => ⟨(D.tiles a.1).2.1, (D.tiles a.1).2.2⟩
  have hf : ∀ (a : κ × Fin D.N) i, ((D.hConstants2 a.1).towerRect (D.iA a.1)).f i ≤ s.n := by
    intro a i
    show (if i < D.iA a.1 then (D.hConstants2 a.1).tensorPowBinomTerm i else 0) ≤ s.n
    split_ifs
    · rw [hsn]
      unfold TowerConstants2.tensorPowBinomTerm
      exact (Nat.sub_le _ _).trans (((D.hConstants2 a.1).anti (Nat.zero_le i)).trans (D.hTilesNLe2 a.1))
    · exact Nat.zero_le _
  have hCoeffZero : ∀ (a : κ × Fin D.N) i, D.iA a.1 ≤ i → ((D.hConstants2 a.1).towerRect (D.iA a.1)).f i = 0 := by
    intro a i h
    show (if i < D.iA a.1 then (D.hConstants2 a.1).tensorPowBinomTerm i else 0) = 0
    rw [if_neg (not_lt.mpr h)]
  have hM1 : ∀ α : κ, 1 ≤ (∏ Q ∈ D.Qs, (Q : ℕ)) * D.u α := fun α =>
    Nat.one_le_iff_ne_zero.mpr (NeZero.ne (D.M α))
  have hq : ∀ a : κ × Fin D.N, s.Y ^ s.n * (D.g.β * s.T) ^ (cc * (s.n + 1)) ≤ (D.M a.1 : ℝ) := by
    intro a
    rw [hsY, hsn, hStepTEqPow]
    have hOneLeBetaT : 1 ≤ D.g.β * D.sc.T := by nlinarith
    have h1 : D.g.β * D.sc.T ^ k ≤ (D.g.β * D.sc.T) ^ k := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hOneLeBeta hKNe) (pow_nonneg hTNonneg _)
    have hExpLe : k * (cc * (D.sc.n + 1)) ≤ c * (D.sc.n + 2) := by
      have h : k * cc ≤ k * c₁ := Nat.mul_le_mul_left _ hDSpec
      calc k * (cc * (D.sc.n + 1)) = (k * cc) * (D.sc.n + 1) := by ring
        _ ≤ (k * c₁ + 1) * (D.sc.n + 1) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ c * (D.sc.n + 2) := Nat.mul_le_mul hc (by omega)
    have h2 : (D.g.β * D.sc.T ^ k) ^ (cc * (D.sc.n + 1)) ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) :=
      calc (D.g.β * D.sc.T ^ k) ^ (cc * (D.sc.n + 1)) ≤ ((D.g.β * D.sc.T) ^ k) ^ (cc * (D.sc.n + 1)) :=
            pow_le_pow_left₀ (mul_nonneg hBetaPos.le (pow_nonneg hTNonneg _)) h1 _
        _ = (D.g.β * D.sc.T) ^ (k * (cc * (D.sc.n + 1))) := by rw [← pow_mul]
        _ ≤ _ := pow_le_pow_right₀ hOneLeBetaT hExpLe
    calc D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T ^ k) ^ (cc * (D.sc.n + 1))
        ≤ D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg hYNonneg _)
      _ ≤ ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) := D.hNZeroLower
      _ ≤ (((∏ Q ∈ D.Qs, (Q : ℕ)) * D.u a.1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h0 => by
            have := hM1 a.1; rw [h0, mul_zero] at this; omega))
  have hΘ : ∀ a : κ × Fin D.N, Real.log (Fintype.card (D.ResiduePair a.1)) ≤ s.T := by
    intro a
    have hCardEq : Fintype.card (D.ResiduePair a.1) = (D.v₁ * D.v' a.1 * w.m0) ^ Fintype.card w.D := by
      simp only [CompositeModulusData.ResiduePair, ResidueVector, Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
    have hle : D.v₁ * D.v' a.1 * w.m0 ≤ commonModulus := by
      calc D.v₁ * D.v' a.1 * w.m0 = D.v₁ * D.v' a.1 * w.m0 * 1 := (mul_one _).symm
        _ ≤ D.v₁ * D.v' a.1 * w.m0 * ((∏ Q ∈ D.Qs, (Q : ℕ)) * D.u a.1) := Nat.mul_le_mul_left _ (hM1 a.1)
        _ = w.m0 * (∏ Q ∈ D.Qs, (Q : ℕ)) * D.u a.1 * D.v₁ * D.v' a.1 := by ring
        _ = targetModulus a.1 * D.v' a.1 := congrArg (· * D.v' a.1) (D.hModulusProduct a.1).symm
        _ = commonModulus := (D.hQFactorization a.1).symm
    have hpos : (0 : ℝ) < ((D.v₁ * D.v' a.1 * w.m0 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero
        (mul_ne_zero (mul_ne_zero (NeZero.ne D.v₁) (NeZero.ne (D.v' a.1))) (NeZero.ne w.m0))
    rw [hCardEq, Nat.cast_pow, Real.log_pow]
    calc (Fintype.card w.D : ℝ) * Real.log ((D.v₁ * D.v' a.1 * w.m0 : ℕ) : ℝ)
        ≤ (Fintype.card w.D : ℝ) * Real.log commonModulus :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hpos (by exact_mod_cast hle)) (Nat.cast_nonneg _)
      _ ≤ D.z := D.hCardMulLogQLeZ
      _ ≤ D.sc.T := D.hZLeT5
      _ ≤ s.T := hTs
  have hPs : ∀ p ∈ D.Ps, (∀ a : 𝓞 L, p.1.ι (D.σ • a) = p.1.ι a ^ (p.1.P : ℕ)) ∧ w.supportedSet < ((p.1.P : ℕ) : ℝ) ∧
      (((p.1.P : ℕ) : ℝ)) ^ Fintype.card w.D ≤ s.T ∧
      ∀ a : κ × Fin D.N, 16 * Real.exp (((D.tA a.1 : ℝ) - D.iA a.1) * D.g.η) ≤ (p.1.P : ℕ) := by
    intro p hp
    obtain ⟨h1, h2, h3, h4, -⟩ := D.hPsSpec p hp
    refine ⟨h1, h2, h3.trans hTs, fun a => ?_⟩
    have hpos : 0 < D.g.β * Real.exp (D.iA a.1 * D.g.η) := mul_pos hBetaPos (Real.exp_pos _)
    have he : Real.exp (D.tA a.1 * D.g.η) = Real.exp (((D.tA a.1 : ℝ) - D.iA a.1) * D.g.η) *
        Real.exp (D.iA a.1 * D.g.η) := by
      rw [← Real.exp_add]; ring_nf
    have key : 16 * Real.exp (((D.tA a.1 : ℝ) - D.iA a.1) * D.g.η) * (D.g.β * Real.exp (D.iA a.1 * D.g.η)) =
        16 * (D.g.β * Real.exp (D.tA a.1 * D.g.η)) := by
      rw [he]; ring
    exact le_of_mul_le_mul_right (by rw [key]; exact h4 a.1) hpos
  have hs : ∀ (a : κ × Fin D.N) (p : Place2 L), 0 ≤ D.s a.1 p ∧ D.s a.1 p ≤ D.g.β * s.T := by
    intro a p
    rcases D.hWeightRange a.1 p with h | ⟨h1, h2⟩
    · rw [h]; exact ⟨le_rfl, mul_nonneg hBetaPos.le (by linarith)⟩
    · exact ⟨(div_nonneg hBetaPos.le hTNonneg).trans h1, h2.trans (mul_le_mul_of_nonneg_left hTs hBetaPos.le)⟩
  let e : (κ × Fin D.N → ResidueVector w.D commonModulus) ≃ (∀ i : κ × Fin D.N, ResidueVector w.D (D.M i.1) × D.ResiduePair i.1) :=
    Equiv.piCongrRight fun i => Equiv.ofBijective _
      (CompositeModulusOverflow.composite_digit_split_bijective w.D w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (q := commonModulus)
        ((D.hQFactorization i.1).trans ((congrArg (· * D.v' i.1) (D.hModulusProduct i.1)).trans
          (by simp only [CompositeModulusData.M, CompositeModulusData.N₀]; ring))))
  have hPairsNondeg : Uniform2 (fun o (i : κ × Fin D.N) => (reduceToModulus D X i o, D.fineDigits X i o)) :=
    Locality.nondegenerate_comp_equiv hX e
  obtain ⟨targetType, hLogQ, hThetaBound, Z, basePoint6, hU, hSplitAux, hFixed, hNormBound, hAssignSpec, hb⟩ :=
    hcap w s D.g hsAux hη D.σ (κ × Fin D.N) hcard (fun i => D.iA i.1) (fun i => D.tA i.1) hIndexBounds
      (fun i => (D.hConstants2 i.1).towerRect (D.iA i.1)) (fun _ _ => rfl) hf hCoeffZero (fun i => D.M i.1) hq
      (fun i => J i.1) (fun i => D.ResiduePair i.1) hΘ (reduceToModulus D X) (D.fineDigits X) hPairsNondeg D.Ps hPs
      (fun i p => D.s i.1 p) hs
  have hUX : Uniform2 (fun o => ((fun i => X i o), Z o)) := by
    have h := Locality.nondegenerate_comp_equiv hU ((e.symm).prodCongr (Equiv.refl targetType))
    have hE : ∀ o, e.symm (fun i => (reduceToModulus D X i o, D.fineDigits X i o)) = fun i => X i o :=
      fun o => e.symm_apply_eq.mpr rfl
    simpa only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, hE] using h
  refine ⟨targetType, hLogQ, Z, basePoint6, hUX, hPairsNondeg, (nondegenerate_pair_iff.mp hU).2.2, hSplitAux, InFixedPolar.mean2 hSplitAux, hFixed,
    by rw [← hSTEq]; exact hNormBound, ?_, ?_⟩
  · intro c' hc'
    rw [← hSTEq]
    exact Setup2.PathApproximation.mono w hAssignSpec (pow_le_pow_right₀ hOneLeST hc')
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeST hc') hBetaPos.le) le_rfl
  · intro p hp
    have hn : (D.ν X).n p = (w.stageFactor p).nu2 (mixRows w.W
        (fun (i : κ × Fin D.N) o => (p.1.ι (w.galoisIntegerLift 1 (reduceToModulus D X i) o), D.fineDigits X i o))
        (fun i => (D.s i.1 p).toNNReal)) := by
      rw [CompositeModulusData.ν, localPointOfFamily_apply _ (Finset.mem_union_left _ hp), CompositeModulusData.primeComponent, if_pos hp]
      rfl
    rw [hn]
    refine (hb p hp).trans (le_of_eq ?_)
    rw [hsn, hSTEq]
    simp only [Nat.card_eq_fintype_card, mul_assoc]

end CompositeModulusEstimates
end ZeroEstimates.Field.Quantitative2
