import EffectiveRoth.CoordinateTransferSetup
import EffectiveRoth.WitnessSpecs
import RationalAbc.WeightedPoint.Vanishing

/-!
# 2-to-3 variable Witt coordinate transfer

Reading edition of project 11, `P.M75506` (lines 99–110), `P.M18118` (lines 13–322), and `P.M87120`
(line 8).
Transfers a 2-variable Witt-coordinate polynomial `A` of exact weight `E` lying in the
approximation ideal `approximationIdeal p (PrimeFieldClosure p) (constantDepth 2 n) n (wittEvalForm p n F) t`
to a 3-variable polynomial `P` agreeing with `embedTwoToThree p n A` modulo
`relationSpace p (PrimeFieldClosure p) n k (valueRelationWitt p n F) * weightAtMost ... 1 E` and
satisfying both the uniform weight bound `k` and the scaled weight bound `τ` at
`lam * ((1 + s) * E - κ * (t - 1))`.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates
open RationalAbcReading.LocalEstimate
open RationalAbcReading.Membership
open RationalAbcReading.WeightedCount.Support
open RationalAbcReading.WeightedPoint

noncomputable section

namespace EffectiveRothReading

namespace CoordinateTransfer

open CoordinateTransferSetup

section Lift
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {F : MvPolynomial (Fin 2) ℤ}

-- Project 11 · P.M18118 · lines 13–57
theorem lift_to_ext (hW : WeightedWittCoeffBound)
    {A : WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n)} {t : ℝ}
    (hA : A ∈ approximationIdeal p (PrimeFieldClosure p) (constantDepth 2 n) n (wittEvalForm p n F) t) :
    ∃ E₀ ∈ weightAtLeast p (extDepth n) (PrimeFieldClosure p)
        (extWeight (threeWeights 0 1) 1) t,
      extTransferHom p n F E₀ = embedTwoToThree p n A := by
  have hcomp : (extTransferHom p n F).comp
        (evalWitt (PrimeFieldClosure p) (fun _ : Unit => n) fun _ => wittVarDiffExt p n) =
      (embedTwoToThree p n).comp
        (evalWitt (PrimeFieldClosure p) (fun _ : Unit => n) fun _ => wittEvalForm p n F) := by
    refine MvPolynomial.algHom_ext fun u => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, evalWitt, evalWitt, aeval_X, aeval_X]
    exact (extTransferHom_wittVarDiffExt_coeff p n F u.2).trans (WittVector.map_coeff _ _ _)
  have hφ : ∀ u : WittCoordIdx (fun _ : Unit => n), (wittVarDiffExt p n).coeff u.1.2 ∈
      exactWeight p (extDepth n) (PrimeFieldClosure p) (extWeight (threeWeights 0 1) 1)
        ((1 : Unit → ℝ) u.1.1 * coordWeight p u) := by
    intro u
    have h := wittVarDiffExt_coeff_mem_exactWeight (p := p) (n := n) hW 1
      (w := extWeight (threeWeights 0 1) 1)
      (by simp [extWeight, threeWeights]) (by simp [extWeight]) u.2
    rw [Nat.cast_one, one_mul] at h
    show _ ∈ exactWeight _ _ _ _ (1 * ((p : ℝ) ^ (u.1.2 + 1) / (p : ℝ) ^ n))
    rw [one_mul]
    exact h
  have hA' : A ∈ Submodule.span (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n))
      ((weightAtLeast p (fun _ : Unit => n) (PrimeFieldClosure p) 1 t).map
        (evalWitt (PrimeFieldClosure p) (fun _ : Unit => n) fun _ =>
          wittEvalForm p n F).toLinearMap : Set _) := hA
  clear hA
  induction hA' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.1 (SetLike.mem_coe.1 hx)
    exact ⟨evalWitt (PrimeFieldClosure p) (fun _ : Unit => n) (fun _ => wittVarDiffExt p n) q,
      aeval_mem_weightAtLeast (fun u => (wittVarDiffExt p n).coeff u.1.2) 1 hφ hq,
      AlgHom.congr_fun hcomp q⟩
  | zero => exact ⟨0, zero_mem _, by rw [map_zero, map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨E₁, h₁, e₁⟩ := hx
    obtain ⟨E₂, h₂, e₂⟩ := hy
    exact ⟨E₁ + E₂, add_mem h₁ h₂, by rw [map_add, map_add, e₁, e₂]⟩
  | smul a x _ hx =>
    obtain ⟨E₁, h₁, e₁⟩ := hx
    have h₀ : embedTwoToExt p n a ∈
        weightAtLeast p (extDepth n) (PrimeFieldClosure p) (extWeight (threeWeights 0 1) 1) 0 :=
      mem_weightAtLeast_iff.2 fun b _ =>
        indexWeight_nonneg (extWeight_nonneg (threeWeights_nonneg le_rfl zero_le_one) zero_le_one) b
    have h₂ := mul_mem_weightAtLeast h₀ h₁
    rw [zero_add] at h₂
    exact ⟨embedTwoToExt p n a * E₁, h₂,
      by rw [map_mul, e₁, extTransferHom_embedTwoToExt, smul_eq_mul, map_mul]⟩

-- Project 11 · P.M18118 · lines 59–127
theorem homogeneous_lift_to_ext (hW : WeightedWittCoeffBound) {d : ℕ} (hF : F.IsHomogeneous d)
    {A : WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n)} {E t : ℝ}
    (hAE : A ∈ exactWeight p (constantDepth 2 n) (PrimeFieldClosure p) 1 E)
    (hA : A ∈ approximationIdeal p (PrimeFieldClosure p) (constantDepth 2 n) n (wittEvalForm p n F) t) :
    ∃ E₁, E₁ ∈ exactWeight p (extDepth n) (PrimeFieldClosure p)
        (extWeight (threeWeights 1 d) d) E ∧
      E₁ ∈ weightAtLeast p (extDepth n) (PrimeFieldClosure p)
        (extWeight (threeWeights 0 1) 1) t ∧
      extTransferHom p n F E₁ = embedTwoToThree p n A := by
  classical
  obtain ⟨E₀, hE₀_t, hψ⟩ := lift_to_ext hW hA
  have himg : ∀ v, extTransferImage p n F v ∈
      exactWeight p (fun _ : Fin 3 => n) (PrimeFieldClosure p) (threeWeights 1 d)
        (extWeight (threeWeights 1 d) d v.1.1 * coordWeight p v) := by
    rintro ⟨⟨_ | l, j⟩, hj⟩
    · rw [extTransferImage_none]
      have h := valueRelationWitt_coeff_mem_exactWeight (p := p) hW hF hj
      rw [mul_div_assoc] at h
      exact h
    · rw [extTransferImage_some]
      have h := X_pow_exactWeight (p := p) (K := PrimeFieldClosure p) (ω := threeWeights 1 d)
        (dep := fun _ : Fin 3 => n) ⟨(l, j), hj⟩ 1
      rw [pow_one, Nat.cast_one, one_mul] at h
      exact h
  have hmono : ∀ (a : WittMultiIndex (extDepth n)) (x : PrimeFieldClosure p),
      extTransferHom p n F (monomial a x) ∈
        exactWeight p (fun _ : Fin 3 => n) (PrimeFieldClosure p) (threeWeights 1 d)
          (indexWeight p (extWeight (threeWeights 1 d) d) a) :=
    fun a x => aeval_monomial_mem_exactWeight _ _ himg a x
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = ∑ a ∈ E₀.support.filter
      (fun a => indexWeight p (extWeight (threeWeights 1 d) d) a = E),
      monomial a (E₀.coeff a) := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = ∑ a ∈ E₀.support.filter
      (fun a => ¬ indexWeight p (extWeight (threeWeights 1 d) d) a = E),
      monomial a (E₀.coeff a) := ⟨_, rfl⟩
  have hsum : extTransferHom p n F S₁ + extTransferHom p n F S₂ = embedTwoToThree p n A := by
    rw [← map_add, hS₁, hS₂, Finset.sum_filter_add_sum_filter_not, ← E₀.as_sum, hψ]
  have h1 : extTransferHom p n F S₁ ∈
      exactWeight p (fun _ : Fin 3 => n) (PrimeFieldClosure p) (threeWeights 1 d) E := by
    rw [hS₁, map_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    have hd : indexWeight p (extWeight (threeWeights 1 d) d) a = E := (Finset.mem_filter.1 ha).2
    rw [← hd]
    exact hmono a _
  have h2 : ∀ b ∈ (extTransferHom p n F S₂).support,
      indexWeight p (threeWeights 1 d) b ≠ E := by
    have hmem : extTransferHom p n F S₂ ∈
        restrictSupport (PrimeFieldClosure p) {b | indexWeight p (threeWeights 1 d) b ≠ E} := by
      rw [hS₂, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      have hd : ¬ indexWeight p (extWeight (threeWeights 1 d) d) a = E :=
        (Finset.mem_filter.1 ha).2
      refine (mem_restrictSupport_iff _).2 fun b hb => ?_
      show indexWeight p (threeWeights 1 d) b ≠ E
      rw [mem_exactWeight_iff.1 (hmono a _) b hb]
      exact hd
    exact fun b hb => (mem_restrictSupport_iff _).1 hmem (Finset.mem_coe.2 hb)
  have hA3 : embedTwoToThree p n A ∈
      exactWeight p (fun _ : Fin 3 => n) (PrimeFieldClosure p) (threeWeights 1 d) E :=
    rename_mem_exactWeight (p := p) (K := PrimeFieldClosure p) (dep := fun _ : Fin 3 => n)
      (depthκ := constantDepth 2 n) (φ := Fin.castSucc) (ω := threeWeights 1 d) (c := 1)
      (fun _ => rfl) (fun k => by fin_cases k <;> simp [threeWeights, Fin.ext_iff]) hAE
  have h3 : extTransferHom p n F S₂ = embedTwoToThree p n A - extTransferHom p n F S₁ := by
    rw [← hsum, add_sub_cancel_left]
  have h4 : extTransferHom p n F S₂ = 0 :=
    eq_zero_of_exactWeight_ne (h3 ▸ Submodule.sub_mem _ hA3 h1) h2
  refine ⟨S₁, ?_, ?_, ?_⟩
  · rw [hS₁]
    refine Submodule.sum_mem _ fun a ha => ?_
    have hd : indexWeight p (extWeight (threeWeights 1 d) d) a = E := (Finset.mem_filter.1 ha).2
    rw [← hd]
    exact monomial_mem_exactWeight _ a _
  · rw [hS₁]
    exact Submodule.sum_mem _ fun a ha =>
      weightAtLeast_of_exactWeight (monomial_mem_exactWeight _ a _)
        (mem_weightAtLeast_iff.1 hE₀_t a (Finset.mem_filter.1 ha).1)
  · rw [← hsum, h4, add_zero]

-- Project 11 · P.M18118 · lines 129–176
theorem extTransferHom_monomial_mem_relationSpace_mul {k : ℕ} {E : ℝ}
    (a : WittMultiIndex (extDepth n)) (x : PrimeFieldClosure p)
    (h1 : 1 ≤ indexWeight p (extWeight 0 1) a)
    (hk : indexWeight p (extWeight 0 1) a ≤ k)
    (hE : indexWeight p (extWeight 1 0) a ≤ E) :
    extTransferHom p n F (monomial a x) ∈
      relationSpace p (PrimeFieldClosure p) n k (valueRelationWitt p n F) *
        weightAtMost p (fun _ : Fin 3 => n) (PrimeFieldClosure p) 1 E := by
  have hrel : extTransferImage p n F =
      fun v => evalWitt (PrimeFieldClosure p) (fun _ : Unit => n) (valueRelationWitt p n F)
        (extRelPart p n v) * extCoordPart p n v := rfl
  rw [extTransferHom, hrel, aeval_mul_monomial]
  refine Submodule.mul_mem_mul ?_ ?_
  · have hg : aeval (fun v => evalWitt (PrimeFieldClosure p) (fun _ : Unit => n)
          (valueRelationWitt p n F) (extRelPart p n v))
        (monomial a (1 : PrimeFieldClosure p)) =
      evalWitt (PrimeFieldClosure p) (fun _ : Unit => n) (valueRelationWitt p n F)
        (aeval (extRelPart p n) (monomial a (1 : PrimeFieldClosure p))) := by
      simp only [aeval_monomial, Finsupp.prod, map_one, one_mul, map_prod, map_pow]
    have hφ : ∀ v, extRelPart p n v ∈
        exactWeight p (fun _ : Unit => n) (PrimeFieldClosure p) 1
          (extWeight 0 1 v.1.1 * coordWeight p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · have h := X_pow_exactWeight (p := p) (K := PrimeFieldClosure p)
          (dep := fun _ : Unit => n) (ω := (1 : Unit → ℝ)) ⟨((), j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact h
      · show (1 : WittCoordinatePolynomial (PrimeFieldClosure p) (fun _ : Unit => n)) ∈
          exactWeight _ _ _ _ (0 * coordWeight p _)
        rw [zero_mul, ← C_1]
        exact C_mem_exactWeight _ 1
    have hq := aeval_monomial_mem_exactWeight (extRelPart p n) (extWeight 0 1) hφ a
      (1 : PrimeFieldClosure p)
    have hmem : evalWitt (PrimeFieldClosure p) (fun _ : Unit => n) (valueRelationWitt p n F)
          (aeval (extRelPart p n) (monomial a (1 : PrimeFieldClosure p))) ∈
        relationSpace p (PrimeFieldClosure p) n k (valueRelationWitt p n F) :=
      Submodule.mem_map_of_mem
        (f := (evalWitt (PrimeFieldClosure p) (fun _ : Unit => n)
          (valueRelationWitt p n F)).toLinearMap)
        (Submodule.mem_inf.2 ⟨weightAtLeast_of_exactWeight hq h1,
          weightAtMost_of_exactWeight hq hk⟩)
    convert hmem using 1
  · have hx : ∀ v, extCoordPart p n v ∈
        exactWeight p (fun _ : Fin 3 => n) (PrimeFieldClosure p) 1
          (extWeight 1 0 v.1.1 * coordWeight p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · show (1 : WittCoordinatePolynomial (PrimeFieldClosure p) (fun _ : Fin 3 => n)) ∈
          exactWeight _ _ _ _ (0 * coordWeight p _)
        rw [zero_mul, ← C_1]
        exact C_mem_exactWeight _ 1
      · have h := X_pow_exactWeight (p := p) (K := PrimeFieldClosure p)
          (dep := fun _ : Fin 3 => n) (ω := (1 : Fin 3 → ℝ)) ⟨(l, j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact h
    exact weightAtMost_of_exactWeight (aeval_monomial_mem_exactWeight _ _ hx a x) hE

end Lift

end CoordinateTransfer

open CoordinateTransferSetup CoordinateTransfer

-- Project 11 · P.M18118 · lines 180–322
/-- Conditional 2-to-3 variable Witt coordinate transfer assuming `WeightedWittCoeffBound`. -/
theorem coordinate_transfer_of_coeff_bound (hW : WeightedWittCoeffBound) : CoordinateTransferProp := by
  intro p _ n d k t F A E κ lam s τ hn hF hA hEk hAt hκ hlam hs h0 h0' h1 h1' h2 h2'
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hκlam : κ * lam = 0 := by
      have h := h2.trans h2'
      push_cast at h
      nlinarith [mul_nonneg hκ hlam]
    refine ⟨embedTwoToThree p n A, Submodule.mem_inf.2 ⟨?_, ?_⟩,
      by rw [sub_self]; exact zero_mem _⟩
    · exact weightAtMost_of_exactWeight
        (rename_mem_exactWeight (p := p) (K := PrimeFieldClosure p) (dep := fun _ : Fin 3 => n)
          (depthκ := constantDepth 2 n) (φ := Fin.castSucc) (ω := 1) (c := 1)
          (fun _ => rfl) (fun _ => rfl) hA) hEk
    · have hτ2 : ∀ l : Fin 2, τ (Fin.castSucc l) ≤ (1 + s) * lam * (1 : Fin 2 → ℝ) l := by
        intro l
        fin_cases l
        · simpa using h0'
        · simpa using h1'
      have hτ : A ∈ weightAtMost p (constantDepth 2 n) (PrimeFieldClosure p)
          (fun l => τ (Fin.castSucc l)) ((1 + s) * lam * E) :=
        mem_weightAtMost_iff.2 fun b hb =>
          (indexWeight_mono hτ2 b).trans_eq (by rw [indexWeight_smul, mem_exactWeight_iff.1 hA b hb])
      have hr := rename_mem_weightAtMost (p := p) (K := PrimeFieldClosure p)
        (dep := fun _ : Fin 3 => n) (depthIn := constantDepth 2 n)
        (φ := Fin.castSucc) (fun _ => rfl) hτ
      refine weightAtMost_mono hr (le_of_eq ?_)
      have e : lam * ((1 + s) * E - κ * ((t : ℝ) - 1)) =
          (1 + s) * lam * E - κ * lam * ((t : ℝ) - 1) := by ring
      rw [e, hκlam]
      ring
  · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hκlam : 0 ≤ κ * lam := mul_nonneg hκ hlam
    obtain ⟨E₁, hE₁_E, hE₁_t, hψ⟩ := homogeneous_lift_to_ext hW hF hA hAt
    obtain ⟨L, hL⟩ : ∃ L, L = ∑ a ∈ E₁.support.filter (fun a => indexWeight p (extWeight 0 1) a < 1),
        monomial a (E₁.coeff a) := ⟨_, rfl⟩
    obtain ⟨H, hH⟩ : ∃ H, H = ∑ a ∈ E₁.support.filter (fun a => ¬ indexWeight p (extWeight 0 1) a < 1),
        monomial a (E₁.coeff a) := ⟨_, rfl⟩
    have hsplit : E₁ = L + H := by
      rw [hL, hH, Finset.sum_filter_add_sum_filter_not]
      exact E₁.as_sum
    have hT : ∀ a ∈ E₁.support,
        slotWeightContrib p n a (some 0) + slotWeightContrib p n a (some 1) +
          d * slotWeightContrib p n a (some 2) + d * slotWeightContrib p n a none = E ∧
          (t : ℝ) ≤ slotWeightContrib p n a (some 2) + slotWeightContrib p n a none := by
      intro a ha
      have e1 := indexWeight_extWeight (p := p) (n := n) (threeWeights 1 d) d a
      have e2 := indexWeight_extWeight (p := p) (n := n) (threeWeights 0 1) 1 a
      rw [threeWeights_zero, threeWeights_one, threeWeights_two,
        mem_exactWeight_iff.1 hE₁_E a ha] at e1
      rw [threeWeights_zero, threeWeights_one, threeWeights_two] at e2
      have ht := mem_weightAtLeast_iff.1 hE₁_t a ha
      rw [e2] at ht
      constructor <;> linarith
    have hg : ∀ a, indexWeight p (extWeight 0 1) a = slotWeightContrib p n a none :=
      fun a => by rw [indexWeight_extWeight]; simp
    have hxyz : ∀ a, indexWeight p (extWeight 1 0) a =
        slotWeightContrib p n a (some 0) + slotWeightContrib p n a (some 1) +
          slotWeightContrib p n a (some 2) :=
      fun a => by rw [indexWeight_extWeight]; simp
    have h1d : ∀ a, indexWeight p (extWeight 1 d) a =
        slotWeightContrib p n a (some 0) + slotWeightContrib p n a (some 1) +
          slotWeightContrib p n a (some 2) + d * slotWeightContrib p n a none :=
      fun a => by rw [indexWeight_extWeight]; simp
    have himg1 : ∀ v, extTransferImage p n F v ∈
        weightAtMost p (fun _ : Fin 3 => n) (PrimeFieldClosure p) 1
          (extWeight 1 d v.1.1 * coordWeight p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · rw [extTransferImage_none]
        have h := valueRelationWitt_coeff_mem_exactWeight (p := p) hW hF hj
        rw [mul_div_assoc] at h
        refine weightAtMost_antitone_weights (fun l => ?_) (weightAtMost_of_exactWeight h le_rfl)
        unfold threeWeights
        split_ifs
        · simpa using hd1
        · simp
      · rw [extTransferImage_some]
        have h := X_pow_exactWeight (p := p) (K := PrimeFieldClosure p) (ω := (1 : Fin 3 → ℝ))
          (dep := fun _ : Fin 3 => n) ⟨(l, j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact weightAtMost_of_exactWeight h le_rfl
    have himgτ : ∀ v, extTransferImage p n F v ∈
        weightAtMost p (fun _ : Fin 3 => n) (PrimeFieldClosure p) τ
          (extWeight τ (d * (1 + s) * lam) v.1.1 * coordWeight p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · rw [extTransferImage_none]
        have h := valueRelationWitt_coeff_mem_exactWeight (p := p) hW hF hj
        have hs' : (valueRelationWitt p n F ()).coeff j ∈
            weightAtMost p (fun _ : Fin 3 => n) (PrimeFieldClosure p)
              (fun l => (1 + s) * lam * threeWeights 1 d l)
              ((1 + s) * lam * ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) :=
          mem_weightAtMost_iff.2 fun b hb => by
            rw [indexWeight_smul, mem_exactWeight_iff.1 h b hb]
        have hτle : ∀ l, τ l ≤ (1 + s) * lam * threeWeights 1 d l := by
          intro l
          unfold threeWeights
          split_ifs with hl
          · subst hl
            nlinarith
          · fin_cases l
            · simpa using h0'
            · simpa using h1'
            · exact absurd rfl hl
        refine weightAtMost_mono (weightAtMost_antitone_weights hτle hs') (le_of_eq ?_)
        show _ = d * (1 + s) * lam * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)
        ring
      · rw [extTransferImage_some]
        have h := X_pow_exactWeight (p := p) (K := PrimeFieldClosure p) (ω := τ)
          (dep := fun _ : Fin 3 => n) ⟨(l, j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact weightAtMost_of_exactWeight h le_rfl
    refine ⟨extTransferHom p n F L, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
    · rw [hL, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      have hE_eq := (hT a (Finset.mem_filter.1 ha).1).1
      refine weightAtMost_mono (aeval_monomial_mem_weightAtMost _ _ himg1 a _) ?_
      rw [h1d]
      nlinarith [slotWeightContrib_nonneg p n a (some 0), slotWeightContrib_nonneg p n a (some 1),
        slotWeightContrib_nonneg p n a (some 2), slotWeightContrib_nonneg p n a none,
        mul_nonneg (sub_nonneg.2 hd1) (slotWeightContrib_nonneg p n a (some 2))]
    · rw [hL, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      obtain ⟨ha_supp, ha_lt⟩ := Finset.mem_filter.1 ha
      obtain ⟨hE_eq, ht'⟩ := hT a ha_supp
      have hnone_lt : slotWeightContrib p n a none < 1 := by rw [← hg]; exact ha_lt
      have h0nn := slotWeightContrib_nonneg p n a (some 0)
      have h1nn := slotWeightContrib_nonneg p n a (some 1)
      have h2nn := slotWeightContrib_nonneg p n a (some 2)
      have hnnn := slotWeightContrib_nonneg p n a none
      refine weightAtMost_mono (aeval_monomial_mem_weightAtMost _ _ himgτ a _) ?_
      rw [indexWeight_extWeight, ← hE_eq]
      nlinarith [mul_le_mul_of_nonneg_right h0' h0nn, mul_le_mul_of_nonneg_right h1' h1nn,
        mul_le_mul_of_nonneg_right h2' h2nn,
        mul_le_mul_of_nonneg_left (show (t : ℝ) - 1 ≤ slotWeightContrib p n a (some 2) by linarith)
          hκlam]
    · have e : embedTwoToThree p n A - extTransferHom p n F L = extTransferHom p n F H := by
        rw [← hψ, hsplit, map_add, add_sub_cancel_left]
      rw [e, hH, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      obtain ⟨ha_supp, ha_ge⟩ := Finset.mem_filter.1 ha
      obtain ⟨hE_eq, _⟩ := hT a ha_supp
      have hnone_ge : 1 ≤ slotWeightContrib p n a none := by rw [← hg]; exact not_lt.1 ha_ge
      have h0nn := slotWeightContrib_nonneg p n a (some 0)
      have h1nn := slotWeightContrib_nonneg p n a (some 1)
      have h2nn := slotWeightContrib_nonneg p n a (some 2)
      have hnone_le_d : slotWeightContrib p n a none ≤ d * slotWeightContrib p n a none :=
        le_mul_of_one_le_left (by linarith) hd1
      have h2_le_d : slotWeightContrib p n a (some 2) ≤ d * slotWeightContrib p n a (some 2) :=
        le_mul_of_one_le_left h2nn hd1
      exact extTransferHom_monomial_mem_relationSpace_mul a _ (by rw [hg]; exact hnone_ge)
        (by rw [hg]; linarith) (by rw [hxyz]; linarith)

-- Project 11 · P.M87120 · line 8
/-- Unconditional 2-to-3 variable Witt coordinate transfer. -/
theorem coordinate_transfer : CoordinateTransferProp :=
  coordinate_transfer_of_coeff_bound weighted_witt_coeff_bound

end EffectiveRothReading
