/- Reading edition
Defines injective samples landing in a set and the projective limit of sampled steps, then
bounds the expected squared norm by a Lipschitz potential sum minus degree plus error
terms.
-/

module
public import P.AuxiliaryBounds.C.ClippedRampsAndIntegerDigitPair
public import P.PrimeCoordinates.F.FrobeniusProjectiveFiltrationLimitPart2
public import P.AuxiliaryBounds.P.ProjectiveLimitOfIndexedSteps

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace LocalModels

variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {indexType2 : Type} [Fintype indexType2]

def IsInjectiveInSet (cls : indexType2 → OnePoint K) (A : Set (OnePoint K)) {k : ℕ} (x : Fin k → indexType2) : Prop :=
  Function.Injective (cls ∘ x) ∧ ∀ j, cls (x j) ∈ A

open Classical in
def sampledProjectiveLimit (cls : indexType2 → OnePoint K) (component2 : indexType2 → TriBits M) {k : ℕ} (x : Fin k → indexType2) : FrobeniusProjectiveFiltration p M :=
  projectiveLimit p (Finset.univ.image (cls ∘ x)) fun v => if h : ∃ j, cls (x j) = v then component2 (x h.choose) else 0

variable {p}

open Classical in
theorem expected_norm_sq_le_sample_sum [Nonempty indexType2] (cls : indexType2 → OnePoint K) (component2 : indexType2 → TriBits M) (A : Set (OnePoint K)) (k : ℕ)
    (Ψ : OnePoint K → FrobeniusProjectiveFiltration p M → ℝ) {ℓ pointPairs ε : ℝ} (hCover18 : ∀ θ, norm2 (component2 θ) ≤ ℓ)
    (hΨ : ∀ s w w', Ψ s w - Ψ s w' ≤ pointPairs * dist w w') (hScaleNonneg10 : 0 ≤ pointPairs) (hε : 0 ≤ ε)
    (hyp : ∀ w : FrobeniusProjectiveFiltration p M, norm2 w ≤ k * ℓ → ∀ A' ⊆ A,
      (𝔼 θ, if cls θ ∈ A' then ProjectiveFiltration.localPairing (cls θ) (component2 θ) w - Ψ (cls θ) w else 0) ≤ ε) :
    (𝔼 x : Fin k → indexType2, if IsInjectiveInSet cls A x then norm2 (sampledProjectiveLimit p cls component2 x) ^ 2 else 0) ≤
      (𝔼 x : Fin k → indexType2, if IsInjectiveInSet cls A x then
          (∑ j, Ψ (cls (x j)) (sampledProjectiveLimit p cls component2 x)) - (sampledProjectiveLimit p cls component2 x).degree4 else 0) +
        k * (ε + ℓ ^ 2 + ℓ * pointPairs) := by
  classical
  have hℓ : 0 ≤ ℓ := (normOf_nonneg _).trans (hCover18 (Classical.arbitrary indexType2))
  have hc0 : 0 ≤ ℓ ^ 2 + ℓ * pointPairs := by positivity
  set T : Fin k → (Fin k → indexType2) → ℝ := fun j x =>
    ProjectiveFiltration.localPairing (cls (x j)) (component2 (x j)) (sampledProjectiveLimit p cls component2 x) - Ψ (cls (x j)) (sampledProjectiveLimit p cls component2 x) with hT
  have hIteNormSqEq : ∀ x : Fin k → indexType2, (if IsInjectiveInSet cls A x then norm2 (sampledProjectiveLimit p cls component2 x) ^ 2 else 0) =
      (if IsInjectiveInSet cls A x then (∑ j, Ψ (cls (x j)) (sampledProjectiveLimit p cls component2 x)) - (sampledProjectiveLimit p cls component2 x).degree4
        else 0) + ∑ j, (if IsInjectiveInSet cls A x then T j x else 0) := by
    intro x
    by_cases hg : IsInjectiveInSet cls A x
    · simp only [if_pos hg]
      have hStepEq9 : sampledProjectiveLimit p cls component2 x = familyLimit p cls component2 x := by
        unfold sampledProjectiveLimit familyLimit
        congr
        funext v
        unfold stepByClass
        congr
      have H : ProjectiveFiltration.IsSupportingFiltration (Finset.univ.image (cls ∘ x)) (stepByClass cls component2 x) (familyLimit p cls component2 x) :=
        projective_limit_condition p (Finset.univ.image (cls ∘ x)) (stepByClass cls component2 x)
      rw [← hStepEq9] at H
      have hs : ∑ v ∈ Finset.univ.image (cls ∘ x), ProjectiveFiltration.localPairing v (stepByClass cls component2 x v) (sampledProjectiveLimit p cls component2 x) =
          ∑ i, ProjectiveFiltration.localPairing (cls (x i)) (component2 (x i)) (sampledProjectiveLimit p cls component2 x) :=
        sum_image_stepByClass component2 hg.1 (fun v z => ProjectiveFiltration.localPairing v z (sampledProjectiveLimit p cls component2 x))
      have e1 : norm2 (sampledProjectiveLimit p cls component2 x) ^ 2 =
          (∑ i, ProjectiveFiltration.localPairing (cls (x i)) (component2 (x i)) (sampledProjectiveLimit p cls component2 x)) - (sampledProjectiveLimit p cls component2 x).degree4 := by
        rw [← H.eq]
        unfold ProjectiveFiltration.filtrationScore
        rw [hs]
      rw [e1]
      simp only [hT]
      rw [Finset.sum_sub_distrib]
      ring
    · simp [if_neg hg]
  have hj : ∀ j : Fin k, (𝔼 x : Fin k → indexType2, if IsInjectiveInSet cls A x then T j x else 0) ≤
      ε + (ℓ ^ 2 + ℓ * pointPairs) := by
    intro j
    rw [← expect_update_expect_eq j]
    refine (Finset.expect_le_expect fun x _ => ?_).trans
      (le_of_eq (Finset.expect_const Finset.univ_nonempty _))
    set y : {i // i ≠ j} → indexType2 := fun i => x i with hy
    set w := familyLimit p cls component2 y with hw
    set goodY : Prop := Function.Injective (cls ∘ y) ∧ ∀ i, cls (y i) ∈ A with hGM
    set A' : Set (OnePoint K) := if goodY then A \ Set.range (cls ∘ y) else ∅ with hA'
    have hSubA : A' ⊆ A := by
      simp only [hA']
      split_ifs
      · exact Set.diff_subset
      · exact Set.empty_subset _
    have hUpdateRestEqY : ∀ θ, (fun i : {i // i ≠ j} => Function.update x j θ i) = y :=
      fun θ => funext fun i => Function.update_of_ne i.2 _ _
    have hUpdateCondIff : ∀ θ, IsInjectiveInSet cls A (Function.update x j θ) ↔ cls θ ∈ A' := by
      intro θ
      constructor
      · rintro ⟨hinj, hBounds2⟩
        have hG : goodY := by
          refine ⟨fun a b hab => Subtype.ext (@hinj a b ?_), fun i => ?_⟩
          · simpa [hy, Function.comp, Function.update_of_ne a.2, Function.update_of_ne b.2] using hab
          · simpa [hy, Function.update_of_ne i.2] using hBounds2 i
        simp only [hA', if_pos hG]
        refine ⟨by simpa using hBounds2 j, ?_⟩
        rintro ⟨i, hi⟩
        apply i.2
        apply hinj
        simpa [hy, Function.comp, Function.update_of_ne i.2] using hi
      · intro hθ
        by_cases hG : goodY
        · simp only [hA', if_pos hG] at hθ
          obtain ⟨hThetaLeft, hThetaRight⟩ := hθ
          obtain ⟨hinj, hBounds2⟩ := hG
          refine ⟨fun a b hab => ?_, fun i => ?_⟩
          · by_cases ha : a = j <;> by_cases hb : b = j
            · rw [ha, hb]
            · exfalso
              apply hThetaRight
              refine ⟨⟨b, hb⟩, ?_⟩
              subst ha
              simpa [hy, Function.comp, Function.update_of_ne hb] using hab.symm
            · exfalso
              apply hThetaRight
              refine ⟨⟨a, ha⟩, ?_⟩
              subst hb
              simpa [hy, Function.comp, Function.update_of_ne ha] using hab
            · have := @hinj ⟨a, ha⟩ ⟨b, hb⟩
                (by simpa [hy, Function.comp, Function.update_of_ne ha, Function.update_of_ne hb] using hab)
              exact congrArg Subtype.val this
          · by_cases hi : i = j
            · subst hi
              simpa using hThetaLeft
            · simpa [hy, Function.update_of_ne hi] using hBounds2 ⟨i, hi⟩
        · simp only [hA', if_neg hG] at hθ
          exact hθ.elim
    have hwn : norm2 w ≤ k * ℓ := by
      refine (norm_familyLimit_le_card_mul cls y hℓ hCover18).trans (mul_le_mul_of_nonneg_right ?_ hℓ)
      exact_mod_cast (Fintype.card_subtype_le _).trans (le_of_eq (Fintype.card_fin k))
    have hIteUpdateLe : ∀ θ, (if IsInjectiveInSet cls A (Function.update x j θ) then T j (Function.update x j θ) else 0) ≤
        (if cls θ ∈ A' then ProjectiveFiltration.localPairing (cls θ) (component2 θ) w - Ψ (cls θ) w else 0) +
          (if cls θ ∈ A' then ℓ ^ 2 + ℓ * pointPairs else 0) := by
      intro θ
      by_cases hg : IsInjectiveInSet cls A (Function.update x j θ)
      · have hθ : cls θ ∈ A' := (hUpdateCondIff θ).1 hg
        rw [if_pos hg, if_pos hθ, if_pos hθ]
        have hxj : Function.update x j θ j = θ := by simp
        have hd : dist (sampledProjectiveLimit p cls component2 (Function.update x j θ)) w ≤ norm2 (component2 θ) := by
          have h1 := dist_familyLimit_erase_le (p := p) component2 hg.1 j
          rw [hUpdateRestEqY θ, hxj] at h1
          have hStepEq9 : sampledProjectiveLimit p cls component2 (Function.update x j θ) = familyLimit p cls component2 (Function.update x j θ) := by
            unfold sampledProjectiveLimit familyLimit
            congr
            funext v
            unfold stepByClass
            congr
          rw [hStepEq9]
          exact h1
        have hd' : dist (sampledProjectiveLimit p cls component2 (Function.update x j θ)) w ≤ ℓ := hd.trans (hCover18 θ)
        simp only [hT, hxj]
        have c1 := ProjectiveFiltration.local_pairing_sub_le_norm_mul_dist (sampledProjectiveLimit p cls component2 (Function.update x j θ)) w (cls θ) (component2 θ)
        have c2 := hΨ (cls θ) w (sampledProjectiveLimit p cls component2 (Function.update x j θ))
        rw [dist_comm] at c2
        have m1 : norm2 (component2 θ) * dist (sampledProjectiveLimit p cls component2 (Function.update x j θ)) w ≤ ℓ * ℓ :=
          mul_le_mul (hCover18 θ) hd' dist_nonneg hℓ
        have hScaledDistLe : pointPairs * dist (sampledProjectiveLimit p cls component2 (Function.update x j θ)) w ≤ pointPairs * ℓ :=
          mul_le_mul_of_nonneg_left hd' hScaleNonneg10
        have hSqAddMulEq : ℓ ^ 2 + ℓ * pointPairs = ℓ * ℓ + pointPairs * ℓ := by ring
        rw [hSqAddMulEq]
        linarith
      · have hθ : cls θ ∉ A' := fun h => hg ((hUpdateCondIff θ).2 h)
        rw [if_neg hg, if_neg hθ, if_neg hθ, add_zero]
    calc (𝔼 θ, if IsInjectiveInSet cls A (Function.update x j θ) then T j (Function.update x j θ) else 0)
        ≤ 𝔼 θ, ((if cls θ ∈ A' then ProjectiveFiltration.localPairing (cls θ) (component2 θ) w - Ψ (cls θ) w else 0) +
            (if cls θ ∈ A' then ℓ ^ 2 + ℓ * pointPairs else 0)) := Finset.expect_le_expect fun θ _ => hIteUpdateLe θ
      _ = (𝔼 θ, if cls θ ∈ A' then ProjectiveFiltration.localPairing (cls θ) (component2 θ) w - Ψ (cls θ) w else 0) +
            𝔼 θ, (if cls θ ∈ A' then ℓ ^ 2 + ℓ * pointPairs else 0) := Finset.expect_add_distrib _ _ _
      _ ≤ ε + (ℓ ^ 2 + ℓ * pointPairs) := by
          gcongr
          · exact hyp w hwn A' hSubA
          · refine (Finset.expect_le_expect fun θ _ => ?_).trans
              (le_of_eq (Finset.expect_const Finset.univ_nonempty _))
            split_ifs
            · exact le_rfl
            · exact hc0
  calc (𝔼 x : Fin k → indexType2, if IsInjectiveInSet cls A x then norm2 (sampledProjectiveLimit p cls component2 x) ^ 2 else 0)
      = 𝔼 x : Fin k → indexType2, ((if IsInjectiveInSet cls A x then (∑ j, Ψ (cls (x j)) (sampledProjectiveLimit p cls component2 x)) -
          (sampledProjectiveLimit p cls component2 x).degree4 else 0) + ∑ j, (if IsInjectiveInSet cls A x then T j x else 0)) :=
        Finset.expect_congr rfl fun x _ => hIteNormSqEq x
    _ = (𝔼 x : Fin k → indexType2, if IsInjectiveInSet cls A x then (∑ j, Ψ (cls (x j)) (sampledProjectiveLimit p cls component2 x)) -
          (sampledProjectiveLimit p cls component2 x).degree4 else 0) + ∑ j, 𝔼 x : Fin k → indexType2, (if IsInjectiveInSet cls A x then T j x else 0) := by
        rw [Finset.expect_add_distrib, Finset.expect_sum_comm]
    _ ≤ (𝔼 x : Fin k → indexType2, if IsInjectiveInSet cls A x then (∑ j, Ψ (cls (x j)) (sampledProjectiveLimit p cls component2 x)) -
          (sampledProjectiveLimit p cls component2 x).degree4 else 0) + ∑ _j : Fin k, (ε + (ℓ ^ 2 + ℓ * pointPairs)) := by
        gcongr with j
        exact hj j
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end ZeroEstimates
