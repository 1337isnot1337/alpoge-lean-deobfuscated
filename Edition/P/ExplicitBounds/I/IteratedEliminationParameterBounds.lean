/- Reading edition
Controls recursive level and size parameters by explicit exponential bounds and combines
regular elimination with the auxiliary system estimate.
-/

import P.ExplicitBounds.P.ProjectiveFrameCountingReductions
import P.ExplicitBounds.H.HeightBoundAssembly

section

noncomputable section
namespace ArithBounds.CountingFieldsBounds2.TowerConstants2.IndependentFrameReduction
open ArithmeticCore ArithmeticCore.V MvPolynomial ArithmeticCore.V.Vojta

def iteratedLevel (A : ℕ) : ℕ → ℕ
  | 0 => A
  | j + 1 => frameStepExponent A (iteratedLevel A j) + 2

def iteratedSize (m c : ℕ) : ℕ → ℕ
  | 0 => m + 1
  | r + 1 => (2 * iteratedSize m c r + 2) ^ c

theorem add_three_le_level (A L : ℕ) : L + 3 ≤ frameStepExponent A L := by
  unfold frameStepExponent ProjectiveEstimates.LevelBounds.levelExponent3
  have h : 0 < 10 ^ 12 * (2 ^ (4 * A + 4) + 1) ^ 3 * 1 := by positivity
  calc L + 3 = 1 * (L + 2 + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h

theorem level_add_five_le_exp_mul (A L : ℕ) : frameStepExponent A L + 5 ≤ 2 ^ (12 * A + 56) * (L + 3) := by
  unfold frameStepExponent ProjectiveEstimates.LevelBounds.levelExponent3
  have e : 2 ^ (12 * A + 56) = 17592186044416 * (2 ^ (4 * A + 4)) ^ 3 := by
    rw [← pow_mul, show (17592186044416 : ℕ) = 2 ^ 44 by norm_num, ← pow_add]
    congr 1
    ring
  rw [e]
  have hP : 1 ≤ 2 ^ (4 * A + 4) := Nat.one_le_two_pow
  generalize 2 ^ (4 * A + 4) = P at hP ⊢
  have h1 : (P + 1) ^ 3 ≤ 8 * P ^ 3 :=
    calc (P + 1) ^ 3 ≤ (2 * P) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * P ^ 3 := by ring
  have h2 : 0 < P ^ 3 * (L + 3) := Nat.mul_pos (pow_pos hP 3) (Nat.succ_pos _)
  have h3 : 10 ^ 12 * (P + 1) ^ 3 * 1 * (L + 2 + 1) ≤ 8000000000000 * (P ^ 3 * (L + 3)) := by
    have h := Nat.mul_le_mul_right (L + 3) (Nat.mul_le_mul_left (10 ^ 12) h1)
    calc _ = 10 ^ 12 * (P + 1) ^ 3 * (L + 3) := by ring
      _ ≤ 10 ^ 12 * (8 * P ^ 3) * (L + 3) := h
      _ = _ := by ring
  have h4 : 17592186044416 * P ^ 3 * (L + 3) = 17592186044416 * (P ^ 3 * (L + 3)) := by ring
  rw [h4]
  generalize 10 ^ 12 * (P + 1) ^ 3 * 1 * (L + 2 + 1) = U at h3 ⊢
  generalize P ^ 3 * (L + 3) = Q at h2 h3 ⊢
  omega

theorem iterated_level_add_three_le_succ (A j : ℕ) : iteratedLevel A j + 3 ≤ iteratedLevel A (j + 1) := by
  have h := add_three_le_level A (iteratedLevel A j)
  simp only [iteratedLevel]
  omega

theorem iterated_level_monotone (A : ℕ) : Monotone (iteratedLevel A) :=
  monotone_nat_of_le_succ fun j => by have := iterated_level_add_three_le_succ A j; omega

theorem le_iterated_level (A j : ℕ) : A ≤ iteratedLevel A j := iterated_level_monotone A (Nat.zero_le j)

theorem iterated_level_add_three_le_exp (A j : ℕ) : iteratedLevel A j + 3 ≤ 2 ^ ((12 * A + 56) * j) * (A + 3) := by
  induction j with
  | zero => simp [iteratedLevel]
  | succ j ih =>
    calc iteratedLevel A (j + 1) + 3 = frameStepExponent A (iteratedLevel A j) + 5 := by simp only [iteratedLevel]
      _ ≤ 2 ^ (12 * A + 56) * (iteratedLevel A j + 3) := level_add_five_le_exp_mul A        _
      _ ≤ 2 ^ (12 * A + 56) * (2 ^ ((12 * A + 56) * j) * (A + 3)) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem diagonal_level_add_le_two_pow_sq (A : ℕ) : iteratedLevel A A + A + 2 ≤ 2 ^ (100 * (A + 1) ^ 2) := by
  have h1 := iterated_level_add_three_le_exp A A
  have h2 : A + 2 < 2 ^ (A + 2) := Nat.lt_two_pow_self
  have h3 : A < 2 ^ A := Nat.lt_two_pow_self
  have h4 : 2 ^ A ≤ 2 ^ ((12 * A + 56) * A + A + 2) := Nat.pow_le_pow_right two_pos (by nlinarith)
  have h5 : 2 ^ ((12 * A + 56) * A) * (A + 3) ≤ 2 ^ ((12 * A + 56) * A + A + 2) := by
    rw [add_assoc, pow_add]
    exact Nat.mul_le_mul_left _ h2
  have hTwicePowBound : 2 ^ ((12 * A + 56) * A + A + 2) * 2 ≤ 2 ^ (100 * (A + 1) ^ 2) := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right two_pos (by nlinarith)
  have h7 := h1.trans h5
  clear h1 h5
  generalize 2 ^ ((12 * A + 56) * A + A + 2) = P at h4 hTwicePowBound h7
  generalize 2 ^ (100 * (A + 1) ^ 2) = Q at hTwicePowBound
  generalize 2 ^ A = R at h3 h4
  omega

theorem lt_iterated_size (m c : ℕ) (hc : c ≠ 0) : ∀ r, m < iteratedSize m c r
  | 0 => Nat.lt_succ_self m
  | r + 1 => (lt_iterated_size m c hc r).trans_le
      ((by omega : iteratedSize m c r ≤ 2 * iteratedSize m c r + 2).trans (Nat.le_self_pow hc _))

theorem four_mul_le_affine_pow (q c : ℕ) (hc : 2 ≤ c) : 4 * q ≤ (2 * q + 2) ^ c :=
  calc 4 * q ≤ (2 * q + 2) ^ 2 := by nlinarith
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hc

theorem iterated_size_succ_le_power (m c : ℕ) (hc : 1 ≤ c) : ∀ r, iteratedSize m c r + 1 ≤
    (m + 2) ^ (3 * c) ^ r
  | 0 => by
    show m + 1 + 1 ≤ (m + 2) ^ (3 * c) ^ 0
    rw [pow_zero, pow_one]
  | r + 1 => by
    have ih := iterated_size_succ_le_power m c hc r
    have e1 : 1 ≤ (3 * c) ^ r := Nat.one_le_pow _ _ (by omega)
    have hY : 2 ≤ m + 2 := by omega
    show (2 * iteratedSize m c r + 2) ^ c + 1 ≤ _
    rw [pow_succ (3 * c) r]
    generalize iteratedSize m c r = q at ih
    generalize (3 * c) ^ r = e at ih e1
    generalize m + 2 = Y at hY ih
    have a : 2 * q + 2 ≤ Y ^ (e + 1) := by
      rw [pow_succ']
      have := Nat.mul_le_mul_right (Y ^ e) hY
      omega
    have b : (2 * q + 2) ^ c ≤ Y ^ ((e + 1) * c) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left a c
    have p : 1 ≤ (2 * q + 2) ^ c := Nat.one_le_pow _ _ (by omega)
    have d : 2 * Y ^ ((e + 1) * c) ≤ Y ^ ((e + 1) * c + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hY
    have f : Y ^ ((e + 1) * c + 1) ≤ Y ^ (e * (3 * c)) :=
        Nat.pow_le_pow_right (by omega) (by nlinarith)
    omega

theorem iterated_exponent_le_constraint (A : ℕ) : (3 * 2 ^ 2 ^ iteratedLevel A A) ^ A ≤ relationExponent A := by
  have hL := diagonal_level_add_le_two_pow_sq A
  have e : relationExponent A = 2 ^ 2 ^ 2 ^ (100 * (A + 1) ^ 2) := rfl
  rw [e]
  generalize iteratedLevel A A = L at hL
  generalize 100 * (A + 1) ^ 2 = N at hL
  have h1 : 3 * 2 ^ 2 ^ L ≤ 2 ^ (2 ^ L + 2) := by
    rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
    omega
  have h2 : (2 ^ L + 2) * A ≤ 2 ^ (L + 2 + A) := by
    rw [pow_add, pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
    have h := Nat.one_le_two_pow (n := L)
    have hA : A ≤ 2 ^ A := Nat.lt_two_pow_self.le
    generalize 2 ^ L = P at h
    generalize 2 ^ A = Q at hA
    nlinarith [Nat.mul_le_mul (show P + 2 ≤ 4 * P by omega) hA]
  have h3 : L + 2 + A ≤ 2 ^ N := by omega
  calc (3 * 2 ^ 2 ^ L) ^ A ≤ (2 ^ (2 ^ L + 2)) ^ A := Nat.pow_le_pow_left h1 A
    _ = 2 ^ ((2 ^ L + 2) * A) := by rw [← pow_mul]
    _ ≤ 2 ^ 2 ^ (L + 2 + A) := Nat.pow_le_pow_right two_pos h2
    _ ≤ 2 ^ 2 ^ 2 ^ N := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h3)

theorem double_exp_level_le_constraint (A : ℕ) : 2 ^ 2 ^ iteratedLevel A A ≤ relationExponent A := by
  have hL := diagonal_level_add_le_two_pow_sq A
  have e : relationExponent A = 2 ^ 2 ^ 2 ^ (100 * (A + 1) ^ 2) := rfl
  rw [e]
  generalize iteratedLevel A A = L at hL
  generalize 100 * (A + 1) ^ 2 = N at hL
  exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))

theorem scaled_double_exp_sq_le {F s : ℕ} (hs : s ≤ F) : (2 ^ 2 ^ F * s + 1 + 1) ^ 2 ≤ 2 ^ 2 ^ (F + 2) := by
  have h1 : s + 2 ≤ 2 ^ 2 ^ F := by
    have a : F < 2 ^ F := Nat.lt_two_pow_self
    have b : 2 ^ F < 2 ^ 2 ^ F := Nat.lt_two_pow_self
    omega
  have e : (2 ^ 2 ^ F * 2 ^ 2 ^ F) ^ 2 = 2 ^ 2 ^ (F + 2) := by
    rw [← pow_add, ← pow_mul]
    congr 1
    rw [pow_add 2 F 2]
    ring
  rw [← e]
  have hK : 1 ≤ 2 ^ 2 ^ F := Nat.one_le_two_pow
  generalize 2 ^ 2 ^ F = K at h1 hK
  exact Nat.pow_le_pow_left (by nlinarith [Nat.mul_le_mul_left K h1]) 2

theorem small_mono {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : Construction6.Small2 X b P)
    (hX : 1 ≤ X)
    (hXBound9 : X ≤ X') (hb : b ≤ b') : Construction6.Small2 X' b' P :=
  ⟨h.1.trans hb, h.2.trans ((Nat.pow_le_pow_right hX hb).trans (Nat.pow_le_pow_left hXBound9 b'))⟩

theorem small_rename_of_injective {X b : ℕ} {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ}
    (h : Construction6.Small2 X b P) : Construction6.Small2 X b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  have e : coeffL1Norm (rename f P) = coeffL1Norm P := by
    unfold coeffL1Norm
    rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h =>
        Finsupp.mapDomain_injective hf h]
    exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain f hf]
  exact (show Construction6.coeffL1Norm (rename f P) = Construction6.coeffL1Norm P from e) ▸ h.2

theorem vector_bound_mono {X b b' s : ℕ} {u : Fin s → ℚ} (hX : 1 ≤ X) (hb : b ≤ b')
    (h : Construction6.HasSmallRelation2 X b u) : Construction6.HasSmallRelation2 X b' u := by
  obtain ⟨H, H0, hH, he⟩ := h
  exact ⟨H, H0, small_mono hH hX le_rfl hb, he⟩

def finsetEnum {ι : Type} (T : Finset ι) : Fin T.card ↪ ι :=
  T.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem finset_enum_mem {ι : Type} (T : Finset ι) (a : Fin T.card) : finsetEnum T a ∈ T := (T.equivFin.symm a).2

theorem univ_map_finset_enum {ι : Type} (T : Finset ι) : Finset.univ.map (finsetEnum T) = T := by
  ext x
  refine ⟨fun hx => ?_, fun hx => Finset.mem_map.2 ⟨T.equivFin ⟨x, hx⟩, Finset.mem_univ _, ?_⟩⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
    exact finset_enum_mem T a
  · simp [finsetEnum]

end ArithBounds.CountingFieldsBounds2.TowerConstants2.IndependentFrameReduction

namespace ArithBounds.CountingFieldsBounds2.TowerConstants2
open ArithmeticCore ArithmeticCore.V MvPolynomial ArithmeticCore.V.Vojta
open IndependentFrameReduction (iteratedLevel iteratedSize)

theorem iterated_elimination_bound : IndependentFrameReduction := by
  classical
  intro hC hS A m k ι Φ _ _ y ξ t J hA hk hξ hy hJ
  obtain ⟨c, hc⟩ : ∃ c, c = 2 ^ 2 ^ IndependentFrameReduction.iteratedLevel A A := ⟨_, rfl⟩
  have c2 : 2 ≤ c := by
    rw [hc]
    exact le_trans (by norm_num) (Nat.pow_le_pow_right two_pos
        (Nat.one_le_two_pow (n := IndependentFrameReduction.iteratedLevel A A)))
  have hP1 : c ≤ relationExponent A := by rw [hc]; exact IndependentFrameReduction.double_exp_level_le_constraint A
  have hP2 : (3 * c) ^ A ≤ relationExponent A := by rw [hc]; exact IndependentFrameReduction.iterated_exponent_le_constraint A
  have hTowerLeC : ∀ n ≤ IndependentFrameReduction.iteratedLevel A A, 2 ^ 2 ^ n ≤ c := fun n hn => by
    rw [hc]
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hn)
  clear hc
  generalize relationExponent A = E at hJ hP1 hP2 ⊢
  have hInduction : ∀ r j (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) (X : ℕ), j + r = A → T.card ≤ r →
      (∀ a, t a ∈ T) → 2 ≤ X → (∀ i, Construction6.Small2 X (2 ^ 2 ^ IndependentFrameReduction.iteratedLevel A j) (ρ i)) →
          IsRegularSystemAt T ρ y →
      (IndependentFrameReduction.iteratedSize m c r : ℝ) * Real.log X ≤ J → HasSmallRelation m E J (y ∘ t) ∨
        ∃ (s : ℕ) (v : Fin s → ι → ℚ), k ≤ s ∧ LinearIndependent ℚ v ∧ LogDerivativeMinorBound ξ y v (2 * J) := by
    intro r
    induction r with
    | zero =>
      intro j T ρ X _ hT ht
      exact absurd (Finset.card_pos.2 ⟨_, ht ⟨0, hk⟩⟩) (by omega)
    | succ r ih =>
      intro j T ρ X hAddEqA hT ht hX hρ hE hAuxEstimate
      have hs : 0 < T.card := Finset.card_pos.2 ⟨_, ht ⟨0, hk⟩⟩
      have L1 : IndependentFrameReduction.iteratedLevel A (j + 1) ≤ IndependentFrameReduction.iteratedLevel A A :=
          IndependentFrameReduction.iterated_level_monotone A (by omega)
      have hIndexGrowth := IndependentFrameReduction.le_iterated_level A j
      have hNextIndexBound := IndependentFrameReduction.add_three_le_level A (IndependentFrameReduction.iteratedLevel A j)
      have hF : frameStepExponent A (IndependentFrameReduction.iteratedLevel A j) + 2 ≤ IndependentFrameReduction.iteratedLevel A A := L1
      have q0 := IndependentFrameReduction.lt_iterated_size m c (by omega) r
      have hLogXNonneg : 0 ≤ Real.log X := Real.log_natCast_nonneg X
      have hWeightLeC : 2 ^ 2 ^ frameStepExponent A (IndependentFrameReduction.iteratedLevel A j) ≤ c := hTowerLeC _ (by omega)
      have hLargerTowerLeC : 2 ^ 2 ^ (frameStepExponent A (IndependentFrameReduction.iteratedLevel A j) + 2) ≤ c := hTowerLeC _ hF
      have hPowerBound : (2 * IndependentFrameReduction.iteratedSize m c r + 2) ^ 2 ^ 2 ^ frameStepExponent A
          (IndependentFrameReduction.iteratedLevel A j) ≤
          IndependentFrameReduction.iteratedSize m c (r + 1) :=
        Nat.pow_le_pow_right (by omega) hWeightLeC
      have h4 : 4 * IndependentFrameReduction.iteratedSize m c r ≤ IndependentFrameReduction.iteratedSize m c (r + 1) :=
          IndependentFrameReduction.four_mul_le_affine_pow _ c c2
      have hFourMulBound : ((4 * IndependentFrameReduction.iteratedSize m c r : ℕ) : ℝ) ≤ IndependentFrameReduction.iteratedSize m c
          (r + 1) := Nat.cast_le.2 h4
      push_cast at hFourMulBound
      have step := hS A (IndependentFrameReduction.iteratedLevel A j) (2 * IndependentFrameReduction.iteratedSize m c r) X T.card
          ι Φ
          (IndependentFrameReduction.finsetEnum T) ρ y ξ J hA hIndexGrowth hs
        hX hρ (by rw [IndependentFrameReduction.univ_map_finset_enum]; exact hE) hξ hy
        (le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hPowerBound) hLogXNonneg) hAuxEstimate)
      rcases step with ⟨v, hWitness, hfr⟩ | hrel
      · right
        refine ⟨T.card, v, ?_, hWitness, hfr⟩
        have h := Finset.card_le_card (s := Finset.univ.map t) (t := T) fun x hx => by
          obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
          exact ht a
        simpa using h
      · obtain ⟨X', hXBound9, hX1, hX2⟩ := Construction6.MainHeightBound.exists_nat_log_interval (J := J)
            (Q := IndependentFrameReduction.iteratedSize m c r)
          ((Nat.zero_le m).trans_lt q0) hX (le_trans (mul_le_mul_of_nonneg_right hFourMulBound hLogXNonneg) hAuxEstimate)
        have hX' : 2 ≤ X' := hX.trans hXBound9
        obtain ⟨H, H0, hH, hHSpec⟩ := Construction6.MainHeightBound.small_relation_of_height_relation hs
            (by omega) hX' hX2 hrel
        have hinj := (IndependentFrameReduction.finsetEnum T).injective
        have hb : T.card ≤ frameStepExponent A (IndependentFrameReduction.iteratedLevel A j) := by omega
        have hb2 := IndependentFrameReduction.scaled_double_exp_sq_le hb
        have cut := hC X' (2 ^ 2 ^ frameStepExponent A (IndependentFrameReduction.iteratedLevel A j) * T.card + 1) k ι T ρ y t
            (rename (IndependentFrameReduction.finsetEnum T) H)
          hX' hE (fun h => H0 (rename_injective _ hinj (h.trans (map_zero _).symm)))
          ((vars_rename _ H).trans fun x hx => by
            obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
            exact IndependentFrameReduction.finset_enum_mem T a)
          (IndependentFrameReduction.small_rename_of_injective hinj hH) (by rw [aeval_rename]; exact hHSpec)
        rcases cut with hCutBase | ⟨j', hJLt, hNotMem20, R, hR, hRenamed⟩
        · left
          refine ⟨X', hX', le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 q0.le)
            (Real.log_natCast_nonneg _)) hX1, IndependentFrameReduction.vector_bound_mono (by omega) ?_ hCutBase⟩
          exact ((Nat.le_succ _).trans (Nat.le_self_pow two_ne_zero _)).trans
              (hb2.trans (hLargerTowerLeC.trans hP1))
        · refine ih (j + 1) (T.erase j') (Function.update ρ j' R) X' (by omega) ?_ ?_ hX' ?_ hRenamed hX1
          · rw [Finset.card_erase_of_mem hJLt]
            omega
          · exact fun a => Finset.mem_erase.2 ⟨fun h => hNotMem20 ⟨a, h⟩, ht a⟩
          · intro i
            rw [Function.update_apply]
            split_ifs with hi
            · exact IndependentFrameReduction.small_mono hR (by omega) le_rfl hb2
            · exact IndependentFrameReduction.small_mono (hρ i) (by omega) hXBound9
                (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos
                  (IndependentFrameReduction.iterated_level_monotone A (Nat.le_succ j))))
  have hQ : IndependentFrameReduction.iteratedSize m c A + 1 ≤ (m + 2) ^ E :=
    (IndependentFrameReduction.iterated_size_succ_le_power m c (by omega) A).trans
      (Nat.pow_le_pow_right (by omega) hP2)
  refine hInduction A 0 Finset.univ (fun _ => 0) 2 (by omega) (by rw [Finset.card_univ]; omega)
    (fun a => Finset.mem_univ _) le_rfl (fun _ => ⟨by simp, by simp [Construction6.coeffL1Norm]⟩)
    ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun v hWitness _ => funext fun l =>
        hWitness l (Finset.mem_univ l)⟩ ?_
  have h2 : Real.log ((2 : ℕ) : ℝ) ≤ 1 := by
    rw [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  calc (IndependentFrameReduction.iteratedSize m c A : ℝ) * Real.log ((2 : ℕ) : ℝ) ≤
      IndependentFrameReduction.iteratedSize m c A * 1 :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ ≤ ((m + 2) ^ E : ℕ) := by rw [mul_one]; exact Nat.cast_le.2 (by omega)
    _ ≤ J := hJ

end ArithBounds.CountingFieldsBounds2.TowerConstants2
