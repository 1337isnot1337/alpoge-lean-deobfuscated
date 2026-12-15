/- Reading edition
Expands tensor powers as sums over ternary words, counts letter occurrences, and combines
divisibility by powers of two with absolute bounds to obtain integer-plus-small
approximations of scaled powers.
-/

module

public import P.Auxiliary.G.GridContractionBoundaryIdentities
public import P.Auxiliary.T.TensorWordsAndInitialZeroPositions

@[expose] public section

open Finset

namespace AuxiliaryTheory

namespace TensorWordExpansion.HasBoundedAnnihilatingPolynomial

section CutParameters
variable {P : Type} [Fintype P] [DecidableEq P] (f : P → Fin 3 → ℚ)

theorem sum_fin_three_levelset_prod (S : Finset P) :
    ∑ w : P → Fin 3, (if ({p | w p = 2} : Finset P) = S then ∏ p, f p (w p) else 0) =
      ∏ p, if p ∈ S then f p 2 else f p 0 + f p 1 := by
  have hp : ∀ p, (if p ∈ S then f p 2 else f p 0 + f p 1) = ∑ c, if (c = 2 ↔ p ∈ S) then f p c else 0 := by
    intro p
    by_cases h : p ∈ S <;> simp [h, Fin.sum_univ_three]
  simp only [hp, Fintype.prod_sum, Fintype.prod_ite_zero]
  refine sum_congr rfl fun w _ => ?_
  congr 1
  simp [Finset.ext_iff]

theorem sum_many_twos_mem_zmultiples (hs : ∀ p, ∃ n : ℤ, f p 0 + f p 1 + f p 2 = n) (h2 : ∀ p, ∃ n : ℤ, f p 2 = 2 * n) (A : ℕ) :
    ∑ w : P → Fin 3, (if A ≤ #{p | w p = 2} then ∏ p, f p (w p) else 0) ∈ AddSubgroup.zmultiples (2 ^ A : ℚ) := by
  choose m hm using hs
  choose n hn using h2
  have hMeasBound : ∑ w : P → Fin 3, (if A ≤ #{p | w p = 2} then ∏ p, f p (w p) else 0) =
      ∑ S : Finset P, if A ≤ #S then ∏ p, (if p ∈ S then f p 2 else f p 0 + f p 1) else 0 := by
    rw [← sum_fiberwise univ fun w : P → Fin 3 => ({p | w p = 2} : Finset P)]
    refine sum_congr rfl fun S _ => ?_
    rw [← sum_fin_three_levelset_prod, sum_congr rfl fun w hw => by rw [(mem_filter.1 hw).2], sum_filter]
    split_ifs <;> simp
  rw [hMeasBound]
  refine sum_mem fun S _ => ?_
  split_ifs with hS
  · refine ⟨2 ^ (#S - A) * ∏ p, if p ∈ S then n p else m p - 2 * n p, ?_⟩
    have hp : ∀ p, (if p ∈ S then f p 2 else f p 0 + f p 1) =
        (if p ∈ S then 2 else 1) * ((if p ∈ S then n p else m p - 2 * n p : ℤ) : ℚ) := by
      intro p
      split_ifs
      · exact hn p
      · push_cast; linarith [hm p, hn p]
    simp only [hp, prod_mul_distrib, prod_ite_mem, univ_inter, prod_const, zsmul_eq_mul]
    rw [← pow_sub_mul_pow (2 : ℚ) hS]
    push_cast
    ring
  · exact zero_mem _

end CutParameters

theorem exists_dyadic_approx (θ : ℝ) (A : ℕ) :
    ∃ m t : ℤ, 0 ≤ (t : ℝ) / 2 ^ A ∧ (t : ℝ) / 2 ^ A ≤ 1 ∧ |θ - m - t / 2 ^ A| ≤ 1 / 2 ^ A := by
  have hp : (0 : ℝ) < 2 ^ A := by positivity
  have h0 := Int.fract_nonneg θ
  have h1 := Int.fract_lt_one θ
  have h2 := Int.floor_le (Int.fract θ * 2 ^ A)
  have h3 := Int.lt_floor_add_one (Int.fract θ * 2 ^ A)
  refine ⟨⌊θ⌋, ⌊Int.fract θ * 2 ^ A⌋, by positivity, ?_, ?_⟩
  · rw [div_le_one hp]; nlinarith
  · rw [Int.self_sub_floor, sub_div' hp.ne', abs_div, abs_of_pos hp, abs_of_nonneg (by linarith)]
    gcongr
    linarith

abbrev Generated (g k j : ℕ) := Fin j → ImportedHeightTransferSite g → Fin k → Fin 3

abbrev SlotIndex (g k j : ℕ) := Fin j × ImportedHeightTransferSite g × Fin k

variable {g k j : ℕ} {Q : Type}

theorem card_slotIndex : Fintype.card (SlotIndex g k j) = j * k * g ^ 2 := by
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
  ring

def flat : Generated g k j ≃ (SlotIndex g k j → Fin 3) where
  toFun ω p := ω p.1 p.2.1 p.2.2
  invFun w i s l := w (i, s, l)

def discriminant_estimates_le_bound (ω : Generated g k j) (c : Fin 3) : ℕ := #{p | flat ω p = c}

theorem letterCount_eq_sum (ω : Generated g k j) (c : Fin 3) : discriminant_estimates_le_bound ω c = ∑ i, ∑ s, #{l | ω i s l = c} := by
  simp only [discriminant_estimates_le_bound, card_filter, Fintype.sum_prod_type]
  rfl

def closing_condition (ω : Generated g k j) (i : Fin j) : CountingAndHeightBounds g k := fun s c =>
  ⟨#{l | ω i s l = c}, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin k))⟩

theorem slotProfile_mem_iff (ω : Generated g k j) (A A' : ℕ) :
    closing_condition ω ∈ admissibleMultiplicityFamilies g k j A A' ↔ discriminant_estimates_le_bound ω 2 < A ∧ discriminant_estimates_le_bound ω 1 < A' := by
  have h : ∀ i s, ∑ c, #{l | ω i s l = c} = k := fun i s => by
    rw [← card_eq_sum_card_fiberwise (t := univ) fun _ _ => mem_univ _, card_univ, Fintype.card_fin]
  simp [admissibleMultiplicityFamilies, closing_condition, letterCount_eq_sum, h]

variable [Fintype Q] [DecidableEq Q] (L : Fin 3 → (CellSide → Q) → ℚ)

def value2 (ω : Generated g k j) (x : Compatibility g → Fin j → Fin k → Q) : ℚ :=
  ∏ i, gridContraction2 (fun s => generated_app L (ω i s)) fun e => x e i

theorem power_eq_sum_words (h : L 0 + L 1 + L 2 = oppositeSideDelta Q) (x : Compatibility g → Fin j → Fin k → Q) :
    scale2 j (line_estimates g (Fin k → Q)) x = ∑ ω : Generated g k j, value2 L ω x := by
  rw [← gridContraction_oppositeSideDelta, tensor_power_eq_sum_words L h, gridContraction_sum]
  simp only [scale2, Finset.sum_apply, Fintype.prod_sum, value2]

theorem profileTerm_eq_sum (τ : CountingAndHeightBounds g k) : glue2 L τ = ∑ w : ImportedHeightTransferSite g → Fin k → Fin 3,
    if ∀ s c, #{l | w s l = c} = τ s c then gridContraction2 fun s => generated_app L (w s) else 0 := by
  simp only [glue2, tensor_sum_eq_sum_words]
  rw [gridContraction_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [gridContraction_ite]

theorem profile_product_eq_sum_words (τ : Fin j → CountingAndHeightBounds g k) (x : Compatibility g → Fin j → Fin k → Q) :
    bigTensor (X := fun _ _ => Fin k → Q) (fun i => glue2 L (τ i)) x =
      ∑ ω : Generated g k j, if closing_condition ω = τ then value2 L ω x else 0 := by
  simp only [bigTensor, profileTerm_eq_sum, Finset.sum_apply, Fintype.prod_sum, ite_apply, Pi.zero_apply,
    Fintype.prod_ite_zero, value2]
  refine sum_congr rfl fun ω _ => ?_
  congr 1
  simp only [funext_iff, closing_condition, Fin.ext_iff]

theorem sum_profiles_eq_sum_words (A A' : ℕ) (x : Compatibility g → Fin j → Fin k → Q) :
    ∑ τ ∈ admissibleMultiplicityFamilies g k j A A', bigTensor (X := fun _ _ => Fin k → Q) (fun i => glue2 L (τ i)) x =
      ∑ ω : Generated g k j, if discriminant_estimates_le_bound ω 2 < A ∧ discriminant_estimates_le_bound ω 1 < A' then value2 L ω x else 0 := by
  simp only [profile_product_eq_sum_words]
  rw [sum_comm]
  simp only [sum_ite_eq, slotProfile_mem_iff]

theorem wordTerm_eq_sum_extensions (ω : Generated g k j) (x : Compatibility g → Fin j → Fin k → Q) :
    value2 L ω x = ∑ E : Fin j → GridEdge g → Fin k → Q, if ∀ i p, E i (boundaryEdge p) = x p i then
      ∏ p : SlotIndex g k j, L (flat ω p) (fun l => E p.1 (cellEdge p.2.1 l) p.2.2) else 0 := by
  simp only [value2, gridContraction2, Fintype.prod_sum, Fintype.prod_ite_zero, Fintype.prod_prod_type, generated_app]
  refine sum_congr rfl fun E _ => ?_
  congr

variable {L} {e b : ℝ}

theorem many_twos_sum_divisible (h : Split2 L e b) (A : ℕ) (x : Compatibility g → Fin j → Fin k → Q) :
    ∃ n : ℤ, ∑ ω : Generated g k j, (if A ≤ discriminant_estimates_le_bound ω 2 then value2 L ω x else 0) = 2 ^ A * n := by
  have hs : ∀ z, ∃ n : ℤ, L 0 z + L 1 z + L 2 z = n := fun z => by
    refine ⟨if ∀ i, z (i, true) = z (i, false) then 1 else 0, (congrFun h.sum z).trans ?_⟩
    rw [oppositeSideDelta]
    split_ifs <;> simp
  suffices H : ∑ ω : Generated g k j, (if A ≤ discriminant_estimates_le_bound ω 2 then value2 L ω x else 0) ∈ AddSubgroup.zmultiples (2 ^ A : ℚ) by
    obtain ⟨n, hn⟩ := H
    exact ⟨n, by rw [← hn, mul_comm]; exact zsmul_eq_mul ..⟩
  have hswap : ∑ ω : Generated g k j, (if A ≤ discriminant_estimates_le_bound ω 2 then value2 L ω x else 0) =
      ∑ E : Fin j → GridEdge g → Fin k → Q, if ∀ i p, E i (boundaryEdge p) = x p i then
        ∑ w : SlotIndex g k j → Fin 3, (if A ≤ #{p | w p = 2} then
          ∏ p : SlotIndex g k j, L (w p) (fun l => E p.1 (cellEdge p.2.1 l) p.2.2) else 0) else 0 := by
    simp only [wordTerm_eq_sum_extensions, ← flat.sum_comp, Finset.ite_sum_zero]
    rw [sum_comm]
    refine sum_congr rfl fun E _ => sum_congr rfl fun ω _ => ?_
    rw [discriminant_estimates_le_bound, ← ite_and, ← ite_and]
    exact if_congr and_comm rfl rfl
  rw [hswap]
  refine sum_mem fun E _ => ?_
  split_ifs
  · exact sum_many_twos_mem_zmultiples (fun (p : SlotIndex g k j) c => L c fun l => E p.1 (cellEdge p.2.1 l) p.2.2) (fun _ => hs _)
      (fun _ => h.even _) A
  · exact zero_mem _

theorem Split2.nonneg2 (h : Split2 L e b) : 0 ≤ e := (sum_nonneg fun _ _ => abs_nonneg _).trans h.small

theorem abs_wordTerm_le (h : Split2 L e b) {A' : ℕ} {ω : Generated g k j} (hω : A' ≤ discriminant_estimates_le_bound ω 1)
    (x : Compatibility g → Fin j → Fin k → Q) : |(value2 L ω x : ℝ)| ≤ e ^ A' * b ^ (j * k * g ^ 2 - A') := by
  have he := Split2.nonneg2 h
  have hb := h.one_le
  obtain ⟨S, hS, rfl⟩ := exists_subset_card_eq hω
  have hnorm : ∀ p, ∑ z, |(L (flat ω p) z : ℝ)| ≤ if p ∈ S then e else b := by
    intro p
    split_ifs with hp
    · rw [(mem_filter.1 (hS hp)).2]; exact h.small
    · generalize flat ω p = c
      fin_cases c
      exacts [h.first, h.small.trans (h.le_one.trans hb), h.last]
  calc |(value2 L ω x : ℝ)| ≤ ∏ i, ∏ s, ∑ z, |(generated_app L (ω i s) z : ℝ)| := by
        rw [value2, Rat.cast_prod, abs_prod]
        exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => abs_gridContraction_le _ _
    _ = ∏ p, ∑ z, |(L (flat ω p) z : ℝ)| := by
        simp only [sum_abs_word_eq_prod, Fintype.prod_prod_type]
        rfl
    _ ≤ ∏ p, if p ∈ S then e else b := prod_le_prod₀ (fun _ _ => by positivity) fun p _ => hnorm p
    _ = e ^ #S * b ^ (j * k * g ^ 2 - #S) := by
        rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter, ← card_slotIndex, ← card_compl]
        congr 3
        ext p
        simp

theorem abs_few_twos_sum_le (h : Split2 L e b) (A A' : ℕ) (x : Compatibility g → Fin j → Fin k → Q) :
    |((∑ ω : Generated g k j, if discriminant_estimates_le_bound ω 2 < A ∧ A' ≤ discriminant_estimates_le_bound ω 1 then value2 L ω x else 0 : ℚ) : ℝ)| ≤
      3 ^ (j * k * g ^ 2) * e ^ A' * b ^ (j * k * g ^ 2 - A') := by
  have he := Split2.nonneg2 h
  have hb := zero_le_one.trans h.one_le
  have hcard : Fintype.card (Generated g k j) = 3 ^ (j * k * g ^ 2) := by
    rw [Fintype.card_congr flat, Fintype.card_fun, Fintype.card_fin, card_slotIndex]
  rw [Rat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (e ^ A' * b ^ (j * k * g ^ 2 - A')) ?_).trans_eq ?_)
  · intro ω _
    split_ifs with hω
    · exact abs_wordTerm_le h hω.2 x
    · rw [Rat.cast_zero, abs_zero]; positivity
  · rw [card_univ, hcard, nsmul_eq_mul, ← mul_assoc]
    norm_cast

theorem exists_common_frame_coordinates (h : Split2 L e b) (g k j A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ) (Z : (Compatibility g → Fin j → Fin k → Q) → ℤ), ∀ x,
      |θ * scale2 j (line_estimates g (Fin k → Q)) x -
        θ₁ * ∑ τ ∈ admissibleMultiplicityFamilies g k j A A', (bigTensor (X := fun _ _ => Fin k → Q) (fun i => glue2 L (τ i)) x : ℝ) - Z x| ≤
      1 / 2 ^ A + 3 ^ (j * k * g ^ 2) * e ^ A' * b ^ (j * k * g ^ 2 - A') := by
  obtain ⟨m, t, hPos12, htLower, hθ⟩ := exists_dyadic_approx θ A
  choose n hn using fun x : Compatibility g → Fin j → Fin k → Q => many_twos_sum_divisible h A x
  have hu : ∀ x : Compatibility g → Fin j → Fin k → Q, ∃ u : ℤ, scale2 j (line_estimates g (Fin k → Q)) x = u ∧ |(u : ℝ)| ≤ 1 := by
    intro x
    rw [tensorPow_lineEstimates]
    split_ifs
    exacts [⟨1, by simp⟩, ⟨0, by simp⟩]
  choose u hu hu1 using hu
  refine ⟨t / 2 ^ A, fun x => m * u x + t * n x, fun x => ?_⟩
  have hDrop := abs_few_twos_sum_le h A A' x
  rw [← Rat.cast_sum, sum_profiles_eq_sum_words]
  set hCeilLe := ∑ ω : Generated g k j, if discriminant_estimates_le_bound ω 2 < A ∧ discriminant_estimates_le_bound ω 1 < A' then value2 L ω x else 0 with hkp
  set relativeDimensionGain := ∑ ω : Generated g k j, if discriminant_estimates_le_bound ω 2 < A ∧ A' ≤ discriminant_estimates_le_bound ω 1 then value2 L ω x else 0 with hdr
  have imported_bound_spec : (u x : ℚ) = 2 ^ A * n x + hCeilLe + relativeDimensionGain := by
    rw [← hu, power_eq_sum_words L h.sum, ← hn, hkp, hdr, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h2 : A ≤ discriminant_estimates_le_bound ω 2 <;> by_cases h1 : A' ≤ discriminant_estimates_le_bound ω 1 <;> simp only [← not_le, h1, h2] <;> simp
  have hVanish5 : (hCeilLe : ℝ) = u x - 2 ^ A * n x - relativeDimensionGain := by
    have : ((u x : ℚ) : ℝ) = ((2 ^ A * n x + hCeilLe + relativeDimensionGain : ℚ) : ℝ) := congrArg _ imported_bound_spec
    push_cast at this
    linarith
  have auxiliaryBlockCompatibility : θ * ((scale2 j (line_estimates g (Fin k → Q)) x : ℚ) : ℝ) - t / 2 ^ A * (hCeilLe : ℝ) - ((m * u x + t * n x : ℤ) : ℝ) =
      (θ - m - t / 2 ^ A) * u x + t / 2 ^ A * relativeDimensionGain := by
    rw [hu, hVanish5]
    push_cast
    field_simp
    ring
  rw [auxiliaryBlockCompatibility]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hu1 x)).trans hθ
  · rw [abs_mul, abs_of_nonneg hPos12]
    exact (mul_le_of_le_one_left (abs_nonneg _) htLower).trans hDrop

end TensorWordExpansion.HasBoundedAnnihilatingPolynomial

end AuxiliaryTheory
