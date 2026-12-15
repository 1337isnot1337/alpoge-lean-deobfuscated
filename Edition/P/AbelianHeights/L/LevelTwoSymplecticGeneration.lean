/- Reading edition
Uses descent on integral vectors and successive reduction of symplectic basis pairs to
establish generation of the level-two symplectic congruence subgroup.
-/

module
public import P.AbelianHeights.T.ThetaMultiplierGeneratorReduction
public import P.AbelianHeights.L.LevelTwoSymplecticGenerators

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix LevelTwoSymplectic

variable {g : ℕ}

private def SupportedPrimitiveOddAt (F : Finset (Fin g)) (p : Fin g) (a c : Fin g → ℤ) : Prop :=
  (∀ j ∉ F, a j = 0 ∧ c j = 0) ∧ IsPrimitive4 (Sum.elim a c) ∧ a p % 2 = 1 ∧
    (∀ i, i ≠ p → a i % 2 = 0) ∧ ∀ i, c i % 2 = 0

private lemma SupportedPrimitiveOddAt.transform_supported_primitive_pair {F : Finset (Fin g)} {p : Fin g} {a c a' c' : Fin g → ℤ}
    (h : SupportedPrimitiveOddAt F p a c) {m : symplecticGroup (Fin g) ℤ} (hm : m ∈ levelTwoGenSubgroup g)
    (hFixes3 : FixesOutside F m) (hWitness : m.1 *ᵥ Sum.elim a c = Sum.elim a' c') :
    SupportedPrimitiveOddAt F p a' c' := by
  obtain ⟨hs, hprim, h1, h2, h3⟩ := h
  have hd : ∀ x, (2 : ℤ) ∣ Sum.elim a' c' x - Sum.elim a c x := fun x => by
    rw [← hWitness]; exact two_dvd_mulVec_sub_self (congruentTwo_of_mem_genSubgroup hm) _ x
  refine ⟨fun j hj => ?_, by rw [← hWitness]; exact hprim.symplectic_mul_vec m, ?_, fun i hi => ?_, fun i => ?_⟩
  · have e := hFixes3.mulVec_coords_outside (Sum.elim a c) hj
    rw [hWitness] at e
    simp only [Sum.elim_inl, Sum.elim_inr] at e
    exact ⟨e.1.trans (hs j hj).1, e.2.trans (hs j hj).2⟩
  · have e := hd (Sum.inl p)
    simp only [Sum.elim_inl] at e
    omega
  · have e := hd (Sum.inl i)
    simp only [Sum.elim_inl] at e
    have := h2 i hi
    omega
  · have e := hd (Sum.inr i)
    simp only [Sum.elim_inr] at e
    have := h3 i
    omega

private def ReachesBasisVector (F : Finset (Fin g)) (p : Fin g) (a c : Fin g → ℤ) : Prop :=
  ∃ h : symplecticGroup (Fin g) ℤ, h ∈ levelTwoGenSubgroup g ∧ FixesOutside F h ∧
    h.1 *ᵥ Sum.elim a c = Sum.elim (Pi.single p 1) 0

private def offIndexAbsSum (p : Fin g) (f : Fin g → ℤ) : ℕ :=
  ∑ i ∈ Finset.univ.erase p, (f i).natAbs

private lemma off_pivot_sum_congr {p : Fin g} {f f' : Fin g → ℤ} (h : ∀ i, i ≠ p → f' i = f i) :
    offIndexAbsSum p f' = offIndexAbsSum p f :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.ne_of_mem_erase hi)]

private lemma off_pivot_sum_lt_of_entry_lt {p i : Fin g} {f f' : Fin g → ℤ} (hip : i ≠ p)
    (h : ∀ x, x ≠ i → x ≠ p → f' x = f x) (hi : (f' i).natAbs < (f i).natAbs) :
    offIndexAbsSum p f' < offIndexAbsSum p f := by
  refine Finset.sum_lt_sum (fun x hx => ?_) ⟨i, Finset.mem_erase.2 ⟨hip, Finset.mem_univ _⟩, hi⟩
  by_cases hxi : x = i
  · subst hxi; exact hi.le
  · rw [h x hxi (Finset.ne_of_mem_erase hx)]

private lemma exists_even_multiple_reducing_natAbs (x y : ℤ) (hy : y ≠ 0) (h : y.natAbs < x.natAbs) :
    ∃ k : ℤ, (x + 2 * k * y).natAbs < x.natAbs := by
  refine ⟨if (0 < x) = (0 < y) then -1 else 1, ?_⟩
  split_ifs with hs <;> simp at hs <;> omega

private lemma reachable_of_primitive_odd (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F) :
    ∀ n₁ n₂ n₃ n₄ : ℕ, ∀ a c : Fin g → ℤ, (a p).natAbs = n₁ → offIndexAbsSum p c = n₂ →
      (c p).natAbs = n₃ → offIndexAbsSum p a = n₄ → SupportedPrimitiveOddAt F p a c → ReachesBasisVector F p a c := by
  intro n₁
  induction n₁ using Nat.strong_induction_on with
  | _ n₁ ih₁ =>
  intro n₂
  induction n₂ using Nat.strong_induction_on with
  | _ n₂ ih₂ =>
  intro n₃
  induction n₃ using Nat.strong_induction_on with
  | _ n₃ hLtCase =>
  intro n₄
  induction n₄ using Nat.strong_induction_on with
  | _ n₄ hNeCase =>
  intro a c hn₁ hn₂ hn₃ hn₄ hA
  subst hn₁ hn₂ hn₃ hn₄
  obtain ⟨hs, hprim, hp1, hpa, hpc⟩ := hA
  have hNonzeroMemF : ∀ i, (a i ≠ 0 ∨ c i ≠ 0) → i ∈ F := fun i hi => by
    by_contra h
    rcases hi with hi | hi
    · exact hi (hs i h).1
    · exact hi (hs i h).2
  have step : ∀ (m : symplecticGroup (Fin g) ℤ) (a' c' : Fin g → ℤ), m ∈ levelTwoGenSubgroup g →
      FixesOutside F m → m.1 *ᵥ Sum.elim a c = Sum.elim a' c' →
      (SupportedPrimitiveOddAt F p a' c' → ReachesBasisVector F p a' c') → ReachesBasisVector F p a c := by
    intro m a' c' hm hFixes3 hCAuxCondition hr
    obtain ⟨h, hh, hHFixes, hReductionSpec⟩ := hr (SupportedPrimitiveOddAt.transform_supported_primitive_pair ⟨hs, hprim, hp1, hpa, hpc⟩ hm hFixes3 hCAuxCondition)
    exact ⟨h * m, mul_mem hh hm, hHFixes.mul hFixes3, by
      rw [MulMemClass.coe_mul, ← mulVec_mulVec, hCAuxCondition, hReductionSpec]⟩
  have hap : a p ≠ 0 := by omega
  by_cases hcp : c p = 0
  swap
  · have hNonzero : (c p).natAbs ≠ (a p).natAbs := by have := hpc p; omega
    rcases lt_or_gt_of_ne hNonzero with hlt | hgt
    · obtain ⟨k, hk⟩ := exists_even_multiple_reducing_natAbs                       (a p) (c p) hcp hlt
      have hlt' : ((a + Pi.single p (2 * k * c p)     : Fin g → ℤ) p).natAbs < (a p).natAbs := by
        simpa using hk
      exact step _ _ _ (even_upper_shear_mem_level_two p k) (fixes_outside_even_upper_shear         hp k) (even_upper_shear_mul_vec p k a c)
        fun h' => ih₁ _ hlt' _ _ _ _ _ rfl rfl rfl    rfl h'
    · obtain ⟨k, hk⟩ := exists_even_multiple_reducing_natAbs                       (c p) (a p) hap hgt
      have hlt' : ((Pi.single p (2 * k * a p) + c     : Fin g → ℤ) p).natAbs < (c p).natAbs := by
        simpa [add_comm] using hk
      exact step _ _ _ (even_lower_shear_mem_level_two p k) (fixes_outside_even_lower_shear         hp k)
        (even_lower_shear_mul_vec p k a c)
        fun h' => hLtCase _ hlt' _ _ _ rfl (off_pivot_sum_congr   fun i hi => by simp [hi]) rfl rfl h'
  by_cases hC : ∃ i, i ≠ p ∧ c i ≠ 0
  · obtain ⟨i, hip, hci⟩ := hC
    have hAbsNe2 := hNonzeroMemF i (Or.inr hci)
    have hNonzero : (c i).natAbs ≠ (a p).natAbs := by have := hpc i; omega
    rcases lt_or_gt_of_ne hNonzero with hlt | hgt
    · obtain ⟨k, hk⟩ := exists_even_multiple_reducing_natAbs (a p) (c i) hci hlt
      have hlt' :
          ((a + Pi.single i (2 * k * c p) + Pi.single p (2 * k * c i) : Fin g → ℤ) p).natAbs <
            (a p).natAbs := by simpa [hcp, hip] using hk
      exact step _ _ _ (upperSymOffDiag_mem i p k) (fixesOutside_upperSymOffDiag hAbsNe2 hp k) (upperSymOffDiag_mulVec i p k a c)
        fun h' => ih₁ _ hlt' _ _ _ _ _ rfl rfl rfl rfl h'
    · obtain ⟨k, hk⟩ := exists_even_multiple_reducing_natAbs (c i) (a p) hap hgt
      have hlt' : offIndexAbsSum p (c + Pi.single i (2 * k * a p) + Pi.single p (2 * k * a i)) <
          offIndexAbsSum p c := off_pivot_sum_lt_of_entry_lt hip (fun x hxi hxp => by simp [hxi, hxp])
            (by simpa [hip] using hk)
      exact step _ _ _ (lowerSymOffDiag_mem i p k) (fixesOutside_lowerSymOffDiag hAbsNe2 hp k)
        (lowerSymOffDiag_mulVec i p k a c)
        fun h' => ih₂ _ hlt' _ _ _ _ rfl rfl rfl rfl h'
  push Not at hC
  have hc0 : c = 0 := funext fun i => by
    by_cases hi : i = p
    · subst hi; exact hcp
    · exact hC i hi
  subst hc0
  by_cases hA' : ∃ i, i ≠ p ∧ a i ≠ 0
  · obtain ⟨i, hip, hai⟩ := hA'
    have hAbsNe2 := hNonzeroMemF i (Or.inl hai)
    have hNonzero : (a i).natAbs ≠ (a p).natAbs := by have := hpa i hip; omega
    rcases lt_or_gt_of_ne hNonzero with hlt | hgt
    · obtain ⟨k, hk⟩ := exists_even_multiple_reducing_natAbs (a p) (a i) hai hlt
      have hlt' : ((a + Pi.single p (2 * k * a i) : Fin g → ℤ) p).natAbs < (a p).natAbs := by
        simpa using hk
      exact step _ (a + Pi.single p (2 * k * a i)) 0 (even_block_transvection_mem_level_two p i k (Ne.symm hip))
        (fixes_outside_even_block_transvection hp hAbsNe2 k _) (by rw [even_block_transvection_mul_vec]; simp)
        fun h' => ih₁ _ hlt' _ _ _ _ _ rfl rfl rfl rfl h'
    · obtain ⟨k, hk⟩ := exists_even_multiple_reducing_natAbs (a i) (a p) hap hgt
      have hlt' : offIndexAbsSum p (a + Pi.single i (2 * k * a p)) < offIndexAbsSum p a :=
        off_pivot_sum_lt_of_entry_lt hip (fun x hxi _ => by simp [hxi]) (by simpa using hk)
      exact step _ (a + Pi.single i (2 * k * a p)) 0 (even_block_transvection_mem_level_two i p k hip)
        (fixes_outside_even_block_transvection hAbsNe2 hp k _) (by rw [even_block_transvection_mul_vec]; simp)
        fun h' => hNeCase _ hlt' _ _ (by simp [Ne.symm hip]) rfl rfl rfl h'
  push Not at hA'
  obtain ⟨u, ha⟩ : ∃ u, a = Pi.single p u := ⟨a p, funext fun x => by
    by_cases hx : x = p
    · subst hx; simp
    · simp [hx, hA' x hx]⟩
  subst ha
  have hu : IsUnit u := hprim u (fun x => by
    cases x with
    | inl x => by_cases hx : x = p <;> simp [hx]
    | inr x => simp)
  rcases Int.isUnit_iff.1 hu with rfl | rfl
  · exact ⟨1, one_mem _, fixes_outside_one F, by rw [OneMemClass.coe_one, one_mulVec]⟩
  · refine ⟨reflectionAt p, reflectionAt_mem p, fixesOutside_reflectionAt hp, ?_⟩
    rw [reflectionAt_mulVec]
    congr 1
    · funext x; simp [Pi.single_apply]; split_ifs <;> omega
    · simp

private lemma exists_map_to_dual_basis_vector (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F) (a c : Fin g → ℤ)
    (hs : ∀ j ∉ F, a j = 0 ∧ c j = 0) (hcp : c p = 1) (haAux6 : ∀ i, a i % 2 = 0)
    (hCLeHalf : ∀ i, i ≠ p → c i % 2 = 0) :
    ∃ h : symplecticGroup (Fin g) ℤ, h ∈ levelTwoGenSubgroup g ∧ FixesOutside F h ∧
      h.1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 ∧
      h.1 *ᵥ Sum.elim a c = Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) := by
  set e : Fin g → ℤ := Pi.single p 1 with he
  set S : Matrix (Fin g) (Fin g) ℤ := single p p (a ⬝ᵥ c) - (vecMulVec a e + vecMulVec e a)
    with hS4
  have hS : Sᵀ = S := by
    rw [hS4, transpose_sub, transpose_add, transpose_vecMulVec, transpose_vecMulVec,
      transpose_single, add_comm (vecMulVec e a)]
  set b : Fin g → ℤ := fun i => a i / 2 with hbDef
  have hab : a = 2 • b := funext fun i => by
    simp only [Pi.smul_apply, hbDef, nsmul_eq_mul, Nat.cast_ofNat]
    have := haAux6 i
    omega
  set S' : Matrix (Fin g) (Fin g) ℤ := single p p (b ⬝ᵥ c) - (vecMulVec b e + vecMulVec e b)
    with hSumPrimeDef
  have hS' : S'ᵀ = S' := by
    rw [hSumPrimeDef, transpose_sub, transpose_add, transpose_vecMulVec, transpose_vecMulVec,
      transpose_single, add_comm (vecMulVec e b)]
  have hS2 : S = 2 • S' := by
    rw [hS4, hSumPrimeDef, hab, smul_dotProduct]
    ext x y
    simp [vecMulVec_apply, single_apply]
    split_ifs <;> ring
  set d : Fin g → ℤ := c - e with hdDef2
  have hd : d p = 0 := by simp [hdDef2, he, hcp]
  have hOuterMulSelfZero : vecMulVec e d * vecMulVec e d = 0 := by
    ext x y
    simp only [mul_apply, vecMulVec_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single p (fun z _ hz => by simp [he, hz]) (by simp)]
    simp [hd]
  have hUV : (1 + vecMulVec e d) * (1 - vecMulVec e d) = 1 := by
    rw [add_mul, one_mul, mul_sub, mul_one, hOuterMulSelfZero]; abel
  have hU : IsCongruentToIdentity 2 (1 + vecMulVec e d) := congruentTwo_iff.2 fun x y => by
    simp only [add_sub_cancel_left, vecMulVec_apply]
    apply Dvd.dvd.mul_left
    by_cases hy : y = p
    · subst hy; simp [hd]
    · have := hCLeHalf y hy
      simp [hdDef2, he, hy]
      omega
  have hSc : a + S *ᵥ c = 0 := by
    funext x
    simp [hS4, sub_mulVec, add_mulVec, vecMulVec_mulVec, single_mulVec, he, hcp,
      Pi.single_apply, Function.update_apply]
  refine ⟨symplecticBlockDiag _ _ hUV * upperShear S hS,
    mul_mem (symplectic_block_diag_mem_level_two _ _ _ hU) (upper_shear_mem_level_two_of_even _ S' _ hS' hS2), ?_, ?_, ?_⟩
  · intro j hj
    have hPNeJ : p ≠ j := fun h => hj (h ▸ hp)
    have hdj : d j = 0 := by simp [hdDef2, he, (hs j hj).2, Ne.symm hPNeJ]
    have hMulSingleZero : S *ᵥ Pi.single j 1 = 0 := by
      funext x
      simp [hS4, he, hPNeJ, Ne.symm hPNeJ, (hs j hj).1, Pi.single_apply, vecMulVec_apply]
    constructor
    · rw [MulMemClass.coe_mul, ← mulVec_mulVec, upper_shear_mul_vec, symplectic_block_diag_mul_vec]
      congr 1 <;> funext x <;>
        simp [he, hdj, Pi.single_apply, vecMulVec_apply, one_apply]
    · rw [MulMemClass.coe_mul, ← mulVec_mulVec, upper_shear_mul_vec, hMulSingleZero,
        symplectic_block_diag_mul_vec]
      congr 1 <;> funext x <;>
        simp [he, Ne.symm hPNeJ, Pi.single_apply, vecMulVec_apply, one_apply]
  · rw [MulMemClass.coe_mul, ← mulVec_mulVec, upper_shear_mul_vec, symplectic_block_diag_mul_vec]
    congr 1 <;> funext x <;>
      simp [he, hd, Pi.single_apply, vecMulVec_apply, one_apply]
  · rw [MulMemClass.coe_mul, ← mulVec_mulVec, upper_shear_mul_vec, hSc, symplectic_block_diag_mul_vec]
    congr 1 <;> funext x <;>
      simp [sub_mulVec, vecMulVec_mulVec, he, hdDef2, hcp, Pi.single_apply]

private lemma IsCongruentToIdentity.entry_sub_identity_mod_two_eq_zero {ι : Type} [DecidableEq ι] {M : Matrix ι ι ℤ}
    (hM : IsCongruentToIdentity 2 M) (x y : ι) : (M x y - if x = y then 1 else 0) % 2 = 0 := by
  have := congruentTwo_iff.1 hM x y
  simp only [Matrix.sub_apply, one_apply] at this
  omega

private lemma exists_mul_fixes_basis_pair (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F)
    (γ : symplecticGroup (Fin g) ℤ) (hγ : FixesOutside F γ) (hCongTwo : IsCongruentToIdentity 2 γ.1) :
    ∃ h : symplecticGroup (Fin g) ℤ, h ∈ levelTwoGenSubgroup g ∧ FixesOutside F h ∧
      (h * γ).1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 ∧
      (h * γ).1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) =
        Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) := by
  set v := γ.1 *ᵥ Sum.elim (Pi.single p 1) 0 with hWitness
  have hVZeroOffF : ∀ j ∉ F, (v ∘ Sum.inl) j = 0 ∧ (v ∘ Sum.inr) j = 0 := by
    intro j hj
    have hpj : p ≠ j := fun h => hj (h ▸ hp)
    simp only [Function.comp_apply, hWitness, mul_vec_inl_basis_apply,
      inr_row_eq_J_of_fixes_inl γ j (hγ j hj).1, inl_row_eq_neg_J_of_fixes_inr γ j (hγ j hj).2]
    simp [J, one_apply, hpj]
  have hprim : IsPrimitive4 (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr)) := by
    rw [Sum.elim_comp_inl_inr, hWitness]
    refine IsPrimitive4.symplectic_mul_vec (fun d hd => isUnit_of_dvd_one ?_) γ
    simpa using hd (Sum.inl p)
  have hadm : SupportedPrimitiveOddAt F p (v ∘ Sum.inl) (v ∘ Sum.inr) := by
    refine ⟨hVZeroOffF, hprim, ?_, fun i hi => ?_, fun i => ?_⟩
    · have h0 := hCongTwo.entry_sub_identity_mod_two_eq_zero (Sum.inl p) (Sum.inl p)
      simp only [↓reduceIte] at h0
      simp only [Function.comp_apply, hWitness, mul_vec_inl_basis_apply]
      omega
    · have h0 := hCongTwo.entry_sub_identity_mod_two_eq_zero (Sum.inl i) (Sum.inl p)
      simp only [Sum.inl.injEq, hi, ↓reduceIte] at h0
      simp only [Function.comp_apply, hWitness, mul_vec_inl_basis_apply]
      omega
    · have h0 := hCongTwo.entry_sub_identity_mod_two_eq_zero (Sum.inr i) (Sum.inl p)
      simp only [reduceCtorEq, ↓reduceIte] at h0
      simp only [Function.comp_apply, hWitness, mul_vec_inl_basis_apply]
      omega
  obtain ⟨h₁, hh₁, hF₁, hv₁⟩ := reachable_of_primitive_odd F p hp _ _ _ _ _ _ rfl rfl rfl rfl hadm
  rw [Sum.elim_comp_inl_inr] at hv₁
  set δ := h₁ * γ with hδ
  have hδ₁ : δ.1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 := by
    rw [hδ, MulMemClass.coe_mul, ← mulVec_mulVec, ← hWitness, hv₁]
  have hDeltaSupport : FixesOutside F δ := hF₁.mul hγ
  have hδ2 : IsCongruentToIdentity 2 δ.1 := by
    rw [hδ, MulMemClass.coe_mul]
    exact congruentTwo_mul (congruentTwo_of_mem_genSubgroup hh₁) hCongTwo
  set w := δ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) with hw
  have hWZeroOffF : ∀ j ∉ F, (w ∘ Sum.inl) j = 0 ∧ (w ∘ Sum.inr) j = 0 := by
    intro j hj
    have hpj : p ≠ j := fun h => hj (h ▸ hp)
    simp only [Function.comp_apply, hw, mul_vec_inr_basis_apply,
      inr_row_eq_J_of_fixes_inl δ j (hDeltaSupport j hj).1, inl_row_eq_neg_J_of_fixes_inr δ j (hDeltaSupport j hj).2]
    simp [J, one_apply, hpj]
  have hwp : (w ∘ Sum.inr) p = 1 := by
    simp only [Function.comp_apply, hw, mul_vec_inr_basis_apply, inr_row_eq_J_of_fixes_inl δ p hδ₁]
    simp [J]
  have hwa : ∀ i, (w ∘ Sum.inl) i % 2 = 0 := fun i => by
    have h0 := hδ2.entry_sub_identity_mod_two_eq_zero (Sum.inl i) (Sum.inr p)
    simp only [reduceCtorEq, ↓reduceIte] at h0
    simp only [Function.comp_apply, hw, mul_vec_inr_basis_apply]
    omega
  have hwc : ∀ i, i ≠ p → (w ∘ Sum.inr) i % 2 = 0 := fun i hi => by
    have h0 := hδ2.entry_sub_identity_mod_two_eq_zero (Sum.inr i) (Sum.inr p)
    simp only [Sum.inr.injEq, hi, ↓reduceIte] at h0
    simp only [Function.comp_apply, hw, mul_vec_inr_basis_apply]
    omega
  obtain ⟨h₂, hh₂, hF₂, he₂, hf₂⟩ := exists_map_to_dual_basis_vector F p hp _ _ hWZeroOffF hwp hwa hwc
  rw [Sum.elim_comp_inl_inr] at hf₂
  refine ⟨h₂ * h₁, mul_mem hh₂ hh₁, hF₂.mul hF₁, ?_, ?_⟩
  · rw [mul_assoc, MulMemClass.coe_mul, ← mulVec_mulVec, ← hδ, hδ₁, he₂]
  · rw [mul_assoc, MulMemClass.coe_mul, ← mulVec_mulVec, ← hδ, ← hw, hf₂]

private lemma mem_closure_of_fixes_pairs_outside2 (F : Finset (Fin g)) :
    ∀ γ : symplecticGroup (Fin g) ℤ, FixesOutside F γ → IsCongruentToIdentity 2 γ.1 →
      γ ∈ levelTwoGenSubgroup g := by
  induction F using Finset.induction_on with
  | empty =>
    intro γ hγ _
    have hGammaEqOne : γ = 1 := by
      apply Subtype.ext
      ext x y
      rw [OneMemClass.coe_one]
      cases y with
      | inl j =>
        have := congrFun (hγ j (Finset.notMem_empty j)).1 x
        rw [mul_vec_inl_basis_apply, sum_elim_single_zero_eq_single_inl] at this
        rw [this]; simp [one_apply, Pi.single_apply]
      | inr j =>
        have := congrFun (hγ j (Finset.notMem_empty j)).2 x
        rw [mul_vec_inr_basis_apply, sum_elim_zero_single_eq_single_inr] at this
        rw [this]; simp [one_apply, Pi.single_apply]
    rw [hGammaEqOne]; exact one_mem _
  | insert p F hp ih =>
    intro γ hγ hCongTwo
    obtain ⟨h, hh, hHFixes, h₁, h₂⟩ :=
      exists_mul_fixes_basis_pair _ p (Finset.mem_insert_self p F) γ hγ hCongTwo
    have hF : FixesOutside F (h * γ) := by
      intro j hj
      by_cases hPNeJ : j = p
      · subst hPNeJ; exact ⟨h₁, h₂⟩
      · exact (hHFixes.mul hγ) j (by simp [hPNeJ, hj])
    have hc : IsCongruentToIdentity 2 (h * γ).1 := by
      rw [MulMemClass.coe_mul]
      exact congruentTwo_mul (congruentTwo_of_mem_genSubgroup hh) hCongTwo
    have hγ' : γ = h⁻¹ * (h * γ) := by group
    rw [hγ']
    exact mul_mem (inv_mem hh) (ih _ hF hc)

theorem level_two_symplectic_generation : levelTwoGeneratedByElementary := by
  intro g γ hγ h2
  exact mem_closure_generators_of_mem (γ := ⟨γ, hγ⟩)
    (mem_closure_of_fixes_pairs_outside2 Finset.univ ⟨γ, hγ⟩
      (fun j hj => absurd (Finset.mem_univ j) hj) h2)

end ArithmeticCore.AbelianHeights2
