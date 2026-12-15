/- Reading edition
Extends a linearly independent family by vectors from a prescribed set up to the span
rank, expresses inverse-matrix coordinates by Cramer's rule, and selects a basis giving
subfield-valued coordinates.
-/

import Mathlib
import P.MixedShimura.U.UltraproductDerivationStatements
set_option autoImplicit false

namespace MixedShimura2.growthMultiplier
open Matrix Module Submodule

section
variable {F : Type} [Field F]

theorem exists_independent_extension {ι : Type} {ρ : ℕ} (v : ι → Fin ρ → F) (S : Set ι) (m : ℕ) (P : Fin m → ι)
    (hP : LinearIndependent F (v ∘ P)) :
    ∀ k : ℕ, m + k ≤ finrank F (span F (Set.range (v ∘ P) ∪ v '' S)) →
      ∃ I : Fin (m + k) → ι, LinearIndependent F (v ∘ I) ∧ (∀ j : Fin m, I (Fin.castAdd k j) = P j) ∧
        ∀ j : Fin (m + k), m ≤ (j : ℕ) → I j ∈ S := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨P, hP, fun j => rfl, fun j hj => absurd j.2 (by omega)⟩
  | succ k ih =>
    intro hk
    obtain ⟨I, hI, hIP, hIS⟩ := ih (by omega)
    have hex : ∃ i ∈ S, v i ∉ span F (Set.range (v ∘ I)) := by
      by_contra hno
      push_neg at hno
      have hle : span F (Set.range (v ∘ P) ∪ v '' S) ≤ span F (Set.range (v ∘ I)) := by
        rw [Submodule.span_le]
        rintro _ (⟨j, rfl⟩ | ⟨i, hi, rfl⟩)
        · exact subset_span ⟨Fin.castAdd k j, by simp [hIP]⟩
        · exact hno i hi
      have h1 := Submodule.finrank_mono hle
      rw [finrank_span_eq_card hI, Fintype.card_fin] at h1
      omega
    obtain ⟨i, hiS, hi⟩ := hex
    refine ⟨Fin.snoc I i, ?_, ?_, ?_⟩
    · rw [Fin.comp_snoc]
      exact linearIndependent_fin_snoc.mpr ⟨hI, hi⟩
    · intro j
      have : (Fin.castAdd (k + 1) j : Fin (m + k + 1)) = Fin.castSucc (Fin.castAdd k j) := Fin.ext rfl
      rw [this, Fin.snoc_castSucc, hIP]
    · show ∀ j : Fin (m + k + 1), m ≤ (j : ℕ) → Fin.snoc (α := fun _ => ι) I i j ∈ S
      intro j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro _
        simp only [Fin.snoc_last]
        exact hiS
      · intro hj'
        simp only [Fin.snoc_castSucc]
        exact hIS j' (by simpa using hj')

theorem vecMul_inv_cramer {ρ : ℕ} (M : Matrix (Fin ρ) (Fin ρ) F) (hM : M.det ≠ 0) (w : Fin ρ → F) (j : Fin ρ) :
    (w ᵥ* M⁻¹) j = (M.updateRow j w).det / M.det := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have hw : w = ∑ i, (w ᵥ* M⁻¹) i • M i := by
    rw [← vecMul_eq_sum, vecMul_vecMul, nonsing_inv_mul _ hu, vecMul_one]
  have h := det_updateRow_sum M j (w ᵥ* M⁻¹)
  rw [← hw] at h
  rw [h, smul_eq_mul, mul_div_assoc, div_self hM, mul_one]

end

theorem rational_inverse_proof : MixedShimura2.Special2.DeterminantRatioDichotomy := by
  intro F _ k₀ ρ a α β _ _ Ω l hOmegaRank2 hCombinedRank2 hρ hRowCondition
  classical
  have hOmegaSpanFinrank : finrank F (span F (Set.range Ω)) = a := by
    have h := rank_eq_finrank_span_row (Matrix.of Ω)
    rw [hOmegaRank2] at h
    exact h.symm
  have hCombinedSpanFinrank : finrank F (span F (Set.range (Sum.elim Ω l))) = ρ := by
    have h := rank_eq_finrank_span_row (Matrix.of (Sum.elim Ω l))
    rw [hCombinedRank2] at h
    exact h.symm
  have hALeRho : a ≤ ρ := by
    rw [← hOmegaRank2]
    exact (Matrix.rank_le_card_width (Matrix.of Ω)).trans_eq (Fintype.card_fin ρ)
  obtain ⟨I₁, hI₁, -, hLeftSpan⟩ := exists_independent_extension (Sum.elim Ω l) (Set.range Sum.inl) 0
    (Fin.elim0 : Fin 0 → α ⊕ β) linearIndependent_empty_type a (by
      have h : Set.range (Sum.elim Ω l ∘ (Fin.elim0 : Fin 0 → α ⊕ β)) ∪ Sum.elim Ω l '' Set.range Sum.inl
          = Set.range Ω := by
        rw [Set.range_eq_empty, Set.empty_union, ← Set.range_comp, Sum.elim_comp_inl]
      rw [h, hOmegaSpanFinrank]
      omega)
  have hSelectedSpanEq : span F (Set.range (Sum.elim Ω l ∘ I₁)) = span F (Set.range Ω) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      obtain ⟨b, hb⟩ := hLeftSpan j (Nat.zero_le _)
      exact subset_span ⟨b, by simp [← hb]⟩
    · rw [finrank_span_eq_card hI₁, Fintype.card_fin, hOmegaSpanFinrank]
      omega
  obtain ⟨I₂, hI₂, hRightExtension, hExtendedSpan⟩ := exists_independent_extension (Sum.elim Ω l) (Set.range Sum.inr) (0 + a) I₁ hI₁ (ρ - a) (by
      have hle : span F (Set.range (Sum.elim Ω l)) ≤
          span F (Set.range (Sum.elim Ω l ∘ I₁) ∪ Sum.elim Ω l '' Set.range Sum.inr) := by
        rw [Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        cases x with
        | inl b =>
          have hb : Ω b ∈ span F (Set.range (Sum.elim Ω l ∘ I₁)) := by
            rw [hSelectedSpanEq]
            exact subset_span ⟨b, rfl⟩
          exact span_mono Set.subset_union_left hb
        | inr b => exact subset_span (Or.inr ⟨Sum.inr b, ⟨b, rfl⟩, rfl⟩)
      have h := Submodule.finrank_mono hle
      rw [hCombinedSpanFinrank] at h
      omega)
  have hc : ρ = 0 + a + (ρ - a) := by omega
  obtain ⟨I, hI⟩ : ∃ I : Fin ρ → α ⊕ β, ∀ j, I j = I₂ (Fin.cast hc j) := ⟨fun j => I₂ (Fin.cast hc j), fun _ => rfl⟩
  have hcc : ∀ x : Fin (0 + a + (ρ - a)), Fin.cast hc (Fin.cast hc.symm x) = x := fun x => Fin.ext rfl
  have hpat : ∀ j : Fin ρ, ((I j).isLeft = true ↔ (j : ℕ) < a) := by
    intro j
    by_cases hj : (j : ℕ) < a
    · have h : Fin.cast hc j = Fin.castAdd (ρ - a) (⟨j, by omega⟩ : Fin (0 + a)) := Fin.ext rfl
      obtain ⟨b, hb⟩ := hLeftSpan ⟨j, by omega⟩ (Nat.zero_le _)
      rw [hI, h, hRightExtension, ← hb]
      simp [hj]
    · obtain ⟨b, hb⟩ := hExtendedSpan (Fin.cast hc j) (by simp; omega)
      rw [hI, ← hb]
      simp [hj]
  obtain ⟨M, hMDef⟩ : ∃ M : Matrix (Fin ρ) (Fin ρ) F, M = Matrix.of fun j => Sum.elim Ω l (I j) := ⟨_, rfl⟩
  have hMRow : ∀ j, M j = Sum.elim Ω l (I j) := by
    intro j
    rw [hMDef]
    rfl
  have hDetNeZero : M.det ≠ 0 := by
    have hind : LinearIndependent F (fun j => M j) := by
      have h : (fun j => M j) = (Sum.elim Ω l ∘ I₂) ∘ Fin.cast hc := by
        funext j
        simp [hMRow, hI]
      rw [h]
      exact hI₂.comp _ (fun x y hxy => by simpa using hxy)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit).mp hind)).ne_zero
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hDetNeZero
  rcases Nat.lt_or_ge a ρ with hlt | hControl4
  · left
    let a₀ : Fin ρ := ⟨a, hlt⟩
    have hInvMulVecSingle : M *ᵥ (M⁻¹ *ᵥ Pi.single a₀ 1) = Pi.single a₀ 1 := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    refine ⟨M⁻¹ *ᵥ Pi.single a₀ 1, ?_, ?_, ?_⟩
    · intro h0
      rw [h0, mulVec_zero] at hInvMulVecSingle
      have h := congrFun hInvMulVecSingle a₀
      simp at h
    · intro b
      have hmem : Ω b ∈ span F (Set.range (Sum.elim Ω l ∘ I₁)) := by
        rw [hSelectedSpanEq]
        exact subset_span ⟨b, rfl⟩
      refine Submodule.span_induction (p := fun w _ => w ⬝ᵥ (M⁻¹ *ᵥ Pi.single a₀ 1) = 0) ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨j, rfl⟩
        have hj : (Sum.elim Ω l ∘ I₁) j = M (Fin.cast hc.symm (Fin.castAdd (ρ - a) j)) := by
          rw [hMRow, hI, hcc, hRightExtension]
          rfl
        rw [hj]
        show (M *ᵥ (M⁻¹ *ᵥ Pi.single a₀ 1)) (Fin.cast hc.symm (Fin.castAdd (ρ - a) j)) = 0
        rw [hInvMulVecSingle]
        apply Pi.single_eq_of_ne
        intro h
        have h' := congrArg Fin.val h
        simp [a₀] at h'
        have := j.2
        omega
      · simp
      · intro x y _ _ hx hy
        rw [add_dotProduct, hx, hy, add_zero]
      · intro c x _ hx
        rw [smul_dotProduct, hx, smul_zero]
    · intro b
      rw [dotProduct_mulVec, dotProduct_single, mul_one, vecMul_inv_cramer M hDetNeZero]
      have hUpdateRow2 : M.updateRow a₀ (l b) = Matrix.of fun j => Sum.elim Ω l (Function.update I a₀ (Sum.inr b) j) := by
        ext j c
        by_cases h : j = a₀
        · subst h
          simp
        · simp [Matrix.updateRow_apply, Function.update_apply, h, hMRow]
      rw [hUpdateRow2, hMDef]
      apply hRowCondition
      intro j
      refine ⟨?_, hpat j⟩
      by_cases h : j = a₀
      · subst h
        simp [a₀]
      · rw [Function.update_of_ne h]
        exact hpat j
  · right
    have hL : ∀ j, ∃ b, I j = Sum.inl b := by
      intro j
      have h := (hpat j).mpr (by omega)
      rcases hIj : I j with b | b
      · exact ⟨b, rfl⟩
      · rw [hIj] at h
        simp at h
    choose I' hI' using hL
    have hM' : Matrix.of (fun j => Ω (I' j)) = M := by
      ext j c
      rw [hMRow, hI']
      rfl
    refine ⟨M⁻¹, I', ?_, ?_⟩
    · rw [hM']
      exact mul_nonsing_inv _ hu
    · intro b j
      show (Ω b ᵥ* M⁻¹) j ∈ k₀
      rw [vecMul_inv_cramer M hDetNeZero]
      have hUpdateRow2 : M.updateRow j (Ω b) = Matrix.of fun j' => Sum.elim Ω l (Function.update I j (Sum.inl b) j') := by
        ext j' c
        by_cases h : j' = j
        · subst h
          simp
        · simp [Matrix.updateRow_apply, Function.update_apply, h, hMRow]
      rw [hUpdateRow2, hMDef]
      apply hRowCondition
      intro j'
      refine ⟨?_, hpat j'⟩
      have : (j' : ℕ) < a := by have := j'.2; omega
      simp only [this, iff_true]
      by_cases h : j' = j
      · subst h
        simp
      · rw [Function.update_of_ne h]
        exact (hpat j').mpr this

end MixedShimura2.growthMultiplier
