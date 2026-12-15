/- Reading edition
Defines signed unipotent families compatible with an integer grading, derives upper and
lower instances from graded SL2 data, and proves additivity of units, diagonal identities,
binomial products and stability of coefficient spans.
-/

module
public import P.PrimeCoordinates.G.GradedSL2ModelData
public import P.PrimeCoordinates.S.StabilizersAndGradedLeadingSpaces

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open SubmoduleModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem coeff_eq_zero_of_sum_smul_eq_zero [Infinite K] {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ} {c : ℕ → V}
    (h : ∀ α : K, ∑ l ∈ Finset.range n, α ^ l • c l = 0) {l : ℕ} (hl : l < n) : c l = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff K (c l)).1 fun φ => ?_
  have hp : ∑ k ∈ Finset.range n, Polynomial.C (φ (c k)) * Polynomial.X ^ k = 0 := Polynomial.funext fun α => by
    have := congrArg φ (h α)
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at this
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_zero]
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have := congrArg (Polynomial.coeff · l) hp
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hl] using this

structure SignedGradedFamily (G : IntegerGrading M) (ε : ℤ) (U : ℕ → M.toSubmoduleModel.endomorphismAlgebra) (u : K → M.toSubmoduleModel.endomorphismAlgebra) : Prop where
  sign : ε = 1 ∨ ε = -1
  zero : U 0 = 1
  deg : ∀ i (l : ℕ), G.π i * U l = U l * G.π (i + ε * l)
  matrixBlock : ∀ α i (l : ℕ), G.π i * u α * G.π (i + ε * l) = α ^ l • (U l * G.π (i + ε * l))
  off : ∀ α i j, ε * (j - i) < 0 → G.π i * u α * G.π j = 0
  add : ∀ α β, u (α + β) = u α * u β

theorem GradedSL2Data.upper_signed_family (S : GradedSL2Data M) : SignedGradedFamily S.toIntegerGrading 1 S.U S.u where
  sign := .inl rfl
  zero := S.U_zero
  deg i l := by simpa using S.proj_mul_U2 i l
  matrixBlock α i l := by simpa using S.proj_u_proj_add α i l
  off α i j hij := S.u_block_zero_of_gt α i j (by omega)
  add := S.u_add

theorem GradedSL2Data.lower_signed_family (S : GradedSL2Data M) : SignedGradedFamily S.toIntegerGrading (-1) S.V S.v where
  sign := .inr rfl
  zero := S.vertical_zero
  deg i l := by
    rw [neg_one_mul, ← sub_eq_add_neg]
    simpa using S.proj_shift_mul_V (i - l) l
  matrixBlock α i l := by
    rw [neg_one_mul, ← sub_eq_add_neg]
    simpa using S.proj_add_v_proj α (i - l) l
  off α i j hij := S.v_block_zero_of_lt α i j (by omega)
  add := S.v_add

namespace SignedGradedFamily
variable {G : IntegerGrading M} {ε : ℤ} {U : ℕ → M.toSubmoduleModel.endomorphismAlgebra} {u : K → M.toSubmoduleModel.endomorphismAlgebra} (h : SignedGradedFamily G ε U u)
include h

theorem cases (i j : ℤ) : ε * (j - i) < 0 ∨ ∃ l : ℕ, j = i + ε * l := by
  rcases h.sign with rfl | rfl
  · exact if hj : j < i then .inl (by omega) else .inr ⟨(j - i).toNat, by omega⟩
  · exact if hj : i < j then .inl (by omega) else .inr ⟨(i - j).toNat, by omega⟩

private theorem sign_mul_self2 : ε * ε = 1 := by rcases h.sign with rfl | rfl <;> rfl

private theorem ne_add_sign_mul_of_pos (i : ℤ) {l : ℕ} (hl : 0 < l) : i ≠ i + ε * l := by rcases h.sign with rfl | rfl <;> omega

theorem diagonal2 (α : K) (i : ℤ) : G.π i * u α * G.π i = G.π i := by simpa [h.zero, G.idem] using h.matrixBlock α i 0

theorem eval_zero_eq_one : u 0 = 1 := G.ext_blocks fun a b => by
  rw [mul_one, G.proj_mul_proj]
  rcases h.cases a b with hab | ⟨l, rfl⟩
  · rw [h.off 0 a b hab, ite_eq_right]
    rintro rfl
    simp at hab
  · rcases l.eq_zero_or_pos with rfl | hl
    · simpa [h.zero, G.idem] using h.matrixBlock 0 a 0
    · rw [h.matrixBlock, zero_pow hl.ne', zero_smul, ite_eq_right (h.ne_add_sign_mul_of_pos a hl)]

def scaleParameter (α : K) : M.toSubmoduleModel.endomorphismAlgebraˣ where
  val := u α
  inv := u (-α)
  val_inv := by rw [← h.add, add_neg_cancel, h.eval_zero_eq_one]
  inv_val := by rw [← h.add, neg_add_cancel, h.eval_zero_eq_one]

theorem scale_parameter_add (α β : K) : h.scaleParameter (α + β) = h.scaleParameter α * h.scaleParameter β := Units.ext (h.add α β)

theorem scale_parameter_zero : h.scaleParameter 0 = 1 := Units.ext h.eval_zero_eq_one

theorem scale_parameter_neg (α : K) : h.scaleParameter (-α) = (h.scaleParameter α)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← h.scale_parameter_add, neg_add_cancel, h.scale_parameter_zero])

theorem diagonal_mul_scaled_eval {τ : ℤ → K} {t : K} (hτ : ∀ i (l : ℕ), τ (i + ε * l) = τ i * t ^ l) (α : K) :
    G.subst_computed_inputs τ * u (α * t) = u α * G.subst_computed_inputs τ := G.ext_blocks fun a b => by
  rw [G.block_diagonal_mul, G.block_mul_diagonal]
  rcases h.cases a b with hab | ⟨l, rfl⟩
  · simp [h.off _ a b hab]
  · rw [h.matrixBlock, h.matrixBlock, hτ, smul_smul, smul_smul]
    congr 1
    ring

theorem diagonal_equalizer_stable {T : M.Sub Unit} (hπ : ∀ i, Stab (G.π i) T) (hU : ∀ l, Stab (U l) T) (α : K) : Stab (u α) T :=
  G.stab_of_stab_blocks fun i j => by
    rcases h.cases i j with hij | ⟨l, rfl⟩
    · rw [h.off α i j hij]
      exact Stab.topPath T
    · rw [h.matrixBlock]
      exact ((hU l).mul (hπ _)).smul _

theorem block_mul2 (α β : K) (i : ℤ) (n : ℕ) : G.π i * (u α * u β) * G.π (i + ε * n) =
    ∑ l ∈ Finset.range (n + 1), (α ^ l * β ^ (n - l)) • (U l * U (n - l) * G.π (i + ε * n)) := by
  have inj : Set.InjOn (fun l : ℕ => i + ε * l) (Finset.range (n + 1)) := fun a _ b _ e => by
    have := congrArg (ε * ·) (add_left_cancel e)
    simp only [← mul_assoc, h.sign_mul_self2, one_mul] at this
    exact_mod_cast this
  have side : ∀ m ∉ (Finset.range (n + 1)).image (fun l : ℕ => i + ε * l),
      G.π i * u α * G.π m = 0 ∨ G.π m * (u β * G.π (i + ε * n)) = 0 := fun m hm => by
    rcases h.cases i m with hm' | ⟨l, rfl⟩
    · exact .inl (h.off α i _ hm')
    · have hl : n < l := by
        by_contra hl
        exact hm (Finset.mem_image.2 ⟨l, Finset.mem_range.2 (by omega), rfl⟩)
      have e : ε * (i + ε * n - (i + ε * l)) = (n : ℤ) - l := by
        linear_combination (↑n - ↑l : ℤ) * h.sign_mul_self2
      exact .inr (by rw [← mul_assoc]; exact h.off β _ _ (by rw [e]; omega))
  rw [← mul_assoc, mul_assoc _ (u β), G.mul_eq_sum_proj_mul _ side, Finset.sum_image inj]
  refine Finset.sum_congr rfl fun l hl => ?_
  have e : i + ε * n = i + ε * l + ε * ↑(n - l) := by
    rw [Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))]
    ring
  have h2 := h.matrixBlock β (i + ε * l) (n - l)
  rw [← e] at h2
  calc G.π i * u α * G.π (i + ε * l) * (u β * G.π (i + ε * n))
      = (G.π i * u α * G.π (i + ε * l)) * (G.π (i + ε * l) * u β * G.π (i + ε * n)) := by
        conv_lhs => rw [← G.idem (i + ε * l)]
        simp only [mul_assoc]
    _ = _ := by
      rw [h.matrixBlock, h2, smul_mul_smul_comm, mul_assoc (U l), ← mul_assoc (G.π _), h.deg, ← e,
        mul_assoc (U _), G.idem]
      simp only [mul_assoc]

theorem mul [Infinite K] (l m : ℕ) : U l * U m = ((l + m).choose m : K) • U (l + m) := G.ext_mul_proj fun b => by
  obtain ⟨i, rfl⟩ : ∃ i, b = i + ε * ↑(l + m) := ⟨b - ε * ↑(l + m), by ring⟩
  have hsum : ∀ α : K, ∑ k ∈ Finset.range (l + m + 1),
      α ^ k • (U k * U (l + m - k) * G.π (i + ε * ↑(l + m)) -
      ((l + m).choose k : K) • (U (l + m) * G.π (i + ε * ↑(l + m)))) = 0 := fun α => by
    have e1 := h.block_mul2 α 1 i (l + m)
    rw [← h.add, h.matrixBlock, add_pow] at e1
    simp only [one_pow, mul_one, Finset.sum_smul, smul_sub, Finset.sum_sub_distrib, smul_smul] at e1 ⊢
    rw [← e1, sub_self]
  have := coeff_eq_zero_of_sum_smul_eq_zero hsum (l := l) (by omega)
  rw [Nat.add_sub_cancel_left, Nat.choose_symm_add, sub_eq_zero] at this
  rw [this, smul_mul_assoc]

theorem proj_span_eval_one_eq_coeff_span (s : Set ℤ) :
    ⨆ i, ((G.leadingCoefficientSpace s).mapEnd (u 1)).mapEnd (G.π i) = ⨆ l ∈ s, ⨆ m, endoRange (U m * G.π l) := by
  simp only [G.endo_map_graded_span, FiniteRankModel.endoMap_iSup, ← endoRange_mul, ← mul_assoc]
  refine le_antisymm (iSup_le fun i => iSup₂_le fun l hl => ?_)
    (iSup₂_le fun l hl => iSup_le fun k => ?_)
  · rcases h.cases i l with hOff | ⟨k, rfl⟩
    · rw [h.off 1 i _ hOff, endo_range_zero]
      exact bot_le
    · rw [h.matrixBlock, one_pow, one_smul]
      exact le_iSup₂_of_le _ hl (le_iSup_of_le k le_rfl)
  · have := h.matrixBlock 1 (l - ε * k) k
    rw [sub_add_cancel, one_pow, one_smul] at this
    exact le_iSup_of_le (l - ε * k) (le_iSup₂_of_le l hl (congrArg endoRange this).ge)

theorem coeff_span_stable [Infinite K] (s : Set ℤ) :
    (∀ i, Stab (G.π i) (⨆ l ∈ s, ⨆ m, endoRange (U m * G.π l))) ∧ ∀ k, Stab (U k) (⨆ l ∈ s, ⨆ m, endoRange (U m * G.π l)) := by
  simp only [Stab, FiniteRankModel.endoMap_iSup, ← endoRange_mul]
  refine ⟨fun i => iSup₂_le fun l hl => iSup_le fun m => ?_,
    fun k => iSup₂_le fun l hl => iSup_le fun m => ?_⟩
  · rw [← mul_assoc, h.deg, mul_assoc, G.proj_mul_proj]
    split_ifs with e
    · rw [e]
      exact le_iSup₂_of_le l hl (le_iSup_of_le m le_rfl)
    · rw [mul_zero, endo_range_zero]
      exact bot_le
  · rw [← mul_assoc, h.mul, smul_mul_assoc]
    exact (endo_range_smul_le _ _).trans (le_iSup₂_of_le l hl (le_iSup_of_le (k + m) le_rfl))
end SignedGradedFamily
end AuxiliaryTheory.PrimeCoordinates
