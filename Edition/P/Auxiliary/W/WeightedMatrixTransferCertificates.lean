/- Reading edition
Defines TransferCertificate from bounded injective integer matrices and proves
scaling invariance, additivity, matrix-image, cut, and nsmul rules for transfers.
-/

module

public import P.Auxiliary.G.GeneratedSubmoduleClassMonoid
public import P.Auxiliary.I.IteratedSubmoduleEntropyInequality

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.GeneratedSubmoduleCone
open ArithmeticModel

variable {A : ArithmeticModel} {ι κ μ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

theorem row_log_cost_smul {q : ℤ} (hq : q ≠ 0) (g : Matrix κ ι ℤ) : logRowSupport (q • g) = logRowSupport g := by
  simp [logRowSupport, hq]

theorem row_log_cost_reindex_rows (g : Matrix κ ι ℤ) (f : κ' ≃ κ) : logRowSupport (g.submatrix f id) = logRowSupport g :=
  Fintype.sum_equiv f _ _ fun _ => rfl

theorem row_log_cost_from_rows (g : Matrix κ ι ℤ) (g' : Matrix κ' ι ℤ) :
    logRowSupport (Matrix.fromRows g g') = logRowSupport g + logRowSupport g' := by
  simp only [logRowSupport, Fintype.sum_sum_type]; rfl

theorem row_log_cost_block_diagonal (g : Matrix κ ι ℤ) (g' : Matrix κ' ι' ℤ) :
    logRowSupport (Matrix.fromBlocks g 0 0 g') = logRowSupport g + logRowSupport g' := by
  simp [logRowSupport, Finset.card_filter, Fintype.sum_sum_type]
  congr!

theorem row_log_cost_one [DecidableEq ι] : logRowSupport (1 : Matrix ι ι ℤ) = Fintype.card ι * Real.log 2 := by
  have h (k : ι) : (Finset.univ.filter fun i => (1 : Matrix ι ι ℤ) k i ≠ 0) = {k} := by
    ext i; simp [Matrix.one_apply, eq_comm]
  simp only [logRowSupport, h, Finset.card_singleton, Nat.cast_one, one_add_one_eq_two]
  simp

theorem injective_mulVec_one [DecidableEq ι] : Function.Injective (1 : Matrix ι ι ℤ).mulVec :=
  fun x y e => by simpa using e

structure TransferCertificate (A : ArithmeticModel) : Type 1 where
  {ι : Type}
  {κ₁ : Type}
  {κ₂ : Type}
  [fin : Fintype ι]
  [finLeft : Fintype κ₁]
  [finRight : Fintype κ₂]
  S : A.M.Sub ι
  word : A.Generated S
  g : Matrix (κ₁ ⊕ κ₂) ι ℤ
  inj : Function.Injective g.mulVec
  R : ℕ
  one_le : 1 ≤ R
  bound : ∀ k i, (g k i).natAbs ≤ R
attribute [instance] TransferCertificate.fin TransferCertificate.finLeft TransferCertificate.finRight

namespace TransferCertificate
variable (p p' : TransferCertificate A)

theorem generated_image : A.Generated (integerMatrixImage p.g p.S) := generated_map _ p.word
def sourceClass : GeneratedClass A := submoduleClass p.S p.word
def targetClass : GeneratedClass A :=
  submoduleClass (leftProjectionImage (integerMatrixImage p.g p.S))
      (generated_map _ p.generated_image) + submoduleClass (flat (integerMatrixImage p.g p.S))
      (generated_comap _ p.generated_image)
def val : ℝ := A.tau2 p.g p.S + A.tau2 (projLeft p.κ₁ p.κ₂) (integerMatrixImage p.g p.S) -
    FiniteRankModel.relativeDimension p.S * Real.log p.R - logRowSupport p.g

def scale (q : ℕ) (hq : 1 ≤ q) : TransferCertificate A where
  S := p.S
  word := p.word
  g := (q : ℤ) • p.g
  inj x y h := p.inj (by
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec] at h
    exact smul_right_injective _ (by omega) h)
  R := q * p.R
  one_le := Nat.mul_pos hq p.one_le
  bound k i := by
    rw [Matrix.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left q (p.bound k i)

theorem targetClass_scale (q : ℕ) (hq : 1 ≤ q) : (p.scale q hq).targetClass = p.targetClass := by
  have h : integerMatrixImage ((q : ℤ) • p.g) p.S = integerMatrixImage p.g p.S := int_image_smul_of_ne_zero (by omega) _ _
  exact congrArg₂ _ (class_eq_of_eq (congrArg _ h) _ _) (class_eq_of_eq (congrArg _ h) _ _)

theorem val_scale (q : ℕ) (hq : 1 ≤ q) : (p.scale q hq).val = p.val := by
  have hq' : (q : ℤ) ≠ 0 := by omega
  have hR := p.one_le
  change A.tau2 ((q : ℤ) • p.g) p.S + A.tau2 (projLeft p.κ₁ p.κ₂) (integerMatrixImage ((q : ℤ) • p.g) p.S) -
    FiniteRankModel.relativeDimension p.S * Real.log (q * p.R : ℕ) - logRowSupport ((q : ℤ) • p.g) = _
  rw [tau_smul hq p.inj p.word, int_image_smul_of_ne_zero hq', row_log_cost_smul hq', Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity), val]
  ring

abbrev blockRowReindexEquiv : (p.κ₁ ⊕ p.κ₂) ⊕ p'.κ₁ ⊕ p'.κ₂ ≃ (p.κ₁ ⊕ p'.κ₁) ⊕ p.κ₂ ⊕ p'.κ₂ := .sumSumSumComm _ _ _ _

theorem injective_reindexed_block_mulVec : Function.Injective ((Matrix.fromBlocks p.g 0 0 p'.g).submatrix
    (p.blockRowReindexEquiv p').symm id).mulVec := by
  intro x y h
  have h' : (Matrix.fromBlocks p.g 0 0 p'.g).mulVec x = (Matrix.fromBlocks p.g 0 0 p'.g).mulVec y :=
    (p.blockRowReindexEquiv p').symm.surjective.injective_comp_right h
  simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add] at h'
  rw [← Sum.elim_comp_inl_inr x, ← Sum.elim_comp_inl_inr y, p.inj (congrArg (· ∘ Sum.inl) h'),
    p'.inj (congrArg (· ∘ Sum.inr) h')]

def add (h : p'.R = p.R) : TransferCertificate A where
  S := blockSum2 p.S p'.S
  word := generated_direct_sum p.word p'.word
  g := (Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.blockRowReindexEquiv p').symm id
  inj := p.injective_reindexed_block_mulVec p'
  R := p.R
  one_le := p.one_le
  bound := by
    rintro ((k | k) | (k | k)) (i | i)
    exacts [p.bound _ _, Nat.zero_le _, Nat.zero_le _, h ▸ p'.bound _ _,
      p.bound _ _, Nat.zero_le _, Nat.zero_le _, h ▸ p'.bound _ _]

theorem image_add_eq_reindexed_directSum (h : p'.R = p.R) :
    integerMatrixImage (p.add p' h).g (p.add p' h).S = reindexSub (p.blockRowReindexEquiv p')
        (blockSum2 (integerMatrixImage p.g p.S) (integerMatrixImage p'.g p'.S)) :=
  (int_image_reindex_rows _ _ _).trans (congrArg _ (map_blockDiagonal_directSum _ _ _ _))

theorem targetClass_add (h : p'.R = p.R) : (p.add p' h).targetClass = p.targetClass + p'.targetClass := by
  rw [targetClass, targetClass, targetClass, add_add_add_comm]
  refine congrArg₂ _ (class_eq_of_eq ?_ _ _) (class_eq_of_eq ?_ _ _)
  · rw [image_add_eq_reindexed_directSum]; exact fst_projection_shuffle_blockSum _ _
  · rw [image_add_eq_reindexed_directSum]; exact flat_shuffle_blockSum _ _

theorem fst_projection_block_diagonal : projLeft (p.κ₁ ⊕ p'.κ₁) (p.κ₂ ⊕ p'.κ₂) =
    (Matrix.fromBlocks (projLeft p.κ₁ p.κ₂) 0 0 (projLeft p'.κ₁ p'.κ₂)).submatrix (Equiv.refl _).symm
        (p.blockRowReindexEquiv p').symm := by
  ext (i | i) ((j | j) | (j | j)) <;> simp [projLeft]
  all_goals congr 1; simp

theorem val_add (h : p'.R = p.R) : (p.add p' h).val = p.val + p'.val := by
  have h₁ : A.tau2 (p.add p' h).g (p.add p' h).S = A.tau2 p.g p.S + A.tau2 p'.g p'.S := by
    rw [← tau_fromBlocks _ _ p.word p'.word, ← tau_reindex (.refl _) (p.blockRowReindexEquiv p'), reindex_refl]; rfl
  have h₂ : A.tau2 (projLeft _ _) (integerMatrixImage (p.add p' h).g (p.add p' h).S) =
      A.tau2 (projLeft _ _) (integerMatrixImage p.g p.S) + A.tau2 (projLeft _ _) (integerMatrixImage p'.g p'.S) := by
    rw [image_add_eq_reindexed_directSum, ← tau_fromBlocks _ _ p.generated_image p'.generated_image,
        ← tau_reindex (p.blockRowReindexEquiv p') (.refl _), ← fst_projection_block_diagonal]; rfl
  have h₃ : FiniteRankModel.relativeDimension (p.add p' h).S = FiniteRankModel.relativeDimension p.S + FiniteRankModel.relativeDimension p'.S := FiniteRankModel.dim_sum _ _
  have h₄ : logRowSupport (p.add p' h).g = logRowSupport p.g + logRowSupport p'.g :=
    (row_log_cost_reindex_rows _ _).trans (row_log_cost_block_diagonal _ _)
  have h₅ : (p.add p' h).R = p.R := rfl
  rw [val, val, val, h₁, h₂, h₃, h₄, h₅, h]
  ring

end TransferCertificate

def HasTransferBound (a b : GeneratedClass A) (v : ℝ) : Prop := ∃ p : TransferCertificate A,
    p.sourceClass = a ∧ p.targetClass = b ∧ v ≤ p.val

theorem HasTransferBound.mono {a b : GeneratedClass A} {v v' : ℝ} (h : HasTransferBound a b v) (hvLe :
    v' ≤ v) : HasTransferBound a b v' := by
  obtain ⟨p, h₁, h₂, h₃⟩ := h
  exact ⟨p, h₁, h₂, hvLe.trans h₃⟩

theorem HasTransferBound.add {a b a' b' : GeneratedClass A} {v v' : ℝ} (h : HasTransferBound a b v)
    (h' : HasTransferBound a' b' v') : HasTransferBound (a + a') (b + b') (v + v') := by
  obtain ⟨p, rfl, rfl, h⟩ := h
  obtain ⟨p', rfl, rfl, h'⟩ := h'
  have hR : (p'.scale p.R p.one_le).R = (p.scale p'.R p'.one_le).R := mul_comm _ _
  refine ⟨(p.scale p'.R p'.one_le).add (p'.scale p.R p.one_le) hR, rfl, ?_, ?_⟩
  · rw [TransferCertificate.targetClass_add, TransferCertificate.targetClass_scale, TransferCertificate.targetClass_scale]
  · rw [TransferCertificate.val_add, TransferCertificate.val_scale, TransferCertificate.val_scale]
    exact add_le_add h h'

theorem HasTransferBound.injectiveImage {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S :
    A.M.Sub ι} (h : A.Generated S) :
    HasTransferBound (submoduleClass S h) (submoduleClass (integerMatrixImage g S) (generated_map _ h))
        (A.tau2 g S - FiniteRankModel.relativeDimension S * Real.log (matrixHeight g) - logRowSupport g) := by
  set g' : Matrix (κ ⊕ Empty) ι ℤ := Matrix.fromRows g 0 with hg'
  have hp : projLeft κ Empty * g' = g := by
    ext k i; simp [Matrix.mul_apply, projLeft, hg']
  refine ⟨⟨S, h, g', fun x y e => hg ?_, max 1 (matrixHeight g), le_max_left _ _, ?_⟩, rfl, ?_, ?_⟩
  · rw [← hp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e]
  · rintro (k | k) i
    · exact le_max_of_le_right (Finset.le_sup (f := fun p : κ × ι => (g p.1 p.2).natAbs) (Finset.mem_univ (k, i)))
    · exact k.elim
  · rw [TransferCertificate.targetClass, empty_class_eq_zero (S := flat _), add_zero]
    exact class_eq_of_eq ((int_image_mul _ g' S).symm.trans (congrArg (ArithmeticModel.integerMatrixImage · S) hp)) _ _
  · have h₁ := tau_mul_le (projLeft κ Empty) g' h
    have h₂ : Real.log (max 1 (matrixHeight g) : ℕ) = Real.log (matrixHeight g) := by
      rcases matrixHeight g with _ | n <;> simp
    have h₃ : logRowSupport g' = logRowSupport g := by rw [hg', row_log_cost_from_rows]; simp [logRowSupport]
    rw [hp] at h₁
    change _ ≤ A.tau2 g' S + A.tau2 (projLeft κ Empty) (ArithmeticModel.integerMatrixImage g' S) -
        FiniteRankModel.relativeDimension S * Real.log (max 1 (matrixHeight g) : ℕ) -
      logRowSupport g'
    rw [h₂, h₃]
    linarith

theorem HasTransferBound.cut2 {S : A.M.Sub (ι ⊕ κ)} (h : A.Generated S) :
    HasTransferBound (submoduleClass S h) (submoduleClass (flat S) (generated_comap _ h) + submoduleClass
        (leftProjectionImage S) (generated_map _ h))
      (A.tau2 (projLeft ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2) := by
  classical
  refine ⟨⟨S, h, 1, injective_mulVec_one, 1, le_rfl, fun k i => ?_⟩, rfl, ?_, ?_⟩
  · rw [Matrix.one_apply]; split_ifs <;> simp
  · rw [TransferCertificate.targetClass, add_comm]
    exact congrArg₂ _ (class_eq_of_eq (congrArg _ (int_image_one S)) _ _) (class_eq_of_eq
        (congrArg _ (int_image_one S)) _ _)
  · have h₁ := tau_nonneg (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) h
    change _ ≤ A.tau2 1 S + A.tau2 (projLeft ι κ) (ArithmeticModel.integerMatrixImage 1 S) -
        FiniteRankModel.relativeDimension S * Real.log (1 : ℕ) - logRowSupport 1
    rw [int_image_one, row_log_cost_one, Nat.cast_one, Real.log_one]
    linarith

theorem HasTransferBound.refl2 (c : GeneratedClass A) : ∃ w, HasTransferBound c c w := by
  classical
  induction c using GeneratedClass.inductionOnClass with | _ ι S h
  have h₁ := HasTransferBound.injectiveImage injective_mulVec_one h
  exact ⟨_, class_eq_of_eq (int_image_one S) _ h ▸ h₁⟩

theorem HasTransferBound.zero_bound : HasTransferBound (0 : GeneratedClass A) 0 0 := by
  have h₁ := HasTransferBound.cut2 (A := A) (ι := Empty) (κ := Empty) (S := ⊥) generated_bot
  simp only [empty_class_eq_zero, add_zero] at h₁
  exact h₁.mono (by simpa using tau_nonneg _ generated_bot)

theorem HasTransferBound.nsmul {a b : GeneratedClass A} {v : ℝ} (h : HasTransferBound a b v) (n :
    ℕ) : HasTransferBound (n • a) (n • b) (n * v) := by
  induction n with
  | zero => simpa using HasTransferBound.zero_bound
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add h

end AuxiliaryTheory.GeneratedSubmoduleCone
