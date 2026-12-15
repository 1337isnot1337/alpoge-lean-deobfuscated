/- Reading edition
Defines mixed moduli on a sum type, merges left and right coordinate tuples into one
modular vector by residue casting, and shows the merge is an equivalence hence balanced.
-/

module

public import P.Zeta.M.MixedModulusResidueLift
public import P.Zeta.M.MixedLiftTranslationEquivariance
public import P.Zeta.G.GradedFamilyChartAveraging

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.DigitMap

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀]

def rightSummands (σ₁ σ₀ : Type) [Fintype σ₁] [Fintype σ₀] : Finset (σ₁ ⊕ σ₀) :=
  Finset.univ.filter fun α => α.isRight

def mixedModuli (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ) : σ₁ ⊕ σ₀ → ℕ := Sum.elim (fun i => q (Sum.inl i)) q'

instance neZero_mixedModuli {q : σ₁ ⊕ σ₀ → ℕ} {q' : σ₀ → ℕ} [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)]
    (α : σ₁ ⊕ σ₀) : NeZero (mixedModuli q q' α) := by
  cases α <;> simp only [mixedModuli, Sum.elim_inl, Sum.elim_inr] <;> infer_instance

variable (N : ℕ) (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ)

def mergeCoordinates (p : (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) × (∀ k : σ₀ × Fin N, ZMod (q' k.1))) :
    ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (chosenModulus N (rightSummands σ₁ σ₀) q (mixedModuli q q') k)
  | (Sum.inl i, l) => ((p.1 (i, l)).val : ZMod _)
  | (Sum.inr i, l) => ((p.2 (i, l)).val : ZMod _)

variable [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)]

private theorem val_cast_val_of_eq {m n : ℕ} [NeZero m] (h : m = n) (x : ZMod m) :
    (((x.val : ZMod n)).val : ZMod m) = x := by
  subst h
  simp

omit [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)] in
private theorem unitBox_inl (i : σ₁) (l : Fin N) :
    chosenModulus N (rightSummands σ₁ σ₀) q (mixedModuli q q') (Sum.inl i, l) = q (Sum.inl i) := by
  simp [chosenModulus, rightSummands]

omit [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)] in
private theorem unitBox_inr (i : σ₀) (l : Fin N) :
    chosenModulus N (rightSummands σ₁ σ₀) q (mixedModuli q q') (Sum.inr i, l) = q' i := by
  simp [chosenModulus, rightSummands, mixedModuli]

private def splitCoordinates (b : ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (chosenModulus N (rightSummands σ₁ σ₀) q (mixedModuli q q') k)) :
    (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) × (∀ k : σ₀ × Fin N, ZMod (q' k.1)) :=
  (fun k => ((b (Sum.inl k.1, k.2)).val : ZMod _), fun k => ((b (Sum.inr k.1, k.2)).val : ZMod _))

private def mergeCoordinatesEquiv :
    ((∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) × (∀ k : σ₀ × Fin N, ZMod (q' k.1))) ≃
      ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (chosenModulus N (rightSummands σ₁ σ₀) q (mixedModuli q q') k) where
  toFun := mergeCoordinates N q q'
  invFun := splitCoordinates N q q'
  left_inv p := Prod.ext (funext fun k => val_cast_val_of_eq (unitBox_inl N q q' k.1 k.2).symm (p.1 k))
    (funext fun k => val_cast_val_of_eq (unitBox_inr N q q' k.1 k.2).symm (p.2 k))
  right_inv b := by
    funext k
    rcases k with ⟨i | i, l⟩
    · exact val_cast_val_of_eq (unitBox_inl N q q' i l) (b (Sum.inl i, l))
    · exact val_cast_val_of_eq (unitBox_inr N q q' i l) (b (Sum.inr i, l))

theorem isBalanced_mergeCoordinates : isBalancedMap (mergeCoordinates N q q') :=
  AuxiliaryTheory.PrimeCoordinates.uniform_fibers_equiv (mergeCoordinatesEquiv N q q')

def projectLeftFamily {w : Setup2} (degreeVec : σ₁ ⊕ σ₀ → ℕ) [∀ α, NeZero (degreeVec α)]
    (y : StructuralData w (∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) :
    StructuralData w (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) :=
  push (comap2 (mergeCoordinates N q q') (isBalanced_mergeCoordinates N q q')
    (mixedLift N (rightSummands σ₁ σ₀) q (mixedModuli q q') degreeVec y ρ))

variable {N}

def extendByZero10 {Δ : Type} (t : Δ → σ₁ × Fin N → ℤ) : Δ → (σ₁ ⊕ σ₀) × Fin N → ℤ
  | d, (Sum.inl i, l) => t d (i, l)
  | _, (Sum.inr _, _) => 0

def addLeftCoordinates {Q : σ₁ × Fin N → ℕ} {P : (σ₁ ⊕ σ₀) × Fin N → ℕ} (B : ∀ k, ZMod (Q k)) (X : ∀ k, ZMod (P k)) :
    ∀ k, ZMod (Q k) :=
  fun k => B k + ((X (Sum.inl k.1, k.2)).val : ZMod (Q k))

end ZetaTheory.SieveParams.DigitMap
