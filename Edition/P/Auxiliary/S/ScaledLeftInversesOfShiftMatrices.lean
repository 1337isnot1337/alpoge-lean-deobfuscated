/- Reading edition
Constructs explicit matrices that are left inverses up to the scalars αᵉ and βᵉ for the
two-term shift matrix, and deduces an exact left inverse when α and β are coprime.
-/

module

public import P.Auxiliary.F.FrobeniusDataAndSymmetricPowerMatrices

@[expose] public section

namespace AuxiliaryTheory.LocalModels
variable {A : Type} [CommRing A]

theorem mul_shiftMatrix_apply {κ : Type} (α β : A) {e : ℕ} (t : Matrix κ (Fin (e + 1)) A) (j : κ)
    (i : Fin e) :
    (t * shiftMatrix α β e) j i = t j i.succ * α + t j i.castSucc * β := by
  have (k : Fin (e + 1)) : (k : ℕ) = i ↔ k = i.castSucc := by simp [Fin.ext_iff]
  simp [Matrix.mul_apply, shiftMatrix, mul_add, Finset.sum_add_distrib, ← Fin.val_succ, Fin.val_inj,
    this]

def alphaScaledLeftInverse (α β : A) (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) A := fun j m =>
  if (j : ℕ) < m then (-β) ^ (m - j - 1 : ℕ) * α ^ (e - (m - j) : ℕ) else 0

def betaScaledLeftInverse (α β : A) (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) A := fun j m =>
  if (m : ℕ) ≤ j then (-α) ^ (j - m : ℕ) * β ^ (e - 1 - (j - m) : ℕ) else 0

theorem alphaScaledLeftInverse_mul_shiftMatrix (α β : A) (e : ℕ) : alphaScaledLeftInverse α β e * shiftMatrix α β e = α ^ e • 1 := by
  ext j i
  simp only [mul_shiftMatrix_apply, Matrix.smul_apply, Matrix.one_apply, alphaScaledLeftInverse, Fin.val_succ,
    Fin.val_castSucc, smul_eq_mul, Fin.ext_iff]
  have := i.2
  generalize (j : ℕ) = a, (i : ℕ) = b at *
  rcases lt_trichotomy a b with h | rfl | h
  · rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_right h.ne,
      show b + 1 - a - 1 = b - a - 1 + 1 by omega,
      show e - (b - a) = e - (b + 1 - a) + 1 by omega]
    ring
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt this
    simp [pow_succ]
  · simp [show ¬a < b + 1 by omega, h.ne', h.le.not_gt]

theorem betaScaledLeftInverse_mul_shiftMatrix (α β : A) (e : ℕ) : betaScaledLeftInverse α β e * shiftMatrix α β e = β ^ e • 1 := by
  ext j i
  simp only [mul_shiftMatrix_apply, Matrix.smul_apply, Matrix.one_apply, betaScaledLeftInverse, Fin.val_succ,
    Fin.val_castSucc, smul_eq_mul, Fin.ext_iff]
  have := j.2
  generalize (j : ℕ) = a, (i : ℕ) = b at *
  rcases lt_trichotomy a b with h | rfl | h
  · simp [show ¬b + 1 ≤ a by omega, h.ne, h.not_ge]
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt this
    simp [pow_succ]
  · rw [ite_eq_left (show b + 1 ≤ a from h), ite_eq_left h.le, ite_eq_right h.ne',
      show a - b = a - (b + 1) + 1 by omega,
      show e - 1 - (a - (b + 1)) = e - 1 - (a - (b + 1) + 1) + 1 by omega]
    ring

theorem exists_leftInverse_shiftMatrix {α β : A} (h : IsCoprime α β) (e : ℕ) :
    ∃ s : Matrix (Fin e) (Fin (e + 1)) A, s * shiftMatrix α β e = 1 := by
  obtain ⟨u, v, huv⟩ := h.pow (m := e) (n := e)
  refine ⟨u • alphaScaledLeftInverse α β e + v • betaScaledLeftInverse α β e, ?_⟩
  simp [Matrix.add_mul, alphaScaledLeftInverse_mul_shiftMatrix, betaScaledLeftInverse_mul_shiftMatrix, smul_smul, ← add_smul, huv]

end AuxiliaryTheory.LocalModels
