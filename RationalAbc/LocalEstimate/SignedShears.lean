import RationalAbc.LocalEstimate.WeightAction

/-!
# The two triangular actions in one notation

For the lower shear block (i,j) is zero for j < i, and otherwise
has exponent j − i. The upper shear reverses the sign. The block
at parameter 1 determines the target weight j − d·l of coefficient l.
At parameter 0 the identity u(0) = 1 gives U(0) = 1. The representation
ρ supplies u(0) = 1 and additivity of the shear parameter.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel Coordinates.GaussianGrid ValuedSpace Matrix
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

open GapFrame
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

-- Project 11 · P.M41085 · lines 22–28
structure SignedShear (P : IntegerResolution M) (d : ℤ)
    (U : ℕ → M.toSubmoduleModel.endomorphismAlgebra)
    (u : K → M.toSubmoduleModel.endomorphismAlgebra) : Prop where
  sign : d = 1 ∨ d = -1
  zero : U 0 = 1
  degree : ∀ i (l : ℕ), P.π i * U l = U l * P.π (i + d * l)
  block : ∀ α i (l : ℕ), P.π i * u α * P.π (i + d * l) = α ^ l • (U l * P.π (i + d * l))
  off : ∀ α i j, d * (j - i) < 0 → P.π i * u α * P.π j = 0
  add : ∀ α β, u (α + β) = u α * u β

variable {P : IntegerResolution M} {d : ℤ}
  {U : ℕ → M.toSubmoduleModel.endomorphismAlgebra}
  {u : K → M.toSubmoduleModel.endomorphismAlgebra}

-- Recover the laws P.M33961 lines 21–24 uses as data.
private theorem from_blocks (sign : d = 1 ∨ d = -1)
    (unit : u 0 = 1)
    (block : ∀ α i (l : ℕ), P.π i * u α * P.π (i + d * l) = α ^ l • (U l * P.π (i + d * l)))
    (off : ∀ α i j, d * (j - i) < 0 → P.π i * u α * P.π j = 0)
    (add : ∀ α β, u (α + β) = u α * u β) : SignedShear P d U u := by
  refine ⟨sign, P.ext_columns fun i => ?_, fun i l => P.ext_columns fun j => ?_, block, off, add⟩
  · simpa [unit, P.idem] using (block 0 i 0).symm
  have col : U l * P.π j = P.π (j - d * l) * u 1 * P.π j := by
    simpa using (block 1 (j - d * l) l).symm
  rw [mul_assoc, col, ← mul_assoc, ← mul_assoc, P.proj_mul, mul_assoc (U l), P.proj_mul]
  by_cases h : i = j - d * l
  · have k : i + d * l = j := by omega
    rw [ite_eq_left h, ite_eq_left k, k, col, h]
  rw [ite_eq_right h, ite_eq_right (show i + d * l ≠ j by omega), zero_mul, zero_mul, mul_zero]

namespace WeightAction

variable {ρ : SpecialLinearGroup (Fin 2) K →* M.toSubmoduleModel.endomorphismAlgebraˣ}
  (A : WeightAction P ρ)

-- Project 11 · P.M41085 · lines 30–44
theorem downShear : SignedShear P 1 A.down (fun x => (ρ (lower x)).1) := by
  apply from_blocks (.inl rfl)
  · have h : lower (0 : K) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [lower]
    simp [h]
  · intro x i l
    simpa using A.lowerBlock x i l
  · exact fun x i j h => A.lowerZero x i j (by omega)
  intro x y
  have h : lower (x + y) = lower x * lower y := by
    ext i j
    change (lower (x + y)).1 i j = ((lower x).1 * (lower y).1) i j
    fin_cases i <;> fin_cases j <;> simp [lower, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h, map_mul, Units.val_mul]

theorem upShear : SignedShear P (-1) A.up (fun x => (ρ (upper x)).1) := by
  apply from_blocks (.inr rfl)
  · have h : upper (0 : K) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [upper]
    simp [h]
  · intro x i l
    simpa using A.upperBlock x (i + -1 * l) l
  · exact fun x i j h => A.upperZero x i j (by omega)
  intro x y
  have h : upper (x + y) = upper x * upper y := by
    ext i j
    change (upper (x + y)).1 i j = ((upper x).1 * (upper y).1) i j
    fin_cases i <;> fin_cases j <;> simp [upper, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  rw [h, map_mul, Units.val_mul]

end WeightAction

namespace SignedShear
variable (H : SignedShear P d U u)
include H

-- Project 11 · P.M41085 · lines 50–68
theorem indices (i j : ℤ) : d * (j - i) < 0 ∨ ∃ l : ℕ, j = i + d * l := by
  rcases lt_or_ge (d * (j - i)) 0 with neg | nonneg
  · exact .inl neg
  refine .inr ⟨(d * (j - i)).toNat, ?_⟩
  rw [Int.toNat_of_nonneg nonneg]
  rcases H.sign with rfl | rfl <;> ring

theorem diagonal_block (α : K) (i : ℤ) : P.π i * u α * P.π i = P.π i := by
  simpa [H.zero] using H.block α i 0

theorem at_zero : u 0 = 1 := by
  refine P.ext_blocks fun i j => ?_
  rw [mul_one]
  rcases H.indices i j with neg | ⟨l, rfl⟩
  · rw [H.off _ _ _ neg, P.orthogonal i j (by rintro rfl; simp at neg)]
  rcases l with _ | l
  · simp [H.diagonal_block, P.idem]
  rw [H.block, zero_pow l.succ_ne_zero, zero_smul, P.orthogonal]
  rcases H.sign with rfl | rfl <;> omega

-- Project 11 · P.M41085 · lines 70–80
def unit (α : K) : M.toSubmoduleModel.endomorphismAlgebraˣ where
  val := u α
  inv := u (-α)
  val_inv := by rw [← H.add, add_neg_cancel, H.at_zero]
  inv_val := by rw [← H.add, neg_add_cancel, H.at_zero]

theorem unit_add (α β : K) : H.unit (α + β) = H.unit α * H.unit β := Units.ext (H.add α β)
theorem unit_zero : H.unit 0 = 1 := Units.ext H.at_zero
theorem unit_neg (α : K) : H.unit (-α) = (H.unit α)⁻¹ := Units.ext rfl

-- Project 11 · P.M41085 · lines 82–99
theorem diagonal_commute {τ : ℤ → K} {t : K}
    (scale : ∀ i (l : ℕ), τ (i + d * l) = τ i * t ^ l) (α : K) :
    P.diagonal τ * u (α * t) = u α * P.diagonal τ := by
  refine P.ext_blocks fun i j => ?_
  rw [← mul_assoc, P.mul_diagonal, smul_mul_assoc, smul_mul_assoc,
      mul_assoc (P.π i) (u α * P.diagonal τ), mul_assoc (u α), P.diagonal_mul,
      mul_smul_comm, mul_smul_comm, ← mul_assoc (P.π i) (u α)]
  rcases H.indices i j with neg | ⟨l, rfl⟩
  · simp only [H.off _ _ _ neg, smul_zero]
  rw [H.block, H.block, smul_smul, smul_smul, scale, mul_pow]
  congr 1
  ring

theorem stabilizes {T : M.Sub Unit} (proj : ∀ i, Stabilizes (P.π i) T)
    (coeff : ∀ l, Stabilizes (U l) T) (α : K) : Stabilizes (u α) T := by
  refine P.stable_of_blocks fun i j => ?_
  rcases H.indices i j with neg | ⟨l, rfl⟩
  · rw [H.off _ _ _ neg]
    exact (Sub.mapEnd_zero T).trans_le bot_le
  rw [H.block]
  exact ((coeff l).mul (proj _)).smul _

end SignedShear
end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
