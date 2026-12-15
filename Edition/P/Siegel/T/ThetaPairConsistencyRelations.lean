/- Reading edition
Studies proportionality of shifted theta-type values along a lattice, proving a quartic
addition relation, symmetry and uniqueness of proportionality constants, and deducing
matrix congruences modulo an odd level L.
-/

import P.Siegel.S.SymplecticPairingAndLogRatio

set_option autoImplicit false

noncomputable section
namespace Siegel2.ValuationGaloisDescent
open Matrix Siegel2.uniformHeightOrSubspace
variable {g : ℕ}

lemma dvd_of_dvd_symplectic_pairing {l : ℤ} {d : AuxVar2 g} (H : ∀ n, l ∣ toFamily2 n d) (i : SymplecticIndex g) : l ∣ d i := by
  rcases i with j | j
  · have := H (Pi.single (.inr j) 1)
    simpa [toFamily2, J, fromBlocks_mulVec] using this
  · have := H (Pi.single (.inl j) 1)
    simpa [toFamily2, J, fromBlocks_mulVec, neg_mulVec] using this
lemma matrix_congr_iff_exists_smul {N : ℕ} {A B : MatrixFamily g ℤ} : CongruentMod N A B ↔ ∃ C : MatrixFamily g ℤ, A = B + (N : ℤ) • C := by
  constructor
  · intro H
    choose C hC using H
    refine ⟨Matrix.of C, ?_⟩
    ext i j
    have := hC i j
    simp only [Matrix.sub_apply] at this
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    omega
  · rintro ⟨C, rfl⟩ i j
    exact ⟨C i j, by rw [add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul]⟩

section inj
variable {F : Type} [Field F] {l : ℤ} {ζ : ℤ → F} {u : AuxVar2 g → F}

def W (ζ : ℤ → F) (u : AuxVar2 g → F) (x c : AuxVar2 g) : F := ζ (toFamily2 x c) * u (c + x)
def pairConsistencyIndicator (l : ℤ) (ζ : ℤ → F) (u : AuxVar2 g → F) (x x' : AuxVar2 g) (κ : F) : Prop :=
  ∀ c, W ζ u x (l • c) = κ * W ζ u x' (l • c)

lemma exists_shift_ne_zero (S : Scheme2 (2 * l) ζ u) (H : arithmeticSubgroup (2 * l) u) (x : AuxVar2 g) : ∃ c, W ζ u x (l • c) ≠ 0 := by
  obtain ⟨m, hm⟩ := H x
  refine ⟨(2 : ℤ) • m, mul_ne_zero (char_isUnit S _).ne_zero ?_⟩
  have : l • (2 : ℤ) • m + x = x + (2 * l) • m := by module
  rwa [this]
lemma pairConsistencyIndicator.self_one (x : AuxVar2 g) : pairConsistencyIndicator l ζ u x x 1 := fun _ => (one_mul _).symm
lemma pairConsistencyIndicator.trans {x y z : AuxVar2 g} {α β : F} (h1 : pairConsistencyIndicator l ζ u x y α) (h2 : pairConsistencyIndicator l ζ u y z β) :
    pairConsistencyIndicator l ζ u x z (α * β) := fun c => by rw [h1, h2, mul_assoc]
lemma pairConsistencyIndicator.model_hom_ext_of_projection (S : Scheme2 (2 * l) ζ u) (H : arithmeticSubgroup (2 * l) u) {x y : AuxVar2 g} {α β : F} (h1 : pairConsistencyIndicator l ζ u x y α)
    (h2 : pairConsistencyIndicator l ζ u x y β) : α = β := by
  obtain ⟨c, hc⟩ := exists_shift_ne_zero S H y
  exact mul_right_cancel₀ hc ((h1 c).symm.trans (h2 c))
lemma pairConsistencyIndicator.discriminant_ne_zero_of_adjoint (S : Scheme2 (2 * l) ζ u) (H : arithmeticSubgroup (2 * l) u) {x y : AuxVar2 g} {α : F} (h1 : pairConsistencyIndicator l ζ u x y α) : α ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_shift_ne_zero S H x
  rintro rfl
  exact hc (by rw [h1, zero_mul])

lemma quartic_addition_relation (S : Scheme2 (2 * l) ζ u) (x y a b c s : AuxVar2 g) :
    2 ^ g * (W ζ u (x + y) (l • a) * W ζ u (x - y) (l • b) * u (l • c) * u (l • ((2 : ℤ) • s - a - b - c))) =
      ∑ m : SymplecticIndex g → Fin 2, ζ (16 * l ^ 2 * S.exists_complex_compatible_form.choose m - 4 * l ^ 2 * toFamily2 s (basisThreePointLimit m)) *
        (W ζ u y (l • (a - s + (2 : ℤ) • basisThreePointLimit m)) * W ζ u y (l • (s - b - (2 : ℤ) • basisThreePointLimit m)) *
          W ζ u x (l • (s - c - (2 : ℤ) • basisThreePointLimit m)) * W ζ u x (l • (a + b + c - s - (2 : ℤ) • basisThreePointLimit m))) := by
  have R := S.exists_complex_compatible_form.choose_spec (l • a + (x + y)) (l • b + (x - y)) (l • c) (l • ((2 : ℤ) • s - a - b - c))
    (-(l • s) - x) (by module)
  have R' := congrArg (fun t => ζ (toFamily2 (x + y) (l • a)) * ζ (toFamily2 (x - y) (l • b)) * t) R
  simp only [Finset.mul_sum] at R'
  refine Eq.trans (by simp only [W]; ring) (R'.trans (Finset.sum_congr rfl fun m _ => ?_))
  have e1 : l • a + (x + y) + (-(l • s) - x) + (2 * l) • basisThreePointLimit m = l • (a - s + (2 : ℤ) • basisThreePointLimit m) + y := by module
  have e2 : l • b + (x - y) + (-(l • s) - x) + (2 * l) • basisThreePointLimit m = -(l • (s - b - (2 : ℤ) • basisThreePointLimit m) + y) := by module
  have hSmulSubRewrite : l • c + (-(l • s) - x) + (2 * l) • basisThreePointLimit m = -(l • (s - c - (2 : ℤ) • basisThreePointLimit m) + x) := by module
  have hSmulSumRewrite : l • ((2 : ℤ) • s - a - b - c) + (-(l • s) - x) + (2 * l) • basisThreePointLimit m =
    -(l • (a + b + c - s - (2 : ℤ) • basisThreePointLimit m) + x) := by module
  rw [e1, e2, hSmulSubRewrite, hSmulSumRewrite, S.even, S.even, S.even]
  have z : ζ (toFamily2 (x + y) (l • a)) * ζ (toFamily2 (x - y) (l • b)) *
      ζ (4 * (2 * l) ^ 2 * S.exists_complex_compatible_form.choose m + 2 * (2 * l) * toFamily2 (-(l • s) - x) (basisThreePointLimit m)) =
      ζ (16 * l ^ 2 * S.exists_complex_compatible_form.choose m - 4 * l ^ 2 * toFamily2 s (basisThreePointLimit m)) * ζ (toFamily2 y (l • (a - s + (2 : ℤ) • basisThreePointLimit m))) *
        ζ (toFamily2 y (l • (s - b - (2 : ℤ) • basisThreePointLimit m))) * ζ (toFamily2 x (l • (s - c - (2 : ℤ) • basisThreePointLimit m))) *
          ζ (toFamily2 x (l • (a + b + c - s - (2 : ℤ) • basisThreePointLimit m))) := by
    simp only [← S.map_add_mul2]; congr 1
    simp only [pairing_add_left4, pairing_add_right2, pairing_sub_left, pairing_sub_right, pairing_neg_left, pairing_smul_left4, pairing_smul_right4]; ring
  simp only [W]
  linear_combination (u (l • (a - s + (2 : ℤ) • basisThreePointLimit m) + y) * u (l • (s - b - (2 : ℤ) • basisThreePointLimit m) + y) *
    u (l • (s - c - (2 : ℤ) • basisThreePointLimit m) + x) * u (l • (a + b + c - s - (2 : ℤ) • basisThreePointLimit m) + x)) * z

lemma pairConsistencyIndicator.add (S : Scheme2 (2 * l) ζ u) (H : arithmeticSubgroup (2 * l) u) (h2 : (2 : F) ≠ 0) {x x' y y' : AuxVar2 g} {α β : F}
    (hx : pairConsistencyIndicator l ζ u x x' α) (hy : pairConsistencyIndicator l ζ u y y' β) (a b : AuxVar2 g) :
    W ζ u (x + y) (l • a) * W ζ u (x - y) (l • b) =
      α ^ 2 * β ^ 2 * (W ζ u (x' + y') (l • a) * W ζ u (x' - y') (l • b)) := by
  obtain ⟨m, hm⟩ := H (l • (a + b))
  obtain ⟨m', hm'⟩ := H 0
  have e1 : l • (a + b) + (2 * l) • m = l • (a + b + (2 : ℤ) • m) := by module
  have e2 : (0 : AuxVar2 g) + (2 * l) • m' = l • ((2 : ℤ) • (a + b + m + m') - a - b - (a + b + (2 : ℤ) • m)) := by
    module
  rw [e1] at hm; rw [e2] at hm'
  have R := quartic_addition_relation S x y a b (a + b + (2 : ℤ) • m) (a + b + m + m')
  have R' := congrArg (fun t => α ^ 2 * β ^ 2 * t)
    (quartic_addition_relation S x' y' a b (a + b + (2 : ℤ) • m) (a + b + m + m'))
  simp only [Finset.mul_sum] at R'
  have E := R.trans ((Finset.sum_congr rfl fun m _ => by rw [hx, hx, hy, hy]; ring).trans R'.symm)
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero g h2) (mul_ne_zero hm hm')) ?_
  linear_combination E

lemma pair_consistent_shift (S : Scheme2 (2 * l) ζ u) (x n : AuxVar2 g) : pairConsistencyIndicator l ζ u (x + (16 * l) • n) x (ζ (16 * l * toFamily2 n x)) := fun c => by
  have : l • c + (x + (16 * l) • n) = l • c + x + (4 * (2 * l)) • ((2 : ℤ) • n) := by module
  rw [W, W, this, apply_add_four_mul_smul S, ← mul_assoc (ζ _) (ζ _) (u _), ← mul_assoc (ζ _) (ζ _) (u _), ← S.map_add_mul2, ← S.map_add_mul2]
  congr 1
  refine char_eq_of_congr S (toFamily2 n c) ?_
  simp only [pairing_add_left4, pairing_add_right2, pairing_smul_left4, pairing_smul_right4]; ring

lemma inj (L : ℕ) (hL : Odd L) (S : Scheme2 (2 * L) ζ u) (H : arithmeticSubgroup (2 * L) u) (h2 : (2 : F) ≠ 0) (hP : HasExactLevel L ζ)
    {x x' : AuxVar2 g} {κ : F} (hx : pairConsistencyIndicator L ζ u x x' κ) (i : SymplecticIndex g) : (L : ℤ) ∣ (x - x') i := by
  obtain ⟨d, hd⟩ : ∃ d, d = x - x' := ⟨_, rfl⟩
  rw [← hd]
  obtain ⟨witness, h1⟩ : ∃ witness, pairConsistencyIndicator L ζ u d 0 witness := by
    obtain ⟨a, ha⟩ := exists_shift_ne_zero S H (x + x')
    refine ⟨κ ^ 2 * W ζ u (x' + x') ((L : ℤ) • a) / W ζ u (x + x') ((L : ℤ) • a), fun b => ?_⟩
    have := hx.add S H h2 (pairConsistencyIndicator.self_one x') a b
    rw [← hd, sub_self] at this
    field_simp
    linear_combination this
  have : ∀ y, ∃ μ, pairConsistencyIndicator L ζ u (y + d) y μ := fun y => by
    obtain ⟨b, hb⟩ := exists_shift_ne_zero S H (y - d)
    refine ⟨witness ^ 2 * W ζ u y ((L : ℤ) • b) / W ζ u (y - d) ((L : ℤ) • b), fun a => ?_⟩
    have := (pairConsistencyIndicator.self_one y).add S H h2 h1 a b
    rw [add_zero, sub_zero] at this
    field_simp
    linear_combination this
  choose μ hμ using this
  have hMuZeroNe : μ 0 ≠ 0 := (hμ 0).discriminant_ne_zero_of_adjoint S H
  have q : ∀ y z, μ (y + z) * μ (y - z) = μ y ^ 2 := fun y z => by
    obtain ⟨a, ha⟩ := exists_shift_ne_zero S H (y + z)
    obtain ⟨b, hb⟩ := exists_shift_ne_zero S H (y - z)
    have := (hμ y).add S H h2 (pairConsistencyIndicator.self_one z) a b
    have e1 : y + d + z = y + z + d := by module
    have e2 : y + d - z = y - z + d := by module
    rw [e1, e2, hμ, hμ] at this
    refine mul_right_cancel₀ (mul_ne_zero ha hb) ?_
    linear_combination this
  obtain ⟨χ, hχ⟩ : ∃ χ : AuxVar2 g → F, ∀ a, μ a ^ 2 = μ 0 ^ 2 * χ a :=
    ⟨fun a => μ a ^ 2 / μ 0 ^ 2, fun a => by field_simp⟩
  have hMuZeroSqNe := pow_ne_zero 2 hMuZeroNe
  have hChiAdd : ∀ a b, χ (a + b) = χ a * χ b := fun a b => by
    have hMuDoubleA := q a a
    have hMuDoubleB := q b b
    have hMuSumDiff := q (a + b) (a - b)
    have e1 : a + b + (a - b) = a + a := by module
    have e2 : a + b - (a - b) = b + b := by module
    rw [sub_self, hχ] at hMuDoubleA hMuDoubleB
    rw [e1, e2, hχ] at hMuSumDiff
    refine mul_left_cancel₀ (mul_ne_zero hMuZeroSqNe hMuZeroSqNe) ?_
    linear_combination (-(μ 0 ^ 2)) * hMuSumDiff + (μ (b + b) * μ 0) * hMuDoubleA + (μ 0 ^ 2 * χ a) * hMuDoubleB
  have hChiZero : χ 0 = 1 := mul_left_cancel₀ hMuZeroSqNe (by rw [mul_one]; exact (hχ 0).symm)
  have hChiZsmul : ∀ (j : ℕ) a, χ ((j : ℤ) • a) = χ a ^ j := fun j a => by
    induction j with
    | zero => simp [hChiZero]
    | succ j ih => rw [pow_succ, ← ih, ← hChiAdd]; congr 1; push_cast; module
  have st : ∀ j : ℕ, ∃ ν : AuxVar2 g → F, ∀ y, pairConsistencyIndicator L ζ u (y + (j : ℤ) • d) y (ν y) ∧ ν y ^ 2 = ν 0 ^ 2 * χ y ^ j := by
    intro j
    induction j with
    | zero => exact ⟨fun _ => 1, fun y => ⟨by simpa using pairConsistencyIndicator.self_one y, by simp⟩⟩
    | succ j ih =>
      obtain ⟨ν, hν⟩ := ih
      refine ⟨fun y => μ (y + (j : ℤ) • d) * ν y, fun y => ⟨?_, ?_⟩⟩
      · have e : y + ((j + 1 : ℕ) : ℤ) • d = y + (j : ℤ) • d + d := by push_cast; module
        rw [e]; exact (hμ _).trans (hν y).1
      · rw [mul_pow, mul_pow, hχ, hχ (0 + _), (hν y).2, hChiAdd, hChiAdd, hChiZero]; ring
  obtain ⟨ν, hν⟩ := st (16 * L)
  have cast : ((16 * L : ℕ) : ℤ) = 16 * L := by push_cast; rfl
  have hNuEqZeta : ∀ y, ν y = ζ (16 * L * toFamily2 d y) := fun y => by
    have := (hν y).1
    rw [cast] at this
    exact this.model_hom_ext_of_projection S H (pair_consistent_shift S y d)
  refine dvd_of_dvd_symplectic_pairing (fun n => ?_) i
  have a1 := (hν n).2
  rw [hNuEqZeta, hNuEqZeta, ← hChiZsmul, cast, pairing_zero_right3, mul_zero, S.z0, one_pow, one_mul] at a1
  have a2 : μ ((16 * L : ℤ) • n) * 1 = ζ (16 * L * toFamily2 n d) * μ 0 := by
    have p1 := pair_consistent_shift S 0 n
    rw [zero_add, pairing_zero_right3, mul_zero, S.z0] at p1
    have p2 := pair_consistent_shift S d n
    have hMuAtZero := hμ 0
    rw [zero_add] at hMuAtZero
    rw [add_comm] at p2
    exact ((hμ _).trans p1).model_hom_ext_of_projection S H (p2.trans hMuAtZero)
  have a3 : ζ (16 * L * toFamily2 n d) ^ 2 = ζ (16 * L * toFamily2 d n) ^ 2 := by
    refine mul_left_cancel₀ hMuZeroSqNe ?_
    rw [a1, ← hχ, ← mul_one (μ (_ • n)), a2]; ring
  have hZetaDoubleEqOne : ζ (32 * L * (2 * toFamily2 n d)) = 1 := by
    have e : (32 * L * (2 * toFamily2 n d) : ℤ) = (4 : ℕ) * (16 * L * toFamily2 n d) := by push_cast; ring
    have z := zeta_mul_zeta_neg S (16 * L * toFamily2 n d)
    rw [← mul_neg, ← pairing_antisymm] at z
    rw [e, char_natMul_eq_pow S]
    calc _ = ζ (16 * L * toFamily2 n d) ^ 2 * ζ (16 * L * toFamily2 n d) ^ 2 := by ring
      _ = (ζ (16 * L * toFamily2 n d) * ζ (16 * L * toFamily2 d n)) ^ 2 := by rw [mul_pow, ← a3]
      _ = 1 := by rw [z, one_pow]
  obtain ⟨k, hk⟩ := hL
  exact IsCoprime.dvd_of_dvd_mul_left (x := (L : ℤ)) (y := 2) ⟨1, -k, by rw [hk]; push_cast; ring⟩ (hP _ hZetaDoubleEqOne)

lemma congr_of_theta_proportional (L : ℕ) (hL : Odd L) (S : Scheme2 (2 * L) ζ u) (H : arithmeticSubgroup (2 * L) u) (h2 : (2 : F) ≠ 0) (hP : HasExactLevel L ζ)
    {A B : MatrixFamily g ℤ} (hA : CongruentMod 32 A 1) (hB : CongruentMod 32 B 1) {κ : F} (e : ∀ a, u (A *ᵥ a) = κ * u (B *ᵥ a)) :
    CongruentMod L A B := by
  obtain ⟨t, ht⟩ : ∃ t : ℤ, (L : ℤ) ^ 2 = 1 + 8 * t := by
    obtain ⟨k, hk⟩ := hL
    obtain ⟨r, hr⟩ := Int.even_mul_succ_self k
    exact ⟨r, by rw [hk]; push_cast; linear_combination 4 * hr⟩
  have key : ∀ {A : MatrixFamily g ℤ}, CongruentMod 32 A 1 → ∀ b c, W ζ u ((32 : ℤ) • A *ᵥ b) ((L : ℤ) • c) =
      u (A *ᵥ (((L : ℤ) ^ 3) • c + (32 : ℤ) • b)) := by
    intro A hA b c
    obtain ⟨C, hC⟩ := matrix_congr_iff_exists_smul.1 hA
    obtain ⟨x, hx⟩ : ∃ x, x = A *ᵥ b := ⟨_, rfl⟩
    have e1 : A *ᵥ (((L : ℤ) ^ 3) • c + (32 : ℤ) • b) =
        (L : ℤ) • c + (32 : ℤ) • x + (4 * (2 * L) : ℤ) • (t • c + (4 * L ^ 2 : ℤ) • C *ᵥ c) := by
      have : (L : ℤ) ^ 3 = L + 8 * L * t := by linear_combination L * ht
      rw [mulVec_add, mulVec_smul, mulVec_smul, ← hx, hC, add_mulVec, one_mulVec, smul_mulVec]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      linear_combination (c i) * this
    rw [e1, ← hx, apply_add_four_mul_smul S, W]
    congr 1
    refine char_eq_of_congr S (L * toFamily2 x c - L * toFamily2 (C *ᵥ c) ((L : ℤ) • c + (32 : ℤ) • x)) ?_
    simp only [pairing_add_left4, pairing_add_right2, pairing_smul_left4, pairing_smul_right4, pairing_self3, pairing_antisymm x c]
    linear_combination (-(32 * L * toFamily2 x c)) * ht
  intro i j
  have := inj L hL S H h2 hP (x := (32 : ℤ) • A *ᵥ Pi.single j 1) (x' := (32 : ℤ) • B *ᵥ Pi.single j 1) (κ := κ)
    (fun c => by rw [key hA, key hB, e]) i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_single_one, col_apply, ← mul_sub] at this
  obtain ⟨k, hk⟩ := hL
  have c2 : IsCoprime (L : ℤ) 2 := ⟨1, -k, by rw [hk]; push_cast; ring⟩
  have hLCoprimeThirtyTwo : IsCoprime (L : ℤ) 32 := by simpa using c2.pow_right (n := 5)
  exact hLCoprimeThirtyTwo.dvd_of_dvd_mul_left this
end inj

end Siegel2.ValuationGaloisDescent
