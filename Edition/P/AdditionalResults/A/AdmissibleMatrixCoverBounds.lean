/- Reading edition
Defines a determinant condition and combines matrix restrictions with weighted convolution
estimates to cover admissible matrices by at most 577 subspaces.
-/

module
public import P.AdditionalResults.D.DeterminantDegreesAndTranslationPowers

@[expose] public section

open ArithmeticResults UpperHalfPlane Matrix Module Real
open scoped MatrixGroups Classical

namespace LargeGaloisImages.H

theorem exists_large_prime_nonsquare {n : ℕ} (h : Squarefree n) (n1 : n ≠ 1) (B : ℕ) : ∃ q > B, q.Prime ∧ ¬IsSquare ((n : ℤ) : ZMod q) := by
  obtain ⟨l, hl, m, rfl⟩ := Nat.exists_prime_and_dvd n1
  have co := Nat.coprime_of_squarefree_mul h
  have m0 : m ≠ 0 := right_ne_zero_of_mul h.ne_zero
  have := Fact.mk hl
  obtain ⟨k, r, hKNeZero, hRCoprime, hRModEq, hRSpec⟩ : ∃ k r : ℕ, k ≠ 0 ∧ r.Coprime k ∧ r ≡ 1 [MOD 4 * m] ∧
      ∀ q, q % 4 = 1 → q ≡ r [MOD k] → jacobiSym l q = -1 := by
    by_cases e : l = 2
    · subst e
      obtain ⟨s, rfl⟩ := co.odd_of_left
      refine ⟨8, 1 + 4 * (2 * s + 1), by norm_num, Nat.Coprime.pow_right 3 (Nat.coprime_two_right.2 (by grind)),
        by simp [Nat.ModEq], fun q a b => ?_⟩
      rw [jacobiSym.mod_right' 2 (by grind), show q % (4 * 2) = 5 by unfold Nat.ModEq at b; omega]
      norm_num
    obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod l) (by rwa [ZMod.ringChar_zmod_n])
    obtain ⟨r, r1, r2⟩ := Nat.chineseRemainder (n := l) (m := 4 * m)
      ((Nat.Coprime.pow_right 2 ((Nat.coprime_primes hl Nat.prime_two).2 e)).mul_right co) a.val 1
    have hRCastEq : (r : ZMod l) = a := ((ZMod.natCast_eq_natCast_iff _ _ _).2 r1).trans (ZMod.natCast_zmod_val a)
    refine ⟨l, r, hl.ne_zero, (hl.coprime_iff_not_dvd.2 fun d => ha ?_).symm, r2, fun q a b => ?_⟩
    · rw [← hRCastEq, (ZMod.natCast_eq_zero_iff _ _).2 d]; exact .zero
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four' (hl.odd_of_ne_two e) a,
        ZMod.nonsquare_iff_jacobiSym_eq_neg_one, Int.cast_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).2 b, hRCastEq]
      exact ha
  obtain ⟨q, hQGt, hQPrime, hQModEq⟩ := Nat.forall_exists_prime_gt_and_modEq B (q := k * (4 * m)) (a := r) (by positivity)
    (hRCoprime.mul_right (Nat.coprime_of_mul_modEq_one 1 (by simpa using hRModEq)))
  have a := (hQModEq.of_mul_left k).trans hRModEq
  have b : q % 4 = 1 := a.of_mul_right m
  refine ⟨q, hQGt, hQPrime, ZMod.nonsquare_of_jacobiSym_eq_neg_one ?_⟩
  rw [Nat.cast_mul, jacobiSym.mul_left, hRSpec q b (hQModEq.of_mul_right _), jacobiSym.mod_right' m (by grind), a,
    Nat.mod_eq_of_lt (by omega), jacobiSym.one_right, mul_one]

variable {p : ℕ} [Fact p.Prime] {φ A B : ModMatrix p} {P Q : SixthRootPoint} {X : EntrywiseBound}

theorem CommutesUpToScalar.mul (a : CommutesUpToScalar φ A) (b : CommutesUpToScalar φ B) : CommutesUpToScalar φ (A * B) := by
  obtain ⟨c, a⟩ := a
  obtain ⟨d, b⟩ := b
  exact ⟨d * c, by rw [mul_assoc, b, mul_smul_comm, ← mul_assoc, a, smul_mul_assoc, smul_smul, mul_assoc]⟩

theorem CommutesUpToScalar.adjugate2 (n : φ ≠ 0) (d : A.det ≠ 0) (a : CommutesUpToScalar φ A) : CommutesUpToScalar φ A.adjugate := by
  obtain ⟨c, a⟩ := a
  have := congrArg (A.adjugate * · * A.adjugate) a
  simp only [← mul_assoc, adjugate_mul, mul_smul_comm, smul_mul_assoc, one_mul] at this
  rw [mul_assoc _ A, mul_adjugate, mul_smul_one, smul_comm, smul_right_inj d] at this
  refine ⟨c⁻¹, (eq_inv_smul_iff₀ fun z => n ?_).2 this.symm⟩
  rwa [z, zero_smul, ((isUnit_iff_isUnit_det A).2 d.isUnit).mul_right_eq_zero] at a

theorem CommutesUpToScalar.of_smul2 {k : ZMod p} (h : k ≠ 0) (a : CommutesUpToScalar φ (k • A)) : CommutesUpToScalar φ A :=
  a.imp fun c e => smul_right_injective _ h (by simpa [smul_comm k c] using e)

def IsAdmissibleDeterminant (φ A : ModMatrix p) (D : ℤ) : Prop :=
  ¬(p : ℤ) ∣ D ∧ CommutesUpToScalar φ A ∨ φ.det = 0 ∧ (p : ℤ) ∣ D ∧ ¬(p : ℤ) ^ 2 ∣ D ∧ ∃ c : ZMod p, A = c • φ

theorem IsAdmissibleDeterminant.det (t : IsAdmissibleDeterminant φ A X.det) (h : 0 < X.det) : X.det = (if (p : ℤ) ∣ X.det then p else 1) * detCoprimePart p X := by
  have hp := (Fact.out : p.Prime)
  have e := det_eq_prime_pow_mul_primeToPart p h
  generalize X.det.natAbs.factorization p = a at e
  have n : ¬(p : ℤ) ∣ detCoprimePart p X := mt Int.natCast_dvd_natCast.1 (Nat.not_dvd_ordCompl hp (Int.natAbs_ne_zero.2 h.ne'))
  generalize detCoprimePart p X = m at e n
  rw [e] at t ⊢
  obtain _ | _ | a := a
  · simp [n]
  · simp
  · have : (p : ℤ) ^ 2 ∣ (p ^ (a + 1 + 1) * m : ℕ) := ⟨p ^ a * m, by push_cast; ring⟩
    exact (t.elim (·.1 ((dvd_pow_self _ two_ne_zero).trans this)) (·.2.2.1 this)).elim

theorem ite_six_div_sqrt_le {t a : ℝ} (a0 : 0 < a) (h : 1 ≤ t * a ^ 2) (c : Prop) : (if c then 6 / √t else 0) ≤ 6 * a := by
  split_ifs
  · rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left (inv_le_of_inv_le₀ a0 (le_sqrt_of_sq_le ?_)) (by norm_num)
    rwa [inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
  · positivity

theorem exists_nat_le_le_two_mul {r : ℝ} (h : 1 ≤ r) : ∃ n : ℕ, 1 ≤ n ∧ n ≤ r ∧ r ≤ 2 * n :=
  ⟨⌊r⌋₊, (Nat.one_le_floor_iff _).2 h, Nat.floor_le (by linarith), by
    have : (1 : ℝ) ≤ ⌊r⌋₊ := Nat.one_le_cast.2 ((Nat.one_le_floor_iff _).2 h)
    linarith [Nat.lt_floor_add_one r]⟩

def CoveredByBoundedSubspaces (τ τ' : ℍ) (S : Set (ModMatrix p)) (ε : ℝ) : Prop := ∃ (i y n : ℕ) (T : Finset (Sub p)), 1 ≤ n ∧ n ^ 4 ≤ y ∧
  y ≤ p ^ (4 - i) ∧ T.card ≤ 577 ∧ (∀ U ∈ T, IsAdmissibleSubspace i U ∧ 1 + weightedIsogenySum i y U τ τ' ≤ n * ε) ∧ ∀ M ∈ S, ∃ U ∈ T, M ∈ U

theorem CoveredByBoundedSubspaces.mono {τ τ' : ℍ} {S S' : Set (ModMatrix p)} {ε ε' : ℝ} (h : CoveredByBoundedSubspaces τ τ' S ε) (s : S' ⊆ S) (e : ε ≤ ε') :
    CoveredByBoundedSubspaces τ τ' S' ε' :=
  let ⟨i, y, n, T, a, b, c, d, f, g⟩ := h
  ⟨i, y, n, T, a, b, c, d, fun U u => ⟨(f U u).1, (f U u).2.trans (by gcongr)⟩, fun M m => g M (s m)⟩

def admissibleReductionSet (φ B : ModMatrix p) (X : EntrywiseBound) (τ τ' : ℍ) : Set (ModMatrix p) :=
  {M | M.det ≠ 0 ∧ CommutesUpToScalar φ (B⁻¹ * M) ∧ (IsMobiusTransform X τ τ' → ¬(p : ℤ) ∣ X.det →
    (reduceMod p X.adjugate * M) ^ 24 = (X.det : ZMod p) ^ 12 • 1 ∧ ∀ k : ZMod p, reduceMod p X.adjugate * M ≠ k • 1)}

theorem pair2 (hp : 37 ≤ p) (n0 : φ ≠ 0) (t0 : φ.trace = 0) {τ τ' : ℍ} (cm : WithoutComplexMultiplication2 τ) (d : B.det ≠ 0)
    (h : (∀ Y, ¬IsMobiusTransform Y τ τ') ∨ IsPrimitiveMatrix X ∧ IsMobiusTransform X τ τ') :
    CoveredByBoundedSubspaces τ τ' (admissibleReductionSet φ B X τ τ')
      (50 / primeWeight2 φ + if IsMobiusTransform X τ τ' ∧ IsAdmissibleDeterminant φ (B⁻¹ * reduceMod p X) X.det then
        50 / p ^ (1 / 12 : ℝ) * (detCoprimePart p X : ℝ) ^ (-1 / 4 : ℝ) else 0) := by
  obtain ⟨W, V, a, b, c, f, k⟩ := la hp n0 t0 ((X.det : ZMod p) ^ 12)
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (by omega)
  have d1 : (1 : ModMatrix p).det ≠ 0 := by simp
  have on : ∀ A : ModMatrix p, A = B * (B⁻¹ * A) * 1 := fun A => by
    rw [mul_one, mul_nonsing_inv_cancel_left _ _ d.isUnit]
  have hDetMulNe : ∀ A : ModMatrix p, A.det ≠ 0 → (B⁻¹ * A).det ≠ 0 := fun A h => by simp [h, d]
  obtain ⟨r, hr, r1⟩ : ∃ r : ℝ, (p : ℝ) = r ^ 12 ∧ 1 ≤ r :=
    ⟨_, (rpow_inv_natCast_pow (by linarith) (by norm_num)).symm, one_le_rpow p1 (by positivity)⟩
  have hPowEq : ∀ (k : ℕ) (s : ℝ), 12 * s = k → (p : ℝ) ^ s = r ^ k := fun k s e => by
    rw [hr, ← rpow_natCast, ← rpow_mul (by linarith), ← rpow_natCast, ← e]; norm_num
  obtain ⟨i, κ, hi, hκ, hKappaEq, hRestSpec⟩ : ∃ i κ : ℕ, (if φ.det = 0 then 3 else 2) = i ∧ primeWeight2 φ = r ^ (3 * κ) ∧ 4 - i = κ ∧
      (κ = 1 ∧ φ.det = 0 ∨ κ = 2 ∧ φ.det ≠ 0) := by
    unfold primeWeight2
    split_ifs with z
    exacts [⟨_, 1, rfl, hPowEq _ _ (by norm_num), rfl, .inl ⟨rfl, z⟩⟩, ⟨_, 2, rfl, hPowEq _ _ (by norm_num), rfl, .inr ⟨rfl, z⟩⟩]
  rw [hi] at c
  rw [hκ, hPowEq 1 _ (by norm_num), pow_one]
  have hCountBound : ∀ (y n : ℕ) (ε : ℝ), 1 ≤ n → n ^ 4 ≤ y → y ≤ p ^ κ → (∀ U ∈ W, 1 + weightedIsogenySum i y (conjugateSubspace B 1 U) τ τ' ≤ n * ε) →
      CoveredByBoundedSubspaces τ τ' {M | M.det ≠ 0 ∧ CommutesUpToScalar φ (B⁻¹ * M)} ε := fun y n ε a1 a2 a3 hUBound =>
    ⟨i, y, n, W.image (conjugateSubspace B 1), a1, a2, hKappaEq ▸ a3, Finset.card_image_le.trans (by omega),
      Finset.forall_mem_image.2 fun U u => ⟨schemeClass_modularAction d d1 (c U u).1, hUBound U u⟩, fun M m =>
        (k _ (hDetMulNe _ m.1) m.2).1.elim fun U u => ⟨_, Finset.mem_image_of_mem _ u.1, on M ▸ (mul_mul_mem_modularAction_iff d d1).2 u.2⟩⟩
  obtain ⟨n, n1, hSquareLe, hValOne37⟩ := exists_nat_le_le_two_mul (one_le_pow₀ r1 (n := 3 * κ))
  have gen : ∀ t : ℝ, 0 ≤ t → (∀ U ∈ W, weightedIsogenySum i (p ^ κ) (conjugateSubspace B 1 U) τ τ' ≤ 24 + 12 * (r ^ (3 * κ) * t)) →
      CoveredByBoundedSubspaces τ τ' {M | M.det ≠ 0 ∧ CommutesUpToScalar φ (B⁻¹ * M)} (50 / r ^ (3 * κ) + 24 * t) := fun t t1 m =>
    hCountBound _ n _ n1 (by
      have := pow_le_pow_left₀ (by positivity) hSquareLe 4
      rw [← pow_mul, show 3 * κ * 4 = 12 * κ by ring, pow_mul, ← hr] at this
      exact_mod_cast this) le_rfl fun U u => by
      have : 25 ≤ n * (50 / r ^ (3 * κ)) := by rw [mul_div_assoc', le_div_iff₀ (by positivity)]; linarith
      linarith [m U u, mul_le_mul_of_nonneg_right hValOne37 t1]
  rcases h with h | ⟨pr, h⟩
  · exact (gen 0 le_rfl fun U u => by simp [convolveMatrix_eq_zero_of_no_compat h]).mono (fun M m => ⟨m.1, m.2.1⟩) (by simp [h X])
  have D1 : (1 : ℝ) ≤ X.det := by exact_mod_cast h.1
  have hSqrtEq : √((p ^ κ : ℕ) : ℝ) = r ^ (6 * κ) := by
    rw [Nat.cast_pow, hr, sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]; ring
  have hSubBound := fun U : Sub p => convolveMatrix_le_of_affineCompatible (i := i) (y := p ^ κ) (U := conjugateSubspace B 1 U) cm pr h (Nat.one_le_pow _ _ (by omega)) (hKappaEq ▸ le_rfl)
  rw [hSqrtEq] at hSubBound
  simp only [hKappaEq, Nat.cast_pow, div_self (show (p : ℝ) ^ κ ≠ 0 by positivity), one_mul] at hSubBound
  rw [on (reduceMod p X), hr] at hSubBound
  simp only [mul_mul_mem_modularAction_iff d d1, isOrthoToGenerators_action_iff d d1] at hSubBound
  replace hSubBound : ∀ U : Sub p, weightedIsogenySum i (p ^ κ) (conjugateSubspace B 1 U) τ τ' ≤ 12 + (if B⁻¹ * reduceMod p X ∈ U then 6 / √(X.det / r ^ (6 * κ))
      else 0) + if OrthogonalToSubspace U (B⁻¹ * reduceMod p X) then 6 / √(X.det * r ^ (6 * κ) / (r ^ 12) ^ 2) else 0 :=
    fun U => by convert hSubBound U
  have hDetModNe : ¬(p : ℤ) ∣ X.det → (reduceMod p X).det ≠ 0 := fun z => det_reduce p X ▸ mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 z
  have hDvdLe : (p : ℤ) ∣ X.det → r ^ 12 ≤ X.det := fun z => by rw [← hr]; exact_mod_cast Int.le_of_dvd h.1 z
  have rk : r ^ (6 * κ) ≤ r ^ 12 := pow_le_pow_right₀ r1 (by omega)
  by_cases ty : IsAdmissibleDeterminant φ (B⁻¹ * reduceMod p X) X.det
  swap
  · refine (gen 0 le_rfl fun U u => (hSubBound U).trans ?_).mono (fun M m => ⟨m.1, m.2.1⟩) (by simp [ty])
    by_cases z : (p : ℤ) ∣ X.det
    · have := ite_six_div_sqrt_le (t := X.det / r ^ (6 * κ)) one_pos (by
        rw [one_pow, mul_one, le_div_iff₀ (by positivity)]; linarith [hDvdLe z]) (B⁻¹ * reduceMod p X ∈ U)
      by_cases hDetLe7 : OrthogonalToSubspace U (B⁻¹ * reduceMod p X)
      · have := ite_six_div_sqrt_le (t := X.det * r ^ (6 * κ) / (r ^ 12) ^ 2) one_pos (by
          rw [one_pow, mul_one, le_div_iff₀ (by positivity), one_mul]
          rcases hRestSpec with ⟨-, e⟩ | ⟨rfl, -⟩
          · have : (p : ℝ) ^ 2 ≤ X.det := by
              exact_mod_cast Int.le_of_dvd h.1 (by_contra fun w => ty (.inr ⟨e, z, w, (c U u).2.2 e _ hDetLe7⟩))
            exact (hr ▸ this).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ r1))
          · exact sq (r ^ 12) ▸ mul_le_mul_of_nonneg_right (hDvdLe z) (by positivity)) (OrthogonalToSubspace U (B⁻¹ * reduceMod p X))
        linarith
      · rw [if_neg hDetLe7]; linarith
    · have := not_or.1 fun w => ty (.inl ⟨z, (c U u).2.1 _ (hDetMulNe _ (hDetModNe z)) w⟩)
      rw [if_neg this.1, if_neg this.2]; norm_num
  rw [if_pos ⟨h, ty⟩]
  have hDetCast := congrArg (Int.cast (R := ℝ)) (ty.det h.1)
  have hOrdComplPos : (0 : ℝ) < detCoprimePart p X := Nat.cast_pos.2 (Nat.ordCompl_pos p (Int.natAbs_ne_zero.2 h.1.ne'))
  obtain ⟨s, hs, s0, s1⟩ : ∃ s : ℝ, (detCoprimePart p X : ℝ) ^ (-1 / 4 : ℝ) = s ∧ 0 < s ∧ detCoprimePart p X * s ^ 4 = 1 := ⟨_, rfl, by positivity, by
    rw [← rpow_natCast, ← rpow_mul hOrdComplPos.le]; norm_num [rpow_neg_one, hOrdComplPos.ne']⟩
  rw [hs]
  rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Nat.cast_ite, Nat.cast_one, hr] at hDetCast
  generalize (detCoprimePart p X : ℝ) = m at hDetCast hOrdComplPos s1
  have hRPos : 0 < r := by linarith
  rcases le_total (r * s) 1 with l | l
  · refine (gen (s ^ 2) (by positivity) fun U u => (hSubBound U).trans ?_).mono (fun M m => ⟨m.1, m.2.1⟩) (by
      rw [add_le_add_iff_left, div_mul_eq_mul_div, le_div_iff₀ hRPos]; nlinarith)
    have a0 : 0 < r ^ (3 * κ) * s ^ 2 := by positivity
    have := ite_six_div_sqrt_le (t := X.det / r ^ (6 * κ)) a0 (by
      rw [show X.det / r ^ (6 * κ) * (r ^ (3 * κ) * s ^ 2) ^ 2 = X.det * s ^ 4 by field_simp; ring, hDetCast, mul_assoc, s1]
      split_ifs <;> simp [one_le_pow₀ r1]) (B⁻¹ * reduceMod p X ∈ U)
    by_cases hDetLe7 : OrthogonalToSubspace U (B⁻¹ * reduceMod p X)
    · have := ite_six_div_sqrt_le (t := X.det * r ^ (6 * κ) / (r ^ 12) ^ 2) a0 (by
        rcases hRestSpec with ⟨rfl, e⟩ | ⟨rfl, e⟩
        · rw [hDetCast, if_pos (by_contra fun z => hDetMulNe _ (hDetModNe z) (((c U u).2.2 e _ hDetLe7).elim fun t w => by simp [w, e])), ← s1]
          exact le_of_eq (by field_simp; ring)
        · rw [hDetCast, if_neg (ty.resolve_right fun w => e w.1).1, one_mul, ← s1]
          exact le_of_eq (by field_simp; ring)) (OrthogonalToSubspace U (B⁻¹ * reduceMod p X))
      linarith
    · rw [if_neg hDetLe7]; linarith
  obtain ⟨n, n1, hSquareLe, hValOne37⟩ := exists_nat_le_le_two_mul (one_le_pow₀ r1 (n := 2))
  have hNPowLe : (n : ℝ) ^ 4 ≤ r ^ 8 := (pow_le_pow_left₀ (by positivity) hSquareLe 4).trans_eq (by ring)
  have hNPowLeP : n ^ 4 ≤ p := by exact_mod_cast (hNPowLe.trans (pow_le_pow_right₀ r1 (by norm_num))).trans_eq hr.symm
  have hOneLeN : (1 : ℝ) ≤ n := Nat.one_le_cast.2 n1
  have hSqrtNPow : √((n ^ 4 : ℕ) : ℝ) = n ^ 2 := by
    rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]; push_cast; ring
  have fin : (25 : ℝ) ≤ n * (50 / r ^ (3 * κ) + 50 / r * s) := by
    have : 25 ≤ n * (50 / r * s) := by
      rw [div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ hRPos]
      nlinarith [mul_le_mul_of_nonneg_right hValOne37 s0.le]
    exact this.trans (by gcongr; exact le_add_of_nonneg_left (by positivity))
  have hNSixLe : (n : ℝ) ^ 6 ≤ r ^ 12 := (pow_le_pow_left₀ (by positivity) hSquareLe 6).trans_eq (by ring)
  have hDetLe7 : ∀ (j : ℕ) (c : Prop), r ^ 12 * (p : ℝ) ^ 2 ≤ X.det * (p ^ j) ^ 2 →
      ((n ^ 4 : ℕ) : ℝ) / p ^ j * (if c then 6 / √(X.det * n ^ 2 / p ^ 2) else 0) ≤ 6 := fun j c w =>
    (mul_le_mul_of_nonneg_left (ite_six_div_sqrt_le (a := p ^ j / n ^ 4) (by positivity) (by
      rw [div_pow, div_mul_div_comm, one_le_div (by positivity)]
      calc (p : ℝ) ^ 2 * (n ^ 4) ^ 2 = n ^ 6 * p ^ 2 * n ^ 2 := by ring
        _ ≤ (X.det : ℝ) * (p ^ j) ^ 2 * n ^ 2 := by gcongr ?_ * _; exact le_trans (by gcongr) w
        _ = _ := by ring) c) (by positivity)).trans_eq (by push_cast; field_simp)
  rcases ty with ⟨z, nm⟩ | ⟨e, z, -⟩
  · have x := hDetModNe z
    refine ⟨2, n ^ 4, n, V.image (conjugateSubspace (reduceMod p X) 1), n1, le_rfl, hNPowLeP.trans (Nat.le_self_pow (by omega) p),
      Finset.card_image_le.trans b, Finset.forall_mem_image.2 fun U u => ⟨schemeClass_modularAction x d1 (f U u).1, ?_⟩, fun M m => ?_⟩
    · have := convolveMatrix_le_of_affineCompatible (i := 2) (y := n ^ 4) (U := conjugateSubspace (reduceMod p X) 1 U) cm pr h (Nat.one_le_pow _ _ n1)
        (hNPowLeP.trans (Nat.le_self_pow (by omega) p))
      rw [if_neg fun w => (f U u).2 ((mul_mul_mem_modularAction_iff x d1).1 (by rwa [mul_one, mul_one])), hSqrtNPow] at this
      linarith [hDetLe7 (4 - 2) (OrthogonalToSubspace (conjugateSubspace (reduceMod p X) 1 U) (reduceMod p X)) (by
        rw [← hr]; exact le_trans (by rw [← pow_succ', ← pow_mul]; exact pow_le_pow_right₀ p1 (by norm_num))
          (le_mul_of_one_le_left (by positivity) D1))]
    · obtain ⟨U, u, w⟩ := (k _ (by simp [reduce_adjugate, det_adjugate, x, m.1]) (CommutesUpToScalar.of_smul2 (k := (B⁻¹).det) (by simp [d]) (by
        have := (nm.adjugate2 n0 (hDetMulNe _ x)).mul m.2.1
        rwa [adjugate_mul_distrib, mul_assoc, ← mul_assoc _ B⁻¹, adjugate_mul, smul_one_mul, mul_smul_comm,
          ← reduce_adjugate] at this))).2 (m.2.2 h z).1 (m.2.2 h z).2
      refine ⟨_, Finset.mem_image_of_mem _ u, (Submodule.smul_mem_iff _ x).1 ?_⟩
      have := (mul_mul_mem_modularAction_iff x d1).2 w
      rwa [mul_one, ← mul_assoc, reduce_adjugate, mul_adjugate, smul_one_mul] at this
  · obtain rfl : κ = 1 := (hRestSpec.resolve_right (·.2 e)).1
    refine (hCountBound _ n _ n1 le_rfl (by rwa [pow_one]) fun U u => ?_).mono (fun M m => ⟨m.1, m.2.1⟩) le_rfl
    have := convolveMatrix_le_of_affineCompatible (i := i) (y := n ^ 4) (U := conjugateSubspace B 1 U) cm pr h (Nat.one_le_pow _ _ n1) (by rwa [hKappaEq, pow_one])
    rw [hSqrtNPow, hKappaEq] at this
    linarith [hDetLe7 1 (OrthogonalToSubspace (conjugateSubspace B 1 U) (reduceMod p X)) (by rw [pow_one]; gcongr; exact hDvdLe z),
      ite_six_div_sqrt_le (t := X.det / n ^ 2) one_pos (by
        rw [one_pow, mul_one, one_le_div (by positivity)]
        exact (pow_le_pow_right₀ hOneLeN (by norm_num)).trans (hNSixLe.trans (hDvdLe z))) (reduceMod p X ∈ conjugateSubspace B 1 U)]

end LargeGaloisImages.H
