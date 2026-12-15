/- Reading edition
Shows the zeroth coefficient of a Witt power is the power of the coefficient and that
truncated one-unit powers depend only on exponents modulo pᵐ. Then approximates perturbed
Witt products by a chart with controlled filtration levels.
-/

module
public import Q.SpecialSubvarieties.L.LocalPoleOrderFiltrationOnRatFunc
public import Q.SpecialSubvarieties.S.ShiftedTeichmullerVanishing

@[expose] public section

noncomputable section
namespace WittAuxiliary
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type*} [Field K] [CharP K p] {Φ : Filtration2 K} {τ : K}

namespace WittChartRepresentation

theorem pow_coeff_zero2 {S : Type*} [CommRing S] (a : WittVector p S) (r : ℕ) :
    (a ^ r).coeff 0 = a.coeff 0 ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, pow_succ, WittVector.mul_coeff_zero, ih]
theorem truncate_pow_eq_pow_mod {S : Type*} [CommRing S] [CharP S p] {m : ℕ} {v : WittVector p S}
    (hWitness : v.coeff 0 = 1) (a : ℕ) :
    WittVector.truncate (m + 1) (v ^ a) = WittVector.truncate (m + 1) (v ^ (a % p ^ m)) := by
  conv_lhs => rw [← Nat.div_add_mod a (p ^ m), pow_add, pow_mul]
  rw [map_mul, map_pow (WittVector.truncate (m + 1)) (v ^ p ^ m), truncate_pow_p_pow_eq_one hWitness, one_pow, one_mul]
omit [Fact p.Prime] in
theorem coeffFactor_eq_of_coeff_zero_eq_one {S : Type*} [CommRing S] (a : WittVector p S) (ha : a.coeff 0 = 1) :
    oneUnitWitt p (fun j => a.coeff j) = a :=
  WittVector.ext fun j => by rcases j with _ | j <;> simp [oneUnitWitt, ha]
end WittChartRepresentation

open WittChartRepresentation in
theorem exists_chart_of_filtered_perturbation (hΦ : Loc Φ τ) {m E : ℕ} {e : Fin n → ℕ} {i0 : Fin n} (he : ¬ p ∣ e i0)
    (hE : ∀ i, e i + m + 1 ≤ E) {Z : WittVector p K} {S η : Fin n → WittVector p K}
    (hDataZ : HasWittDegreeBound Φ 0 m Z) (hZCoeffZero : Z.coeff 0 = τ) (hS : ∀ i, HasWittDegreeBound Φ 0 m (S i))
    (hS0 : ∀ i, Φ.U ((S i).coeff 0)) (hη : ∀ i, HasWittDegreeBound Φ (-(E : ℤ)) m (η i)) :
    ∃ y : V n → K, (∀ i, y (i, 0) ∈ Φ.F (-(e i : ℤ))) ∧
      (∀ i j, 1 ≤ j → j ≤ m → y (i, j) ∈ Φ.F (copyTailWeight p i0 (i, j))) ∧
      ∀ i, WittVector.truncate (m + 1) (Z ^ e i * S i + η i) =
        WittVector.truncate (m + 1) (chart2 p e i0 y i) := by
  have hp : p.Prime := Fact.out
  have hm := hΦ.mono
  have hτ := hΦ.ne
  obtain ⟨u, hZEq, huSpec⟩ : ∃ u, Z = WittVector.teichmuller p τ * u ∧
      u = WittVector.teichmuller p τ⁻¹ * Z :=
    ⟨_, by rw [← mul_assoc, ← map_mul (WittVector.teichmuller p), mul_inv_cancel₀ hτ, map_one,
      one_mul], rfl⟩
  have hu0 : u.coeff 0 = 1 := by rw [huSpec, teichmuller_mul_coeff2]; simp [hZCoeffZero, hτ]
  have hu1 : HasWittDegreeBound Φ 1 m u := by rw [huSpec]; exact (HasWittDegreeBound.mul (HasWittDegreeBound.teichmuller2 hΦ.inv) hDataZ).of_eq2 (add_zero 1)
  have huProp : WittFilteredShifted Φ 0 m u := fun j hj => by
    rcases j with _ | j
    · simpa [hu0] using Φ.one
    · exact hm (mul_le_mul_of_nonneg_right (by omega) (by positivity)) (hu1 _ hj)
  obtain ⟨c, hc⟩ : ∃ c : Fin n → K, ∀ i, c i = (Z ^ e i * S i + η i).coeff 0 := ⟨_, fun _ => rfl⟩
  have hq : ∀ i, Φ.U ((S i).coeff 0 + (η i).coeff 0 * τ⁻¹ ^ e i) := fun i =>
    hΦ.loc _ _ (hS0 i) (hm (by have := hE i; simp only [pow_zero, mul_one]; omega)
      (Φ.mul (hη i 0 (Nat.zero_le _)) (Φ.pow hΦ.inv (e i))))
  have hc' : ∀ i, c i = τ ^ e i * ((S i).coeff 0 + (η i).coeff 0 * τ⁻¹ ^ e i) := fun i => by
    rw [hc, WittVector.add_coeff_zero, WittVector.mul_coeff_zero, pow_coeff_zero2, hZCoeffZero]
    linear_combination (-(η i).coeff 0) * mul_inv_cancel₀ (pow_ne_zero (e i) hτ)
  have hcNeZero : ∀ i, c i ≠ 0 := fun i => by rw [hc' i]; exact mul_ne_zero (pow_ne_zero _ hτ) (hq i).1
  obtain ⟨B, hBDef⟩ : ∃ B : _ → WittVector p K,
      ∀ i, B i = WittVector.teichmuller p (c i)⁻¹ * (Z ^ e i * S i + η i) := ⟨_, fun _ => rfl⟩
  have hAB : ∀ i, Z ^ e i * S i + η i = WittVector.teichmuller p (c i) * B i := fun i => by
    rw [hBDef i, ← mul_assoc, ← map_mul (WittVector.teichmuller p), mul_inv_cancel₀ (hcNeZero i),
      map_one, one_mul]
  have hB0 : ∀ i, (B i).coeff 0 = 1 := fun i => by
    rw [hBDef i, teichmuller_mul_coeff2, ← hc i]; simp [hcNeZero i]
  obtain ⟨G, hGDef⟩ : ∃ G : _ → WittVector p K, ∀ i, G i =
      WittVector.teichmuller p (τ ^ e i * (c i)⁻¹) * S i +
        WittVector.teichmuller p (c i)⁻¹ * η i * u ^ (p ^ m * e i - e i) := ⟨_, fun _ => rfl⟩
  have hpe : ∀ k : ℕ, k + (p ^ m * k - k) = p ^ m * k := fun k =>
    Nat.add_sub_of_le (Nat.le_mul_of_pos_left k (pow_pos hp.pos m))
  have hTruncEq : ∀ i, WittVector.truncate (m + 1) (B i) =
      WittVector.truncate (m + 1) (u ^ e i * G i) := fun i => by
    have e1 : B i = WittVector.teichmuller p (τ ^ e i * (c i)⁻¹) * u ^ e i * S i +
        WittVector.teichmuller p (c i)⁻¹ * η i := by
      simp only [hBDef i, hZEq, mul_pow, ← map_pow, map_mul]; ring
    have e2 : u ^ e i * G i = WittVector.teichmuller p (τ ^ e i * (c i)⁻¹) * u ^ e i * S i +
        WittVector.teichmuller p (c i)⁻¹ * η i * (u ^ p ^ m) ^ e i := by
      rw [← pow_mul, ← hpe (e i), pow_add, hGDef i]; ring
    rw [e1, e2, map_add, map_add, map_mul (WittVector.truncate (m + 1))
      (WittVector.teichmuller p (c i)⁻¹ * η i), map_pow, truncate_pow_p_pow_eq_one hu0, one_pow, mul_one]
  have hGCoeffZero : ∀ i, (G i).coeff 0 = 1 := fun i => by
    simpa [hB0, WittVector.mul_coeff_zero, pow_coeff_zero2, hu0] using
      (truncate_eq_iff_coeff.1 (hTruncEq i) 0 (Nat.zero_le m)).symm
  have hGProp : ∀ i, HasWittDegreeBound Φ 0 m (G i) := fun i => by
    rw [hGDef i]
    refine (HasWittDegreeBound.mul (HasWittDegreeBound.teichmuller2 (γ := 0) ?_) (hS i)).add ((WittFilteredShifted.toI hm
      (WittFilteredShifted.mul hm (HasWittDegreeBound.toR hm (HasWittDegreeBound.mul (HasWittDegreeBound.teichmuller2 (γ := e i) ?_) (hη i))) (WittFilteredShifted.pow hm huProp _))).mono
        hm (by have := hE i; omega))
    · rw [hc' i, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hτ), one_mul]
      exact (hq i).2.2
    · rw [hc' i, mul_inv, ← inv_pow]; simpa using Φ.mul (Φ.pow hΦ.inv (e i)) (hq i).2.2
  obtain ⟨a, -, ha⟩ := Nat.exists_mul_mod_eq_of_coprime 1
    (Nat.Coprime.pow_right m ((Nat.Prime.coprime_iff_not_dvd hp).2 he).symm) (pow_pos hp.pos m).ne'
  obtain ⟨R, hRDef⟩ : ∃ R, R = G i0 ^ a := ⟨_, rfl⟩
  have hRCoeffZero : R.coeff 0 = 1 := by rw [hRDef, pow_coeff_zero2, hGCoeffZero, one_pow]
  have hRI : HasWittDegreeBound Φ 0 m R := by rw [hRDef]; simpa using HasWittDegreeBound.pow (hGProp i0) a
  obtain ⟨v, hvDef⟩ : ∃ v, v = u * R := ⟨_, rfl⟩
  have hTruncPow : WittVector.truncate (m + 1) (v ^ e i0) = WittVector.truncate (m + 1) (B i0) := by
    rw [hTruncEq i0, hvDef, mul_pow, map_mul, map_mul, hRDef, ← pow_mul', truncate_pow_eq_pow_mod (hGCoeffZero i0), ha,
      ← truncate_pow_eq_pow_mod (hGCoeffZero i0), pow_one]
  obtain ⟨D, hDDef⟩ : ∃ D : _ → WittVector p K, ∀ i, D i = G i * R ^ (p ^ m * e i - e i) :=
    ⟨_, fun _ => rfl⟩
  have hTruncMul : ∀ i, WittVector.truncate (m + 1) (v ^ e i * D i) =
      WittVector.truncate (m + 1) (B i) := fun i => by
    have hPowMulEq : v ^ e i * D i = u ^ e i * G i * (R ^ p ^ m) ^ e i := by
      rw [← pow_mul, ← hpe (e i), pow_add, hvDef, hDDef i]; ring
    rw [hPowMulEq, hTruncEq i, map_mul (WittVector.truncate (m + 1)) (u ^ e i * G i),
      map_pow (WittVector.truncate (m + 1)) (R ^ p ^ m), truncate_pow_p_pow_eq_one hRCoeffZero, one_pow, mul_one]
  obtain ⟨y, hy0, hyCoeff, hyi⟩ : ∃ y : V n → K, (∀ i, y (i, 0) = c i) ∧
      (∀ j, j ≠ 0 → y (i0, j) = v.coeff j) ∧
      (∀ i j, i ≠ i0 → j ≠ 0 → y (i, j) = (D i).coeff j) :=
    ⟨fun x => if x.2 = 0 then c x.1 else if x.1 = i0 then v.coeff x.2 else (D x.1).coeff x.2,
      fun i => by simp, fun j hj => by simp [hj], fun i j hi hj => by simp [hi, hj]⟩
  have hRecon : ∀ i (w : WittVector p K), w.coeff 0 = 1 →
      (∀ j, j ≠ 0 → y (i, j) = w.coeff j) → oneUnitWitt p (fun j => y (i, j)) = w := fun i w hw h =>
    WittVector.ext fun j => by rcases j with _ | j <;> simp [oneUnitWitt, hw, h]
  have hv1 := hRecon i0 v (by rw [hvDef, WittVector.mul_coeff_zero, hu0, hRCoeffZero, one_mul]) hyCoeff
  refine ⟨y, fun i => by rw [hy0, hc' i]; simpa using Φ.mul (Φ.pow hΦ.mem (e i)) (hq i).2.1,
    fun i j hj1 hjm => ?_, fun i => ?_⟩
  · have hj0 : j ≠ 0 := by omega
    by_cases hi : i = i0
    · rw [hi, hyCoeff j hj0, hvDef]; simpa [copyTailWeight, hj0] using HasWittDegreeBound.mul hu1 hRI j hjm
    · rw [hyi i j hi hj0, hDDef i]
      simpa [copyTailWeight, hi] using (hGProp i).mul (HasWittDegreeBound.pow hRI _) j hjm
  · rw [hAB i, map_mul]
    unfold chart2
    by_cases hi : i = i0
    · subst hi
      rw [← hTruncPow, if_pos rfl, mul_one, hy0, hv1, map_mul]
    · rw [← hTruncMul i, if_neg hi, hy0, hv1, hRecon i (D i) (by
        rw [hDDef i, WittVector.mul_coeff_zero, pow_coeff_zero2, hGCoeffZero, hRCoeffZero, one_pow, one_mul])
          (fun j hj => hyi i j hi hj), mul_assoc,
        map_mul (WittVector.truncate (m + 1)) (WittVector.teichmuller p (c i))]
end WittAuxiliary
