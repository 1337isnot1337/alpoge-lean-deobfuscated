/- Reading edition
Constructs a single translated group element whose images under finitely many additive
maps simultaneously exceed a prescribed valuation threshold depending on the number of
maps.
-/

module
public import P.Arithmetic.G.GaloisOrbitInterpolationStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.Loc
open NumberField IsDedekindDomain ArithmeticCore.UniformSelection.Core

variable {L : Type} [Field L] [NumberField L]

theorem Valuation4.not_add_le_of_le_of_not_le {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) {x y : L} {s : Γ} (hx : v x ≤ s) (hy : ¬ v y ≤ s) : ¬ v (x + y) ≤ s := by
  intro h
  apply hy
  have hxy : x + y - x = y := by ring
  calc v y = v (x + y - x) := by rw [hxy]
    _ ≤ max (v (x + y)) (v x) := v.map_sub _ _
    _ ≤ s := max_le h hx

theorem mul_le_mul_left_of_le {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (a : Γ) {b c : Γ}
    (h : b ≤ c) : a * b ≤ a * c := by
  gcongr

theorem valuation_bound_nat_iff (w : pairConsistencyIndicator L) (q n : ℕ) (y : L) :
    ValuationAtMostPow w q (n : ℤ) y ↔ w.valuation L y ≤ w.valuation L (q : L) ^ n := by
  unfold ValuationAtMostPow
  rw [zpow_natCast, map_pow]

theorem forward_chain : ForwardChain := by
  intro L _ _ G _ w q C r f g₀ C₀ hq hint hC
  set v := w.valuation L
  set t := v (q : L) with ht
  have hPos12 : t ≠ 0 := by
    rw [ht, Valuation.ne_zero_iff]
    exact Nat.cast_ne_zero.mpr hq.1.ne_zero
  have htLower : t ≤ 1 := by
    have h : w.valuation L (algebraMap (𝓞 L) L (q : 𝓞 L)) ≤ 1 := w.valuation_le_one _
    simpa using h
  have h0 : ∀ j g, v (f j g) ≤ 1 := fun j g => by
    have h := hint j g
    unfold ValuationAtMostPow at h
    simpa using h
  have hC' : ∀ j, ∃ g, ¬ v (f j g) ≤ t ^ C := fun j => by
    obtain ⟨g, hg⟩ := hC j
    exact ⟨g, fun h => hg ((valuation_bound_nat_iff w q C _).mpr h)⟩
  have hVal2 : ∀ j h (n : ℕ) (g : G), f j (g₀ + q ^ C₀ • (h + q ^ n • g)) =
      f j (g₀ + q ^ C₀ • h) + (q : L) ^ (C₀ + n) * f j g := by
    intro j h n g
    rw [smul_add, smul_smul, ← pow_add, ← add_assoc, map_add, map_nsmul, nsmul_eq_mul]
    push_cast
    ring
  have step : ∀ m, m ≤ r → ∃ h : G, ∀ j : Fin r, j.val < m →
      ¬ v (f j (g₀ + q ^ C₀ • h)) ≤ t ^ (C₀ + m * C) := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨0, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨h, hh⟩ := ih (Nat.le_of_succ_le hm)
      have hExp : C₀ + (m + 1) * C = C₀ + m * C + C := by ring
      have hmono : t ^ (C₀ + (m + 1) * C) ≤ t ^ (C₀ + m * C) :=
        pow_le_pow_right_of_le_one' htLower (by rw [hExp]; exact Nat.le_add_right _ _)
      let cVar : Fin r := ⟨m, hm⟩
      by_cases hApproxCtl : v (f cVar (g₀ + q ^ C₀ • h)) ≤ t ^ (C₀ + (m + 1) * C)
      · obtain ⟨g, hg⟩ := hC' cVar
        refine ⟨h + q ^ (m * C) • g, fun j hj => ?_⟩
        rw [hVal2]
        have hPointwise : v ((q : L) ^ (C₀ + m * C) * f j g) = t ^ (C₀ + m * C) * v (f j g) := by
          rw [map_mul, map_pow]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · intro hle
          have hUpper : v ((q : L) ^ (C₀ + m * C) * f j g) ≤ t ^ (C₀ + m * C) := by
            rw [hPointwise]
            calc t ^ (C₀ + m * C) * v (f j g) ≤ t ^ (C₀ + m * C) * 1 :=
                mul_le_mul_left_of_le _ (h0 j g)
              _ = t ^ (C₀ + m * C) := mul_one _
          have h1 := Valuation4.not_add_le_of_le_of_not_le v hUpper (hh j hlt)
          rw [add_comm] at h1
          exact h1 (hle.trans hmono)
        · have hj' : j = cVar := Fin.ext heq
          subst hj'
          have hPowLe : ¬ v ((q : L) ^ (C₀ + m * C) * f cVar g) ≤ t ^ (C₀ + (m + 1) * C) := by
            rw [hPointwise, hExp, pow_add t (C₀ + m * C) C]
            intro hle
            apply hg
            have hinv : (t ^ (C₀ + m * C))⁻¹ * t ^ (C₀ + m * C) = 1 :=
              inv_mul_cancel₀ (pow_ne_zero _ hPos12)
            calc v (f cVar g) = (t ^ (C₀ + m * C))⁻¹ * (t ^ (C₀ + m * C) * v (f cVar g)) := by
                  rw [← mul_assoc, hinv, one_mul]
              _ ≤ (t ^ (C₀ + m * C))⁻¹ * (t ^ (C₀ + m * C) * t ^ C) :=
                  mul_le_mul_left_of_le _ hle
              _ = t ^ C := by rw [← mul_assoc, hinv, one_mul]
          exact Valuation4.not_add_le_of_le_of_not_le v hApproxCtl hPowLe
      · refine ⟨h, fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact fun hle => hh j hlt (hle.trans hmono)
        · have hj' : j = cVar := Fin.ext heq
          subst hj'
          exact hApproxCtl
  obtain ⟨h, hh⟩ := step r le_rfl
  refine ⟨h, fun j => ?_⟩
  have hcast : ((C₀ : ℤ) + (r : ℤ) * (C : ℤ)) = ((C₀ + r * C : ℕ) : ℤ) := by push_cast; ring
  rw [hcast, valuation_bound_nat_iff]
  exact hh j j.isLt

end ArithmeticCore.UniformSelection.Loc
