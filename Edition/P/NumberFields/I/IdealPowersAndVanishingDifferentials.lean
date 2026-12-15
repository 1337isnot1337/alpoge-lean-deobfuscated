/- Reading edition
Uses the Leibniz rule to control differentials of ideal powers and derives a local
vanishing criterion assuming the different annihilates Kähler differentials.
-/

import P.NumberFields.P.PresentationAndTaylorLiftingImplications

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField IsDedekindDomain

namespace LocalPowerCriterionForZeroDifferential

theorem differential_mem_pow_pred_smul {R : Type} [CommRing R] (I : Ideal R) :
    ∀ (e : ℕ) (z : R), z ∈ I ^ e → KaehlerDifferential.D ℤ R z ∈ (I ^ (e - 1)) • (⊤ : Submodule R (Ω[R⁄ℤ]))
  | 0, _, _ => by simp
  | 1, _, _ => by simp
  | e + 2, z, hz => by
    rw [pow_succ] at hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro a ha b hb
      rw [Derivation.leibniz]
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.smul_mem_smul (Ideal.pow_le_pow_right (by omega) ha) trivial
      · have h := differential_mem_pow_pred_smul I (e + 1) a ha
        rw [show e + 2 - 1 = e + 1 by omega, pow_succ, mul_comm, ← smul_eq_mul, Submodule.smul_assoc]
        exact Submodule.smul_mem_smul hb h
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb

theorem different_smul_eq_zero (hK : DifferentAnnihilatesDifferentials) {F : Type} [Field F] [NumberField F] {δ : 𝓞 F}
    (hδ : δ ∈ differentIdeal ℤ (𝓞 F)) (ω : Ω[𝓞 F⁄ℤ]) : δ • ω = 0 := by
  have hω : ω ∈ Submodule.span (𝓞 F) (Set.range (KaehlerDifferential.D ℤ (𝓞 F))) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hω
  · rintro _ ⟨x, rfl⟩; exact hK F δ x hδ
  · simp
  · intro a b _ _ ha hb; rw [smul_add, ha, hb, add_zero]
  · intro a b _ hb; rw [smul_comm, hb, smul_zero]

end LocalPowerCriterionForZeroDifferential

theorem local_power_criterion_of_different : reductionFromSharedHypothesis := by
  intro hK F _ _ x hx
  set ω := KaehlerDifferential.D ℤ (𝓞 F) x
  let A : Ideal (𝓞 F) := (Submodule.span (𝓞 F) {ω}).annihilator
  have hA : ∀ a, a ∈ A ↔ a • ω = 0 := fun a => Submodule.mem_annihilator_span_singleton ω a
  have hD : differentIdeal ℤ (𝓞 F) ≤ A := fun δ hδ => (hA δ).2 (LocalPowerCriterionForZeroDifferential.different_smul_eq_zero hK hδ ω)
  by_contra hNonzero
  have hANeTop : A ≠ ⊤ := by
    intro h
    apply hNonzero
    simpa using (hA 1).1 (h ▸ Submodule.mem_top)
  obtain ⟨M, hM, hALeM⟩ := Ideal.exists_le_maximal A hANeTop
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hDifferentNeZero : differentIdeal ℤ (𝓞 F) ≠ 0 := hD0
  have hMNeBot : M ≠ ⊥ := fun h => hD0 (le_bot_iff.1 (h ▸ hD.trans hALeM))
  let v : HeightOneSpectrum (𝓞 F) := ⟨M, hM.isPrime, hMNeBot⟩
  have hIdealNeZero : v.asIdeal ≠ 0 := by simpa using v.ne_bot
  have hProductNeZero : differentTimesRadical F ≠ 0 :=
    mul_ne_zero hDifferentNeZero fun h => hD0 (by rw [eq_bot_iff, ← Submodule.zero_eq_bot, ← h]; exact Ideal.le_radical)
  obtain ⟨e, c, hc, hLc⟩ := WfDvdMonoid.max_power_factor hProductNeZero v.irreducible
  have he1 : v.asIdeal ^ e ∣ differentTimesRadical F := ⟨c, hLc⟩
  have hPowSuccNotDvdProduct : ¬ v.asIdeal ^ (e + 1) ∣ differentTimesRadical F := by
    rintro ⟨d, hd⟩
    apply hc
    rw [hLc, pow_succ, mul_assoc] at hd
    exact ⟨d, mul_left_cancel₀ (pow_ne_zero _ hIdealNeZero) hd⟩
  obtain ⟨y, N, hN, -, hxy⟩ := hx v e he1 hPowSuccNotDvdProduct
  have hω : ω ∈ (v.asIdeal ^ (e - 1)) • (⊤ : Submodule (𝓞 F) (Ω[𝓞 F⁄ℤ])) := by
    have h1 := LocalPowerCriterionForZeroDifferential.differential_mem_pow_pred_smul v.asIdeal e _ hxy
    have h2 : KaehlerDifferential.D ℤ (𝓞 F) (y ^ N) ∈
        (v.asIdeal ^ (e - 1)) • (⊤ : Submodule (𝓞 F) (Ω[𝓞 F⁄ℤ])) := by
      rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul (𝓞 F), smul_smul]
      exact Submodule.smul_mem_smul ((v.asIdeal ^ (e - 1)).mul_mem_right _ hN) trivial
    have h3 : ω = KaehlerDifferential.D ℤ (𝓞 F) (x - y ^ N) + KaehlerDifferential.D ℤ (𝓞 F) (y ^ N) := by
      rw [← map_add, sub_add_cancel]
    rw [h3]
    exact Submodule.add_mem _ h1 h2
  have hPowSuccNotDvdDifferent : ¬ v.asIdeal ^ (e - 1 + 1) ∣ differentIdeal ℤ (𝓞 F) := by
    intro h
    rcases Nat.eq_zero_or_pos e with rfl | he
    · apply hPowSuccNotDvdProduct
      unfold differentTimesRadical
      exact h.trans (dvd_mul_right _ _)
    · rw [Nat.sub_add_cancel he] at h
      apply hPowSuccNotDvdProduct
      have hle : differentIdeal ℤ (𝓞 F) ≤ v.asIdeal :=
        (Ideal.dvd_iff_le.1 h).trans (Ideal.pow_le_self he.ne')
      have hRadicalLeIdeal : (differentIdeal ℤ (𝓞 F)).radical ≤ v.asIdeal := v.isPrime.radical_le_iff.2 hle
      unfold differentTimesRadical
      rw [pow_succ]
      exact mul_dvd_mul h (Ideal.dvd_iff_le.2 hRadicalLeIdeal)
  obtain ⟨a, J, hFactorEq, hNotDvdJ⟩ := WfDvdMonoid.max_power_factor hDifferentNeZero v.irreducible
  have ha : a ≤ e - 1 := by
    by_contra h
    apply hPowSuccNotDvdDifferent
    rw [hNotDvdJ]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  obtain ⟨t, htJ, htv⟩ : ∃ t ∈ J, t ∉ v.asIdeal := by
    by_contra h
    push_neg at h
    exact hFactorEq (Ideal.dvd_iff_le.2 fun t ht => h t ht)
  have hAnnihilatesPowSmul : ∀ m ∈ (v.asIdeal ^ (e - 1)) • (⊤ : Submodule (𝓞 F) (Ω[𝓞 F⁄ℤ])), t • m = 0 := by
    intro m hm
    refine Submodule.smul_induction_on (p := fun m => t • m = 0) hm ?_ ?_
    · intro r hr n _
      rw [smul_smul]
      apply LocalPowerCriterionForZeroDifferential.different_smul_eq_zero hK
      rw [hNotDvdJ, mul_comm t r]
      exact Ideal.mul_mem_mul (Ideal.pow_le_pow_right ha hr) htJ
    · intro m₁ m₂ h1 h2
      rw [smul_add, h1, h2, add_zero]
  exact htv (hALeM ((hA t).2 (hAnnihilatesPowSmul ω hω)))

end ArithmeticCore.NumberFields
