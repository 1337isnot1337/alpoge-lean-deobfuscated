/- Reading edition
Shows that a strict contraction preserving a nonzero multiplier group vanishes and deduces
rigidity of twelfth roots of unity satisfying a divisibility condition.
-/

module
public import P.Consequences.L.LatticeMultipliersAndTorsionCoordinatesPart3

@[expose] public section

namespace ArithmeticResults

variable {L₁ L₂ : PeriodPair}

theorem eq_zero_of_multiplier_contraction {c : ℂ}
    (hc : ∀ β ∈ multiplierSubgroup L₁ L₂, c * β ∈ multiplierSubgroup L₁ L₂) (hc1 : ‖c‖ < 1)
    {β₀ : ℂ} (hβ₀ : β₀ ∈ multiplierSubgroup L₁ L₂) (hBetaZeroNe : β₀ ≠ 0) : c = 0 := by
  have hω : L₁.ω₁ ≠ 0 := by simpa using L₁.indep.ne_zero 0
  have hPowBound8 : ∀ k : ℕ, c ^ k * β₀ ∈ multiplierSubgroup L₁ L₂ := by
    intro k
    induction k with
    | zero => simpa using hβ₀
    | succ k ih => simpa [pow_succ, mul_assoc, mul_left_comm] using hc _ ih
  let f : ℕ → L₂.lattice := fun k => ⟨c ^ k * β₀ * L₁.ω₁, hPowBound8 k _ L₁.ω₁_mem_lattice⟩
  have hlim : Filter.Tendsto (fun k => c ^ k * β₀ * L₁.ω₁) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc1).mul_const β₀).mul_const L₁.ω₁
  have hf : Filter.Tendsto f Filter.atTop (nhds 0) := tendsto_subtype_rng.mpr hlim
  rw [nhds_discrete, Filter.tendsto_pure] at hf
  obtain ⟨k, hk⟩ := hf.exists
  have hk' : c ^ k * β₀ * L₁.ω₁ = 0 := congrArg Subtype.val hk
  have : c ^ k = 0 := by simpa [hBetaZeroNe, hω] using hk'
  exact pow_eq_zero_iff'.mp this |>.1

theorem root_eq_one_of_multiplier_divisibility {p : ℕ} (hp : 3 ≤ p) {u : ℂ} (hu : u ^ 12 = 1)
    (h : ∀ β ∈ multiplierSubgroup L₁ L₂, (u * β - β) / p ∈ multiplierSubgroup L₁ L₂) {β₀ : ℂ}
    (hβ₀ : β₀ ∈ multiplierSubgroup L₁ L₂) (hBetaZeroNe : β₀ ≠ 0) :
    u = 1 := by
  have hu1 : ‖u‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hu (by norm_num)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hpAux3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hc : ∀ β ∈ multiplierSubgroup L₁ L₂, (u - 1) / p * β ∈ multiplierSubgroup L₁ L₂ := by
    intro β hβ
    convert h β hβ using 1
    ring
  have hnorm : ‖(u - 1) / (p : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_natCast, div_lt_one (by linarith)]
    calc ‖u - 1‖ ≤ ‖u‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [hu1, norm_one]; norm_num
      _ < p := by linarith
  have h0 := eq_zero_of_multiplier_contraction hc hnorm hβ₀ hBetaZeroNe
  rw [div_eq_zero_iff, sub_eq_zero] at h0
  exact h0.resolve_right hp0

end ArithmeticResults
