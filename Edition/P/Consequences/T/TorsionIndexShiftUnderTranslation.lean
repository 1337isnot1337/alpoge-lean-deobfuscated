/- Reading edition
Proves that translating the variable by one in a damped Weierstrass family corresponds to
shifting the p-torsion index by a unit vector, via lattice membership of torsion
differences.
-/

module
public import P.Consequences.W.WeierstrassAuxiliaryTaylorBounds

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.FinalCountingInequality

open Filter Topology

private lemma nat_mul_div_sub_val_mem_lattice {p : ℕ} [NeZero p] (Λ : PeriodPair) {ω : ℂ}
    (hω : ω ∈ Λ.lattice) (n : ℕ) :
    (n : ℂ) * ω / p - ((n : ZMod p).val : ℂ) * ω / p ∈ Λ.lattice := by
  rw [ZMod.val_natCast]
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hn : (n : ℂ) = ((n % p : ℕ) : ℂ) + p * ((n / p : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mod_add_div n p).symm
  have h : (n : ℂ) * ω / p - ((n % p : ℕ) : ℂ) * ω / p = (n / p) • ω := by
    rw [nsmul_eq_mul, hn]
    field_simp
    ring
  rw [h]
  exact nsmul_mem hω _

private lemma torsionPoint_shift_diff_mem {p : ℕ} [NeZero p] (Λ : PeriodPair) (i : Fin 2)
    (a : Fin 2 → ZMod p) :
    torsionLift Λ a + ![Λ.ω₁, Λ.ω₂] i / p - torsionLift Λ (a + Pi.single i 1) ∈ Λ.lattice := by
  obtain ⟨b, hb⟩ : ∃ b : Fin 2 → ZMod p, b = a + Pi.single i 1 := ⟨_, rfl⟩
  rw [← hb]
  have h₀ := nat_mul_div_sub_val_mem_lattice (p := p) Λ Λ.ω₁_mem_lattice
    ((a 0).val + if i = 0 then 1 else 0)
  have h₁ := nat_mul_div_sub_val_mem_lattice (p := p) Λ Λ.ω₂_mem_lattice
    ((a 1).val + if i = 1 then 1 else 0)
  have e₀ : ((((a 0).val + if i = 0 then 1 else 0 : ℕ)) : ZMod p) = b 0 := by
    subst hb
    fin_cases i <;> simp
  have e₁ : ((((a 1).val + if i = 1 then 1 else 0 : ℕ)) : ZMod p) = b 1 := by
    subst hb
    fin_cases i <;> simp
  rw [e₀] at h₀
  rw [e₁] at h₁
  have e : torsionLift Λ a + ![Λ.ω₁, Λ.ω₂] i / p - torsionLift Λ b =
      ((((a 0).val + if i = 0 then 1 else 0 : ℕ) : ℂ) * Λ.ω₁ / p - ((b 0).val : ℂ) * Λ.ω₁ / p) +
        ((((a 1).val + if i = 1 then 1 else 0 : ℕ) : ℂ) * Λ.ω₂ / p - ((b 1).val : ℂ) * Λ.ω₂ / p) := by
    simp only [torsionLift]
    fin_cases i <;> simp <;> ring
  rw [e]
  exact add_mem h₀ h₁

private lemma real_mul_period_not_mem (Λ : PeriodPair) (i : Fin 2) {r : ℝ} (h0 : 0 < r)
    (h1 : r < 1) : (r : ℂ) * ![Λ.ω₁, Λ.ω₂] i ∉ Λ.lattice := by
  intro H
  obtain ⟨m, n, e⟩ := PeriodPair.mem_lattice.mp H
  have hm : ∃ k : ℤ, (k : ℝ) = r := by
    fin_cases i
    · have := LinearIndependent.pair_iff.mp Λ.indep ((m : ℝ) - r) n
        (by simp only [Complex.real_smul]; push_cast; simp at e; linear_combination e)
      exact ⟨m, by linarith [this.1]⟩
    · have := LinearIndependent.pair_iff.mp Λ.indep m ((n : ℝ) - r)
        (by simp only [Complex.real_smul]; push_cast; simp at e; linear_combination e)
      exact ⟨n, by linarith [this.2]⟩
  obtain ⟨k, hk⟩ := hm
  have hkReal : (0 : ℤ) < k := by exact_mod_cast hk ▸ h0
  have hkBound5 : k < 1 := by exact_mod_cast hk ▸ h1
  omega

theorem translate_shifts_torsion_index : TranslateShiftsTorsionIndex := by
  intro p _ Λ l Y S G i _ hC a t ht
  obtain ⟨hS, -, hG⟩ := hC
  have hd := torsionPoint_shift_diff_mem Λ i a
  set ω := ![Λ.ω₁, Λ.ω₂] i
  set b := a + Pi.single i 1
  have key : ∀ u : ℂ, |u.im| ≤ Y + 1 → ω / 2 + u * ω / p + torsionLift Λ b ∉ Λ.lattice →
      G a (u + 1) = G b u := by
    intro u hu hz
    have e : ω / 2 + (u + 1) * ω / p + torsionLift Λ a =
        (ω / 2 + u * ω / p + torsionLift Λ b) + (torsionLift Λ a + ω / p - torsionLift Λ b) := by
      ring
    have hu' : |(u + 1).im| ≤ Y + 1 := by simpa using hu
    have hz' : ω / 2 + (u + 1) * ω / p + torsionLift Λ a ∉ Λ.lattice := by
      rw [e]
      intro h
      have e' : ω / 2 + u * ω / p + torsionLift Λ b = (ω / 2 + u * ω / p + torsionLift Λ b) +
          (torsionLift Λ a + ω / p - torsionLift Λ b) - (torsionLift Λ a + ω / p - torsionLift Λ b) := by
        ring
      exact hz (e' ▸ sub_mem h hd)
    rw [((hG a).2 (u + 1) hu').2 hz', ((hG b).2 u hu).2 hz, hS, e]
    exact congrArg (S u * ·) (Λ.weierstrassP_add_coe _ ⟨_, hd⟩)
  by_cases hz : ω / 2 + t * ω / p + torsionLift Λ b ∈ Λ.lattice
  swap
  · exact key t ht hz
  have hApproxDist : ∀ δ : ℝ, 0 < δ → δ < 1 → G a (t + δ + 1) = G b (t + δ) := by
    intro δ h0 h1
    have hδ : |(t + δ).im| ≤ Y + 1 := by simpa using ht
    refine key _ hδ fun h => ?_
    have hp : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
    refine real_mul_period_not_mem Λ i (r := δ / p) (by positivity)
      ((div_lt_one (by linarith)).mpr (by linarith)) ?_
    have e : ((δ / p : ℝ) : ℂ) * ω =
        (ω / 2 + (t + δ) * ω / p + torsionLift Λ b) - (ω / 2 + t * ω / p + torsionLift Λ b) := by
      push_cast
      ring
    rw [e]
    exact sub_mem h hz
  have fa : Tendsto (fun δ : ℝ => G a (t + δ + 1)) (𝓝[>] 0) (𝓝 (G a (t + 1))) := by
    have hc : ContinuousAt (G a) (t + 1) :=
      ((hG a).1 (t + 1) (by simpa using ht)).continuousAt
    have hl : Tendsto (fun δ : ℝ => t + (δ : ℂ) + 1) (𝓝 0) (𝓝 (t + 1)) := by
      have : Continuous (fun δ : ℝ => t + (δ : ℂ) + 1) := by fun_prop
      simpa using this.tendsto 0
    exact (hc.tendsto.comp hl).mono_left nhdsWithin_le_nhds
  have fb : Tendsto (fun δ : ℝ => G b (t + δ)) (𝓝[>] 0) (𝓝 (G b t)) := by
    have hc : ContinuousAt (G b) t := ((hG b).1 t ht).continuousAt
    have hl : Tendsto (fun δ : ℝ => t + (δ : ℂ)) (𝓝 0) (𝓝 t) := by
      have : Continuous (fun δ : ℝ => t + (δ : ℂ)) := by fun_prop
      simpa using this.tendsto 0
    exact (hc.tendsto.comp hl).mono_left nhdsWithin_le_nhds
  have ev : (fun δ : ℝ => G a (t + δ + 1)) =ᶠ[𝓝[>] 0] fun δ => G b (t + δ) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ
    exact hApproxDist δ hδ.1 hδ.2
  exact tendsto_nhds_unique (fa.congr' ev) fb

end ArithmeticResults.EllipticTorsionTheory.FinalCountingInequality
