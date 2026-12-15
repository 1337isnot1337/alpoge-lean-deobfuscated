/- Reading edition
Shows lattice sections vanishing on a determining orbit are zero, multiples of fixed cells
stay fixed, and Galois scalar actions propagate, assembling the determining orbit
consequences.
-/

import P.Periods.C.ConcreteEstimateInterfaces
import P.Periods.A.ArithmeticThetaSystemHomomorphisms
import P.Periods.V.VanishingAlongMultiplesFromInitial
import P.Periods.T.ThetaSectionRelationsAndOrbitHeights
import P.Periods.S.SemilinearGaloisActionOnThetaSections
import P.Periods.T.ThetaRelationsAnnihilateJets

namespace PeriodLatticeRealization.ConcreteEstimates

open Transcendence.K Torsion5 MvPolynomial

namespace DeterminingOrbitConsequences

variable {g k q : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : ArithmeticThetaSystem g k Γ} {ι : Type} {ψ : ι → V (Fin g) → ℂ}

theorem section_of_lattice_section {F : V (Fin g) → ℂ} (h : IsLatticeSection X.Ω X.lattice q F) :
    IsWeightedAutomorphic (2 * k) X.Ω q F := by
  refine ⟨h.1, fun l => ?_⟩
  let m : RatCharSpace (Fin g) := (fun i => l.1 i, fun i => l.2 i)
  have hm : m ∈ intLattice (Fin g) := ⟨fun i _ => ⟨l.1 i, by simp [m]⟩, fun i _ => ⟨l.2 i, by simp [m]⟩⟩
  have e : ((2 * k : ℕ) : ℝ) • localShiftPoint l = withTensor (2 • k • m) := by
    ext <;> simp [withTensor, localShiftPoint, m, mul_assoc]
  rw [e]
  exact h.2 _ (X.lattice.nsmul_mem (X.exponent m hm) 2)

theorem eval_homogeneous (h : ∀ l, IsLatticeSection X.Ω X.lattice q (ψ l)) {Q : MvPolynomial ι ℂ} {n : ℕ}
    (hQ : Q.IsHomogeneous n) : IsLatticeSection X.Ω X.lattice (n * q) fun a => eval (ψ · a) Q := by
  refine ⟨(IsWeightedAutomorphic.eval (w := fun _ => q) (x := fun a l => ψ l a) (fun l => section_of_lattice_section (h l))
    fun d hd => ?_).holomorphic, fun l hl => funext fun a => ?_⟩
  · rw [← hQ hd]
    simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul]
  · have e : (ψ · a) = ex ((q : ℝ) * sym (withTensor l) a) • (ψ · (a + withTensor l)) :=
      funext fun b => (congrFun ((h b).2 l hl) a).symm
    rw [e, eval_smul_of_isHomogeneous hQ, translateWitt, ← zpow_natCast, ← ex_int_mul]
    push_cast
    rw [mul_assoc]

theorem pow9 {F : V (Fin g) → ℂ} (h : IsLatticeSection X.Ω X.lattice q F) :
    ∀ n : ℕ, IsLatticeSection X.Ω X.lattice ((n + 1) * q) (F ^ (n + 1))
  | 0 => by simpa using h
  | n + 1 => by
    have := (pow9 h n).mul h
    rwa [← pow_succ, show (n + 1) * q + q = (n + 1 + 1) * q by ring] at this

theorem eq_zero_of_vanishes_on_orbit {r : ℕ} {a : V (Fin g)} (hDetermining2 : X.IsDeterminingOrbit r a) (r₀ : r ≠ 0) {F : V (Fin g) → ℂ}
    (h : IsLatticeSection X.Ω X.lattice q F) (hq : q ∣ r) (z : ∀ j : ℕ, F (j • a) = 0) : F = 0 := by
  obtain ⟨t, ht⟩ := hq.trans (dvd_pow_self r two_ne_zero)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (right_ne_zero_of_mul (ht ▸ pow_ne_zero 2 r₀) : t ≠ 0)
  have form := pow9 h s
  rw [mul_comm, ← ht] at form
  funext x
  have := congrFun (hDetermining2 _ form fun j => by rw [Pi.pow_apply, z j, zero_pow (Nat.succ_ne_zero s)]) x
  simpa using this

theorem shiftConsistent_nsmul {r N n : ℕ} {a : V (Fin g)} (hX : ∀ l, IsLatticeSection X.Ω X.lattice (N ^ 2) (scaledThetaCoordinate N X.Ω l))
    (N₀ : N ≠ 0) (r₀ : r ≠ 0) (hr : ((n + 2) * N ^ 2).factorial ∣ r) (hDetermining2 : X.IsDeterminingOrbit r a) :
    IsZariskiDenseOrbit N n X.Ω (fun j : ℕ => j • (N : ℝ) • a) := by
  intro Q m hm hQ zero x
  rcases eq_or_ne m 0 with rfl | m₀
  · have e (z : LayeredIndex (Fin g) N → ℂ) : eval z Q = eval 0 Q := by
      simpa using (eval_smul_of_isHomogeneous hQ 0 z).symm
    rw [e, ← e (trivialAbelianVariety N X.Ω ((0 : ℕ) • (N : ℝ) • a))]
    exact zero 0
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have hDvd : m * N ^ 2 ∣ r := (Nat.dvd_factorial (by positivity) (by nlinarith)).trans hr
  have G := eq_zero_of_vanishes_on_orbit hDetermining2 r₀ (eval_homogeneous hX hQ) hDvd fun j => by
    have e : (scaledThetaCoordinate N X.Ω · (j • a)) = trivialAbelianVariety N X.Ω (j • (N : ℝ) • a) := by
      funext b
      simp only [scaledThetaCoordinate, smul_comm (N : ℝ) j a]
    simp only [e]
    exact zero j
  have e : (scaledThetaCoordinate N X.Ω · ((N : ℝ)⁻¹ • x)) = trivialAbelianVariety N X.Ω x := by
    funext b
    simp only [scaledThetaCoordinate, smul_inv_smul₀ N₁]
  simpa [e] using congrFun G ((N : ℝ)⁻¹ • x)

theorem fixed_cell_nsmul (un : PackedMaskCompatible) (hUniform17 : FixedHeightRules) {a : V (Fin g)} (fa : X.IsGaloisFixed a) (j : ℕ) :
    X.IsGaloisFixed (j • a) := by
  rcases eq_or_ne j 0 with rfl | j₀
  · intro τ
    simpa [withTensor_zero] using (un _ _ _ X τ).2.1 0 0 (by simp)
  · exact ((hUniform17 _ _ _ X a 0 fa).2 j (j • a) j₀ (by simp)).1

theorem exists_conj_scalar (un : PackedMaskCompatible) (hUniform17 : FixedHeightRules) {r N : ℕ} {a : V (Fin g)}
    (hX : ∀ l, IsLatticeSection X.Ω X.lattice (N ^ 2) (scaledThetaCoordinate N X.Ω l)) (ne : ∀ x, ∃ b, scaledThetaCoordinate N X.Ω b x ≠ 0)
    (N₀ : N ≠ 0) (hN : Even N) (r₀ : r ≠ 0) (hr : N ^ 2 + N ^ 2 ∣ r) (hDetermining2 : X.IsDeterminingOrbit r a) (σ : Γ) (fa : X.IsGaloisFixed a)
    (hσ : ∀ j < (16 * (N * k) ^ 2) ^ g, ∃ κ : ℂ,
      σ.1 ∘ (scaledThetaCoordinate N X.Ω · (j • a)) = κ • (scaledThetaCoordinate N X.Ω · (j • a))) :
    X.CancelsOnSteps σ (scaledThetaCoordinate N X.Ω) := by
  have k₀ := X.ne_zero
  choose F' hF' c using fun b => ArithmeticThetaSystem.exists_conjugate_section σ N₀ hN (hX b)
  have first (b b') : ∀ j < (16 * (N * k) ^ 2) ^ g,
      (F' b * scaledThetaCoordinate N X.Ω b' - F' b' * scaledThetaCoordinate N X.Ω b) (j • a) = 0 := by
    intro j hj
    obtain ⟨κ', hκ'⟩ := hσ j hj
    obtain ⟨κ, hKappa, hκ⟩ := fixed_cell_nsmul un hUniform17 fa j σ N N₀ hN
    have e (b) : κ * F' b (j • a) = κ' * scaledThetaCoordinate N X.Ω b (j • a) := by
      rw [← hκ _ _ (hX b) (hF' b) (c b)]
      simpa using congrFun hκ' b
    refine mul_left_cancel₀ hKappa ?_
    simp only [Pi.sub_apply, Pi.mul_apply, mul_zero, mul_sub, ← mul_assoc, e]
    ring
  have cross (x) (b b') : F' b x * scaledThetaCoordinate N X.Ω b' x = F' b' x * scaledThetaCoordinate N X.Ω b x := by
    have form : IsLatticeSection X.Ω X.lattice (N ^ 2 + N ^ 2) (F' b * scaledThetaCoordinate N X.Ω b' - F' b' * scaledThetaCoordinate N X.Ω b) :=
      (latticeSectionSpace X.Ω X.lattice _).sub_mem ((hF' b).mul (hX b')) ((hF' b').mul (hX b))
    have all := (section_of_lattice_section form).vanish_all_multiples_of_initial X.siegelProof (even_two_mul k) (by positivity)
      (by positivity) fun j hj => first b b' j (by
        rwa [show (N ^ 2 + N ^ 2 + (N ^ 2 + N ^ 2)) * (2 * k) ^ 2 = 16 * (N * k) ^ 2 by ring] at hj)
    exact sub_eq_zero.1 (congrFun (eq_zero_of_vanishes_on_orbit hDetermining2 r₀ form hr all) x)
  obtain ⟨t, ht⟩ := IsWeightedAutomorphic.exists_scalar_proportional X.siegelProof (by positivity) (fun b => section_of_lattice_section (hX b))
    (fun b => section_of_lattice_section (hF' b)) ne fun x _ b b' => cross x b b'
  refine ⟨t, fun t₀ => ?_, fun l => by simpa [ht] using c l⟩
  obtain ⟨b, hb⟩ := ne a
  obtain ⟨κ, -, hκ⟩ := fa σ N N₀ hN
  have := hκ _ _ (hX b) (hF' b) (c b)
  rw [ht, t₀, zero_smul, Pi.zero_apply, Pi.zero_apply, mul_zero, map_eq_zero_iff _ σ.1.injective] at this
  exact hb this

end DeterminingOrbitConsequences

open DeterminingOrbitConsequences in
theorem determining_orbit_consequences : PackedMaskCompatible → NormalTorsionKernel → FixedHeightRules → DeterminingOrbitConsequences := by
  intro un hFactor hUniform17 g k Γ X r N n a N₀ hN r₀ hr hDetermining2
  have lv := hFactor g k Γ X N N₀ hN
  have N₁ : 0 < N ^ 2 := by positivity
  refine ⟨shiftConsistent_nsmul lv.1.form N₀ r₀ hr hDetermining2, fun σ fa hσ => exists_conj_scalar un hUniform17 lv.1.form lv.2.1 N₀ hN r₀ ?_ hDetermining2 σ fa hσ⟩
  exact (Nat.dvd_factorial (by omega) (by nlinarith)).trans hr

end PeriodLatticeRealization.ConcreteEstimates
