/- Reading edition
Shows lattice sections are stable under scalar multiples, and uses residue congruence
rigidity with a Frobenius like automorphism to deduce a conjugation property of theta
coordinates at an odd prime.
-/

import P.Periods.L.LevelScalingOfCharacteristics
import P.Periods.R.RationalQuotientDivisibility

namespace PeriodLatticeRealization.ConcreteEstimates.LevelScaling

open Transcendence.K Torsion5 AbelianVarietyGalois ArithmeticThetaSystem

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem lattice_section_smul {Ω : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (RatCharSpace (Fin g))} {q : ℕ}
    {F : V (Fin g) → ℂ} (h : IsLatticeSection Ω Λ q F) (c : ℂ) : IsLatticeSection Ω Λ q (c • F) :=
  ⟨h.1.smul c, fun l hl => funext fun x => by
    have := congrFun (h.2 l hl) x
    simp only [translateWitt, Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [mul_left_comm, this]⟩

theorem residue_conjugation_of_reduction (red : ResidueCongruenceRigidity) {X : ArithmeticThetaSystem g k Γ} {N : ℕ} (N₀ : N ≠ 0)
    (four : 4 ∣ N) (form : ∀ b, IsLatticeSection X.Ω X.lattice (N ^ 2) (scaledThetaCoordinate N X.Ω b)) {p : ℕ}
    [Fact p.Prime] (p₂ : p ≠ 2) {e : AlgNumbers →+* ℂ} {ι : AlgNumbers →+* PadicAlgCl p} {σ : Γ} {γ : RingAut AlgNumbers}
    (hσ : ∀ z, σ.1 (e z) = e (γ z)) (hγ : ActsByResiduePower ι 1 γ) {y : LayeredIndex (Fin g) 8 → AlgNumbers}
    (hy : LatticeDescription e y (thetaNullValue 8 X.Ω)) (level2 : HasEqualNonzeroNorms ι y) (exists_conj_scalar : X.CancelsOnSteps σ (scaledThetaCoordinate N X.Ω)) :
    X.FixesPrimeToPTorsion σ p := by
  obtain ⟨c, hc⟩ := four
  have c₀ : 0 < c := Nat.pos_of_ne_zero fun h => N₀ (by rw [hc, h, mul_zero])
  have h4 : c * 4 = N := by rw [hc, mul_comm]
  obtain ⟨d, -, hd⟩ := exists_conj_scalar
  intro n P hn hP
  refine fixed_of_torsion_unipotent (fun m m₀ P => exists_div_quotient _ m₀ P) (X.action σ) Fact.out (l := k * c)
    (mul_ne_zero X.ne_zero c₀.ne') (fun m Q hm hQ => ?_) n P hn hP
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective Q
  have m₀ : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
  have ht : m • t ∈ X.lattice := (QuotientAddGroup.eq_zero_iff _).1 (by rw [QuotientAddGroup.mk_nsmul]; exact hQ)
  obtain ⟨t', mv⟩ := X.exists_labelSymmetry σ (n := 2 * m) (by positivity) t
  have act : X.action σ (t : RatCharSpace (Fin g) ⧸ X.lattice) = t' := by
    have h₁ := HasLabelSymmetry.of_dvd3 (by positivity) (one_dvd _) mv
    rwa [HasLabelSymmetry, Nat.cast_one, inv_one, one_smul, one_smul] at h₁
  have ht' : m • t' ∈ X.lattice := mv.smul_mem_of_mem_integral_lattice (by positivity) ht
  have val (b) : σ.1 (scaledThetaCoordinate N X.Ω b (withTensor t)) = d * scaledThetaCoordinate N X.Ω b (withTensor t') := by
    simpa using conj_eval_of_section (lattice_section_smul (form b) d) (hd b) m₀ ht mv
  have rel : σ.1 ∘ (scaledThetaCoordinate 4 X.Ω · (withTensor (c • t))) = d • (scaledThetaCoordinate 4 X.Ω · (withTensor (c • t'))) := by
    funext b
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, withTensor_nsmul2, theta_scaled_level_eq c₀ h4]
    exact val _
  have mem : c • t - c • t' ∈ intLattice (Fin g) := red g p X.Ω e ι y σ.1 γ (c • t) (c • t') m d X.siegelProof p₂ hy level2
    hσ hγ hm (by rw [← smul_sub, smul_comm, smul_sub m t t']; exact nsmul_mem (X.le (sub_mem ht ht')) c) rel
  have z := (QuotientAddGroup.eq_zero_iff _).2 (X.exponent _ mem)
  rw [act, ← neg_eq_zero, ← z]
  simp only [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub, smul_sub, mul_smul, neg_sub]

end PeriodLatticeRealization.ConcreteEstimates.LevelScaling
