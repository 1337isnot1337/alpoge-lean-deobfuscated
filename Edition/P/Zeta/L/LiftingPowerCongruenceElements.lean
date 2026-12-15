/- Reading edition
Shows that a Galois element satisfying a power congruence modulo a contracted prime lifts
to an element of the larger Galois group satisfying the same congruence modulo the
original prime.
-/

module

public import P.Zeta.S.SurjectivityOfInertiaRestriction
public import P.Zeta.F.FrobeniusCongruenceAndInertiaCoset

@[expose] public section

namespace ZetaTheory.LocalFactors.TowerLift

open NumberField IsDedekindDomain

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

theorem exists_lift_of_power_congruence [IsGalois K L] [IsGalois K M] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ)
    (Q : Ideal (𝓞 M)) [Q.IsPrime] (hQ : Q.comap (algebraMap (𝓞 K) (𝓞 M)) = v.asIdeal)
    (h : Gal(L/K)) (hh : ∀ y : 𝓞 L, h • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈
      Q.comap (algebraMap (𝓞 L) (𝓞 M))) :
    ∃ g : Gal(M/K), restrictGaloisHom L g = h ∧
      ∀ z : 𝓞 M, g • z - z ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ Q := by
  have : Q.LiesOver v.asIdeal := ⟨hQ.symm⟩
  have : v.asIdeal.IsMaximal := v.isMaximal
  have hmax : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal (P := Q) (p := v.asIdeal)
  set σ := arithFrobAt (𝓞 K) Gal(M/K) Q
  have hσ : IsArithFrobAt (𝓞 K) σ Q := IsArithFrobAt.arithFrobAt (𝓞 K) Gal(M/K) Q
  have hQUnder : Q.under (𝓞 K) = v.asIdeal := hQ
  have hQuotientSmulEq : ∀ y : 𝓞 M, Ideal.Quotient.mk Q (σ • y) =
      Ideal.Quotient.mk Q y ^ Nat.card (𝓞 K ⧸ v.asIdeal) := by
    intro y
    rw [← map_pow, Ideal.Quotient.eq, ← hQUnder]
    exact hσ y
  have hFrobPow : ∀ k : ℕ, ∀ x : 𝓞 M, Ideal.Quotient.mk Q ((σ ^ k) • x) =
      Ideal.Quotient.mk Q x ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ k) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', mul_smul, hQuotientSmulEq, ih, ← pow_mul, ← pow_succ]
  have h₀ : ∀ z : 𝓞 M, (σ ^ j) • z - z ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ Q := by
    intro z
    rw [← Ideal.Quotient.eq, hFrobPow, map_pow]
  have hP : (Q.comap (algebraMap (𝓞 L) (𝓞 M))).IsPrime := Ideal.IsPrime.comap _
  have hres : ∀ y : 𝓞 L, restrictGaloisHom L (σ ^ j) • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈
      Q.comap (algebraMap (𝓞 L) (𝓞 M)) := by
    intro y
    rw [Ideal.mem_comap, map_sub, algebraMap_restrictNormal_smul2, map_pow]
    exact h₀ _
  obtain ⟨i, hi, hri⟩ := exists_inertia_lift_restrictNormal Q _ ((frob_congr_iff_inv_mul_mem_inertia hres).1 hh)
  refine ⟨σ ^ j * i, ?_, (frob_congr_iff_inv_mul_mem_inertia h₀).2 (by rwa [inv_mul_cancel_left])⟩
  rw [map_mul, hri, mul_inv_cancel_left]

end ZetaTheory.LocalFactors.TowerLift
