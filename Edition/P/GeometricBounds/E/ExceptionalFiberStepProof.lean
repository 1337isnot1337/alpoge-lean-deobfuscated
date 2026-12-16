/- Reading edition
Shows that a Laurent element with simple pole whose high powers lie in a subalgebra
belongs to its normalization, and identifies genus zero algebras with polynomial rings,
deriving the exceptional fiber step.
-/

import P.GeometricBounds.P.PresentationStepStatements
import P.GeometricBounds.B.BranchMultiplicityAndNormalization
import P.GeometricBounds.G.GenusZeroConductorUniformizer

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.StepBounds.AuxiliaryEstimates6
open Genus2 LaurentBasics

private theorem pow_mul_aeval_mem {A : Subalgebra ℂ ℂ⸨X⸩} {T : ℂ⸨X⸩} {m : ℕ} (h : ∀ j ≥ m, T ^ j ∈ A)
    (q : ℂ[X]) : T ^ m * aeval T q ∈ A := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, mul_add]; exact A.add_mem hp hq
  | monomial n c =>
    rw [aeval_monomial, mul_left_comm, ← pow_add]
    exact A.mul_mem (A.algebraMap_mem c) (h _ (Nat.le_add_right _ _))

private theorem mem_normalization_of_high_powers {A B : Subalgebra ℂ ℂ⸨X⸩} (hB : IsNormalization A B) {g : ℕ} (hg : 0 < g)
    {T : ℂ⸨X⸩} (hT : IsMonicPole 1 T) (h : ∀ j ≥ 2 * g, T ^ j ∈ A) : T ∈ B := by
  have hT₀ : T ≠ 0 := fun h₀ => by
    have h₁ := hT.1
    rw [h₀, HahnSeries.coeff_zero] at h₁
    exact zero_ne_one h₁
  refine (hB T).2 ⟨⟨X ^ (2 * g) - C ⟨T ^ (2 * g), h _ le_rfl⟩, monic_X_pow_sub_C _ (by omega), ?_⟩,
    T ^ (2 * g), h _ le_rfl, pow_ne_zero _ hT₀, ?_⟩
  · simp
  · rw [← pow_succ]
    exact h _ (by omega)

private theorem exists_polynomial_equiv_genus_zero (hGap9 : GenusGapProperties) {B : Subalgebra ℂ ℂ⸨X⸩} (hB : HasGapCount B 0) {T : ℂ⸨X⸩}
    (hT : IsMonicPole 1 T) (hTMem19 : T ∈ B) : ∃ Ψ : ℂ[X] ≃ₐ[ℂ] B, ∀ q, (Ψ q).1 = aeval T q := by
  obtain ⟨Ψ, hΨ⟩ := exists_poly_equiv_of_genus_zero hGap9 hB
  set c := ((Ψ X).1 - T).coeff 0
  have hmem : (Ψ X).1 - T - algebraMap ℂ ℂ⸨X⸩ c ∈ B :=
    B.sub_mem (B.sub_mem (Ψ X).2 hTMem19) (B.algebraMap_mem c)
  have hC : ∀ (t : ℂ) (n : ℤ), (algebraMap ℂ ℂ⸨X⸩ t).coeff n = if n = 0 then t else 0 := fun t n => by
    rw [algebraMap_eq_C5, HahnSeries.C_apply, HahnSeries.coeff_single]
    split_ifs <;> rfl
  have hcoeff : ∀ n ≤ (0 : ℤ), ((Ψ X).1 - T - algebraMap ℂ ℂ⸨X⸩ c).coeff n = 0 := fun n hn => by
    rw [HahnSeries.coeff_sub, hC]
    rcases lt_trichotomy n (-1) with h | rfl | h
    · have hn₀ : n ≠ 0 := by omega
      simp [hΨ.2 n h, hT.2 n h, hn₀]
    · have h₁ := hΨ.1
      have h₂ := hT.1
      simp only [Nat.cast_one] at h₁ h₂
      simp [h₁, h₂]
    · obtain rfl : n = 0 := by omega
      simp [c]
  have he : (Ψ X).1 - T - algebraMap ℂ ℂ⸨X⸩ c = 0 := by
    by_contra hNonzero
    exact hNonzero (HahnSeries.coeff_order_eq_zero.1 (hcoeff _ (hB.1 _ hmem)))
  refine ⟨(algEquivAevalXAddC (-c)).trans Ψ, fun q => ?_⟩
  have hX : B.val.comp (((algEquivAevalXAddC (-c)).trans Ψ : ℂ[X] ≃ₐ[ℂ] B) : ℂ[X] →ₐ[ℂ] B) = aeval T := by
    refine algHom_ext ?_
    have h₁ : (Ψ X).1 = T + algebraMap ℂ ℂ⸨X⸩ c := by rw [← sub_eq_zero, ← he]; ring
    have h₂ : ∀ t : ℂ, ((Ψ (C t)) : ℂ⸨X⸩) = algebraMap ℂ ℂ⸨X⸩ t := fun t => by
      rw [← Polynomial.algebraMap_eq (R := ℂ), AlgEquiv.commutes]
      rfl
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, algEquivAevalXAddC_apply,
      map_add, Subalgebra.coe_val, h₁, h₂, aeval_X, map_neg]
    ring
  exact DFunLike.congr_fun hX q

theorem exceptional_fiber_step_holds : ExceptionalFiberStep := by
  intro e sep g n k d M hg hk hd hM
  set A := (M 0).toSaturatedFiltration.ring
  have hA : HasGapCount A g := e.coordinates3.1 g _ hM.1
  obtain ⟨B, -, hB, -⟩ := (e.coordinates3.2 A g hA).2.2.2
  choose χ hχ using fun i => ((e.points ℂ g (M 0).toSaturatedFiltration hM.1).2 ((M 0).val i) (hM.2 i)).1
  obtain ⟨Q, hQ, hsep⟩ := (sep g k (M 0).toSaturatedFiltration hM.1 hk).2 B (range χ) hB (finite_range χ)
  refine ⟨Q, hQ, fun a u ha hF hD hcu => ?_⟩
  have hk₀ : 0 < k := by omega
  let φ : A := ⟨_, (((e.coordinateData3 g ℂ _ hM.1).2.2.2.1 k (by omega) _).2 ⟨a, rfl⟩).1⟩
  let f : A := ⟨_, (((e.coordinateData3 g ℂ _ hM.1).2.2.2.1 (k + 1) (by omega) _).2 ⟨0, rfl⟩).1⟩
  have hu : IsPlaneModel2 φ f (u 0).1 := hD.1 φ f rfl rfl
  have hinj := hsep a φ ha rfl
  obtain ⟨β, m, hBeta, h₂, h₃, -⟩ := hcu.1
  obtain ⟨hB₀, hc⟩ := genus_zero_and_conductor_of_branch_eq e.coordinates3 e.equations2 e.coordinateEquations hA hB hk₀ hd hu h₂ h₃
  obtain ⟨i, -, -⟩ := hB.le_isIntegrallyClosed_exists_gapCount e.coordinates3 hA
  obtain ⟨T, hT, hTProp⟩ := e.exists_dualising_not_nodal g k d (fun s => (M s).toSaturatedFiltration) a (fun s => (u s).1) B hk₀ (by omega) hd hF hB
    (fun φ' hφ' => (hsep a φ' ha hφ').mono subset_union_left) hcu.1
  obtain ⟨Ψ, hΨ⟩ := exists_polynomial_equiv_genus_zero e.coordinates3 hB₀ hT (mem_normalization_of_high_powers hB hg hT hTProp)
  let x₀ : A →ₐ[ℂ] ℂ := ((aeval (0 : ℂ)).comp (Ψ.symm : B →ₐ[ℂ] ℂ[X])).comp (Subalgebra.inclusion i)
  have hx₀ : ∀ y : A, x₀ y = (Ψ.symm (Subalgebra.inclusion i y)).eval 0 := fun y => by
    simp [x₀, eval]
  have hx0Mem : x₀ ∈ conductorSupport A B := fun y hy => by
    rw [hx₀]
    by_contra hNonzero
    set q := Ψ.symm (Subalgebra.inclusion i y)
    have hq : y.1 = aeval T q := by rw [← hΨ, AlgEquiv.apply_symm_apply]; rfl
    obtain ⟨p, r, hpr⟩ := ((((irreducible_X (R := ℂ)).coprime_iff_not_dvd (n := q)).2
      (by rwa [X_dvd_iff, coeff_zero_eq_eval_zero])).pow_left : IsCoprime ((X : ℂ[X]) ^ (2 * g)) q)
    have hBA : B ≤ A := fun z hz => by
      obtain ⟨s, hs⟩ := Ψ.surjective ⟨z, hz⟩
      have hzs : z = aeval T s := by rw [← hΨ, hs]
      have hT₂ : T ^ (2 * g) = aeval T ((X : ℂ[X]) ^ (2 * g)) := by rw [map_pow, aeval_X]
      have hz' : z = T ^ (2 * g) * aeval T (p * s) + y.1 * (Ψ (r * s)).1 := by
        rw [hzs, hq, hΨ, hT₂, ← map_mul, ← map_mul, ← map_add]
        congr 1
        linear_combination (-s) * hpr
      rw [hz']
      exact A.add_mem (pow_mul_aeval_mem hTProp _) (hy _ (Ψ (r * s)).2)
    have hAB : A = B := le_antisymm i hBA
    have h := hA.2
    rw [hAB, hB₀.2] at h
    exact hg.ne (by exact_mod_cast h)
  have hφ₀ : x₀ φ = β := by
    have h := hx0Mem _ hc
    rw [map_pow, map_sub, AlgHom.commutes] at h
    exact sub_eq_zero.1 ((pow_eq_zero_iff hg.ne').1 h)
  refine ⟨T, hT, fun j hj => ⟨hTProp j hj, fun l => ?_⟩⟩
  have hl : χ l φ = β := by
    rw [hχ]
    by_contra hNonzero
    refine hcu.2 l ?_
    rw [(hD.2 l)]
    exact hBeta _ hNonzero
  have hxl : x₀ = χ l := hinj (Or.inl hx0Mem) (Or.inr ⟨l, rfl⟩) (hφ₀.trans hl.symm)
  have h := hχ l ⟨T ^ j, hTProp j hj⟩
  rw [← hxl, hx₀] at h
  rw [← h]
  have hInclusion : Subalgebra.inclusion i ⟨T ^ j, hTProp j hj⟩ = Ψ (X ^ j) := Subtype.ext (by rw [hΨ]; simp)
  rw [hInclusion, AlgEquiv.symm_apply_apply, eval_pow, eval_X, zero_pow (by omega)]

end ArithmeticCore.MilnorWood2.StepBounds.AuxiliaryEstimates6
