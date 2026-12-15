/- Reading edition
Proves that reducing a function field along a valuation ring preserves transcendence of a
parameter and cannot increase the degree over the parameter, via normalized polynomial
relations.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace reduction_degree_bound_proof

open Polynomial IntermediateField Module

variable {k K κ L : Type} [Field k] [Field K] [Algebra k K] [Field κ] [Field L] [Algebra κ L]

theorem exists_scaled_polynomials_with_coeff_one (V : ValuationSubring K) {ι : Type} [Fintype ι] (p : ι → k[X])
    (hp : ∃ i, p i ≠ 0) :
    ∃ (a : k) (P : ι → (V.comap (algebraMap k K))[X]),
      (∀ i, (P i).map (V.comap (algebraMap k K)).subtype = C a⁻¹ * p i) ∧
      ∃ i j, (P i).coeff j = 1 := by
  classical
  set O := V.comap (algebraMap k K)
  obtain ⟨one_le_I_two, hi1⟩ := hp
  let N := Finset.univ.sup fun i => (p i).natDegree
  let S : Finset (ι × ℕ) := Finset.univ ×ˢ Finset.range (N + 1)
  have hS : S.Nonempty := ⟨(one_le_I_two, 0), by simp [S]⟩
  obtain ⟨⟨i0, hInvJNonneg⟩, -, hmax⟩ :=
    S.exists_max_image (fun q => O.valuation ((p q.1).coeff q.2)) hS
  set a := (p i0).coeff hInvJNonneg
  have hle : ∀ i j, O.valuation ((p i).coeff j) ≤ O.valuation a := by
    intro i j
    have hN : (p i).natDegree ≤ N :=
      Finset.le_sup (f := fun i => (p i).natDegree) (Finset.mem_univ i)
    by_cases hj : j ≤ N
    · exact hmax (i, j) (by simp [S]; omega)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      exact zero_le
  have ha : a ≠ 0 := by
    intro h0
    have h := hle one_le_I_two (p one_le_I_two).natDegree
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h
    exact hi1 (leadingCoeff_eq_zero.mp h)
  have hint : ∀ i j, a⁻¹ * (p i).coeff j ∈ O := by
    intro i j
    rw [← O.valuation_le_one_iff, map_mul, map_inv₀]
    have hWitness : O.valuation a ≠ 0 := by rwa [ne_eq, Valuation.zero_iff]
    calc (O.valuation a)⁻¹ * O.valuation ((p i).coeff j)
        ≤ (O.valuation a)⁻¹ * O.valuation a := by gcongr; exact hle i j
      _ = 1 := inv_mul_cancel₀ hWitness
  have hl : ∀ i, C a⁻¹ * p i ∈ lifts O.subtype := fun i =>
    (lifts_iff_coeff_lifts _).2 fun n =>
      ⟨⟨a⁻¹ * (p i).coeff n, hint i n⟩, by simp [coeff_C_mul]⟩
  choose P hP using fun i => (mem_lifts _).1 (hl i)
  refine ⟨a, P, hP, i0, hInvJNonneg, O.subtype_injective ?_⟩
  rw [map_one, ← coeff_map, hP, coeff_C_mul, inv_mul_cancel₀ ha]

theorem exists_constant_residue_map (V : ValuationSubring K) (ρ : V →+* L)
    (hRhoBound18 : ρ '' {f | f.1 ∈ (algebraMap k K).range} ⊆ (algebraMap κ L).range) :
    ∃ σ : V.comap (algebraMap k K) →+* κ, ∀ a : V.comap (algebraMap k K),
      algebraMap κ L (σ a) = ρ ⟨algebraMap k K a, ValuationSubring.mem_comap.1 a.2⟩ := by
  have h : ∀ a : V.comap (algebraMap k K),
      ∃ b, algebraMap κ L b = ρ ⟨algebraMap k K a, ValuationSubring.mem_comap.1 a.2⟩ :=
    fun a => hRhoBound18 ⟨_, ⟨a.1, rfl⟩, rfl⟩
  choose f hf using h
  have inj := (algebraMap κ L).injective
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, hf⟩
  · apply inj
    rw [hf, map_one, ← ρ.map_one]
    congr 1; ext; simp
  · intro a b
    apply inj
    rw [hf, map_mul, hf, hf, ← map_mul]
    congr 1; ext; simp
  · apply inj
    rw [hf, map_zero, ← ρ.map_zero]
    congr 1; ext; simp
  · intro a b
    apply inj
    rw [hf, map_add, hf, hf, ← map_add]
    congr 1; ext; simp

theorem bound_of_specialization (V : ValuationSubring K) (ρ : V →+* L) (φ : V)
    (hRhoBound18 : ρ '' {f | f.1 ∈ (algebraMap k K).range} ⊆ (algebraMap κ L).range)
    {ι : Type} [Fintype ι] (p : ι → k[X]) (hp : ∃ i, p i ≠ 0) (x : ι → V)
    (hsum : ∑ i, aeval φ.1 (p i) * (x i).1 = 0) :
    ∃ Q : ι → κ[X], (∃ i, Q i ≠ 0) ∧ ∑ i, aeval (ρ φ) (Q i) * ρ (x i) = 0 := by
  obtain ⟨a, P, hP, i0, hInvJNonneg, h1⟩ := exists_scaled_polynomials_with_coeff_one V p hp
  obtain ⟨σ, hσ⟩ := exists_constant_residue_map V ρ hRhoBound18
  let e : V.comap (algebraMap k K) →+* V :=
    { toFun := fun c => ⟨algebraMap k K c, ValuationSubring.mem_comap.1 c.2⟩
      map_one' := by ext; simp
      map_mul' := by intros; ext; simp
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  have hK : ∀ i, V.subtype ((P i).eval₂ e φ) = algebraMap k K a⁻¹ * aeval φ.1 (p i) := by
    intro i
    have he : V.subtype.comp e = (algebraMap k K).comp (V.comap (algebraMap k K)).subtype := by
      ext; rfl
    rw [hom_eval₂, he, ← eval₂_map, hP, eval₂_mul, eval₂_C, aeval_def]
    rfl
  have hL : ∀ i, ρ ((P i).eval₂ e φ) = aeval (ρ φ) ((P i).map σ) := by
    intro i
    have he : ρ.comp e = (algebraMap κ L).comp σ := by ext c; simp [hσ, e]
    rw [hom_eval₂, aeval_def, eval₂_map, he]
  refine ⟨fun i => (P i).map σ, ⟨i0, fun h => ?_⟩, ?_⟩
  · have h2 := congrArg (coeff · hInvJNonneg) h
    simp [coeff_map, h1] at h2
  · have h0 : ∑ i, (P i).eval₂ e φ * x i = 0 := by
      apply V.subtype_injective
      simp only [map_sum, map_mul, hK, map_zero]
      simp only [ValuationSubring.subtype_apply, mul_assoc]
      rw [← Finset.mul_sum, hsum, mul_zero]
    have h3 := congrArg ρ h0
    simpa [map_sum, map_mul, hL] using h3

theorem transcendental_and_finrank_le_of_reduction (V : ValuationSubring K) (ρ : V →+* L) (φ : V) (hρ : Function.Surjective ρ)
    (hRhoBound18 : ρ '' {f | f.1 ∈ (algebraMap k K).range} ⊆ (algebraMap κ L).range)
    (hStepError : Transcendental κ (ρ φ)) : Transcendental k φ.1 ∧
    (FiniteDimensional k⟮φ.1⟯ K → FiniteDimensional κ⟮ρ φ⟯ L ∧
      finrank κ⟮ρ φ⟯ L ≤ finrank k⟮φ.1⟯ K) := by
  have tr : Transcendental k φ.1 := by
    rintro ⟨p, hp0, hFactor20⟩
    obtain ⟨Q, ⟨i, hQ⟩, hs⟩ := bound_of_specialization V ρ φ hRhoBound18 (ι := Unit) (fun _ => p)
      ⟨(), hp0⟩ (fun _ => 1) (by simp [hFactor20])
    exact hStepError ⟨Q i, hQ, by simpa using hs⟩
  refine ⟨tr, fun hfin => ?_⟩
  have key : ∀ s : Finset L, LinearIndependent (κ⟮ρ φ⟯) (fun i : s => (i : L)) →
      s.card ≤ finrank k⟮φ.1⟯ K := by
    intro s hs
    by_contra hlt
    push Not at hlt
    choose x hx using fun y : s => hρ y
    have hOneLe : ¬ LinearIndependent (k⟮φ.1⟯) (fun y : s => (x y).1) := by
      intro hli
      have h := hli.fintype_card_le_finrank
      simp only [Fintype.card_coe] at h
      omega
    obtain ⟨g, hg, i0, hiBound3⟩ := Fintype.not_linearIndependent_iff.1 hOneLe
    have rep : ∀ y : s, ∃ r d : k[X], d ≠ 0 ∧ (g y : K) = aeval φ.1 r / aeval φ.1 d := by
      intro y
      obtain ⟨r, d, hrd⟩ := (mem_adjoin_simple_iff (F := k) (α := φ.1) (g y : K)).1 (g y).2
      by_cases hd : d = 0
      · exact ⟨0, 1, one_ne_zero, by simp [hrd, hd]⟩
      · exact ⟨r, d, hd, hrd⟩
    choose r d hd hrd using rep
    have hDep2 : ∀ y, aeval φ.1 (d y) ≠ 0 := fun y h => tr ⟨d y, hd y, h⟩
    classical
    let p : s → k[X] := fun y => r y * ∏ z ∈ Finset.univ.erase y, d z
    have hEvalProducts : ∀ y, aeval φ.1 (p y) = (g y : K) * ∏ z, aeval φ.1 (d z) := by
      intro y
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ y), hrd y]
      simp only [p, map_mul, map_prod]
      field_simp [hDep2 y]
    have hg' : ∑ y, (g y : K) * (x y).1 = 0 := by
      have h := congrArg (fun t : K => t) hg
      simpa [Algebra.smul_def] using h
    have hp : ∃ y, p y ≠ 0 := by
      refine ⟨i0, mul_ne_zero (fun h0 => hiBound3 ?_) ?_⟩
      · apply Subtype.ext
        simp [hrd i0, h0]
      · exact Finset.prod_ne_zero_iff.2 fun z _ => hd z
    have hsum : ∑ y, aeval φ.1 (p y) * (x y).1 = 0 := by
      simp only [hEvalProducts, mul_comm _ (∏ z, _), mul_assoc]
      rw [← Finset.mul_sum, hg', mul_zero]
    obtain ⟨Q, ⟨j, hQ⟩, hs'⟩ := bound_of_specialization V ρ φ hRhoBound18 p hp x hsum
    have hind := Fintype.linearIndependent_iff.1 hs
      (fun y => aeval (AdjoinSimple.gen κ (ρ φ)) (Q y)) (by
        simpa [Algebra.smul_def, AdjoinSimple.coe_aeval_gen_apply, hx] using hs') j
    apply hStepError ⟨Q j, hQ, ?_⟩
    have h := congrArg (fun t : κ⟮ρ φ⟯ => (t : L)) hind
    simpa [AdjoinSimple.coe_aeval_gen_apply] using h
  have hrank : Module.rank (κ⟮ρ φ⟯) L ≤ finrank k⟮φ.1⟯ K := rank_le key
  exact ⟨Module.rank_lt_aleph0_iff.1 (hrank.trans_lt Cardinal.natCast_lt_aleph0),
    finrank_le_of_rank_le hrank⟩

end reduction_degree_bound_proof

theorem reduction_degree_bound_proof : DegreeLe2 := by
  intro k K κ L _ _ _ _ _ _ V ρ φ hρ hRhoBound18 hStepError
  exact reduction_degree_bound_proof.transcendental_and_finrank_le_of_reduction V ρ φ hρ hRhoBound18 hStepError

end ArithmeticCore.SmoothCurveData
