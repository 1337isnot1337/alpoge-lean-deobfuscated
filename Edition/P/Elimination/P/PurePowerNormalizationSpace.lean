/- Reading edition
For infinite K, finite φ, finite-dim U, and a v ≠ 0, projects normalizationSpace U
a via coeff 0 and applies transcendence and normalization hypotheses to bound its
L-span powers by monomial 1 f₀ and C (X v^a v) + monomial 1 (h v) with f₀, h v ∈ U.
-/

import P.Elimination.W.WeightedPolynomialEliminationPrinciples

open MvPolynomial
noncomputable section
namespace ArithmeticCore.PolynomialElimination

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]

def normalizationSpace (U : Submodule K (MvPolynomial φ L)) (a : φ → ℕ) :
    Submodule K (Polynomial (MvPolynomial φ L)) :=
  Submodule.span K (Set.range fun v => Polynomial.C (X v ^ a v)) ⊔
    U.map ((Polynomial.monomial 1).restrictScalars K)

private theorem linear_independent_X_powers (a : φ → ℕ) (ha : ∀ v, a v ≠ 0) :
    LinearIndependent K (fun v => (X v ^ a v : MvPolynomial φ L)) := by
  classical
  have hinj : Function.Injective fun v => Finsupp.single v (a v) := by
    intro v w hvw
    by_contra hvNeW
    have := congrArg (fun f => f v) hvw
    simp [Ne.symm hvNeW] at this
    exact ha v this
  have hL : LinearIndependent L (fun v => (X v ^ a v : MvPolynomial φ L)) := by
    have := (MvPolynomial.basisMonomials φ L).linearIndependent.comp _ hinj
    convert this using 1
    funext v
    simp [X_pow_eq_monomial]
  refine hL.restrict_scalars ?_
  intro c d hcd
  simp only [Algebra.smul_def, mul_one] at hcd
  exact (algebraMap K L).injective hcd

private theorem normalization_space_decomposition {U : Submodule K (MvPolynomial φ L)} {a : φ → ℕ}
    {y : Polynomial (MvPolynomial φ L)} (hy : y ∈ normalizationSpace U a) :
    y.coeff 0 ∈ Submodule.span K (Set.range fun v => (X v ^ a v : MvPolynomial φ L)) ∧
      ∃ u ∈ U, y = Polynomial.C (y.coeff 0) + Polynomial.monomial 1 u := by
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hq
  have key : p = Polynomial.C (p.coeff 0) ∧
      p.coeff 0 ∈ Submodule.span K (Set.range fun v => (X v ^ a v : MvPolynomial φ L)) := by
    clear hy hq
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      dsimp only
      rw [Polynomial.coeff_C_zero]
      exact ⟨rfl, Submodule.subset_span ⟨v, rfl⟩⟩
    | zero => simp
    | add x y _ _ hx hy =>
      refine ⟨?_, by simpa using Submodule.add_mem _ hx.2 hy.2⟩
      rw [Polynomial.coeff_add, map_add, ← hx.1, ← hy.1]
    | smul c x _ hx =>
      refine ⟨?_, by simpa using Submodule.smul_mem _ c hx.2⟩
      rw [Polynomial.coeff_smul, ← Polynomial.smul_C, ← hx.1]
  have hc : (p + ((Polynomial.monomial 1).restrictScalars K) u).coeff 0 = p.coeff 0 := by simp
  rw [hc]
  exact ⟨key.2, u, hu, by rw [LinearMap.restrictScalars_apply, ← key.1]⟩

theorem exists_pure_power_normalization [Infinite K] [Fintype φ] (hTransBound : PolynomialTranscendenceBound)
    (hnorm : ProjectionPreservingNormalization) (U : Submodule K (MvPolynomial φ L)) (hU : U.FG) (a : φ → ℕ) (ha : ∀ v, a v ≠ 0) :
    ∃ f₀ ∈ U, ∃ (h : φ → MvPolynomial φ L) (s : ℕ), (∀ v, h v ∈ U) ∧
      Submodule.span L (normalizationSpace U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
        Submodule.span L (insert (Polynomial.monomial 1 f₀)
            (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) *
          Submodule.span L (normalizationSpace U a : Set (Polynomial (MvPolynomial φ L))) ^ s ⊔
        ⨆ j ≤ s, Submodule.span L (normalizationSpace U a : Set (Polynomial (MvPolynomial φ L))) ^ j := by
  classical
  let π : Polynomial (MvPolynomial φ L) →ₗ[K] MvPolynomial φ L :=
    (Polynomial.lcoeff (MvPolynomial φ L) 0).restrictScalars K
  have hπ : ∀ y, π y = y.coeff 0 := fun y => rfl
  have hli := linear_independent_X_powers (K := K) (L := L) a ha
  have hConstPowMem : ∀ v, Polynomial.C (X v ^ a v) ∈ normalizationSpace U a := fun v =>
    Submodule.mem_sup_left (Submodule.subset_span ⟨v, rfl⟩)
  have hMapEqSpan : (normalizationSpace U a).map π =
      Submodule.span K (Set.range fun v => (X v ^ a v : MvPolynomial φ L)) := by
    apply le_antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact (normalization_space_decomposition hy).1
    · rw [Submodule.span_le]
      rintro _ ⟨v, rfl⟩
      exact ⟨_, hConstPowMem v, by rw [hπ, Polynomial.coeff_C_zero]⟩
  have hSpanFinrank : Module.finrank K (Submodule.span K (Set.range fun v => (X v ^ a v : MvPolynomial φ L))) =
      Fintype.card φ := finrank_span_eq_card hli
  have hSubmoduleFG : (normalizationSpace U a).FG := (Submodule.fg_span (Set.finite_range _)).sup (hU.map _)
  obtain ⟨V', s, hVSub, hFinrankLe, hMapEq, hSpanPowLe⟩ := hnorm K L (Polynomial (MvPolynomial φ L)) (MvPolynomial φ L)
    (Fintype.card φ + 1) (normalizationSpace U a) π (hTransBound L φ) hSubmoduleFG (by rw [hMapEqSpan, hSpanFinrank]; omega)
  have hq : ∀ v, ∃ q ∈ V', π q = X v ^ a v := fun v => by
    have : X v ^ a v ∈ V'.map π := by rw [hMapEq, hMapEqSpan]; exact Submodule.subset_span ⟨v, rfl⟩
    exact Submodule.mem_map.mp this
  choose q hqMem hMapEqPow using hq
  have hh : ∀ v, ∃ u ∈ U, q v = Polynomial.C (X v ^ a v) + Polynomial.monomial 1 u := fun v => by
    obtain ⟨-, u, hu, heq⟩ := normalization_space_decomposition (hVSub (hqMem v))
    refine ⟨u, hu, ?_⟩
    rw [← hMapEqPow v, hπ]
    exact heq
  choose h hMemU hqDecomposition using hh
  have : FiniteDimensional K (normalizationSpace U a) := Module.Finite.iff_fg.mpr hSubmoduleFG
  have : FiniteDimensional K V' := Submodule.finiteDimensional_of_le hVSub
  have hKerFinrankLeOne : Module.finrank K (LinearMap.ker (π.domRestrict V')) ≤ 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (π.domRestrict V')
    have h2 : Module.finrank K (LinearMap.range (π.domRestrict V')) = Fintype.card φ := by
      rw [LinearMap.range_domRestrict, hMapEq, hMapEqSpan, hSpanFinrank]
    omega
  obtain ⟨w, hw⟩ := finrank_le_one_iff.mp hKerFinrankLeOne
  have hw0 : π ((w : V') : Polynomial (MvPolynomial φ L)) = 0 := w.2
  obtain ⟨-, f₀, hf₀, hwf⟩ := normalization_space_decomposition (hVSub (w : V').2)
  rw [← hπ, hw0, map_zero, zero_add] at hwf
  have hSpanLe : Submodule.span L (V' : Set (Polynomial (MvPolynomial φ L))) ≤
      Submodule.span L (insert (Polynomial.monomial 1 f₀)
        (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) := by
    rw [Submodule.span_le]
    intro y hy
    apply Submodule.span_le_restrictScalars K L
    have hyS : π y ∈ Submodule.span K (Set.range fun v => (X v ^ a v : MvPolynomial φ L)) := by
      rw [← hMapEqSpan, ← hMapEq]; exact Submodule.mem_map_of_mem hy
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hyS
    have hr : y - ∑ v, c v • q v ∈ V' := V'.sub_mem hy (V'.sum_mem fun v _ => V'.smul_mem _ (hqMem v))
    have hrk : (⟨_, hr⟩ : V') ∈ LinearMap.ker (π.domRestrict V') := by
      rw [LinearMap.mem_ker]
      change π (y - ∑ v, c v • q v) = 0
      rw [map_sub, map_sum]
      simp only [map_smul, hMapEqPow]
      rw [hc, sub_self]
    obtain ⟨d, hd⟩ := hw ⟨_, hrk⟩
    have hd' : d • ((w : V') : Polynomial (MvPolynomial φ L)) = y - ∑ v, c v • q v :=
      congrArg (fun z : LinearMap.ker (π.domRestrict V') => ((z : V') : Polynomial (MvPolynomial φ L))) hd
    have hy' : y = d • Polynomial.monomial 1 f₀ +
        ∑ v, c v • (Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v)) := by
      rw [← hwf, hd']
      simp only [← hqDecomposition]
      abel
    rw [hy']
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨v, rfl⟩)))
  refine ⟨f₀, hf₀, h, s, hMemU, le_trans hSpanPowLe ?_⟩
  gcongr ?_ * _ ⊔ _

end ArithmeticCore.PolynomialElimination
