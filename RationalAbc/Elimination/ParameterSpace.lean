import RationalAbc.Elimination.SubspaceReduction
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Tactic.Abel

/-!
# Keeping the constant coefficients while reducing the subspace

Project 11, P.M07592. Original mathematics by Alpöge–Anonymous–Claude.
Take the span of the prescribed pure powers together with the original
subspace multiplied by a fresh univariate parameter. Project to the
constant coefficient and reduce the subspace while preserving its image.
The pure powers are independent. The reduced space has at most one more
dimension than their span, so at most one additional polynomial is needed
to generate its kernel.
-/

open MvPolynomial
noncomputable section
namespace RationalAbcReading.Elimination

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]

-- Project 11 · P.M07592 · lines 9–12
def parameterSpace (U : Submodule K (MvPolynomial φ L)) (a : φ → ℕ) :
    Submodule K (Polynomial (MvPolynomial φ L)) :=
  Submodule.span K (Set.range fun v => Polynomial.C (X v ^ a v)) ⊔
    U.map ((Polynomial.monomial 1).restrictScalars K)

-- Project 11 · P.M07592 · lines 14–31
private theorem independent_pure_powers (a : φ → ℕ) (ha : ∀ v, a v ≠ 0) :
    LinearIndependent K (fun v => (X v ^ a v : MvPolynomial φ L)) := by
  classical
  have hinj : Function.Injective fun v => Finsupp.single v (a v) := by
    intro v w hvw
    by_contra hne
    have := congrArg (fun f => f v) hvw
    simp [Ne.symm hne] at this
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

-- Project 11 · P.M07592 · lines 33–57
private theorem parameterSpace_decomposition {U : Submodule K (MvPolynomial φ L)} {a : φ → ℕ}
    {y : Polynomial (MvPolynomial φ L)} (hy : y ∈ parameterSpace U a) :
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

-- Rank-nullity leaves at most one new generator in the kernel.
-- Work with the underlying vectors so subsequent spans use a single carrier.
private theorem kernel_generator_of_rank {A B : Type} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (π : A →ₗ[K] B) (V : Submodule K A)
    [FiniteDimensional K V] (n : ℕ) (hr : Module.finrank K V ≤ n + 1)
    (hi : Module.finrank K (V.map π) = n) :
    ∃ w ∈ V, π w = 0 ∧ ∀ x ∈ V, π x = 0 → ∃ d : K, d • w = x := by
  have hk : Module.finrank K (LinearMap.ker (π.domRestrict V)) ≤ 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥V) (V₂ := B) (π.domRestrict V)
    rw [LinearMap.range_domRestrict, hi] at h
    omega
  obtain ⟨w, hw⟩ := (finrank_le_one_iff (K := K) (V := ↥(LinearMap.ker (π.domRestrict V)))).mp hk
  refine ⟨w.val.val, w.val.property, w.property, ?_⟩
  intro x hx hx0
  obtain ⟨d, hd⟩ := hw ⟨⟨x, hx⟩, hx0⟩
  exact ⟨d, congrArg (fun z : LinearMap.ker (π.domRestrict V) => z.val.val) hd⟩

set_option maxHeartbeats 1600000 in  -- Project 11 · P.M07592 · lines 59–137
theorem choose_parameter_relations [Infinite K] [Fintype φ] (dependence : PolynomialDependence)
    (hnorm : SubspaceReduction) (U : Submodule K (MvPolynomial φ L)) (hU : U.FG) (a : φ → ℕ) (ha : ∀ v, a v ≠ 0) :
    ∃ f₀ ∈ U, ∃ (h : φ → MvPolynomial φ L) (s : ℕ), (∀ v, h v ∈ U) ∧
      Submodule.span L (parameterSpace U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
        Submodule.span L (insert (Polynomial.monomial 1 f₀)
            (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) *
          Submodule.span L (parameterSpace U a : Set (Polynomial (MvPolynomial φ L))) ^ s ⊔
        ⨆ j ≤ s, Submodule.span L (parameterSpace U a : Set (Polynomial (MvPolynomial φ L))) ^ j := by
  classical
  let π : Polynomial (MvPolynomial φ L) →ₗ[K] MvPolynomial φ L :=
    (Polynomial.lcoeff (MvPolynomial φ L) 0).restrictScalars K
  have hπ : ∀ y, π y = y.coeff 0 := fun y => rfl
  have hli := independent_pure_powers (K := K) (L := L) a ha
  have hconst : ∀ v, Polynomial.C (X v ^ a v) ∈ parameterSpace U a := fun v =>
    Submodule.mem_sup_left (Submodule.subset_span ⟨v, rfl⟩)
  have himage : (parameterSpace U a).map π =
      Submodule.span K (Set.range fun v => (X v ^ a v : MvPolynomial φ L)) := by
    apply le_antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact (parameterSpace_decomposition hy).1
    · rw [Submodule.span_le]
      rintro _ ⟨v, rfl⟩
      exact ⟨_, hconst v, by rw [hπ, Polynomial.coeff_C_zero]⟩
  have himageRank : Module.finrank K (Submodule.span K (Set.range fun v => (X v ^ a v : MvPolynomial φ L))) =
      Fintype.card φ := finrank_span_eq_card hli
  have hfinite : (parameterSpace U a).FG := (Submodule.fg_span (Set.finite_range _)).sup (hU.map _)
  obtain ⟨V', s, hsmall, hrank, hpreserves, hrelation⟩ := hnorm K L (Polynomial (MvPolynomial φ L)) (MvPolynomial φ L)
    (Fintype.card φ + 1) (parameterSpace U a) π (dependence L φ) hfinite (by rw [himage, himageRank]; omega)
  have hq : ∀ v, ∃ q ∈ V', π q = X v ^ a v := fun v => by
    have : X v ^ a v ∈ V'.map π := by rw [hpreserves, himage]; exact Submodule.subset_span ⟨v, rfl⟩
    exact Submodule.mem_map.mp this
  choose q hqMem hqCoeff using hq
  have hh : ∀ v, ∃ u ∈ U, q v = Polynomial.C (X v ^ a v) + Polynomial.monomial 1 u := fun v => by
    obtain ⟨-, u, hu, heq⟩ := parameterSpace_decomposition (hsmall (hqMem v))
    refine ⟨u, hu, ?_⟩
    rw [← hqCoeff v, hπ]
    exact heq
  choose h hhMem hqForm using hh
  have : FiniteDimensional K (parameterSpace U a) := Module.Finite.iff_fg.mpr hfinite
  have : FiniteDimensional K V' := Submodule.finiteDimensional_of_le hsmall
  obtain ⟨w, hwMem, hw0, hw⟩ := kernel_generator_of_rank π V' (Fintype.card φ) hrank
    (by rw [hpreserves, himage, himageRank])
  obtain ⟨-, f₀, hf₀, hwf⟩ := parameterSpace_decomposition (hsmall hwMem)
  rw [← hπ, hw0, map_zero, zero_add] at hwf
  have hspan : Submodule.span L (V' : Set (Polynomial (MvPolynomial φ L))) ≤
      Submodule.span L (insert (Polynomial.monomial 1 f₀)
        (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) := by
    rw [Submodule.span_le]
    intro y hy
    apply Submodule.span_le_restrictScalars K L
    have hyS : π y ∈ Submodule.span K (Set.range fun v => (X v ^ a v : MvPolynomial φ L)) := by
      rw [← himage, ← hpreserves]; exact Submodule.mem_map_of_mem hy
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hyS
    have hr : y - ∑ v, c v • q v ∈ V' := V'.sub_mem hy (V'.sum_mem fun v _ => V'.smul_mem _ (hqMem v))
    have hrk : π (y - ∑ v, c v • q v) = 0 := by
      rw [map_sub, map_sum]
      simp only [map_smul, hqCoeff]
      rw [hc, sub_self]
    obtain ⟨d, hd'⟩ := hw _ hr hrk
    have hy' : y = d • Polynomial.monomial 1 f₀ +
        ∑ v, c v • (Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v)) := by
      rw [← hwf, hd']
      simp only [← hqForm]
      exact (sub_add_cancel _ _).symm
    rw [hy']
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨v, rfl⟩)))
  refine ⟨f₀, hf₀, h, s, hhMem, le_trans hrelation ?_⟩
  gcongr ?_ * _ ⊔ _

end RationalAbcReading.Elimination
