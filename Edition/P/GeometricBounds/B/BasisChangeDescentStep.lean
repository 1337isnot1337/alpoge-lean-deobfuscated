/- Reading edition
Proves injectivity-based reflection of filtration ring membership and finsum base change
to deduce descent of equivariant basis changes from a field to a subring avoiding finitely
many elements.
-/

import P.GeometricBounds.L.LaurentSeriesScalarIdentities
import P.GeometricBounds.L.LocalModelGrowthWiring

noncomputable section

namespace ArithmeticCore.MilnorWood2.Genus2.LocalModelGrowth

open LaurentFiltrations (CellDecomposition)
open RootMonodromy (monicPolynomialRootFacts puiseuxRootParametrization)
open LaurentFiltrations (CellDecomposition)
open RootMonodromy (monicPolynomialRootFacts puiseuxRootParametrization)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace basis_change_descent_step

variable {S K : Type} [CommRing S] [CommRing K] {g : ℕ}

theorem map_injective7 (ρ : S →+* K) (hρ : Function.Injective ρ) {x y : S⸨X⸩}
    (h : x.map ρ = y.map ρ) : x = y := by
  ext n
  apply hρ
  have := congrArg (fun z : K⸨X⸩ => z.coeff n) h
  simpa using this

def mapLattice (ρ : S →+* K) : S⸨X⸩ →+ K⸨X⸩ where
  toFun x := x.map ρ
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem map_smul' (ρ : S →+* K) (a : S) (x : S⸨X⸩) : (a • x).map ρ = ρ a • x.map ρ := by
  ext n
  simp [HahnSeries.coeff_smul]

theorem map_finsum_smul (ρ : S →+* K) (hρ : Function.Injective ρ) (b : ℕ → S) (F : ℕ → S⸨X⸩) :
    (∑ᶠ l, b l • F l).map ρ = ∑ᶠ l, ρ (b l) • (F l).map ρ := by
  have hMapSmul : (fun l => ρ (b l) • (F l).map ρ) = fun l => mapLattice ρ (b l • F l) := by
    funext l
    simp [mapLattice, map_smul']
  rw [hMapSmul]
  show mapLattice ρ _ = _
  by_cases hfin : (Function.support fun l => b l • F l).Finite
  · exact (mapLattice ρ).map_finsum hfin
  · have hs : (Function.support fun l => mapLattice ρ (b l • F l)) =
        Function.support fun l => b l • F l := by
      ext l
      simp only [Function.mem_support, ne_eq]
      constructor
      · intro h h0
        apply h
        rw [h0]
        exact map_zero _
      · intro h h0
        apply h
        apply map_injective7 ρ hρ
        rw [show (b l • F l).map ρ = mapLattice ρ (b l • F l) from rfl, h0]
        exact (map_zero (mapLattice ρ)).symm
    rw [finsum_of_infinite_support hfin, finsum_of_infinite_support (by rwa [hs])]
    exact map_zero _

theorem exists_factor_of_surjective (shiftedVertexProduct : BasisReduction) (ρ : S →+* K) (hρ : Function.Injective ρ) (C₀ : SaturatedFiltration S g)
    (hC₀ : C₀.IsStandard) (w : S⸨X⸩) (hw : w.map ρ ∈ (C₀.map ρ).ring) : w ∈ C₀.ring := by
  have hB := shiftedVertexProduct S g C₀ hC₀
  have hV : (C₀.map ρ).IsStandard := (hB.2.2.2.2.2.1 K ρ).1
  have h1 := ((shiftedVertexProduct K g (C₀.map ρ) hV).1 (w.map ρ)).1 hw
  refine (hB.1 w).2 (map_injective7 ρ hρ ?_)
  rw [map_finsum_smul ρ hρ]
  exact h1

theorem two_mul_genus_dvd_small (hg : 0 < g) : 2 * g ∣ small g := by
  unfold small
  apply Nat.dvd_factorial (by omega)
  calc 2 * g ≤ 4 * g + 2 := by omega
    _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _

end basis_change_descent_step

theorem basis_change_descent_step : BasisChangeDescentStep := by
  intro cells
  have cl := cells.order_zero_constant_coeff.base2
  have hRoot := cells.order_zero_constant_coeff.root
  have shiftedVertexProduct := cells.order_zero_constant_coeff.hReduce
  intro K _ g C D μ Φ hg hiso hD
  classical
  have hsymm : IsLeadingScaledAuto μ⁻¹ Φ.symm := (((cl K).2 μ).2 Φ hiso.1).1
  have hCoeffZero : ∀ m < -((2 * g : ℕ) : ℤ),
      (HahnSeries.single (-((2 * g : ℕ) : ℤ)) (1 : K)).coeff m = 0 :=
    fun m hm => HahnSeries.coeff_single_of_ne (ne_of_lt hm)
  have hz := hsymm (-((2 * g : ℕ) : ℤ)) _ hCoeffZero
  set z : K⸨X⸩ := Φ.symm (HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1) with hzDef
  refine ⟨(Finset.range (2 * g + 1)).image (fun l : ℕ => z.coeff (-(l : ℤ))), ?_⟩
  intro S _ ρ C₀ D₀ μ₀ hρ hT hBase hC₀ hCAux hC hD' hμ
  subst hC hD'
  have hB := shiftedVertexProduct S g C₀ hC₀
  have hBD := shiftedVertexProduct S g D₀ hCAux
  have hMapProp : (C₀.map ρ).IsStandard := (hB.2.2.2.2.2.1 K ρ).1
  have hZMem : z ∈ (C₀.map ρ).ring := by
    have h1 : (D₀.map ρ).f (2 * g) ∈ (D₀.map ρ).ring := Algebra.subset_adjoin ⟨2 * g, rfl⟩
    rw [← hiso.2] at h1
    obtain ⟨x, hx, hxe⟩ := Subalgebra.mem_map.1 h1
    have hxe' : Φ x = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
      rw [← hD]
      simpa using hxe
    have : z = x := by
      rw [hzDef, ← hxe', AlgEquiv.symm_apply_apply]
    rw [this]
    exact hx
  have hCoeffRange : ∀ l : ℕ, z.coeff (-(l : ℤ)) ∈ Set.range ρ := by
    intro l
    by_cases hl : l ≤ 2 * g
    · exact hT (Finset.mem_coe.2 (Finset.mem_image.2 ⟨l, Finset.mem_range.2 (by omega), rfl⟩))
    · have h0 : z.coeff (-(l : ℤ)) = 0 := (hz.1 _ (by push_cast; omega))
      exact ⟨0, by rw [h0, map_zero]⟩
  let a : ℕ → S := fun l => (hCoeffRange l).choose
  have ha : ∀ l, ρ (a l) = z.coeff (-(l : ℤ)) := fun l => (hCoeffRange l).choose_spec
  let z₀ : S⸨X⸩ := ∑ᶠ l, a l • C₀.f l
  have hMapZ2 : z₀.map ρ = z := by
    have hZDecomp := ((shiftedVertexProduct K g _ hMapProp).1 z).1 hZMem
    calc z₀.map ρ = ∑ᶠ l, ρ (a l) • (C₀.f l).map ρ := basis_change_descent_step.map_finsum_smul ρ hρ _ _
      _ = ∑ᶠ l : ℕ, z.coeff (-(l : ℤ)) • (C₀.map ρ).f l := by simp only [ha]; rfl
      _ = z := hZDecomp.symm
  have hCoeffMap : ∀ n, ρ (z₀.coeff n) = z.coeff n := by
    intro n
    rw [← hMapZ2]
    simp
  have hzZeroMem2 : z₀ ∈ C₀.ring :=
    basis_change_descent_step.exists_factor_of_surjective shiftedVertexProduct ρ hρ C₀ hC₀ z₀ (by rw [hMapZ2]; exact hZMem)
  have hMapMu : Units.map (ρ : S →* K) μ₀ = μ := Units.ext (by simpa using hμ)
  have hMuPow : ρ ((μ₀ ^ (-((2 * g : ℕ) : ℤ)) : Sˣ) : S) = ((μ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) := by
    rw [← hMapMu, ← map_zpow]
    rfl
  have hunit :
      ((μ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) * ((μ⁻¹ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) = 1 := by
    rw [← Units.val_mul, ← mul_zpow, mul_inv_cancel, one_zpow, Units.val_one]
  let y₀ : S⸨X⸩ := ((μ₀ ^ (-((2 * g : ℕ) : ℤ)) : Sˣ) : S) • z₀
  have hYCoeff : ∀ n, ρ (y₀.coeff n) = ((μ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) * z.coeff n := by
    intro n
    simp only [y₀, HahnSeries.coeff_smul, smul_eq_mul, map_mul, hMuPow, hCoeffMap]
  have hYProp : IsMonicPole (2 * g) y₀ := by
    constructor
    · apply hρ
      rw [hYCoeff, hz.2, HahnSeries.coeff_single_same, mul_one, hunit, map_one]
    · intro n hn
      apply hρ
      rw [hYCoeff, hz.1 n hn, mul_zero, map_zero]
  have h2g : IsUnit (((2 * g : ℕ)) : S) := by
    obtain ⟨c, hc⟩ := basis_change_descent_step.two_mul_genus_dvd_small hg
    rw [hc, Nat.cast_mul] at hBase
    exact isUnit_of_mul_isUnit_left hBase
  obtain ⟨Ψ, ⟨hΨ, hPsiProp⟩, -⟩ := hRoot S (2 * g) y₀ (by omega) h2g hYProp
  obtain ⟨Λ, hΛ, hLambdaProp⟩ := ((cl S).2 μ₀).1
  have hPhiProp : IsLeadingScaledAuto μ₀ (Ψ.trans Λ) := by
    have := (((cl S).2 1).2 Ψ hΨ).2.1 μ₀ Λ hΛ
    rwa [one_mul] at this
  have hzZeroEqSmul : z₀ = (((μ₀ ^ (-((2 * g : ℕ) : ℤ)) : Sˣ)⁻¹ : Sˣ) : S) • y₀ := by
    simp only [y₀, smul_smul, Units.inv_mul, one_smul]
  have hTransZZero : (Ψ.trans Λ) z₀ = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
    rw [AlgEquiv.trans_apply, hzZeroEqSmul, algEquiv_smul, hPsiProp, algEquiv_smul]
    ext n
    rw [HahnSeries.coeff_smul, hLambdaProp, HahnSeries.coeff_single]
    split_ifs with h
    · subst h
      simp
    · simp
  obtain ⟨Φ', hPhiSpec, hPhiEq2⟩ := (((cl S).2 μ₀).2 (Ψ.trans Λ) hPhiProp).2.2.1 K ρ
  rw [hMapMu] at hPhiSpec
  have hPhiPrimeZ : Φ' z = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
    rw [← hMapZ2, hPhiEq2, hTransZZero]
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
    split_ifs <;> simp
  have hPhiZSingle : Φ z = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
    rw [hzDef, AlgEquiv.apply_symm_apply]
  obtain ⟨Λ', hLambdaScale, hLambdaPrimeSpec2⟩ := ((cl K).2 μ⁻¹).1
  have hA : IsLeadingScaledAuto 1 (Φ.trans Λ') := by
    have := (((cl K).2 μ).2 Φ hiso.1).2.1 μ⁻¹ Λ' hLambdaScale
    rwa [mul_inv_cancel] at this
  have hA' : IsLeadingScaledAuto 1 (Φ'.trans Λ') := by
    have := (((cl K).2 μ).2 Φ' hPhiSpec).2.1 μ⁻¹ Λ' hLambdaScale
    rwa [mul_inv_cancel] at this
  let scaledZ : K⸨X⸩ := ((μ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) • z
  have hTwoGSpec : IsMonicPole (2 * g) scaledZ := by
    constructor
    · simp only [scaledZ, HahnSeries.coeff_smul, smul_eq_mul]
      rw [hz.2, HahnSeries.coeff_single_same, mul_one, hunit]
    · intro n hn
      simp only [scaledZ, HahnSeries.coeff_smul, smul_eq_mul]
      rw [hz.1 n hn, mul_zero]
  have hTwoGUnit2 : IsUnit (((2 * g : ℕ)) : K) := by
    have := h2g.map ρ
    rwa [map_natCast] at this
  have hAutUnique : ∀ F : K⸨X⸩ ≃ₐ[K] K⸨X⸩, F z = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 →
      (F.trans Λ') scaledZ = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
    intro F hF
    rw [AlgEquiv.trans_apply, algEquiv_smul, hF, algEquiv_smul]
    ext n
    rw [HahnSeries.coeff_smul, hLambdaPrimeSpec2, HahnSeries.coeff_single]
    split_ifs with h
    · subst h
      rw [smul_eq_mul, mul_one]
      exact hunit
    · simp
  obtain ⟨normalAut, -, huniq⟩ := hRoot K (2 * g) scaledZ (by omega) hTwoGUnit2 hTwoGSpec
  have hAB : Φ.trans Λ' = Φ'.trans Λ' :=
    (huniq _ ⟨hA, hAutUnique Φ hPhiZSingle⟩).trans (huniq _ ⟨hA', hAutUnique Φ' hPhiPrimeZ⟩).symm
  have hPhiEq : Φ' = Φ := by
    refine AlgEquiv.ext fun x => ?_
    apply Λ'.injective
    have := congrArg (fun F : K⸨X⸩ ≃ₐ[K] K⸨X⸩ => F x) hAB
    simpa using this.symm
  refine ⟨Ψ.trans Λ, hPhiProp, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
    apply basis_change_descent_step.exists_factor_of_surjective shiftedVertexProduct ρ hρ D₀ hCAux
    show ((Ψ.trans Λ) x).map ρ ∈ _
    rw [← hPhiEq2, hPhiEq, ← hiso.2]
    exact Subalgebra.mem_map.2 ⟨x.map ρ, (hB.2.2.2.2.2.1 K ρ).2.2.2.1 x hx, rfl⟩
  · intro hy
    refine Subalgebra.mem_map.2 ⟨(Ψ.trans Λ).symm y, ?_, by simp⟩
    apply basis_change_descent_step.exists_factor_of_surjective shiftedVertexProduct ρ hρ C₀ hC₀
    have h1 : Φ (((Ψ.trans Λ).symm y).map ρ) = y.map ρ := by
      rw [← hPhiEq, hPhiEq2, AlgEquiv.apply_symm_apply]
    have h2 : y.map ρ ∈ (C₀.map ρ).ring.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩) := by
      rw [hiso.2]
      exact (hBD.2.2.2.2.2.1 K ρ).2.2.2.1 y hy
    obtain ⟨x, hx, hxe⟩ := Subalgebra.mem_map.1 h2
    have h3 : ((Ψ.trans Λ).symm y).map ρ = x := by
      apply Φ.injective
      rw [h1]
      simpa using hxe.symm
    rw [h3]
    exact hx

end ArithmeticCore.MilnorWood2.Genus2.LocalModelGrowth
