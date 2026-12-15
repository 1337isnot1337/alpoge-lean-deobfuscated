/- Reading edition
Builds the real-linear period isomorphism and its complex structure, shows rational orbit
spans are complex-stable, and uses vanishing sections to prove points avoid the lattice
and torsion fixedness transfers.
-/

import P.Periods.C.ConcreteEstimateInterfaces
import P.Periods.A.ArithmeticThetaSystemHomomorphisms

namespace PeriodLatticeRealization.ConcreteEstimates

open Transcendence.K Torsion5 Matrix ArithmeticThetaSystem

namespace DenseOrbitUnramified

section ArithmeticBounds

variable {g : ℕ}

noncomputable def periodLinearMap2 (Ω : Matrix (Fin g) (Fin g) ℂ) : V (Fin g) →ₗ[ℝ] (Fin g → ℂ) where
  toFun := remaining_condition Ω
  map_add' a b := by
    ext i
    simp only [remaining_condition, hcLe2, mulVec, dotProduct, Prod.fst_add, Prod.snd_add, Pi.add_apply, Complex.ofReal_add, mul_add,
      Finset.sum_add_distrib]
    ring
  map_smul' t a := by
    ext i
    simp only [remaining_condition, hcLe2, mulVec, dotProduct, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, RingHom.id_apply, Complex.real_smul, Pi.add_apply, Finset.mul_sum, mul_add]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

theorem periodLinearMap_apply (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) : periodLinearMap2 Ω a = remaining_condition Ω a := rfl

theorem periodLinearMap_injective {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω) : Function.Injective (periodLinearMap2 Ω) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  have h1 : a.1 = 0 := by
    have hm : (Ω.map Complex.im) *ᵥ a.1 = 0 := by
      ext i
      have := congrArg Complex.im (congrFun ha i)
      simpa [periodLinearMap_apply, remaining_condition, hcLe2, mulVec, dotProduct, Complex.im_sum, Complex.mul_im] using this
    by_contra hNonzero
    have := h.2.dotProduct_mulVec_pos hNonzero
    rw [hm, dotProduct_zero] at this
    exact lt_irrefl _ this
  have h2 : a.2 = 0 := by
    ext i
    have := congrFun ha i
    simp only [periodLinearMap_apply, remaining_condition, hcLe2, h1, Pi.add_apply, Pi.zero_apply] at this
    simpa [mulVec, dotProduct, hcLe2] using this
  exact Prod.ext h1 h2

theorem finrank_eq2 : Module.finrank ℝ (V (Fin g)) = Module.finrank ℝ (Fin g → ℂ) := by
  simp [Module.finrank_prod, Module.finrank_pi_fintype, Complex.finrank_real_complex]
  ring

noncomputable def periodLinearEquiv {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω) : V (Fin g) ≃ₗ[ℝ] (Fin g → ℂ) :=
  LinearEquiv.ofBijective (periodLinearMap2 Ω) ⟨periodLinearMap_injective h,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank finrank_eq2).1 (periodLinearMap_injective h)⟩

noncomputable def complexStructure2 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω) : V (Fin g) →ₗ[ℝ] V (Fin g) :=
  (periodLinearEquiv h).symm.toLinearMap ∘ₗ (Complex.I • LinearMap.id) ∘ₗ (periodLinearEquiv h).toLinearMap

theorem period_complex_structure {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω) (v : V (Fin g)) :
    remaining_condition Ω (complexStructure2 h v) = Complex.I • remaining_condition Ω v := by
  have := (periodLinearEquiv h).apply_symm_apply (Complex.I • remaining_condition Ω v)
  exact this

theorem eq_complex_structure_of_period {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω) {v w : V (Fin g)} (hw : remaining_condition Ω w = Complex.I • remaining_condition Ω v) :
    w = complexStructure2 h v :=
  periodLinearMap_injective h (by rw [periodLinearMap_apply, periodLinearMap_apply, hw, period_complex_structure])

theorem span_rat_points_eq_top : Submodule.span ℝ (Set.range (withTensor : RatCharSpace (Fin g) → V (Fin g))) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  have hx : x = ∑ i, x.1 i • withTensor ((Pi.single i 1, 0) : RatCharSpace (Fin g)) +
      ∑ i, x.2 i • withTensor ((0, Pi.single i 1) : RatCharSpace (Fin g)) := by
    ext j <;> simp only [withTensor, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
      Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      simp [Pi.single_apply] <;>
      rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)] <;> simp
  rw [hx]
  exact add_mem (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

end ArithmeticBounds

variable {g k g' k' : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : ArithmeticThetaSystem g k Γ} {Y : ArithmeticThetaSystem g' k' Γ}

theorem hom_commutes_complex_structure (ψ : Hom Y X) (w : V (Fin g')) : ψ.real (complexStructure2 Y.siegelProof w) = complexStructure2 X.siegelProof (ψ.real w) := by
  obtain ⟨N, hN⟩ := ψ.linear
  refine eq_complex_structure_of_period X.siegelProof ?_
  rw [hN, period_complex_structure, hN, mulVec_smul]

def maps2 (φ : Hom Y X) : Submodule ℚ (RatCharSpace (Fin g)) := ⨆ ρ : Hom X X, LinearMap.range (ρ.comp φ).hLattice10

theorem orbit_mem_rational_span (φ : Hom Y X) (ρ : Hom X X) (w : V (Fin g')) :
    ρ.real (φ.real w) ∈ Submodule.span ℝ (withTensor '' (maps2 φ : Set (RatCharSpace (Fin g)))) := by
  have key : Submodule.span ℝ (Set.range (withTensor : RatCharSpace (Fin g') → V (Fin g'))) ≤
      (Submodule.span ℝ (withTensor '' (maps2 φ : Set (RatCharSpace (Fin g))))).comap (ρ.real ∘ₗ φ.real) := by
    rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    refine Submodule.subset_span ⟨(ρ.comp φ).hLattice10 c, Submodule.mem_iSup_of_mem ρ ⟨c, rfl⟩, ?_⟩
    show withTensor (ρ.hLattice10 (φ.hLattice10 c)) = ρ.real (φ.real (withTensor c))
    rw [φ.realTensor, ρ.realTensor]
  exact key (span_rat_points_eq_top ▸ Submodule.mem_top)

theorem withTensor_add2 (a b : RatCharSpace (Fin g)) : withTensor (a + b) = withTensor a + withTensor b := map_add ratToRealLinear a b

theorem withTensor_zero : withTensor (0 : RatCharSpace (Fin g)) = 0 := map_zero ratToRealLinear

theorem orbitSpan_isComplexStable (φ : Hom Y X) : IsComplexStableSpan X.Ω (maps2 φ) := by
  intro v hWitness w hw
  rw [eq_complex_structure_of_period X.siegelProof hw]
  have key : Submodule.span ℝ (withTensor '' (maps2 φ : Set (RatCharSpace (Fin g)))) ≤
      (Submodule.span ℝ (withTensor '' (maps2 φ : Set (RatCharSpace (Fin g))))).comap (complexStructure2 X.siegelProof) := by
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    refine Submodule.iSup_induction _ (motive := fun u : RatCharSpace (Fin g) =>
      complexStructure2 X.siegelProof (withTensor u) ∈ Submodule.span ℝ (withTensor '' (maps2 φ : Set (RatCharSpace (Fin g))))) hu ?_ ?_ ?_
    · rintro ρ _ ⟨c, rfl⟩
      show complexStructure2 X.siegelProof (withTensor (ρ.hLattice10 (φ.hLattice10 c))) ∈ _
      rw [← ρ.realTensor, ← φ.realTensor, ← hom_commutes_complex_structure ρ, ← hom_commutes_complex_structure φ]
      exact orbit_mem_rational_span φ ρ _
    · rw [withTensor_zero, map_zero]
      exact zero_mem _
    · intro x y hx hy
      rw [withTensor_add2, map_add]
      exact add_mem hx hy
  exact key hWitness

theorem bot_isComplexStable : IsComplexStableSpan X.Ω ⊥ := by
  intro v hWitness w hw
  have hvZero : v = 0 := by
    simpa [withTensor_zero] using hWitness
  rw [eq_complex_structure_of_period X.siegelProof hw, hvZero, map_zero]
  exact zero_mem _

theorem nsmul_not_mem_lattice (cut : VanishingSectionExists) (X : ArithmeticThetaSystem g k Γ) (a : V (Fin g)) (ν : ℕ) (g₀ : g ≠ 0)
    (hPowNeZero4 : ν ≠ 0) (hs : IsDeterminingSet X (.range fun ρ : Hom X X => ρ.real a)) : ν • a ∉ X.periodLattice3 := by
  intro ha
  have ne : (⊥ : Submodule ℚ (RatCharSpace (Fin g))) ≠ ⊤ := by
    intro h
    have h1 : ((Pi.single ⟨0, Nat.pos_of_ne_zero g₀⟩ 1, 0) : RatCharSpace (Fin g)) ∈ (⊥ : Submodule ℚ (RatCharSpace (Fin g))) :=
      h ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at h1
    have h2 := congrArg (fun x : RatCharSpace (Fin g) => x.1 ⟨0, Nat.pos_of_ne_zero g₀⟩) h1
    simp at h2
  obtain ⟨r, r₀, hRMem10, F, F₀, hF, hz⟩ := cut g k Γ X ⊥ ν ne hPowNeZero4 bot_isComplexStable
  refine F₀ (hs r r₀ hRMem10 F hF ?_)
  rintro _ ⟨ρ, rfl⟩
  refine hz _ 0 (zero_mem _) ?_
  rw [sub_zero, ← map_nsmul]
  exact ρ.real_mem_periodLattice ha

theorem orbitSpan_eq_top (cut : VanishingSectionExists) (X : ArithmeticThetaSystem g k Γ) (a : V (Fin g)) (ν : ℕ) (hPowNeZero4 : ν ≠ 0)
    (hs : IsDeterminingSet X (.range fun ρ : Hom X X => ρ.real a)) (φ : Hom Y X) (b : V (Fin g'))
    (hb : ν • a - φ.real b ∈ X.periodLattice3) : maps2 φ = ⊤ := by
  by_contra ne
  obtain ⟨r, r₀, hRMem10, F, F₀, hF, hz⟩ := cut g k Γ X (maps2 φ) ν ne hPowNeZero4 (orbitSpan_isComplexStable φ)
  refine F₀ (hs r r₀ hRMem10 F hF ?_)
  rintro _ ⟨ρ, rfl⟩
  refine hz _ _ (orbit_mem_rational_span φ ρ b) ?_
  rw [← map_nsmul, ← map_sub]
  exact ρ.real_mem_periodLattice hb

def IsPrimaryFixedMod (X : ArithmeticThetaSystem g k Γ) (σ : Γ) (p : ℕ) (x : RatCharSpace (Fin g)) : Prop :=
  ∃ s : ℕ, p ^ s • (X.action σ (x : RatCharSpace (Fin g) ⧸ X.lattice) - (x : RatCharSpace (Fin g) ⧸ X.lattice)) = 0

theorem add9 {σ : Γ} {p : ℕ} {x y : RatCharSpace (Fin g)} (hx : IsPrimaryFixedMod X σ p x) (hy : IsPrimaryFixedMod X σ p y) :
    IsPrimaryFixedMod X σ p (x + y) := by
  obtain ⟨s, hs⟩ := hx
  obtain ⟨t, ht⟩ := hy
  refine ⟨s + t, ?_⟩
  have e₁ : ∀ z : RatCharSpace (Fin g) ⧸ X.lattice, p ^ (s + t) • z = p ^ s • p ^ t • z := fun z => by rw [pow_add, mul_smul]
  have e₂ : ∀ z : RatCharSpace (Fin g) ⧸ X.lattice, p ^ (s + t) • z = p ^ t • p ^ s • z := fun z => by
    rw [pow_add, mul_comm, mul_smul]
  rw [QuotientAddGroup.mk_add, map_add, add_sub_add_comm, smul_add, e₂, hs, e₁, ht, smul_zero, smul_zero, add_zero]

theorem hom_image_primary_fixed {σ : Γ} {p : ℕ} (hp : p.Prime) (hY : Y.FixesPrimeToPTorsion σ p) (ψ : Hom Y X) (c : RatCharSpace (Fin g')) :
    IsPrimaryFixedMod X σ p (ψ.hLattice10 c) := by
  obtain ⟨m₁, hm1Pos, hm₁⟩ := RationalLattice.exists_int_matrix_multiple c
  have hm : (k' * m₁) • c ∈ Y.lattice := by
    rw [mul_smul]
    exact Y.exponent _ hm₁
  obtain ⟨s, m', hm', hFactor⟩ := Nat.exists_eq_pow_mul_and_not_dvd (mul_ne_zero Y.ne_zero hm1Pos) p hp.one_lt.ne'
  have wittAdditionPullback : Nat.Coprime (p ^ s) m' := Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.2 hm')
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 wittAdditionPullback
  have hZsmulMem : ((k' * m₁ : ℕ) : ℤ) • c ∈ Y.lattice := by rw [natCast_zsmul]; exact hm
  have hc : c = (u * (p ^ s : ℕ) : ℤ) • c + (v * m' : ℤ) • c := by rw [← add_smul, huv, one_smul]
  have h1 : ((m' • ((u * (p ^ s : ℕ) : ℤ) • c) : RatCharSpace (Fin g')) : RatCharSpace (Fin g') ⧸ Y.lattice) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff, ← natCast_zsmul, smul_smul]
    have : ((m' : ℤ) * (u * (p ^ s : ℕ))) = u * ((k' * m₁ : ℕ) : ℤ) := by rw [hFactor]; push_cast; ring
    rw [this, ← smul_smul]
    exact Y.lattice.zsmul_mem hZsmulMem u
  have hAction := ψ.action σ _ _ (hY m' _ hm' (by rw [← QuotientAddGroup.mk_nsmul]; exact h1))
  have h2 : (((p ^ s) • ((v * m' : ℤ) • c) : RatCharSpace (Fin g')) : RatCharSpace (Fin g') ⧸ Y.lattice) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff, ← natCast_zsmul, smul_smul]
    have : (((p ^ s : ℕ) : ℤ) * (v * m')) = v * ((k' * m₁ : ℕ) : ℤ) := by rw [hFactor]; push_cast; ring
    rw [this, ← smul_smul]
    exact Y.lattice.zsmul_mem hZsmulMem v
  obtain ⟨c', hc'⟩ := QuotientAddGroup.mk_surjective (Y.action σ ((v * m' : ℤ) • c : RatCharSpace (Fin g')))
  have eventually_exp_orbit := ψ.action σ _ _ hc'.symm
  have h3 : ((p ^ s • (c' - (v * m' : ℤ) • c) : RatCharSpace (Fin g')) : RatCharSpace (Fin g') ⧸ Y.lattice) = 0 := by
    rw [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub, smul_sub, hc', ← map_nsmul,
      ← QuotientAddGroup.mk_nsmul, h2, map_zero, zero_sub, neg_eq_zero]
  refine ⟨s, ?_⟩
  have h4 := (QuotientAddGroup.eq_zero_iff _).2 (ψ.lattice _ ((QuotientAddGroup.eq_zero_iff _).1 h3))
  rw [map_nsmul, map_sub, QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub] at h4
  conv_lhs => rw [hc, map_add, QuotientAddGroup.mk_add, map_add, hAction, eventually_exp_orbit]
  rw [add_sub_add_left_eq_sub]
  exact h4

theorem prime_condition_of_retraction {φ : Hom Y X} (htop : maps2 φ = ⊤) {σ : Γ} {p : ℕ} (hp : p.Prime)
    (hY : Y.FixesPrimeToPTorsion σ p) : X.FixesPrimeToPTorsion σ p := by
  intro n y hn hy
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hx : x ∈ maps2 φ := htop ▸ Submodule.mem_top
  obtain ⟨s, hs⟩ : IsPrimaryFixedMod X σ p x := by
    refine Submodule.iSup_induction _ (motive := IsPrimaryFixedMod X σ p) hx ?_ ?_ ?_
    · rintro ρ _ ⟨c, rfl⟩
      exact hom_image_primary_fixed hp hY (ρ.comp φ) c
    · exact ⟨0, by simp⟩
    · intro x y hx hy
      exact add9 hx hy
  have hn' : n • (X.action σ (x : RatCharSpace (Fin g) ⧸ X.lattice) - (x : RatCharSpace (Fin g) ⧸ X.lattice)) = 0 := by
    rw [smul_sub, ← map_nsmul, hy, map_zero, sub_zero]
  have wittAdditionPullback : Nat.Coprime (p ^ s) n := Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.2 hn)
  have h1 : addOrderOf (X.action σ (x : RatCharSpace (Fin g) ⧸ X.lattice) - (x : RatCharSpace (Fin g) ⧸ X.lattice)) ∣ 1 :=
    wittAdditionPullback.gcd_eq_one ▸ Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hs) (addOrderOf_dvd_of_nsmul_eq_zero hn')
  have h2 := addOrderOf_dvd_iff_nsmul_eq_zero.1 h1
  rw [one_smul] at h2
  exact sub_eq_zero.1 h2

end DenseOrbitUnramified

theorem patchState : VanishingSectionExists → DenseOrbitUnramified := by
  intro cut g k Γ X a ν g₀ hPowNeZero4 hs
  refine ⟨DenseOrbitUnramified.nsmul_not_mem_lattice cut X a ν g₀ hPowNeZero4 hs, fun g' k' Y φ b hb S hY => ?_⟩
  intro e p _ ι σ γ hp hσ hγ
  exact DenseOrbitUnramified.prime_condition_of_retraction (DenseOrbitUnramified.orbitSpan_eq_top cut X a ν hPowNeZero4 hs φ b hb) Fact.out (hY e p ι σ γ hp hσ hγ)

end PeriodLatticeRealization.ConcreteEstimates
