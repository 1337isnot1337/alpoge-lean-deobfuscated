/- Reading edition
Transports nonzero lattice coset representatives and Weierstrass invariants to show that
complex automorphisms fixing both curves preserve multipliers carrying one compatible
lattice into the other.
-/

module
public import P.Consequences.T.TransportOfLatticeCosetRepresentativesPart3
public import P.Consequences.O.OverlatticeInvariantsByCosetSumsPart3
public import P.Consequences.P.PeriodLatticeRescalingLawsPart3
public import P.Consequences.A.AffinePointMapToEqualCurvePart3
public import P.Consequences.P.PeriodLatticeUniquenessFromInvariantsPart3

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve WeierstrassCurve.Affine

variable {W₁ W₂ : WeierstrassCurve ℂ} (τ : ℂ ≃+* ℂ) {L₁ L₂ : PeriodPair}

private lemma eisenstein_eq_of_lattice_eq3 {P Q : PeriodPair} (h : P.lattice = Q.lattice) (n : ℕ) :
    P.G n = Q.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

private lemma g2_eq_of_lattice_eq {P Q : PeriodPair} (h : P.lattice = Q.lattice) :
    P.g₂ = Q.g₂ := by
  rw [PeriodPair.g₂, PeriodPair.g₂, eisenstein_eq_of_lattice_eq3 h]

private lemma g3_eq_of_lattice_eq {P Q : PeriodPair} (h : P.lattice = Q.lattice) :
    P.g₃ = Q.g₃ := by
  rw [PeriodPair.g₃, PeriodPair.g₃, eisenstein_eq_of_lattice_eq3 h]

private lemma map_g2_of_curve_fixed {f : ℂ →+* ℂ} {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : IsCompatiblePeriodPair W L) (hf : W.map f = W) : f L.g₂ = L.g₂ := by
  have h := congrArg WeierstrassCurve.c₄ hf
  rw [WeierstrassCurve.map_c₄] at h
  rw [hL.1, map_div₀, h, map_ofNat]

private lemma map_g3_of_curve_fixed {f : ℂ →+* ℂ} {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : IsCompatiblePeriodPair W L) (hf : W.map f = W) : f L.g₃ = L.g₃ := by
  have h := congrArg WeierstrassCurve.c₆ hf
  rw [WeierstrassCurve.map_c₆] at h
  rw [hL.2, map_div₀, h, map_ofNat]

private lemma overlattice_g2_eq_map_of_coset_equiv {f : ℂ →+* ℂ} {L L' L'' : PeriodPair} {s s'' : Finset ℂ}
    (hs : NonzeroLatticeCosetRepresentatives L L' s) (hs'' : NonzeroLatticeCosetRepresentatives L L'' s'') (e : s ≃ s'')
    (he : ∀ t : s, L.weierstrassP (e t) = f (L.weierstrassP t)) (hg₂ : f L.g₂ = L.g₂) :
    L''.g₂ = f L'.g₂ := by
  rw [g2_eq_add_coset_sum hs'', g2_eq_add_coset_sum hs, map_add, map_sum, hg₂,
    ← Finset.sum_coe_sort s'', ← Finset.sum_coe_sort s, ← e.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [he t, map_sub, map_mul, map_mul, map_pow, map_ofNat, map_ofNat, hg₂]

private lemma overlattice_g3_eq_map_of_coset_equiv {f : ℂ →+* ℂ} {L L' L'' : PeriodPair} {s s'' : Finset ℂ}
    (hs : NonzeroLatticeCosetRepresentatives L L' s) (hs'' : NonzeroLatticeCosetRepresentatives L L'' s'') (e : s ≃ s'')
    (he : ∀ t : s, L.weierstrassP (e t) = f (L.weierstrassP t)) (hg₂ : f L.g₂ = L.g₂)
    (hg₃ : f L.g₃ = L.g₃) : L''.g₃ = f L'.g₃ := by
  rw [g3_eq_add_coset_sum hs'', g3_eq_add_coset_sum hs, map_add, map_sum, hg₃,
    ← Finset.sum_coe_sort s'', ← Finset.sum_coe_sort s, ← e.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [he t, map_sub, map_mul, map_pow, map_ofNat, hg₂, hg₃]

private lemma weierstrass_point_eq_map_of_curve_eq {f : ℂ →+* ℂ} {W W' : WeierstrassCurve ℂ}
    (h : W.map f = W') {L L₁ : PeriodPair} {t u : ℂ}
    (hu : weierstrassPoint (W.map f) L₁ u = mapAffinePoint f (weierstrassPoint W L t)) :
    weierstrassPoint W' L₁ u = mapAffinePointTo f h (weierstrassPoint W L t) := by
  subst h
  exact hu

theorem exists_conjugate_lattice_coset_reps (hF : WeierstrassPFiberDescription) (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁)
    (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂) (hL₁ : IsCompatiblePeriodPair W₁ L₁)
    (hL₂ : IsCompatiblePeriodPair W₂ L₂) {L' : PeriodPair} {β : ℂ} (hβ : β ≠ 0)
    (hL' : ∀ z, z ∈ L'.lattice ↔ β * z ∈ L₂.lattice) {s : Finset ℂ} (hs : NonzeroLatticeCosetRepresentatives L₁ L' s) :
    ∃ (L'' : PeriodPair) (s'' : Finset ℂ), (∀ z, z ∈ L''.lattice ↔ τ β * z ∈ L₂.lattice) ∧
      NonzeroLatticeCosetRepresentatives L₁ L'' s'' ∧ ∃ e : s ≃ s'', ∀ t : s,
        weierstrassPoint W₁ L₁ (e t) = mapAffinePointTo (τ : ℂ →+* ℂ) hτ₁ (weierstrassPoint W₁ L₁ t) := by
  have hLattice : IsCompatiblePeriodPair (W₁.map (τ : ℂ →+* ℂ)) L₁ := by rw [hτ₁]; exact hL₁
  obtain ⟨L'', s'', hs'', e, he⟩ := exists_mapped_coset_representatives hF (τ : ℂ →+* ℂ) hL₁ hLattice hs
  have hg₂ := map_g2_of_curve_fixed hL₁ hτ₁
  have hg₃ := map_g3_of_curve_fixed hL₁ hτ₁
  have h₂ := overlattice_g2_eq_map_of_coset_equiv hs hs'' e (fun t ↦ (he t).1) hg₂
  have h₃ := overlattice_g3_eq_map_of_coset_equiv hs hs'' e (fun t ↦ (he t).1) hg₂ hg₃
  obtain ⟨L₀, hLZeroSpec, hGTwoScale, hGThreeScale, -⟩ := exists_rescaled_period_pair L₂ hβ
  have hLatticeEq : L'.lattice = L₀.lattice := by
    ext z
    rw [hL', hLZeroSpec]
  have hTauBeta : τ β ≠ 0 := (map_ne_zero τ).mpr hβ
  obtain ⟨L₃, hLThreeSpec, hg23, hGThreeRescale, -⟩ := exists_rescaled_period_pair L₂ hTauBeta
  have hLatticeEq2 : L''.lattice = L₃.lattice := by
    refine lattice_eq_of_invariants_eq ?_ ?_
    · rw [h₂, g2_eq_of_lattice_eq hLatticeEq, hGTwoScale, map_mul, map_pow,
        map_g2_of_curve_fixed hL₂ hτ₂, hg23]
      rfl
    · rw [h₃, g3_eq_of_lattice_eq hLatticeEq, hGThreeScale, map_mul, map_pow,
        map_g3_of_curve_fixed hL₂ hτ₂, hGThreeRescale]
      rfl
  refine ⟨L'', s'', fun z ↦ by rw [hLatticeEq2, hLThreeSpec], hs'', e, fun t ↦ ?_⟩
  exact weierstrass_point_eq_map_of_curve_eq hτ₁ (he t).2

theorem map_lattice_multiplier_of_curves_fixed (hF : WeierstrassPFiberDescription) (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁)
    (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂) (hL₁ : IsCompatiblePeriodPair W₁ L₁)
    (hL₂ : IsCompatiblePeriodPair W₂ L₂) {β : ℂ} (hβ : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice) :
    ∀ ω ∈ L₁.lattice, τ β * ω ∈ L₂.lattice := by
  rcases eq_or_ne β 0 with rfl | hBetaNe18
  · intro ω _
    rw [map_zero, zero_mul]
    exact zero_mem _
  obtain ⟨L', hL', -⟩ := exists_rescaled_period_pair L₂ hBetaNe18
  obtain ⟨s, hs⟩ := exists_nonzero_lattice_coset_reps (L := L₁) (L' := L') fun ω hω ↦ (hL' ω).mpr (hβ ω hω)
  obtain ⟨L'', s'', hLSpec, hs'', -⟩ := exists_conjugate_lattice_coset_reps τ hF hτ₁ hτ₂ hL₁ hL₂ hBetaNe18 hL' hs
  exact fun ω hω ↦ (hLSpec ω).mp (hs''.1 hω)

end ArithmeticResults
