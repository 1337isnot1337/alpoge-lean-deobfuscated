/- Reading edition
Uses complex uniformization and lattices enlarged by torsion points to compute cyclic
quotient invariants for special curves with j equal to 0 or 1728.
-/

module
public import P.Consequences.S.SpecialJQuotientInvariantReductions
public import P.Consequences.C.ComplexWeierstrassPeriodExistence
public import P.Consequences.W.WeierstrassPSurjectiveEvenFibers
public import P.Consequences.S.SpecialCurveInvariantSpecialization
public import P.Consequences.L.LatticeDeterminedByInvariants
public import P.Consequences.P.PrimeNormLatticeKernelGenerator

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve PeriodPair Filter Topology


private lemma exists_basis_adjoin_torsion (α β t : ℂ) (hind : LinearIndependent ℝ ![α, β]) (p a b : ℤ)
    (hp : p ≠ 0) (hPMulMem3 : (p : ℂ) * t = a * α + b * β) (hb : IsCoprime b p) :
    ∃ γ : ℂ, LinearIndependent ℝ ![α, γ] ∧ ∀ z : ℂ,
      (∃ m n : ℤ, (m : ℂ) * α + n * γ = z) ↔
        ∃ j m n : ℤ, (m : ℂ) * α + n * β = z - j * t := by
  obtain ⟨u, v, huv⟩ := hb
  have huv' : (u : ℂ) * b + v * p = 1 := by exact_mod_cast huv
  refine ⟨u * t + v * β, ?_, fun z => ⟨?_, ?_⟩⟩
  · rw [LinearIndependent.pair_iff] at hind ⊢
    intro s r hsr
    simp only [Complex.real_smul] at hsr
    have h2 : (((p * s + r * u * a : ℝ)) : ℂ) * α + ((r : ℝ) : ℂ) * β = 0 := by
      have : (p : ℂ) * ((s : ℂ) * α + (r : ℂ) * (u * t + v * β)) = 0 := by rw [hsr, mul_zero]
      push_cast
      linear_combination this + (-(r : ℂ) * u) * hPMulMem3 + (-(r : ℂ) * β) * huv'
    have h3 := hind _ _ (by simpa only [Complex.real_smul] using h2)
    have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
    obtain ⟨h4, h5⟩ := h3
    subst h5
    refine ⟨?_, rfl⟩
    simpa [hp'] using h4
  · rintro ⟨m, n, h⟩
    exact ⟨n * u, m, n * v, by push_cast; linear_combination h⟩
  · rintro ⟨j, m, n, h⟩
    refine ⟨m - n * u * a + j * a * v, n * p + j * b, ?_⟩
    push_cast
    linear_combination h + (n * u - j * v) * hPMulMem3 + (j * t + n * β) * huv'

private lemma exists_period_pair_adjoin_torsion (Λ : PeriodPair) (t : ℂ) (p : ℕ) (hp : p.Prime)
    (hPMulMem3 : (p : ℂ) * t ∈ Λ.lattice) (ht : t ∉ Λ.lattice) :
    ∃ Λ' : PeriodPair, ∀ z, z ∈ Λ'.lattice ↔ ∃ j : ℤ, z - j * t ∈ Λ.lattice := by
  obtain ⟨a, b, hab⟩ := mem_lattice.mp hPMulMem3
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hirr : Irreducible (p : ℤ) := (Nat.prime_iff_prime_int.mp hp).irreducible
  have hpNeZero : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpt : ((p : ℤ) : ℂ) * t = a * Λ.ω₁ + b * Λ.ω₂ := by push_cast; exact hab.symm
  by_cases hb : (p : ℤ) ∣ b
  · have ha : ¬ (p : ℤ) ∣ a := by
      rintro ⟨a', rfl⟩
      obtain ⟨b', rfl⟩ := hb
      apply ht
      refine mem_lattice.mpr ⟨a', b', ?_⟩
      apply mul_left_cancel₀ hpNeZero
      push_cast at hab ⊢
      linear_combination hab
    have hcop : IsCoprime a (p : ℤ) := ((hirr.coprime_iff_not_dvd).mpr ha).symm
    obtain ⟨γ, hind, hγ⟩ := exists_basis_adjoin_torsion Λ.ω₂ Λ.ω₁ t
      (LinearIndependent.pair_symm_iff.mp Λ.indep) p b a hp0 (by rw [hpt]; ring) hcop
    refine ⟨⟨γ, Λ.ω₂, LinearIndependent.pair_symm_iff.mp hind⟩, fun z => ?_⟩
    rw [mem_lattice]
    simp only [mem_lattice]
    constructor
    · rintro ⟨m, n, h⟩
      obtain ⟨j, m', n', h'⟩ := (hγ z).mp ⟨n, m, by rw [← h]; ring⟩
      exact ⟨j, n', m', by rw [← h']; ring⟩
    · rintro ⟨j, m, n, h⟩
      obtain ⟨m', n', h'⟩ := (hγ z).mpr ⟨j, n, m, by rw [← h]; ring⟩
      exact ⟨n', m', by rw [← h']; ring⟩
  · have hcop : IsCoprime b (p : ℤ) := ((hirr.coprime_iff_not_dvd).mpr hb).symm
    obtain ⟨γ, hind, hγ⟩ := exists_basis_adjoin_torsion Λ.ω₁ Λ.ω₂ t Λ.indep p a b hp0 hpt hcop
    refine ⟨⟨Λ.ω₁, γ, hind⟩, fun z => ?_⟩
    rw [mem_lattice]
    simp only [mem_lattice]
    exact hγ z

private lemma sumInvPow_four_six_eq (Λ : PeriodPair) (z : ℂ) (hz : z ∉ Λ.lattice)
    (hd : Λ.derivWeierstrassP z ≠ 0) :
    Λ.sumInvPow z 4 = Λ.weierstrassP z ^ 2 - Λ.g₂ / 12 ∧
      Λ.sumInvPow z 6 =
        Λ.weierstrassP z ^ 3 - 3 * Λ.g₂ / 20 * Λ.weierstrassP z - Λ.g₃ / 10 := by
  set P := Λ.weierstrassP with hPEq
  set D := Λ.derivWeierstrassP with hDDef
  have hopen : IsOpen (Λ.lattice : Set ℂ)ᶜ := Λ.isClosed_lattice.isOpen_compl
  have hP : ∀ w ∉ Λ.lattice, HasDerivAt P (D w) w := fun w hw => by
    have := (Λ.differentiableOn_weierstrassP.differentiableAt (hopen.mem_nhds hw)).hasDerivAt
    rwa [Λ.deriv_weierstrassP] at this
  have hD : ∀ w ∉ Λ.lattice, HasDerivAt D (deriv D w) w := fun w hw =>
    (Λ.differentiableOn_derivWeierstrassP.differentiableAt (hopen.mem_nhds hw)).hasDerivAt
  have hU : IsOpen ((Λ.lattice : Set ℂ)ᶜ ∩ D ⁻¹' {0}ᶜ) :=
    Λ.differentiableOn_derivWeierstrassP.continuousOn.isOpen_inter_preimage hopen
      isClosed_singleton.isOpen_compl
  have hA : ∀ w, w ∉ Λ.lattice → D w ≠ 0 → deriv D w = 6 * P w ^ 2 - Λ.g₂ / 2 := by
    intro w hw hdAux
    have h1 : HasDerivAt (fun y => D y ^ 2 - (4 * P y ^ 3 - Λ.g₂ * P y - Λ.g₃))
        (2 * D w * deriv D w - (4 * (3 * P w ^ 2 * D w) - Λ.g₂ * D w)) w := by
      refine (((hD w hw).pow 2).sub
        (((((hP w hw).pow 3).const_mul 4).sub ((hP w hw).const_mul Λ.g₂)).sub_const
          Λ.g₃)).congr_deriv ?_
      push_cast
      ring
    have h0 : HasDerivAt (fun y => D y ^ 2 - (4 * P y ^ 3 - Λ.g₂ * P y - Λ.g₃)) 0 w := by
      apply (hasDerivAt_const w (0 : ℂ)).congr_of_eventuallyEq
      filter_upwards [hopen.mem_nhds hw] with y hy
      rw [Λ.derivWeierstrassP_sq y hy, sub_self]
    have h2 := h1.unique h0
    have h3 : D w * (2 * deriv D w - 12 * P w ^ 2 + Λ.g₂) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h hdAux
    · linear_combination h / 2
  have hB : ∀ w, w ∉ Λ.lattice → D w ≠ 0 → deriv (deriv D) w = 12 * P w * D w := by
    intro w hw hdAux
    have hDerivD : deriv D =ᶠ[𝓝 w] fun y => 6 * P y ^ 2 - Λ.g₂ / 2 := by
      filter_upwards [hU.mem_nhds ⟨hw, hdAux⟩] with y hy using hA y hy.1 hy.2
    rw [hDerivD.deriv_eq]
    refine ((((hP w hw).pow 2).const_mul 6).sub_const (Λ.g₂ / 2)).deriv.trans ?_
    push_cast
    ring
  have hDerivDerivD : deriv (deriv D) =ᶠ[𝓝 z] fun y => 12 * P y * D y := by
    filter_upwards [hU.mem_nhds ⟨hz, hd⟩] with y hy using hB y hy.1 hy.2
  have hC : deriv (deriv (deriv D)) z = 12 * D z * D z + 12 * P z * deriv D z := by
    rw [hDerivDerivD.deriv_eq]
    exact (((hP z hz).const_mul 12).mul (hD z hz)).deriv
  have hE : Λ.derivWeierstrassPExcept z = D := Λ.derivWeierstrassPExcept_of_notMem z hz
  have h4 := Λ.iteratedDeriv_derivWeierstrassPExcept_self z (n := 0 + 1)
  have hIterDeriv := Λ.iteratedDeriv_derivWeierstrassPExcept_self z (n := 0 + 1 + 1 + 1)
  rw [hE] at h4 hIterDeriv
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h4 hIterDeriv
  norm_num [Nat.factorial] at h4 hIterDeriv
  have hsq := Λ.derivWeierstrassP_sq z hz
  have hAz := hA z hz hd
  constructor
  · linear_combination (hAz - h4) / 6
  · linear_combination (hC - hIterDeriv + 12 * hsq + 12 * P z * hAz) / 120

private lemma G_adjoin_eq_sum_sumInvPow (Λ Λ' : PeriodPair) (t : ℂ) (p : ℕ) (hp : 0 < p)
    (hmem : ∀ z, z ∈ Λ'.lattice ↔ ∃ j : ℤ, z - j * t ∈ Λ.lattice)
    (hOrderEq22 : ∀ j : ℤ, (j : ℂ) * t ∈ Λ.lattice ↔ (p : ℤ) ∣ j) (r : ℕ) (hr : 2 < r) :
    Λ'.G r = ∑ k ∈ Finset.range p, Λ.sumInvPow (k * t) r := by
  have hLatticeShift : ∀ x : Fin p × Λ.lattice, (x.2 : ℂ) - ((x.1 : ℕ) : ℂ) * t ∈ Λ'.lattice := by
    intro x
    rw [hmem]
    exact ⟨-((x.1 : ℕ) : ℤ), by convert x.2.2 using 1; push_cast; ring⟩
  let e : Fin p × Λ.lattice → Λ'.lattice := fun x => ⟨_, hLatticeShift x⟩
  have he : Function.Bijective e := by
    constructor
    · rintro ⟨k, l⟩ ⟨k', l'⟩ h
      have h' : (l : ℂ) - ((k : ℕ) : ℂ) * t = l' - ((k' : ℕ) : ℂ) * t := congrArg Subtype.val h
      have hDvdSub2 : (p : ℤ) ∣ ((k' : ℕ) : ℤ) - ((k : ℕ) : ℤ) := by
        rw [← hOrderEq22]
        have : (((((k' : ℕ) : ℤ) - ((k : ℕ) : ℤ) : ℤ)) : ℂ) * t = l' - l := by
          push_cast
          linear_combination h'
        rw [this]
        exact sub_mem l'.2 l.2
      have hk : k = k' := by
        have h0 := Int.eq_zero_of_abs_lt_dvd hDvdSub2 (by
          have := k.isLt
          have := k'.isLt
          rw [abs_lt]
          constructor <;> omega)
        ext
        omega
      subst hk
      have hl : l = l' := Subtype.ext (by simpa using h')
      rw [hl]
    · rintro ⟨z, hz⟩
      obtain ⟨j, hj⟩ := (hmem z).mp hz
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
      have hnn : 0 ≤ (-j) % (p : ℤ) := Int.emod_nonneg _ hp0
      have hlt : (-j) % (p : ℤ) < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp)
      have hk : ((-j) % (p : ℤ)).toNat < p := by omega
      have hl : z + ((((-j) % (p : ℤ)).toNat : ℕ) : ℂ) * t ∈ Λ.lattice := by
        have hd : (p : ℤ) ∣ j + (-j) % (p : ℤ) := by
          rw [Int.emod_def]
          exact ⟨-((-j) / p), by ring⟩
        have h2 := (hOrderEq22 _).mpr hd
        have h3 : z + ((((-j) % (p : ℤ)).toNat : ℕ) : ℂ) * t =
            (z - j * t) + (((j + (-j) % (p : ℤ) : ℤ)) : ℂ) * t := by
          rw [show ((((-j) % (p : ℤ)).toNat : ℕ) : ℂ) = (((-j) % (p : ℤ) : ℤ) : ℂ) by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]]
          push_cast
          ring
        rw [h3]
        exact add_mem hj h2
      refine ⟨(⟨_, hk⟩, ⟨_, hl⟩), Subtype.ext ?_⟩
      simp [e]
  have h1 : HasSum (fun l : Λ'.lattice => ((l : ℂ) ^ r)⁻¹) (Λ'.G r) := by
    have := Λ'.hasSum_sumInvPow 0 hr
    simpa [sumInvPow_zero] using this
  have h2 : HasSum (fun x : Fin p × Λ.lattice => (((x.2 : ℂ) - ((x.1 : ℕ) : ℂ) * t) ^ r)⁻¹)
      (Λ'.G r) :=
    (Equiv.ofBijective e he).hasSum_iff.mpr h1
  have h3 := h2.prod_fiberwise (fun k => Λ.hasSum_sumInvPow (((k : ℕ) : ℂ) * t) hr)
  rw [h3.unique (hasSum_fintype _)]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ => Λ.sumInvPow ((k : ℂ) * t) r) p

open Classical in
private lemma twoCubic_xRep_ne_zero {K : Type} [Field K] (W : WeierstrassCurve K)
    (P : W.toAffine.Point) (h0 : P ≠ 0) (h2 : 2 • P ≠ 0) : importedTwoCubic W (P.xRep 0) ≠ 0 := by
  cases P with
  | zero => exact absurd rfl h0
  | some x y h =>
    intro hc
    apply h2
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero, importedTwoCubic, b₂, b₄, b₆] at hc
    have heq := (Affine.equation_iff x y).mp h.1
    have hsq : (2 * y + W.a₁ * x + W.a₃) ^ 2 = 0 := by linear_combination hc + 4 * heq
    have hy : 2 * y + W.a₁ * x + W.a₃ = 0 := pow_eq_zero_iff two_ne_zero |>.mp hsq
    have hneg : -(Affine.Point.some x y h) = Affine.Point.some x y h := by
      rw [Affine.Point.neg_some]
      congr 1
      simp only [Affine.negY]
      linear_combination -hy
    rw [two_nsmul]
    nth_rewrite 1 [← hneg]
    exact neg_add_cancel _


open Classical in
private lemma exists_quotient_period_pair_invariants (W : WeierstrassCurve ℂ) (Λ : PeriodPair) (hg₂ : Λ.g₂ = W.c₄ / 12)
    (hg₃ : Λ.g₃ = W.c₆ / 216) (φ : ℂ →+ W.toAffine.Point) (hKernel28 : ∀ z, φ z = 0 ↔ z ∈ Λ.lattice)
    (hx : ∀ z ∉ Λ.lattice, (φ z).xRep 0 = Λ.weierstrassP z - W.b₂ / 12) (p : ℕ) (t : ℂ)
    (hp : p.Prime) (hFiveLe11 : 5 ≤ p) (hT : addOrderOf (φ t) = p) :
    ∃ Λ' : PeriodPair, (∀ z, z ∈ Λ'.lattice ↔ ∃ j : ℤ, z - j * t ∈ Λ.lattice) ∧
      Λ'.g₂ = (cyclicQuotientCurve W p (φ t)).c₄ / 12 ∧ Λ'.g₃ = (cyclicQuotientCurve W p (φ t)).c₆ / 216 := by
  have hOrderEq22 : ∀ j : ℤ, (j : ℂ) * t ∈ Λ.lattice ↔ (p : ℤ) ∣ j := by
    intro j
    rw [← hKernel28, ← zsmul_eq_mul, map_zsmul, ← addOrderOf_dvd_iff_zsmul_eq_zero, hT]
  have hnd : ∀ k ∈ Finset.Ico 1 p, ¬ p ∣ k := fun k hk hDvdSub2 => by
    rw [Finset.mem_Ico] at hk
    exact absurd (Nat.le_of_dvd (by omega) hDvdSub2) (by omega)
  have hNotMemLattice : ∀ k ∈ Finset.Ico 1 p, ((k : ℕ) : ℂ) * t ∉ Λ.lattice := fun k hk hm => by
    have := (hOrderEq22 k).mp (by exact_mod_cast hm)
    exact hnd k hk (by exact_mod_cast this)
  have ht : t ∉ Λ.lattice := by
    have := hNotMemLattice 1 (by rw [Finset.mem_Ico]; omega)
    simpa using this
  have hPMulMem3 : (p : ℂ) * t ∈ Λ.lattice := by
    have := (hOrderEq22 p).mpr dvd_rfl
    exact_mod_cast this
  obtain ⟨Λ', hmem⟩ := exists_period_pair_adjoin_torsion Λ t p hp hPMulMem3 ht
  have hxk : ∀ k ∈ Finset.Ico 1 p,
      (k • φ t).xRep 0 = Λ.weierstrassP (k * t) - W.b₂ / 12 := by
    intro k hk
    rw [← map_nsmul, nsmul_eq_mul]
    exact hx _ (hNotMemLattice k hk)
  have hFactorEq : ∀ k ∈ Finset.Ico 1 p, importedTwoCubic W ((k • φ t).xRep 0) =
      Λ.derivWeierstrassP (k * t) ^ 2 := by
    intro k hk
    rw [hxk k hk, Λ.derivWeierstrassP_sq _ (hNotMemLattice k hk), hg₂, hg₃]
    simp only [importedTwoCubic, c₄, c₆]
    ring
  have hDerivNeZero : ∀ k ∈ Finset.Ico 1 p, Λ.derivWeierstrassP (k * t) ≠ 0 := by
    intro k hk h0
    have hkNsmulNeZero : k • φ t ≠ 0 := by
      rw [ne_eq, ← addOrderOf_dvd_iff_nsmul_eq_zero, hT]
      exact hnd k hk
    have hne2 : 2 • k • φ t ≠ 0 := by
      rw [smul_smul, ne_eq, ← addOrderOf_dvd_iff_nsmul_eq_zero, hT]
      intro hDvdSub2
      rcases (Nat.Prime.dvd_mul hp).mp hDvdSub2 with h | h
      · exact absurd (Nat.le_of_dvd two_pos h) (by omega)
      · exact hnd k hk h
    exact twoCubic_xRep_ne_zero W _ hkNsmulNeZero hne2 (by rw [hFactorEq k hk, h0]; ring)
  have hsum := fun k (hk : k ∈ Finset.Ico 1 p) => sumInvPow_four_six_eq Λ _ (hNotMemLattice k hk) (hDerivNeZero k hk)
  have hG : ∀ r, 2 < r → Λ'.G r = Λ.G r + ∑ k ∈ Finset.Ico 1 p, Λ.sumInvPow (k * t) r := by
    intro r hr
    rw [G_adjoin_eq_sum_sumInvPow Λ Λ' t p hp.pos hmem hOrderEq22 r hr, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot hp.pos]
    simp [sumInvPow_zero]
  have hτ : torsionQuadraticSum W p (φ t) = 6 * ∑ k ∈ Finset.Ico 1 p, Λ.sumInvPow (k * t) 4 := by
    rw [torsionQuadraticSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hxk k hk, (hsum k hk).1, hg₂]
    simp only [c₄]
    ring
  have hω : torsionCubicSum W p (φ t) + W.b₂ / 12 * torsionQuadraticSum W p (φ t) =
      10 * ∑ k ∈ Finset.Ico 1 p, Λ.sumInvPow (k * t) 6 := by
    rw [torsionCubicSum, torsionQuadraticSum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hxk k hk, (hsum k hk).2, hg₂, hg₃]
    simp only [c₄, c₆]
    ring
  have hc₄ : (cyclicQuotientCurve W p (φ t)).c₄ = W.c₄ + 120 * torsionQuadraticSum W p (φ t) := by
    simp only [cyclicQuotientCurve, c₄, b₂, b₄]
    ring
  have hC6Eq3 : (cyclicQuotientCurve W p (φ t)).c₆ =
      W.c₆ + 252 * W.b₂ * torsionQuadraticSum W p (φ t) + 3024 * torsionCubicSum W p (φ t) := by
    simp only [cyclicQuotientCurve, c₆, b₂, b₄, b₆]
    ring
  have hG2Eq : Λ'.g₂ = (cyclicQuotientCurve W p (φ t)).c₄ / 12 := by
    rw [PeriodPair.g₂, hG 4 (by norm_num), hc₄, hτ]
    have : 60 * Λ.G 4 = W.c₄ / 12 := hg₂
    linear_combination this
  have hgThree : Λ'.g₃ = (cyclicQuotientCurve W p (φ t)).c₆ / 216 := by
    rw [PeriodPair.g₃, hG 6 (by norm_num), hC6Eq3]
    have : 140 * Λ.G 6 = W.c₆ / 216 := hg₃
    linear_combination this - 14 * hω
  exact ⟨Λ', hmem, hG2Eq, hgThree⟩

private lemma not_dvd_of_dvd_mul_add_one {p l : ℕ} (hp : p.Prime) (g : ℤ)
    (h : (p : ℤ) ∣ (l : ℤ) * g + 1) : ¬ p ∣ l := by
  intro hl
  have hl' : (p : ℤ) ∣ (l : ℤ) * g := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hl) g
  have h1 : (p : ℤ) ∣ 1 := by
    have := dvd_sub h hl'
    rwa [add_sub_cancel_left] at this
  have : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using h1)
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

open Classical in
private lemma exists_lattice_of_scaled_torsion_x (hA : ComplexUniformization3) (W : WeierstrassCurve ℂ) (hb₂ : W.b₂ = 0)
    (hΔ : W.Δ ≠ 0) (p : ℕ) (hp : p.Prime) (hFiveLe11 : 5 ≤ p) (T₀ : W.toAffine.Point)
    (hOrderEq22 : addOrderOf T₀ = p) (ζ : ℂ) (hζ : ζ ≠ 0) (h₄ : W.c₄ * ζ ^ 4 = W.c₄)
    (h₆ : W.c₆ * ζ ^ 6 = W.c₆) (l : ℕ) (hl : ¬ p ∣ l)
    (hAutX2 : (l • T₀).xRep 0 = (ζ ^ 2)⁻¹ * T₀.xRep 0) :
    ∃ (L : PeriodPair) (t : ℂ), t ∉ L.lattice ∧ (p : ℂ) * t ∈ L.lattice ∧
      (∀ j : ℤ, (j : ℂ) * t ∈ L.lattice ↔ (p : ℤ) ∣ j) ∧ (∀ z ∈ L.lattice, ζ * z ∈ L.lattice) ∧
      ((l : ℂ) * t - ζ * t ∈ L.lattice ∨ (l : ℂ) * t + ζ * t ∈ L.lattice) ∧
      ∀ κ : ℂ, κ ≠ 0 → (∀ z, κ * z ∈ L.lattice ↔ ∃ j : ℤ, z - j * t ∈ L.lattice) →
        (cyclicQuotientCurve W p T₀).c₄ = κ ^ 4 * W.c₄ ∧ (cyclicQuotientCurve W p T₀).c₆ = κ ^ 6 * W.c₆ := by
  obtain ⟨L, hL⟩ := exists_complex_weierstrass_periods W hΔ
  obtain ⟨φ, hsurj, hKernel28, hx⟩ := hA W L hL
  obtain ⟨t, rfl⟩ := hsurj T₀
  have hLGTwo : L.g₂ = W.c₄ / 12 := hL.1
  have hLGThree : L.g₃ = W.c₆ / 216 := hL.2
  obtain ⟨M, hM, hM₂, hMRel, hMScaling⟩ := exists_scaled_periodPair L ζ hζ
  have hZetaFourthNe : ζ ^ 4 ≠ 0 := pow_ne_zero _ hζ
  have hZetaSixthNe : ζ ^ 6 ≠ 0 := pow_ne_zero _ hζ
  have hG2Eq2 : M.g₂ = L.g₂ := by
    apply mul_right_cancel₀ hZetaFourthNe
    rw [hM₂, hLGTwo]
    linear_combination (-1 / 12 : ℂ) * h₄
  have hG3Eq : M.g₃ = L.g₃ := by
    apply mul_right_cancel₀ hZetaSixthNe
    rw [hMRel, hLGThree]
    linear_combination (-1 / 216 : ℂ) * h₆
  have hML : M.lattice = L.lattice := lattice_eq_of_invariants_eq2 M L hG2Eq2 hG3Eq
  have hWeierstrassPEq2 : M.weierstrassP = L.weierstrassP := (invariants_eq_of_lattice_eq2 M L hML).1
  have hRotStable : ∀ z ∈ L.lattice, ζ * z ∈ L.lattice := by
    intro z hz
    rw [← hML, hM, inv_mul_cancel_left₀ hζ]
    exact hz
  have hRootAux11 : ∀ z, ζ * z ∈ L.lattice → z ∈ L.lattice := by
    intro z hz
    rw [← hML, hM] at hz
    rwa [inv_mul_cancel_left₀ hζ] at hz
  have hWeierstrassPScale : ∀ z, L.weierstrassP (ζ * z) = (ζ ^ 2)⁻¹ * L.weierstrassP z := by
    intro z
    rw [← hMScaling z, hWeierstrassPEq2]
    field_simp
  have hMultMem : ∀ j : ℤ, (j : ℂ) * t ∈ L.lattice ↔ (p : ℤ) ∣ j := by
    intro j
    rw [← hKernel28, ← zsmul_eq_mul, map_zsmul, ← addOrderOf_dvd_iff_zsmul_eq_zero, hOrderEq22]
  have ht : t ∉ L.lattice := by
    intro h
    have := (hMultMem 1).mp (by simpa using h)
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
  have hPMulMem3 : (p : ℂ) * t ∈ L.lattice := by
    have := (hMultMem p).mpr dvd_rfl
    exact_mod_cast this
  have hlt : (l : ℂ) * t ∉ L.lattice := by
    intro h
    have := (hMultMem l).mp (by exact_mod_cast h)
    exact hl (by exact_mod_cast this)
  have hNotMemLattice2 : ζ * t ∉ L.lattice := fun h => ht (hRootAux11 t h)
  have hxl : (l • φ t).xRep 0 = L.weierstrassP ((l : ℂ) * t) := by
    rw [← map_nsmul, nsmul_eq_mul, hx _ hlt, hb₂]
    ring
  have hx1 : (φ t).xRep 0 = L.weierstrassP t := by
    rw [hx _ ht, hb₂]
    ring
  have hWpEq : L.weierstrassP ((l : ℂ) * t) = L.weierstrassP (ζ * t) := by
    rw [← hxl, hAutX2, hx1, hWeierstrassPScale]
  refine ⟨L, t, ht, hPMulMem3, hMultMem, hRotStable, (weierstrassP_surjective_and_fibers L).2 _ hlt _ hNotMemLattice2 hWpEq, ?_⟩
  intro κ hκ hKappaNeZero
  obtain ⟨Λ', hmem, hG2Eq, hgThree⟩ := exists_quotient_period_pair_invariants W L hLGTwo hLGThree φ hKernel28 hx p t hp hFiveLe11 hOrderEq22
  obtain ⟨N, hN, hN₂, hN₃, -⟩ := exists_scaled_periodPair L κ⁻¹ (inv_ne_zero hκ)
  have hLatticeEq : N.lattice = Λ'.lattice := by
    ext z
    rw [hN, inv_inv, hKappaNeZero, hmem]
  obtain ⟨-, -, hc₂, hc₃⟩ := invariants_eq_of_lattice_eq2 N Λ' hLatticeEq
  have hInvPow : (κ⁻¹) ^ 4 ≠ 0 := pow_ne_zero _ (inv_ne_zero hκ)
  constructor
  · have e1 : (cyclicQuotientCurve W p (φ t)).c₄ = 12 * N.g₂ := by rw [hc₂, hG2Eq]; ring
    rw [e1]
    have e2 : N.g₂ * κ⁻¹ ^ 4 = W.c₄ / 12 := by rw [hN₂, hLGTwo]
    field_simp at e2 ⊢
    linear_combination e2
  · have e1 : (cyclicQuotientCurve W p (φ t)).c₆ = 216 * N.g₃ := by rw [hc₃, hgThree]; ring
    rw [e1]
    have e2 : N.g₃ * κ⁻¹ ^ 6 = W.c₆ / 216 := by rw [hN₃, hLGThree]
    field_simp at e2 ⊢
    linear_combination e2

private lemma ne_zero_of_quadratic_norm_prime (a b : ℤ) (p : ℕ) (hp : p.Prime) (ζ : ℂ)
    (hCmCase : (ζ ^ 2 + 1 = 0 ∧ a ^ 2 + b ^ 2 = p) ∨
      (ζ ^ 2 + ζ + 1 = 0 ∧ a ^ 2 - a * b + b ^ 2 = p)) :
    (a : ℂ) + b * ζ ≠ 0 := by
  intro h
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rcases hCmCase with ⟨hζ, hab⟩ | ⟨hζ, hab⟩
  · apply hp0
    have : ((a ^ 2 + b ^ 2 : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination ((a : ℂ) - b * ζ) * h + (b : ℂ) ^ 2 * hζ
    rw [hab] at this
    exact_mod_cast this
  · apply hp0
    have : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination ((a : ℂ) - b - b * ζ) * h + (b : ℂ) ^ 2 * hζ
    rw [hab] at this
    exact_mod_cast this

open Classical in
private theorem special_j_quotient_invariants_complex (hA : ComplexUniformization3) (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : ℂ)
    (T₀ : (specialJFamily j₀ (0 : ℂ)).toAffine.Point) (hp : p.Prime) (hFiveLe11 : 5 ≤ p)
    (hAdmissible84 : SpecialJPrimeNormData p j₀ a b l θ) (hOrderEq22 : addOrderOf T₀ = p)
    (hAutX2 : (l • T₀).xRep 0 = specialJAutomorphismX j₀ θ (T₀.xRep 0)) :
    ∃ θ' : ℂ, (j₀ = 1728 ∧ θ' ^ 2 + 1 = 0 ∧
        (cyclicQuotientCurve (specialJFamily j₀ (0 : ℂ)) p T₀).c₄ = (a + b * θ') ^ 4 * 1296 ∧
        (cyclicQuotientCurve (specialJFamily j₀ (0 : ℂ)) p T₀).c₆ = 0) ∨
      (j₀ = 0 ∧ θ' ^ 2 + θ' + 1 = 0 ∧ (cyclicQuotientCurve (specialJFamily j₀ (0 : ℂ)) p T₀).c₄ = 0 ∧
        (cyclicQuotientCurve (specialJFamily j₀ (0 : ℂ)) p T₀).c₆ = (a + b * θ') ^ 6 * 46656) := by
  rcases hAdmissible84 with ⟨⟨rfl, hθ, hab, hdvd⟩ | ⟨rfl, hθ, hab, hdvd⟩, hκ⟩
  ·
    have hl : ¬ p ∣ l := not_dvd_of_dvd_mul_add_one hp l (by rw [← sq]; exact hdvd)
    have hThetaNe19 : θ ≠ 0 := by
      rintro rfl
      norm_num at hθ
    have hb₂ : (specialJFamily (1728 : ℤ) (0 : ℂ)).b₂ = 0 := by simp [specialJFamily, b₂]
    have hc₄ : (specialJFamily (1728 : ℤ) (0 : ℂ)).c₄ = 1296 := by
      simp [specialJFamily, c₄, b₂, b₄]
      norm_num
    have hC6Eq3 : (specialJFamily (1728 : ℤ) (0 : ℂ)).c₆ = 0 := by simp [specialJFamily, c₆, b₂, b₄, b₆]
    have hΔ : (specialJFamily (1728 : ℤ) (0 : ℂ)).Δ ≠ 0 := by
      simp [specialJFamily, Δ, b₂, b₄, b₆, b₈]
    have hThetaFour : θ ^ 4 = 1 := by linear_combination (θ ^ 2 - 1) * hθ
    have hXTransform : (l • T₀).xRep 0 = (θ ^ 2)⁻¹ * T₀.xRep 0 := by
      rw [hAutX2, show θ ^ 2 = -1 by linear_combination hθ]
      simp [specialJAutomorphismX]
    obtain ⟨L, t, ht, hPMulMem3, hMultMem, hRotStable, hTorsionCase, hfin⟩ :=
      exists_lattice_of_scaled_torsion_x hA _ hb₂ hΔ p hp hFiveLe11 T₀ hOrderEq22 θ hThetaNe19 (by rw [hThetaFour, mul_one])
        (by rw [hC6Eq3, zero_mul]) l hl hXTransform
    have hMemLattice5 : ((a + b * l : ℤ) : ℂ) * t ∈ L.lattice := (hMultMem _).mpr hκ
    rcases hTorsionCase with hs | hs
    · have hCmCase : (θ ^ 2 + 1 = 0 ∧ a ^ 2 + b ^ 2 = p) ∨
          (θ ^ 2 + θ + 1 = 0 ∧ a ^ 2 - a * b + b ^ 2 = p) := Or.inl ⟨hθ, hab⟩
      have hMulMem26 : ((a : ℂ) + b * θ) * t ∈ L.lattice := by
        have : ((a : ℂ) + b * θ) * t =
            ((a + b * l : ℤ) : ℂ) * t - (b : ℤ) • ((l : ℂ) * t - θ * t) := by
          rw [zsmul_eq_mul]; push_cast; ring
        rw [this]
        exact sub_mem hMemLattice5 (Submodule.smul_mem _ _ hs)
      obtain ⟨hFourthCase, hSixthCase⟩ := hfin _ (ne_zero_of_quadratic_norm_prime a b p hp θ hCmCase)
        (prime_norm_kernel_iff_int_multiple L θ hRotStable a b p hp hCmCase t ht hPMulMem3 hMulMem26)
      refine ⟨θ, Or.inl ⟨rfl, hθ, ?_, ?_⟩⟩
      · rw [hFourthCase, hc₄]
      · rw [hSixthCase, hC6Eq3, mul_zero]
    · have hCmCase : ((-θ) ^ 2 + 1 = 0 ∧ a ^ 2 + b ^ 2 = p) ∨
          ((-θ) ^ 2 + -θ + 1 = 0 ∧ a ^ 2 - a * b + b ^ 2 = p) :=
        Or.inl ⟨by linear_combination hθ, hab⟩
      have hRootAux11 : ∀ z ∈ L.lattice, -θ * z ∈ L.lattice := fun z hz => by
        rw [neg_mul]; exact neg_mem (hRotStable z hz)
      have hMulMem26 : ((a : ℂ) + b * -θ) * t ∈ L.lattice := by
        have : ((a : ℂ) + b * -θ) * t =
            ((a + b * l : ℤ) : ℂ) * t - (b : ℤ) • ((l : ℂ) * t + θ * t) := by
          rw [zsmul_eq_mul]; push_cast; ring
        rw [this]
        exact sub_mem hMemLattice5 (Submodule.smul_mem _ _ hs)
      obtain ⟨hFourthCase, hSixthCase⟩ := hfin _ (ne_zero_of_quadratic_norm_prime a b p hp (-θ) hCmCase)
        (prime_norm_kernel_iff_int_multiple L (-θ) hRootAux11 a b p hp hCmCase t ht hPMulMem3 hMulMem26)
      refine ⟨-θ, Or.inl ⟨rfl, by linear_combination hθ, ?_, ?_⟩⟩
      · rw [hFourthCase, hc₄]
      · rw [hSixthCase, hC6Eq3, mul_zero]
  ·
    have hl : ¬ p ∣ l := not_dvd_of_dvd_mul_add_one hp (l + 1) (by convert hdvd using 1; ring)
    have hThetaNe19 : θ ≠ 0 := by
      rintro rfl
      norm_num at hθ
    have hThetaCube : θ ^ 3 = 1 := by linear_combination (θ - 1) * hθ
    have hb₂ : (specialJFamily (0 : ℤ) (0 : ℂ)).b₂ = 0 := by simp [specialJFamily, b₂]
    have hc₄ : (specialJFamily (0 : ℤ) (0 : ℂ)).c₄ = 0 := by simp [specialJFamily, c₄, b₂, b₄]
    have hC6Eq3 : (specialJFamily (0 : ℤ) (0 : ℂ)).c₆ = 46656 := by
      simp [specialJFamily, c₆, b₂, b₄, b₆]
      norm_num
    have hΔ : (specialJFamily (0 : ℤ) (0 : ℂ)).Δ ≠ 0 := by
      simp [specialJFamily, Δ, b₂, b₄, b₆, b₈]
    have hXTransform : (l • T₀).xRep 0 = (θ ^ 2)⁻¹ * T₀.xRep 0 := by
      rw [hAutX2]
      simp only [specialJAutomorphismX, show ((0 : ℤ) = 1728) ↔ False by norm_num, ite_false]
      field_simp
      linear_combination (T₀.xRep 0) * hThetaCube
    obtain ⟨L, t, ht, hPMulMem3, hMultMem, hRotStable, hTorsionCase, hfin⟩ :=
      exists_lattice_of_scaled_torsion_x hA _ hb₂ hΔ p hp hFiveLe11 T₀ hOrderEq22 θ hThetaNe19 (by rw [hc₄, zero_mul])
        (by rw [show θ ^ 6 = (θ ^ 3) ^ 2 by ring, hThetaCube, one_pow, mul_one]) l hl hXTransform
    have hMemLattice5 : ((a + b * l : ℤ) : ℂ) * t ∈ L.lattice := (hMultMem _).mpr hκ
    rcases hTorsionCase with hs | hs
    · have hCmCase : (θ ^ 2 + 1 = 0 ∧ a ^ 2 + b ^ 2 = p) ∨
          (θ ^ 2 + θ + 1 = 0 ∧ a ^ 2 - a * b + b ^ 2 = p) := Or.inr ⟨hθ, hab⟩
      have hMulMem26 : ((a : ℂ) + b * θ) * t ∈ L.lattice := by
        have : ((a : ℂ) + b * θ) * t =
            ((a + b * l : ℤ) : ℂ) * t - (b : ℤ) • ((l : ℂ) * t - θ * t) := by
          rw [zsmul_eq_mul]; push_cast; ring
        rw [this]
        exact sub_mem hMemLattice5 (Submodule.smul_mem _ _ hs)
      obtain ⟨hFourthCase, hSixthCase⟩ := hfin _ (ne_zero_of_quadratic_norm_prime a b p hp θ hCmCase)
        (prime_norm_kernel_iff_int_multiple L θ hRotStable a b p hp hCmCase t ht hPMulMem3 hMulMem26)
      refine ⟨θ, Or.inr ⟨rfl, hθ, ?_, ?_⟩⟩
      · rw [hFourthCase, hc₄, mul_zero]
      · rw [hSixthCase, hC6Eq3]
    · exfalso
      have hmem : ((l ^ 2 - l + 1 : ℤ) : ℂ) * t ∈ L.lattice := by
        have : ((l ^ 2 - l + 1 : ℤ) : ℂ) * t =
            ((l : ℤ) - 1) • ((l : ℂ) * t + θ * t) - θ * ((l : ℂ) * t + θ * t) := by
          rw [zsmul_eq_mul]; push_cast; linear_combination t * hθ
        rw [this]
        exact sub_mem (Submodule.smul_mem _ _ hs) (hRotStable _ hs)
      have h1 := (hMultMem _).mp hmem
      have h2 : (p : ℤ) ∣ 2 * l := by
        have := dvd_sub hdvd h1
        convert this using 1
        ring
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h2 with h | h
      · have := Int.le_of_dvd (by norm_num) h
        omega
      · exact hl (by exact_mod_cast h)

theorem special_j_quotient_of_uniformization : QuotientInvariantsOfUniformization := fun hA =>
  special_curve_invariants_of_complex (special_j_quotient_invariants_complex hA)

end ArithmeticResults
