/- Reading edition
Adjoins a p-torsion point to a period lattice and expresses the new g2 and g3 via ℘ at
multiples, concluding the isogenous curve j-invariant formula.
-/

module
public import P.Consequences.E.ExceptionalPrimesAndSpecialJEstimates
public import P.Consequences.W.WeierstrassPSurjectiveEvenFibers

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve PeriodPair Filter Topology

private lemma exists_basis_adjoin_torsion (α β t : ℂ) (hind : LinearIndependent ℝ ![α, β]) (p a b : ℤ)
    (hp : p ≠ 0) (hpTMem : (p : ℂ) * t = a * α + b * β) (hb : IsCoprime b p) :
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
      linear_combination this + (-(r : ℂ) * u) * hpTMem + (-(r : ℂ) * β) * huv'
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
    linear_combination h + (n * u - j * v) * hpTMem + (j * t + n * β) * huv'

theorem exists_periodPair_adjoin_torsion (Λ : PeriodPair) (t : ℂ) (p : ℕ) (hp : p.Prime)
    (hpTMem : (p : ℂ) * t ∈ Λ.lattice) (ht : t ∉ Λ.lattice) :
    ∃ Λ' : PeriodPair, ∀ z, z ∈ Λ'.lattice ↔ ∃ j : ℤ, z - j * t ∈ Λ.lattice := by
  obtain ⟨a, b, hab⟩ := mem_lattice.mp hpTMem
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

private lemma G_adjoin_eq_sum_sumInvPow (Λ Λ' : PeriodPair) (t : ℂ) (p : ℕ) (hp : 0 < p)
    (hmem : ∀ z, z ∈ Λ'.lattice ↔ ∃ j : ℤ, z - j * t ∈ Λ.lattice)
    (hOrder26 : ∀ j : ℤ, (j : ℂ) * t ∈ Λ.lattice ↔ (p : ℤ) ∣ j) (r : ℕ) (hr : 2 < r) :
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
        rw [← hOrder26]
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
        have h2 := (hOrder26 _).mpr hd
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


private lemma period_lattice_countable (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  have : Countable L.lattice := L.latticeEquivProd.toEquiv.symm.surjective.countable
  exact Set.countable_coe_iff.mp this

private lemma exists_derivWeierstrassP_ne_zero2 (L : PeriodPair) :
    ∃ w ∉ L.lattice, L.derivWeierstrassP w ≠ 0 := by
  by_contra! h
  have hCubicZero : ∀ x : ℂ, 4 * x ^ 3 - L.g₂ * x - L.g₃ = 0 := by
    intro x
    obtain ⟨w, hw, hwx⟩ := (weierstrassP_surjective_and_fibers L).1 x
    have := L.derivWeierstrassP_sq w hw
    rw [h w hw, hwx] at this
    linear_combination -this
  have h24Zero : (24 : ℂ) = 0 := by linear_combination hCubicZero 2 - 2 * hCubicZero 1 + hCubicZero 0
  norm_num at h24Zero

theorem deriv_derivWeierstrassP3 (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    deriv L.derivWeierstrassP z = 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 := by
  set P := L.weierstrassP with hPEq
  set D := L.derivWeierstrassP with hDDef
  have hopen : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hP : ∀ w ∉ L.lattice, HasDerivAt P (D w) w := fun w hw ↦ by
    have := (L.differentiableOn_weierstrassP.differentiableAt (hopen.mem_nhds hw)).hasDerivAt
    rwa [L.deriv_weierstrassP] at this
  have hD : ∀ w ∉ L.lattice, HasDerivAt D (deriv D w) w := fun w hw ↦
    (L.differentiableOn_derivWeierstrassP.differentiableAt (hopen.mem_nhds hw)).hasDerivAt
  have hU : IsOpen ((L.lattice : Set ℂ)ᶜ ∩ D ⁻¹' {0}ᶜ) :=
    L.differentiableOn_derivWeierstrassP.continuousOn.isOpen_inter_preimage hopen
      isClosed_singleton.isOpen_compl
  have hA : ∀ w, w ∉ L.lattice → D w ≠ 0 → deriv D w = 6 * P w ^ 2 - L.g₂ / 2 := by
    intro w hw hDerivEq
    have h1 : HasDerivAt (fun y ↦ D y ^ 2 - (4 * P y ^ 3 - L.g₂ * P y - L.g₃))
        (2 * D w * deriv D w - (4 * (3 * P w ^ 2 * D w) - L.g₂ * D w)) w := by
      refine (((hD w hw).pow 2).sub
        (((((hP w hw).pow 3).const_mul 4).sub ((hP w hw).const_mul L.g₂)).sub_const
          L.g₃)).congr_deriv ?_
      push_cast
      ring
    have h0 : HasDerivAt (fun y ↦ D y ^ 2 - (4 * P y ^ 3 - L.g₂ * P y - L.g₃)) 0 w := by
      apply (hasDerivAt_const w (0 : ℂ)).congr_of_eventuallyEq
      filter_upwards [hopen.mem_nhds hw] with y hy
      rw [L.derivWeierstrassP_sq y hy, sub_self]
    have h2 := h1.unique h0
    have h3 : D w * (2 * deriv D w - 12 * P w ^ 2 + L.g₂) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h hDerivEq
    · linear_combination h / 2
  obtain ⟨w₀, hw₀, hd₀⟩ := exists_derivWeierstrassP_ne_zero2 L
  have hf : AnalyticOnNhd ℂ (deriv D) (L.lattice : Set ℂ)ᶜ :=
    L.analyticOnNhd_derivWeierstrassP.deriv
  have hg : AnalyticOnNhd ℂ (fun w ↦ 6 * P w ^ 2 - L.g₂ / 2) (L.lattice : Set ℂ)ᶜ :=
    fun w hw ↦ (analyticAt_const.mul ((L.analyticOnNhd_weierstrassP w hw).pow 2)).sub
      analyticAt_const
  have hconn : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
    (Set.Countable.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
      (period_lattice_countable L)).isPreconnected
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hconn hw₀
    (by filter_upwards [hU.mem_nhds ⟨hw₀, hd₀⟩] with y hy using hA y hy.1 hy.2) hz

theorem sumInvPow_four_six_eq (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    L.sumInvPow z 4 = L.weierstrassP z ^ 2 - L.g₂ / 12 ∧
      L.sumInvPow z 6 =
        L.weierstrassP z ^ 3 - 3 * L.g₂ / 20 * L.weierstrassP z - L.g₃ / 10 := by
  set P := L.weierstrassP with hPEq
  set D := L.derivWeierstrassP with hDDef
  have hopen : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hP : ∀ w ∉ L.lattice, HasDerivAt P (D w) w := fun w hw ↦ by
    have := (L.differentiableOn_weierstrassP.differentiableAt (hopen.mem_nhds hw)).hasDerivAt
    rwa [L.deriv_weierstrassP] at this
  have hD : ∀ w ∉ L.lattice, HasDerivAt D (deriv D w) w := fun w hw ↦
    (L.differentiableOn_derivWeierstrassP.differentiableAt (hopen.mem_nhds hw)).hasDerivAt
  have hB : ∀ w, w ∉ L.lattice → deriv (deriv D) w = 12 * P w * D w := by
    intro w hw
    have hDerivD : deriv D =ᶠ[𝓝 w] fun y ↦ 6 * P y ^ 2 - L.g₂ / 2 := by
      filter_upwards [hopen.mem_nhds hw] with y hy using deriv_derivWeierstrassP3 L hy
    rw [hDerivD.deriv_eq]
    refine ((((hP w hw).pow 2).const_mul 6).sub_const (L.g₂ / 2)).deriv.trans ?_
    push_cast
    ring
  have hSecondDeriv : deriv (deriv D) =ᶠ[𝓝 z] fun y ↦ 12 * P y * D y := by
    filter_upwards [hopen.mem_nhds hz] with y hy using hB y hy
  have hC : deriv (deriv (deriv D)) z = 12 * D z * D z + 12 * P z * deriv D z := by
    rw [hSecondDeriv.deriv_eq]
    exact (((hP z hz).const_mul 12).mul (hD z hz)).deriv
  have hE : L.derivWeierstrassPExcept z = D := L.derivWeierstrassPExcept_of_notMem z hz
  have h4 := L.iteratedDeriv_derivWeierstrassPExcept_self z (n := 0 + 1)
  have hIterDeriv := L.iteratedDeriv_derivWeierstrassPExcept_self z (n := 0 + 1 + 1 + 1)
  rw [hE] at h4 hIterDeriv
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h4 hIterDeriv
  norm_num [Nat.factorial] at h4 hIterDeriv
  have hsq := L.derivWeierstrassP_sq z hz
  have hDerivNeZero2 := deriv_derivWeierstrassP3 L hz
  constructor
  · linear_combination (hDerivNeZero2 - h4) / 6
  · linear_combination (hC - hIterDeriv + 12 * hsq + 12 * P z * hDerivNeZero2) / 120

private lemma intMul_mem_lattice_iff_dvd (L : PeriodPair) (z : ℂ) (p : ℕ) (hp : p.Prime)
    (hz : z ∉ L.lattice) (hpz : (p : ℂ) * z ∈ L.lattice) (j : ℤ) :
    (j : ℂ) * z ∈ L.lattice ↔ (p : ℤ) ∣ j := by
  constructor
  · intro hj
    by_contra hnd
    have hirr : Irreducible (p : ℤ) := (Nat.prime_iff_prime_int.mp hp).irreducible
    obtain ⟨u, v, huv⟩ := ((hirr.coprime_iff_not_dvd).mpr hnd).symm
    apply hz
    have h1 : (u : ℂ) * ((j : ℂ) * z) + (v : ℂ) * ((p : ℂ) * z) = z := by
      have : (u : ℂ) * j + v * p = 1 := by exact_mod_cast huv
      linear_combination z * this
    rw [← h1]
    exact add_mem (by rw [← zsmul_eq_mul]; exact zsmul_mem hj u)
      (by rw [← zsmul_eq_mul]; exact zsmul_mem hpz v)
  · rintro ⟨m, rfl⟩
    have : ((((p : ℤ) * m : ℤ)) : ℂ) * z = m • ((p : ℂ) * z) := by
      rw [zsmul_eq_mul]
      push_cast
      ring
    rw [this]
    exact zsmul_mem hpz m

private lemma natMul_not_mem_lattice (L : PeriodPair) (z : ℂ) (p : ℕ) (hp : p.Prime)
    (hz : z ∉ L.lattice) (hpz : (p : ℂ) * z ∈ L.lattice) :
    ∀ k ∈ Finset.Ico 1 p, ((k : ℕ) : ℂ) * z ∉ L.lattice := fun k hk hm ↦ by
  have := (intMul_mem_lattice_iff_dvd L z p hp hz hpz k).mp (by exact_mod_cast hm)
  rw [Finset.mem_Ico] at hk
  have h2 : p ∣ k := by exact_mod_cast this
  exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)

private lemma G_adjoin_eq_add_sum (L L' : PeriodPair) (p : ℕ) (hp : p.Prime) (z : ℂ)
    (hz : z ∉ L.lattice) (hpz : (p : ℂ) * z ∈ L.lattice)
    (hL' : ∀ w, w ∈ L'.lattice ↔ ∃ k : ℤ, w - k * z ∈ L.lattice) (r : ℕ) (hr : 2 < r) :
    L'.G r = L.G r + ∑ k ∈ Finset.Ico 1 p, L.sumInvPow (k * z) r := by
  rw [G_adjoin_eq_sum_sumInvPow L L' z p hp.pos hL' (intMul_mem_lattice_iff_dvd L z p hp hz hpz) r hr,
    Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos]
  simp [sumInvPow_zero]

theorem g2_adjoin_eq (L L' : PeriodPair) (p : ℕ) (hp : p.Prime) (z : ℂ) (hz : z ∉ L.lattice)
    (hpz : (p : ℂ) * z ∈ L.lattice)
    (hL' : ∀ w, w ∈ L'.lattice ↔ ∃ k : ℤ, w - k * z ∈ L.lattice) :
    L'.g₂ = L.g₂ + 60 * ∑ k ∈ Finset.Ico 1 p, (L.weierstrassP (k * z) ^ 2 - L.g₂ / 12) := by
  have e' : L'.g₂ = 60 * L'.G 4 := rfl
  have e : L.g₂ = 60 * L.G 4 := rfl
  have hNotMem95 := natMul_not_mem_lattice L z p hp hz hpz
  rw [e', G_adjoin_eq_add_sum L L' p hp z hz hpz hL' 4 (by norm_num),
    Finset.sum_congr rfl fun k hk ↦ (sumInvPow_four_six_eq L (hNotMem95 k hk)).1]
  rw [e]
  ring

theorem g3_adjoin_eq (L L' : PeriodPair) (p : ℕ) (hp : p.Prime) (z : ℂ) (hz : z ∉ L.lattice)
    (hpz : (p : ℂ) * z ∈ L.lattice)
    (hL' : ∀ w, w ∈ L'.lattice ↔ ∃ k : ℤ, w - k * z ∈ L.lattice) :
    L'.g₃ = L.g₃ + 140 * ∑ k ∈ Finset.Ico 1 p, (L.weierstrassP (k * z) ^ 3 -
      3 * L.g₂ / 20 * L.weierstrassP (k * z) - L.g₃ / 10) := by
  have e' : L'.g₃ = 140 * L'.G 6 := rfl
  have e : L.g₃ = 140 * L.G 6 := rfl
  have hNotMem95 := natMul_not_mem_lattice L z p hp hz hpz
  rw [e', G_adjoin_eq_add_sum L L' p hp z hz hpz hL' 6 (by norm_num),
    Finset.sum_congr rfl fun k hk ↦ (sumInvPow_four_six_eq L (hNotMem95 k hk)).2]
  rw [e]
  ring

open Classical in
theorem isogenous_j_eq_lattice_jInvariant (hD : LatticeDiscriminantProduct) (W : WeierstrassCurve ℂ)
    (L L' : PeriodPair) (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hW : IsCompatiblePeriodPair W L)
    (P : W.toAffine.Point) (hP : addOrderOf P = p) (z : ℂ) (hz : z ∉ L.lattice)
    (hpz : (p : ℂ) * z ∈ L.lattice)
    (hL' : ∀ w, w ∈ L'.lattice ↔ ∃ k : ℤ, w - k * z ∈ L.lattice)
    (hx : ∀ k ∈ Finset.Ico 1 p, (k • P).xRep 0 = L.weierstrassP (k * z) - W.b₂ / 12) :
    torsionInvariant W p P = 1728 * L'.g₂ ^ 3 / (L'.g₂ ^ 3 - 27 * L'.g₃ ^ 2) := by
  obtain ⟨hg₂, hg₃⟩ := hW
  have hOrder26 := intMul_mem_lattice_iff_dvd L z p hp hz hpz
  have hnd : ∀ k ∈ Finset.Ico 1 p, ¬ p ∣ k := fun k hk hDvdSub2 ↦ by
    rw [Finset.mem_Ico] at hk
    exact absurd (Nat.le_of_dvd (by omega) hDvdSub2) (by omega)
  have hNotMem95 := natMul_not_mem_lattice L z p hp hz hpz
  have hFactorEq : ∀ k ∈ Finset.Ico 1 p, importedTwoCubic W ((k • P).xRep 0) =
      L.derivWeierstrassP (k * z) ^ 2 := by
    intro k hk
    rw [hx k hk, L.derivWeierstrassP_sq _ (hNotMem95 k hk), hg₂, hg₃]
    simp only [importedTwoCubic, c₄, c₆]
    ring
  have hDerivNeZero : ∀ k ∈ Finset.Ico 1 p, L.derivWeierstrassP (k * z) ≠ 0 := by
    intro k hk h0
    have hkPNeZero : k • P ≠ 0 := by
      rw [ne_eq, ← addOrderOf_dvd_iff_nsmul_eq_zero, hP]
      exact hnd k hk
    have hne2 : 2 • k • P ≠ 0 := by
      rw [smul_smul, ne_eq, ← addOrderOf_dvd_iff_nsmul_eq_zero, hP]
      intro hDvdSub2
      rcases (Nat.Prime.dvd_mul hp).mp hDvdSub2 with h | h
      · exact absurd (Nat.le_of_dvd two_pos h) (by omega)
      · exact hnd k hk h
    exact twoCubic_xRep_ne_zero W _ hkPNeZero hne2 (by rw [hFactorEq k hk, h0]; ring)
  have hG := G_adjoin_eq_add_sum L L' p hp z hz hpz hL' 4 (by norm_num)
  have hc₄ : W.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p,
      (6 * (k • P).xRep 0 ^ 2 + W.b₂ * (k • P).xRep 0 + W.b₄) = 12 * L'.g₂ := by
    have hs : ∑ k ∈ Finset.Ico 1 p, (6 * (k • P).xRep 0 ^ 2 + W.b₂ * (k • P).xRep 0 + W.b₄) =
        6 * ∑ k ∈ Finset.Ico 1 p, L.sumInvPow (k * z) 4 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hx k hk, (sumInvPow_four_six_eq L (hNotMem95 k hk)).1, hg₂]
      simp only [c₄]
      ring
    rw [hs, PeriodPair.g₂, hG]
    have : 60 * L.G 4 = W.c₄ / 12 := hg₂
    linear_combination (-12) * this
  have hDiscEq : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 = W.Δ := by
    rw [hg₂, hg₃]
    linear_combination (-1 / 1728 : ℂ) * W.c_relation
  have hzNeZero : z ≠ 0 := fun h ↦ hz (h ▸ zero_mem _)
  have hinj : Set.InjOn (fun k : ℕ ↦ (k : ℂ) * z) (Finset.Ico 1 p) := by
    intro k _ k' _ h
    exact_mod_cast mul_right_cancel₀ hzNeZero h
  have hcard : ((Finset.Ico 1 p).image (fun k : ℕ ↦ (k : ℂ) * z)).card = p - 1 := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hModInj : ∀ j k : ℕ, j < p → k < p → (p : ℤ) ∣ (j : ℤ) - k → j = k := by
    intro j k hj hk hDvdSub2
    have := Int.eq_zero_of_abs_lt_dvd hDvdSub2 (by rw [abs_lt]; constructor <;> omega)
    omega
  have key := hD L L' ((Finset.Ico 1 p).image (fun k : ℕ ↦ (k : ℂ) * z))
    (fun w hw ↦ (hL' w).mpr ⟨0, by simpa using hw⟩)
    (by rw [hcard]; exact Nat.Odd.sub_odd hodd odd_one)
    (by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨(hL' _).mpr ⟨k, by simp⟩, hNotMem95 k hk⟩)
    (by
      intro x hx x' hx' hxx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hx'
      have : (((k : ℤ) - k' : ℤ) : ℂ) * z ∈ L.lattice := by
        push_cast
        rwa [sub_mul]
      rw [Finset.mem_Ico] at hk hk'
      rw [hModInj k k' hk.2 hk'.2 ((hOrder26 _).mp this)])
    (by
      intro w hw
      obtain ⟨j, hj⟩ := (hL' w).mp hw
      have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
      have hdj : (p : ℤ) ∣ j - j % p := by
        rw [Int.emod_def]
        exact ⟨j / p, by ring⟩
      have hLatticeMem : w - ((j % p : ℤ) : ℂ) * z ∈ L.lattice := by
        have h2 := (hOrder26 _).mpr hdj
        have : w - ((j % p : ℤ) : ℂ) * z = (w - j * z) + (((j - j % p : ℤ)) : ℂ) * z := by
          push_cast
          ring
        rw [this]
        exact add_mem hj h2
      by_cases hr : j % (p : ℤ) = 0
      · left
        simpa [hr] using hLatticeMem
      · right
        have hnn := Int.emod_nonneg j hp0.ne'
        have hlt := Int.emod_lt_of_pos j hp0
        refine ⟨((j % p).toNat : ℂ) * z, Finset.mem_image.mpr ⟨(j % p).toNat, ?_, rfl⟩, ?_⟩
        · rw [Finset.mem_Ico]
          omega
        · have : (((j % (p : ℤ)).toNat : ℕ) : ℂ) = ((j % p : ℤ) : ℂ) := by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
          rw [this]
          exact hLatticeMem)
  rw [hcard, Nat.sub_add_cancel hp.one_le, hDiscEq, Finset.prod_image hinj] at key
  have hQ : ∏ k ∈ Finset.Ico 1 p, L.derivWeierstrassP (k * z) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hDerivNeZero
  have hProdEq : ∏ k ∈ Finset.Ico 1 p, importedTwoCubic W ((k • P).xRep 0) =
      (∏ k ∈ Finset.Ico 1 p, L.derivWeierstrassP (k * z)) ^ 2 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl hFactorEq
  rw [torsionInvariant, normalizedTorsionProduct, hc₄, hProdEq, mul_div_assoc', div_div, ← pow_succ,
    Nat.sub_add_cancel hp.one_le, ← key, ← pow_mul]
  rw [show 2 * 2 = 4 from rfl, mul_div_mul_right _ _ (pow_ne_zero 4 hQ)]
  ring

end ArithmeticResults
