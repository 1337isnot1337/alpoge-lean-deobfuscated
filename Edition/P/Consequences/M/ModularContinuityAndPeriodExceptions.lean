/- Reading edition
Uses continuity of the modular group action and countability of translated period lattices
to derive an exceptional set conclusion from the assumed expansion estimates.
-/

module
public import P.Consequences.C.CuspFormMassAndPeriodBounds
public import P.Consequences.L.LatticeDiscretenessAtZero
public import P.Consequences.C.CuspFormZeroSetCountable
public import P.Consequences.F.FundamentalDomainPreimageRepresentatives
public import P.Consequences.F.FundamentalDomainUltrafilterLimits
public import P.Consequences.U.UpperHalfPlaneLocalInjectivity

@[expose] public section

namespace ArithmeticResults

open StatementData Real MeasureTheory UpperHalfPlane CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm ENNReal

private lemma continuous_sl2z_action (g : SL(2, ℤ)) : Continuous fun τ : ℍ => g • τ :=
  continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ g)

private lemma countable_sub_mem_period_lattice (L : PeriodPair) (x : ℂ) :
    {w : ℂ | x - w ∈ L.lattice}.Countable := by
  refine Set.Countable.mono ?_ ((lattice_countable2 L).image fun l => x - l)
  intro w hw
  exact ⟨x - w, hw, by ring⟩

theorem period_exceptions_of_expansion : MultiplicityBoundaryOfEichler := by
  intro hE M f a c L hM hc ha hf hP
  have : NeZero M := ⟨by omega⟩
  obtain ⟨-, hDeriv, -, hlim⟩ := hE M f a hM hf
  have hΦ : ∀ τ : ℍ, HasDerivAt (fun z : ℂ => eichlerIntegral a (ofComplex z))
      (2 * π * Complex.I * (f : ℍ → ℂ) τ) τ := by
    intro τ
    simpa using hDeriv 1 τ
  have hcont : Continuous (eichlerIntegral a) := continuous_of_hasDerivAt hΦ
  choose l hl using hlim
  have hZeroCountable : {τ : ℍ | f τ = 0}.Countable := cusp_form_zeros_countable f a hf ha
  have : Fintype (SL(2, ℤ) ⧸ Gamma0 M) := Subgroup.fintypeQuotientOfFiniteIndex
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  refine ⟨(⋃ q : SL(2, ℤ) ⧸ Gamma0 M, {w | (c : ℂ) * l (q.out⁻¹) - w ∈ L.lattice}) ∪
    ⋃ z ∈ {τ : ℍ | f τ = 0}, {w | (c : ℂ) * eichlerIntegral a z - w ∈ L.lattice}, ?_, ?_⟩
  · exact (Set.countable_iUnion fun q => countable_sub_mem_period_lattice L _).union
      (hZeroCountable.biUnion fun z _ => countable_sub_mem_period_lattice L _)
  intro k w hw
  by_contra hcon
  obtain ⟨U, hSU, hUMem⟩ := mem_closure_iff_ultrafilter.1 hw
  have hxw : Tendsto (fun x : ℂ => x) (U : Filter ℂ) (𝓝 w) := tendsto_id'.2 hUMem
  have hwit : ∀ x ∈ {w | hasDistinctPeriodPreimages M a c L k w}, ∃ (q : Fin k → SL(2, ℤ) ⧸ Gamma0 M) (ρ : Fin k → ℍ),
      (∀ i, ρ i ∈ ModularGroup.fd) ∧ (∀ i, (c : ℂ) * eichlerIntegral a ((q i).out⁻¹ • ρ i) - x ∈ L.lattice) ∧
      ∀ i j, ∀ γ ∈ Gamma0 M, γ • ((q i).out⁻¹ • ρ i) = (q j).out⁻¹ • ρ j → i = j :=
    fun x hx => exists_fd_reps_of_distinct_period_preimages hP hx
  choose! q ρ hPointwise21 hFix24 hInj3 using hwit
  have hq : ∀ i, ∃ q₀, ∀ᶠ x in (U : Filter ℂ), q x i = q₀ := by
    intro i
    obtain ⟨q₀, hq₀⟩ := (U.map fun x => q x i).eq_pure_of_finite
    refine ⟨q₀, ?_⟩
    have hmem : ({q₀} : Set _) ∈ U.map fun x => q x i := by
      rw [hq₀]
      exact Ultrafilter.mem_pure.2 rfl
    exact Ultrafilter.mem_map.1 hmem
  choose q₀ hq₀ using hq
  have hEventually : ∀ᶠ x in (U : Filter ℂ), x ∈ {w | hasDistinctPeriodPreimages M a c L k w} ∧ ∀ i, q x i = q₀ i :=
    (show ∀ᶠ x in (U : Filter ℂ), x ∈ {w | hasDistinctPeriodPreimages M a c L k w} from hSU).and
      (Filter.eventually_all.2 hq₀)
  have hRhoLimit : ∀ i, ∃ τ₀ : ℍ, Tendsto (fun x => ρ x i) (U : Filter ℂ) (𝓝 τ₀) := by
    intro i
    rcases fd_ultrafilter_tendsto_point_or_cusp U (ρ := fun x => ρ x i)
        (hEventually.mono fun x hx => hPointwise21 x hx.1 i) with h | h
    · exact h
    · exfalso
      have h1 : Tendsto (fun x => (c : ℂ) * eichlerIntegral a ((q₀ i).out⁻¹ • ρ x i) - x) (U : Filter ℂ)
          (𝓝 ((c : ℂ) * l (q₀ i).out⁻¹ - w)) :=
        (((hl _).comp h).const_mul _).sub hxw
      have h2 : (c : ℂ) * l (q₀ i).out⁻¹ - w ∈ (L.lattice : Set ℂ) :=
        L.isClosed_lattice.mem_of_tendsto h1 (hEventually.mono fun x hx => by
          simpa [hx.2 i] using hFix24 x hx.1 i)
      exact hcon (Or.inl (Or.inl (Set.mem_iUnion.2 ⟨q₀ i, h2⟩)))
  choose τ₀ hTauHalf using hRhoLimit
  have hNormalizedLimit : ∀ i, Tendsto (fun x => (q x i).out⁻¹ • ρ x i) (U : Filter ℂ)
      (𝓝 ((q₀ i).out⁻¹ • τ₀ i)) := by
    intro i
    refine ((continuous_sl2z_action _).continuousAt.tendsto.comp (hTauHalf i)).congr' ?_
    exact hEventually.mono fun x hx => by simp [hx.2 i]
  have hLatticeMem : ∀ i, (c : ℂ) * eichlerIntegral a ((q₀ i).out⁻¹ • τ₀ i) - w ∈ L.lattice := by
    intro i
    exact L.isClosed_lattice.mem_of_tendsto
      ((((hcont.tendsto _).comp (hNormalizedLimit i)).const_mul (c : ℂ)).sub hxw)
      (hEventually.mono fun x hx => hFix24 x hx.1 i)
  refine hcon (Or.inr ⟨fun i => (q₀ i).out⁻¹ • τ₀ i, hLatticeMem, ?_⟩)
  intro i j γ hγ hSlash
  by_cases hz : f ((q₀ j).out⁻¹ • τ₀ j) = 0
  · exact (hcon (Or.inl (Or.inr (Set.mem_biUnion (show _ ∈ {τ : ℍ | f τ = 0} from hz)
      (show w ∈ {w | (c : ℂ) * eichlerIntegral a _ - w ∈ L.lattice} from hLatticeMem j))))).elim
  obtain ⟨V, hV, hinj⟩ := locally_injOn_of_deriv_ne_zero hΦ
    (τ₀ := (q₀ j).out⁻¹ • τ₀ j)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      Complex.I_ne_zero) hz)
  have hGammaLimit2 : Tendsto (fun x => γ • ((q x i).out⁻¹ • ρ x i)) (U : Filter ℂ)
      (𝓝 ((q₀ j).out⁻¹ • τ₀ j)) := by
    have hGammaTau : γ • ((q₀ i).out⁻¹ • τ₀ i) = (q₀ j).out⁻¹ • τ₀ j := hSlash
    have := (continuous_sl2z_action γ).continuousAt.tendsto.comp (hNormalizedLimit i)
    rw [hGammaTau] at this
    exact this
  have hd : ∀ᶠ x in (U : Filter ℂ), (c : ℂ) * eichlerIntegral a (γ • ((q x i).out⁻¹ • ρ x i)) -
      (c : ℂ) * eichlerIntegral a ((q x j).out⁻¹ • ρ x j) ∈ L.lattice := hEventually.mono fun x hx => by
    have h1 := hP γ hγ ((q x i).out⁻¹ • ρ x i)
    have h2 := hFix24 x hx.1 i
    have h3 := hFix24 x hx.1 j
    have := L.lattice.sub_mem (L.lattice.add_mem h1 h2) h3
    convert this using 1
    ring
  have hDiffLimit : Tendsto (fun x => (c : ℂ) * eichlerIntegral a (γ • ((q x i).out⁻¹ • ρ x i)) -
      (c : ℂ) * eichlerIntegral a ((q x j).out⁻¹ • ρ x j)) (U : Filter ℂ) (𝓝 0) := by
    have := (((hcont.tendsto _).comp hGammaLimit2).const_mul (c : ℂ)).sub
      (((hcont.tendsto _).comp (hNormalizedLimit j)).const_mul (c : ℂ))
    simpa using this
  have h0 := eventually_eq_zero_of_tendsto_lattice L hd hDiffLimit
  obtain ⟨x, hx, h0x, hxGamma, hxNormalized⟩ := (hEventually.and (h0.and ((hGammaLimit2.eventually_mem hV).and ((hNormalizedLimit j).eventually_mem hV)))).exists
  have heq : γ • ((q x i).out⁻¹ • ρ x i) = (q x j).out⁻¹ • ρ x j :=
    hinj hxGamma hxNormalized (mul_left_cancel₀ hc0 (sub_eq_zero.1 h0x))
  exact hInj3 x hx.1 i j γ hγ heq

end ArithmeticResults
