/- Reading edition
Characterizes power series with zero constant term, proves uniqueness of close
homomorphisms from formally unramified algebras, and builds Taylor-type power series
sections for formally smooth algebras and normal domains étale in codimension one.
-/

import P.PureShimura.F.FrobeniusLiftsAndLocalIntegrality

set_option autoImplicit false

noncomputable section
namespace PureShimura2.AsympMonotone.T
open MvPowerSeries

variable {σ : Type} [Finite σ]

theorem mem_span_X_of_constantCoeff_eq_zero {R : Type} [CommRing R] {f : MvPowerSeries σ R} (h : constantCoeff f = 0) :
    f ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ R)) := by
  classical
  haveI := Fintype.ofFinite σ
  choose k hk using fun (m : σ →₀ ℕ) (h : m ≠ 0) => Finsupp.ne_iff.mp h
  let g : σ → MvPowerSeries σ R := fun i m => if h : m = 0 then 0 else if k m h = i then coeff m f else 0
  have hg : ∀ i m, coeff m (g i) = if h : m = 0 then 0 else if k m h = i then coeff m f else 0 := fun _ _ => rfl
  rw [show f = ∑ i, g i from MvPowerSeries.ext fun m => by
    by_cases h0 : m = 0 <;> simp [hg, h0, h]]
  refine Ideal.sum_mem _ fun i _ => Ideal.mem_of_dvd _ (X_dvd_iff.mpr fun m hm => ?_) (Ideal.subset_span ⟨i, rfl⟩)
  rw [hg]
  split_ifs with h1 h2
  exacts [rfl, absurd hm (h2 ▸ hk m h1), rfl]

theorem constant_coeff_zero_of_mem_span {R : Type} [CommRing R] {f : MvPowerSeries σ R}
    (h : f ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ R))) : constantCoeff f = 0 :=
  (Ideal.span_le (I := RingHom.ker constantCoeff)).mpr (by rintro _ ⟨i, rfl⟩; exact constantCoeff_X i) h

theorem exists_lift_mod_adic {A S T : Type} [CommRing A] [CommRing S] [CommRing T] [Algebra A S] [Algebra.FormallySmooth A S]
    (I : Ideal T) [IsAdicComplete I T] (α : A →+* T) (c : S →+* T) (h : ∀ a, c (algebraMap A S a) - α a ∈ I) :
    ∃ g : S →+* T, g.comp (algebraMap A S) = α ∧ ∀ s, g s - c s ∈ I := by
  letI := α.toAlgebra
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (R := A) (I := I)
    ⟨(Ideal.Quotient.mk I).comp c, fun a => Ideal.Quotient.eq.mpr (h a)⟩
  exact ⟨g, RingHom.ext g.commutes, fun s => Ideal.Quotient.eq.mp (AlgHom.congr_fun hg s)⟩

theorem hom_eq_of_unramified_close {A S T : Type} [CommRing A] [CommRing S] [CommRing T] [Algebra A S] [Algebra.FormallyUnramified A S]
    (I : Ideal T) [IsHausdorff I T] (g g' : S →+* T) (h : g'.comp (algebraMap A S) = g.comp (algebraMap A S))
    (h' : ∀ s, g s - g' s ∈ I) : g = g' := by
  letI := (g.comp (algebraMap A S)).toAlgebra
  exact congrArg AlgHom.toRingHom (Algebra.FormallyUnramified.ext_of_iInf (R := A) I
    (by simpa using (inferInstance : IsHausdorff I T).iInf_pow_smul) (g₁ := ⟨g, fun _ => rfl⟩)
    (g₂ := ⟨g', RingHom.congr_fun h⟩) fun s => Ideal.Quotient.eq.mpr (h' s))

variable {A : Type} [CommRing A] (τ : A →+* MvPowerSeries σ A) (hτ : ∀ a, constantCoeff (τ a) = a)
include hτ

theorem exists_taylor_section_of_smooth (S : Type) [CommRing S] [Algebra A S] [Algebra.FormallySmooth A S] : ∃ g : S →+* MvPowerSeries σ S,
    g.comp (algebraMap A S) = (map (algebraMap A S)).comp τ ∧ ∀ s, constantCoeff (g s) = s := by
  obtain ⟨g, h1, h2⟩ := exists_lift_mod_adic (Ideal.span (Set.range X)) ((map (algebraMap A S)).comp τ) (C : S →+* MvPowerSeries σ S)
    fun a => mem_span_X_of_constantCoeff_eq_zero (by simp [hτ])
  exact ⟨g, h1, fun s => by simpa [sub_eq_zero] using constant_coeff_zero_of_mem_span (h2 s)⟩

theorem exists_power_series_section (B : Type) [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B] [Algebra A B]
    [Algebra.FormallySmooth A (FractionRing B)] (h : ∀ (P : Ideal B) [P.IsPrime],
      IsDiscreteValuationRing (Localization.AtPrime P) → Algebra.FormallyEtale A (Localization.AtPrime P)) :
    ∃ g : B →+* MvPowerSeries σ B, g.comp (algebraMap A B) = (map (algebraMap A B)).comp τ ∧
      ∀ b, constantCoeff (g b) = b := by
  obtain ⟨G, hG1, G2⟩ := exists_taylor_section_of_smooth τ hτ (FractionRing B)
  have inj := IsFractionRing.injective B (FractionRing B)
  have inj' : Function.Injective (map (σ := σ) (algebraMap B (FractionRing B))) := fun f f' e =>
    MvPowerSeries.ext fun m => inj (by simpa using congrArg (coeff m) e)
  have key : ∀ b m, ∃ c, algebraMap B (FractionRing B) c = coeff m (G (algebraMap B _ b)) := fun b m =>
    Submodule.mem_one.mp (mem_one_of_forall_height_one_localization _ fun P _ hP => by
      haveI := h P hP
      obtain ⟨g, g1, g2⟩ := exists_taylor_section_of_smooth τ hτ (Localization.AtPrime P)
      obtain ⟨ι, hι⟩ : ∃ ι : Localization.AtPrime P →+* FractionRing B, ∀ b, ι (algebraMap B _ b) = algebraMap B _ b :=
        ⟨IsLocalization.lift (M := P.primeCompl) fun y => IsUnit.mk0 _
          ((map_ne_zero_iff _ inj).mpr fun e => y.2 (e ▸ P.zero_mem)), IsLocalization.lift_eq _⟩
      have hA : ι.comp (algebraMap A _) = algebraMap A (FractionRing B) := RingHom.ext fun a => by
        rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply A B, hι, ← IsScalarTower.algebraMap_apply]
      have e := hom_eq_of_unramified_close (A := A) (Ideal.span (Set.range X)) (G.comp ι) ((map ι).comp g)
        (by rw [RingHom.comp_assoc, RingHom.comp_assoc, g1, hA, hG1, ← RingHom.comp_assoc, ← map_comp, hA])
        fun s => mem_span_X_of_constantCoeff_eq_zero (by simp [G2, g2])
      obtain ⟨⟨c, t⟩, hc⟩ := IsLocalization.surj P.primeCompl (coeff m (g (algebraMap B _ b)))
      refine ⟨t, t.2, Submodule.mem_one.mpr ⟨c, ?_⟩⟩
      rw [← hι b, ← RingHom.comp_apply, e, RingHom.comp_apply, coeff_map, ← hι c, ← hc, map_mul, hι, Algebra.smul_def,
        mul_comm])
  choose g hg using key
  have hg' : ∀ b, map (algebraMap B (FractionRing B)) (show MvPowerSeries σ B from g b) = G (algebraMap B _ b) :=
    fun b => MvPowerSeries.ext fun m => hg b m
  refine ⟨⟨⟨⟨fun b => g b, inj' ?_⟩, fun _ _ => inj' ?_⟩, inj' ?_, fun _ _ => inj' ?_⟩, RingHom.ext fun a => inj' ?_,
    fun b => inj ((hg b 0).trans (G2 _))⟩
  · exact (hg' _).trans (by simp only [map_one])
  · exact (hg' _).trans (by rw [map_mul, map_mul, map_mul, ← hg', ← hg'])
  · exact (hg' _).trans (by simp only [map_zero])
  · exact (hg' _).trans (by rw [map_add, map_add, map_add, ← hg', ← hg'])
  · refine (hg' _).trans ?_
    rw [← IsScalarTower.algebraMap_apply, ← RingHom.comp_apply, hG1, IsScalarTower.algebraMap_eq A B, map_comp]; rfl

theorem exists_taylor_lift_of_etale_codim_one (B : Type) [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B] [Algebra A B]
    [Algebra.FormallySmooth A (FractionRing B)] (h : ∀ (P : Ideal B) [P.IsPrime],
      IsDiscreteValuationRing (Localization.AtPrime P) → Algebra.FormallyEtale A (Localization.AtPrime P))
    {O : Type} [CommRing O] (x : B →+* O) : ∃ s : B →+* MvPowerSeries σ O,
      s.comp (algebraMap A B) = (map (x.comp (algebraMap A B))).comp τ ∧ ∀ b, constantCoeff (s b) = x b := by
  obtain ⟨g, g1, g2⟩ := exists_power_series_section τ hτ B h
  exact ⟨(map x).comp g, by rw [RingHom.comp_assoc, g1, map_comp, RingHom.comp_assoc], fun b => by simp [g2]⟩

end PureShimura2.AsympMonotone.T
