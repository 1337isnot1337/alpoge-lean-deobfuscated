/- Reading edition
On a locally Noetherian scheme, equality of two ideal sheaves at one stalk extends to a
neighbourhood, using localization and local-to-global ideal containment arguments.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.E.EtaleChartOverlapComparison
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.C.CoordinateDifferentialsAndDerivations
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.D.DerivativeIdealsOfCommutativeAlgebras
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.S.StalkDerivativesAndClosedOrderLoci
import R.AdditionalResults.S.SmoothPullbackOfDerivativeIdealSheaves
import R.AdditionalResults.T.TruncatedTaylorQuotientHom
import R.AdditionalResults.T.TaylorCongruencesAndStableIdeals
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.N.NoetherianComponentsAndSchemeInstances
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

private theorem exists_mul_mem_of_localization_map_le {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (M : Submonoid R) (hM : IsLocalization M S) (A B : Ideal R)
    (hA : Submodule.FG A)
    (hAB : Ideal.map (algebraMap R S) A ≤ Ideal.map (algebraMap R S) B) :
    ∃ u : R, u ∈ M ∧ ∀ a ∈ A, u * a ∈ B := by
  classical
  have := hM
  obtain ⟨G, hG⟩ := hA
  have key : ∀ a : R, ∃ u : R, u ∈ M ∧ (a ∈ A → u * a ∈ B) := by
    intro a
    by_cases ha : a ∈ A
    · have h1 : algebraMap R S a ∈ Ideal.map (algebraMap R S) B :=
        hAB (Ideal.mem_map_of_mem _ ha)
      rw [IsLocalization.mem_map_algebraMap_iff (M := M) (S := S)] at h1
      obtain ⟨⟨b, s⟩, hRewrite32⟩ := h1
      rw [← map_mul] at hRewrite32
      obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (M := M) (S := S)).mp hRewrite32
      refine ⟨(c : R) * (s : R), M.mul_mem c.2 s.2, fun _ => ?_⟩
      have hScaledEq : (c : R) * (s : R) * a = (c : R) * (b : R) := by linear_combination hc
      rw [hScaledEq]
      exact Ideal.mul_mem_left B _ b.2
    · exact ⟨1, M.one_mem, fun hmem => absurd hmem ha⟩
  choose u huMem16 huB using key
  refine ⟨∏ g ∈ G, u g, (Submonoid.prod_mem M fun g _ => huMem16 g), ?_⟩
  intro a ha
  rw [← hG] at ha
  induction ha using Submodule.span_induction with
  | mem z hz =>
      have hzMemG : z ∈ G := Finset.mem_coe.mp hz
      have hzMemA : z ∈ A := by rw [← hG]; exact Submodule.subset_span hz
      rw [← Finset.mul_prod_erase G u hzMemG]
      have hProdRearrange : u z * (∏ g ∈ G.erase z, u g) * z
          = (∏ g ∈ G.erase z, u g) * (u z * z) := by ring
      rw [hProdRearrange]
      exact Ideal.mul_mem_left B _ (huB z hzMemA)
  | zero => rw [mul_zero]; exact B.zero_mem
  | add y z _ _ hy hz => rw [mul_add]; exact B.add_mem hy hz
  | smul c y _ hy =>
      rw [smul_eq_mul, mul_left_comm]
      exact Ideal.mul_mem_left B c hy

private theorem map_le_of_unit_mul_mem {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (w : R) (hw : IsUnit (φ w)) (A B : Ideal R)
    (hAB : ∀ a ∈ A, w * a ∈ B) :
    Ideal.map φ A ≤ Ideal.map φ B := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  obtain ⟨t, ht⟩ := hw.exists_right_inv
  have h1 : φ (w * a) ∈ Ideal.map φ B := Ideal.mem_map_of_mem φ (hAB a ha)
  have h4 : t * φ (w * a) ∈ Ideal.map φ B := Ideal.mul_mem_left _ _ h1
  rw [map_mul, ← mul_assoc, mul_comm t (φ w), ht, one_mul] at h4
  exact Ideal.mem_comap.mpr h4

theorem stalk_ideal_eq_nhds {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I J : X.IdealSheafData) (x : X) (h : stalkIdeal I x = stalkIdeal J x) :
    ∃ W : X.Opens, x ∈ W ∧ ∀ y : X, y ∈ W → stalkIdeal I y = stalkIdeal J y := by
  obtain ⟨U, hxU, hU⟩ := Scheme.exists_affine_open_mem2 x
  have hUAffine : IsAffineOpen U := hU
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let stalkAlgebra : Algebra Γ(X, U) ↑(X.presheaf.stalk x) :=
    (X.presheaf.germ U x hxU).hom.toAlgebra
  have halg : (algebraMap Γ(X, U) ↑(X.presheaf.stalk x)) = (X.presheaf.germ U x hxU).hom := rfl
  have hloc : IsLocalization (hUAffine.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
      ↑(X.presheaf.stalk x) := hUAffine.isLocalization_stalk ⟨x, hxU⟩
  have hMapStalk : Ideal.map (algebraMap Γ(X, U) ↑(X.presheaf.stalk x)) (I.ideal ⟨U, hU⟩)
      = Ideal.map (algebraMap Γ(X, U) ↑(X.presheaf.stalk x)) (J.ideal ⟨U, hU⟩) := by
    have h1 := stalk_ideal_eq_germ_map I x ⟨U, hU⟩ hxU
    have h2 := stalk_ideal_eq_germ_map J x ⟨U, hU⟩ hxU
    rw [h1, h2] at h
    rw [halg]
    exact h
  obtain ⟨u₁, huOneMem, hu₁⟩ := exists_mul_mem_of_localization_map_le _ hloc (I.ideal ⟨U, hU⟩)
    (J.ideal ⟨U, hU⟩) (IsNoetherian.noetherian _) (le_of_eq hMapStalk)
  obtain ⟨unitFactor, huTwoMem, hu₂⟩ := exists_mul_mem_of_localization_map_le _ hloc (J.ideal ⟨U, hU⟩)
    (I.ideal ⟨U, hU⟩) (IsNoetherian.noetherian _) (le_of_eq hMapStalk.symm)
  have hmb : ∀ (z : ↥X) (hz : z ∈ U),
      z ∈ X.basicOpen (u₁ * unitFactor) ↔ IsUnit ((X.presheaf.germ U z hz).hom (u₁ * unitFactor)) := by
    intro z hz
    exact X.mem_basicOpen (u₁ * unitFactor) z hz
  have hGermUnit : IsUnit ((X.presheaf.germ U x hxU).hom (u₁ * unitFactor)) := by
    have hmem : u₁ * unitFactor ∈ (hUAffine.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl :=
      Submonoid.mul_mem _ huOneMem huTwoMem
    have hUnitsLoc := IsLocalization.map_units
      (M := (hUAffine.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl)
      (S := ↑(X.presheaf.stalk x)) ⟨u₁ * unitFactor, hmem⟩
    rw [halg] at hUnitsLoc
    exact hUnitsLoc
  refine ⟨X.basicOpen (u₁ * unitFactor), (hmb x hxU).mpr hGermUnit, ?_⟩
  intro y hy
  have hyU : y ∈ U := X.basicOpen_le (u₁ * unitFactor) hy
  have hGermMulUnit : IsUnit ((X.presheaf.germ U y hyU).hom (u₁ * unitFactor)) := (hmb y hyU).mp hy
  have hv1 : ∀ a ∈ I.ideal ⟨U, hU⟩, u₁ * unitFactor * a ∈ J.ideal ⟨U, hU⟩ := by
    intro a ha
    have he : u₁ * unitFactor * a = unitFactor * (u₁ * a) := by ring
    rw [he]
    exact Ideal.mul_mem_left _ _ (hu₁ a ha)
  have hMulMem : ∀ a ∈ J.ideal ⟨U, hU⟩, u₁ * unitFactor * a ∈ I.ideal ⟨U, hU⟩ := by
    intro a ha
    have he : u₁ * unitFactor * a = u₁ * (unitFactor * a) := by ring
    rw [he]
    exact Ideal.mul_mem_left _ _ (hu₂ a ha)
  rw [stalk_ideal_eq_germ_map I y ⟨U, hU⟩ hyU, stalk_ideal_eq_germ_map J y ⟨U, hU⟩ hyU]
  exact le_antisymm
    (map_le_of_unit_mul_mem (X.presheaf.germ U y hyU).hom (u₁ * unitFactor) hGermMulUnit _ _ hv1)
    (map_le_of_unit_mul_mem (X.presheaf.germ U y hyU).hom (u₁ * unitFactor) hGermMulUnit _ _ hMulMem)

private theorem not_mem_of_mem_primeCompl {R : Type*} [CommRing R] {m : Ideal R} [m.IsPrime]
    {x : R} (hx : x ∈ m.primeCompl) : x ∉ m := hx

private theorem exists_mul_mem_of_local_map_le {R : Type*} [CommRing R] (S : Type*) [CommRing S]
    [Algebra R S] (m : Ideal R) [hmp : m.IsPrime] [IsLocalization m.primeCompl S]
    {A B : Ideal R} (hAB : Ideal.map (algebraMap R S) A ≤ Ideal.map (algebraMap R S) B)
    {a : R} (ha : a ∈ A) : ∃ t : R, t ∉ m ∧ t * a ∈ B := by
  have hmem : algebraMap R S a ∈ Ideal.map (algebraMap R S) B :=
    hAB (Ideal.mem_map_of_mem _ ha)
  obtain ⟨⟨b, s⟩, hbs⟩ := (IsLocalization.mem_map_algebraMap_iff m.primeCompl S).mp hmem
  have hAlgEq : algebraMap R S (a * (s : R)) = algebraMap R S (b : R) := by
    rw [map_mul]
    exact hbs
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists m.primeCompl S).mp hAlgEq
  have hcNotMem : (c : R) ∉ m := not_mem_of_mem_primeCompl c.2
  have hsNotMem : (s : R) ∉ m := not_mem_of_mem_primeCompl s.2
  refine ⟨(c : R) * (s : R), ?_, ?_⟩
  · intro hcs
    rcases hmp.mem_or_mem hcs with h1 | h1
    · exact hcNotMem h1
    · exact hsNotMem h1
  · have hRewrite32 : ((c : R) * (s : R)) * a = (c : R) * (b : R) := by
      rw [← hc]
      ring
    rw [hRewrite32]
    exact Ideal.mul_mem_left _ _ b.2

private theorem le_of_local_mul_mem {R : Type*} [CommRing R] {A B : Ideal R}
    (h : ∀ m : Ideal R, m.IsMaximal → ∀ a ∈ A, ∃ t : R, t ∉ m ∧ t * a ∈ B) : A ≤ B := by
  intro a ha
  by_contra hab
  obtain ⟨C, hCSpec⟩ : ∃ C : Ideal R, ∀ r : R, r ∈ C ↔ r * a ∈ B := by
    refine ⟨{ carrier := {r : R | r * a ∈ B}
              add_mem' := ?_
              zero_mem' := ?_
              smul_mem' := ?_ }, fun r => Iff.rfl⟩
    · intro x y hx hy
      show (x + y) * a ∈ B
      rw [add_mul]
      exact B.add_mem hx hy
    · show (0 : R) * a ∈ B
      rw [zero_mul]
      exact B.zero_mem
    · intro c x hx
      show (c • x) * a ∈ B
      rw [smul_eq_mul, mul_assoc]
      exact Ideal.mul_mem_left _ _ hx
  have hCNeTop : C ≠ ⊤ := by
    intro hCTop
    have h1 : (1 : R) ∈ C := by
      rw [hCTop]
      exact Submodule.mem_top
    have h2 := (hCSpec 1).mp h1
    rw [one_mul] at h2
    exact hab h2
  obtain ⟨m, hm, hCLeM⟩ := Ideal.exists_le_maximal C hCNeTop
  obtain ⟨t, htm, htSpec⟩ := h m hm a ha
  exact htm (hCLeM ((hCSpec t).mpr htSpec))

private theorem ideal_le_of_stalk_le {Y : Scheme.{u}} (A B : Y.IdealSheafData)
    (W : Y.affineOpens) (h : ∀ x : ↥Y, x ∈ W.1 → stalkIdeal A x ≤ stalkIdeal B x) :
    A.ideal W ≤ B.ideal W := by
  refine le_of_local_mul_mem ?_
  intro m hm a ha
  have hmp : m.IsPrime := hm.isPrime
  set y : PrimeSpectrum Γ(Y, W.1) := ⟨m, hmp⟩ with hyDef2
  set x : ↥Y := W.2.fromSpec.base y with hxDef
  have hy : x ∈ W.1 := by
    have hmem : x ∈ Set.range (W.2.fromSpec.base) := ⟨y, rfl⟩
    rw [W.2.range_fromSpec] at hmem
    exact hmem
  let prime_dvd_coeff_of_shifted_aeval_zero : Algebra Γ(Y, W.1) ↑(Y.presheaf.stalk x) :=
    (Y.presheaf.germ W.1 x hy).hom.toAlgebra
  have hloc : IsLocalization m.primeCompl ↑(Y.presheaf.stalk x) :=
    W.2.isLocalization_stalk' y hy
  refine exists_mul_mem_of_local_map_le (↑(Y.presheaf.stalk x)) m ?_ ha
  have halg : (algebraMap Γ(Y, W.1) ↑(Y.presheaf.stalk x))
      = (Y.presheaf.germ W.1 x hy).hom := rfl
  rw [halg, ← stalk_ideal_eq_germ_map A x W hy, ← stalk_ideal_eq_germ_map B x W hy]
  exact h x hy

private theorem ideal_eq_of_stalk_eq {Y : Scheme.{u}} (A B : Y.IdealSheafData)
    (W : Y.affineOpens) (h : ∀ x : ↥Y, x ∈ W.1 → stalkIdeal A x = stalkIdeal B x) :
    A.ideal W = B.ideal W :=
  le_antisymm (ideal_le_of_stalk_le A B W fun x hx => le_of_eq (h x hx))
    (ideal_le_of_stalk_le B A W fun x hx => le_of_eq (h x hx).symm)

theorem restrict_eq_of_stalk_eq {X : Scheme.{u}} (I J : X.IdealSheafData) (U : X.Opens)
    (h : ∀ y : X, y ∈ U → stalkIdeal I y = stalkIdeal J y) :
    restrictIdeal2 I U = restrictIdeal2 J U := by
  have key : ∀ V : U.toScheme.affineOpens,
      (restrictIdeal2 I U).ideal V = (restrictIdeal2 J U).ideal V := by
    intro V
    have hAffineImg : IsAffineOpen (U.ι ''ᵁ V.1) := V.2.image_of_isOpenImmersion U.ι
    have hWU : (U.ι ''ᵁ V.1) ≤ U := by
      intro z hz
      have hz' : z ∈ (fun w => U.ι.base w) '' (↑V.1 : Set U.toScheme) := hz
      obtain ⟨v, -, rfl⟩ := hz'
      exact v.2
    have e : V.1 ≤ U.ι ⁻¹ᵁ (U.ι ''ᵁ V.1) := by
      intro v hvMemV
      have h2 : U.ι.base v ∈ (fun w => U.ι.base w) '' (↑V.1 : Set U.toScheme) := ⟨v, hvMemV, rfl⟩
      exact h2
    have hIJ : I.ideal ⟨U.ι ''ᵁ V.1, hAffineImg⟩ = J.ideal ⟨U.ι ''ᵁ V.1, hAffineImg⟩ := by
      refine ideal_eq_of_stalk_eq I J ⟨U.ι ''ᵁ V.1, hAffineImg⟩ ?_
      intro z hz
      exact h z (hWU hz)
    show (I.comap U.ι).ideal V = (J.comap U.ι).ideal V
    rw [Scheme.IdealSheafData.comap_ideal_eq_map I U.ι ⟨U.ι ''ᵁ V.1, hAffineImg⟩ V e,
      Scheme.IdealSheafData.comap_ideal_eq_map J U.ι ⟨U.ι ''ᵁ V.1, hAffineImg⟩ V e, hIJ]
  have h1 : ∀ V : U.toScheme.affineOpens,
      (restrictIdeal2 I U).ideal V ≤ (restrictIdeal2 J U).ideal V := fun V => le_of_eq (key V)
  have h2 : ∀ V : U.toScheme.affineOpens,
      (restrictIdeal2 J U).ideal V ≤ (restrictIdeal2 I U).ideal V := fun V => le_of_eq (key V).symm
  exact le_antisymm h1 h2

theorem exists_nhds_restrict_eq_of_stalk_eq {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I J : X.IdealSheafData) (x : X) (h : stalkIdeal I x = stalkIdeal J x) :
    ∃ W : X.Opens, x ∈ W ∧ (∀ y : X, y ∈ W → stalkIdeal I y = stalkIdeal J y) ∧
      restrictIdeal2 I W = restrictIdeal2 J W := by
  obtain ⟨W, hxW, hW⟩ := stalk_ideal_eq_nhds I J x h
  exact ⟨W, hxW, hW, restrict_eq_of_stalk_eq I J W hW⟩

end SchemeGeometry
