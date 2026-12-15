/- Reading edition
Proves every ad-semisimple element of a complex semisimple Lie algebra is moved into a
given Cartan subalgebra by finitely many exponentials of ad-nilpotent elements, using
regular elements, openness of conjugates and charpoly coefficients.
-/

import Mathlib
import P.PureShimura.L.LieTheoreticInputStatements
set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryPolynomial2
open LieAlgebra LieSubalgebra

theorem semisimple_apply_eq_zero_of_pow_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V] (f : Module.End ℂ V)
    (hf : f.IsSemisimple) (n : ℕ) (y : V) (hy : (f ^ n) y = 0) : f y = 0 := by
  have hp' : ∀ v ∈ LinearMap.ker (f ^ n), f v ∈ LinearMap.ker (f ^ n) := by
    intro v hWitness
    simp only [LinearMap.mem_ker] at hWitness ⊢
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, hWitness, map_zero]
  have hp : LinearMap.ker (f ^ n) ∈ f.invtSubmodule := by
    rw [Module.End.mem_invtSubmodule]; exact fun v hWitness => hp' v hWitness
  have key : ∀ (m : ℕ) (v : LinearMap.ker (f ^ n)), (((f.restrict hp') ^ m) v : V) = (f ^ m) v := by
    intro m
    induction m with
    | zero => intro v; simp
    | succ m ih =>
      intro v
      rw [pow_succ', Module.End.mul_apply, LinearMap.restrict_coe_apply, ih, ← Module.End.mul_apply,
        ← pow_succ']
  have h0 : f.restrict hp' = 0 := by
    apply Module.End.eq_zero_of_isNilpotent_isSemisimple _ (hf.restrict hp)
    refine ⟨n, ?_⟩
    ext v
    rw [key]
    simp
  have := congrArg (fun g : Module.End ℂ (LinearMap.ker (f ^ n)) => ((g ⟨y, hy⟩ : LinearMap.ker (f ^ n)) : V)) h0
  simpa [LinearMap.restrict_coe_apply] using this

theorem exists_cartan_containing_semisimple {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
    (x : 𝔤) (hx : (LieAlgebra.ad ℂ 𝔤 x).IsSemisimple) :
    ∃ K : LieSubalgebra ℂ 𝔤, K.IsCartanSubalgebra ∧ x ∈ K := by
  have hC : ∀ y ∈ engel ℂ x, ⁅x, y⁆ = 0 := fun y hy => by
    obtain ⟨n, hn⟩ := (mem_engel_iff ℂ x y).mp hy
    simpa using semisimple_apply_eq_zero_of_pow_eq_zero _ hx n y hn
  obtain ⟨c, hc⟩ := LieAlgebra.exists_isCartanSubalgebra_engel ℂ (engel ℂ x)
  have hxK : x ∈ (engel ℂ c).map (engel ℂ x).incl := by
    rw [mem_map]
    refine ⟨⟨x, self_mem_engel ℂ x⟩, (mem_engel_iff ℂ c _).mpr ⟨1, ?_⟩, rfl⟩
    apply Subtype.ext
    have h1 : ⁅x, (c : 𝔤)⁆ = 0 := hC c c.2
    simp only [pow_one, LieAlgebra.ad_apply, LieSubalgebra.coe_bracket, ZeroMemClass.coe_zero]
    rw [← lie_skew, h1, neg_zero]
  refine ⟨(engel ℂ c).map (engel ℂ x).incl, ⟨?_, ?_⟩, hxK⟩
  · have e := LieSubalgebra.equivMapOfInjective (engel ℂ x).incl (engel ℂ c)
      (fun a b h => Subtype.ext h)
    exact e.nilpotent_iff_equiv_nilpotent.mp hc.nilpotent
  · apply le_antisymm _ (LieSubalgebra.le_normalizer _)
    intro n hn
    rw [mem_normalizer_iff] at hn
    have h1 := hn x hxK
    rw [mem_map] at h1
    obtain ⟨z, -, hz⟩ := h1
    have hNMemEngel : n ∈ engel ℂ x := by
      rw [mem_engel_iff]
      refine ⟨2, ?_⟩
      have h2 : ⁅x, ⁅n, x⁆⁆ = 0 := by rw [← hz]; exact hC z z.2
      rw [pow_two, Module.End.mul_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply, ← lie_skew x n, lie_neg, h2, neg_zero]
    have hnN : (⟨n, hNMemEngel⟩ : engel ℂ x) ∈ (engel ℂ c).normalizer := by
      rw [mem_normalizer_iff]
      intro y hy
      have h3 := hn y (by rw [mem_map]; exact ⟨y, hy, rfl⟩)
      rw [mem_map] at h3
      obtain ⟨w, hw, hw'⟩ := h3
      have : w = ⁅(⟨n, hNMemEngel⟩ : engel ℂ x), y⁆ := Subtype.ext hw'
      rw [← this]; exact hw
    rw [hc.self_normalizing] at hnN
    rw [mem_map]
    exact ⟨_, hnN, rfl⟩


section Aut
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

def expAd2 (e : 𝔤) : Module.End ℂ 𝔤 :=
  ∑ j ∈ Finset.range (Module.finrank ℂ 𝔤), (j.factorial : ℂ)⁻¹ • LieAlgebra.ad ℂ 𝔤 e ^ j

theorem pow_finrank_eq_zero_of_isNilpotent2 (f : Module.End ℂ 𝔤) (hf : IsNilpotent f) :
    f ^ Module.finrank ℂ 𝔤 = 0 := by
  obtain ⟨m, hm⟩ := hf
  have h := Module.End.ker_pow_le_ker_pow_finrank f m
  rw [hm, LinearMap.ker_zero, top_le_iff, LinearMap.ker_eq_top] at h
  exact h

local instance moduleRatOfComplex : Module ℚ 𝔤 := Module.compHom 𝔤 (algebraMap ℚ ℂ)

def expAdEquiv (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤 :=
  LieDerivation.exp (LieDerivation.ad ℂ 𝔤 e)
    (by rw [LieDerivation.coe_ad_apply_eq_ad_apply]; exact he)

theorem expAdEquiv_apply (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) (y : 𝔤) :
    expAdEquiv e he y = expAd2 e y := by
  unfold expAdEquiv
  rw [LieDerivation.exp_map_apply, LieDerivation.coe_ad_apply_eq_ad_apply,
    IsNilpotent.exp_eq_sum (pow_finrank_eq_zero_of_isNilpotent2 _ he), expAd2, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply]
  show (algebraMap ℚ ℂ ((j.factorial : ℚ)⁻¹)) • ((LieAlgebra.ad ℂ 𝔤 e ^ j) y) =
    ((j.factorial : ℂ)⁻¹) • ((LieAlgebra.ad ℂ 𝔤 e ^ j) y)
  simp

def expAdWordEquiv : (w : List 𝔤) → (∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) → 𝔤 ≃ₗ⁅ℂ⁆ 𝔤
  | [], _ => LieEquiv.refl
  | e :: w, h => (expAdWordEquiv w fun a ha => h a (List.mem_cons_of_mem e ha)).trans
      (expAdEquiv e (h e List.mem_cons_self))

theorem expAdWordEquiv_apply (w : List 𝔤) (h : ∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) (y : 𝔤) :
    expAdWordEquiv w h y = (w.map expAd2).prod y := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    simp only [expAdWordEquiv, LieEquiv.trans_apply, List.map_cons, List.prod_cons, Module.End.mul_apply]
    rw [expAdEquiv_apply, ih]

omit [FiniteDimensional ℂ 𝔤] in
theorem lieEquiv_map_mem_engel (σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) (y z : 𝔤) (hz : z ∈ LieSubalgebra.engel ℂ y) :
    σ z ∈ LieSubalgebra.engel ℂ (σ y) := by
  rw [LieSubalgebra.mem_engel_iff] at hz ⊢
  obtain ⟨n, hn⟩ := hz
  refine ⟨n, ?_⟩
  have key : ∀ m (v : 𝔤), (LieAlgebra.ad ℂ 𝔤 (σ y) ^ m) (σ v) = σ ((LieAlgebra.ad ℂ 𝔤 y ^ m) v) := by
    intro m
    induction m with
    | zero => intro v; simp
    | succ m ih =>
      intro v
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply,
        LieAlgebra.ad_apply, LieEquiv.map_lie]
  rw [key, hn, map_zero]

theorem expAdEquiv_symm_apply (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e))
    (hNonzero : IsNilpotent (LieAlgebra.ad ℂ 𝔤 (-e))) (x : 𝔤) :
    (expAdEquiv e he).symm x = expAdEquiv (-e) hNonzero x := by
  show IsNilpotent.exp (-(LieDerivation.ad ℂ 𝔤 e).toLinearMap) x =
    IsNilpotent.exp (LieDerivation.ad ℂ 𝔤 (-e)).toLinearMap x
  rw [map_neg]; rfl

end Aut

def RegularConjugatesIntoCartan : Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
  [LieAlgebra.IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) [H.IsCartanSubalgebra] (y : 𝔤),
  (LieSubalgebra.engel ℂ y).IsCartanSubalgebra →
  ∃ w : List 𝔤, (∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) ∧ (w.map expAd2).prod y ∈ H

def CartanIsEngelOfElement : Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
  [LieAlgebra.IsKilling ℂ 𝔤] (K : LieSubalgebra ℂ 𝔤) [K.IsCartanSubalgebra],
  ∃ y ∈ K, LieSubalgebra.engel ℂ y = K

theorem cartan_bracket_eq_zero2 {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
    [LieAlgebra.IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) [H.IsCartanSubalgebra] :
    ∀ a ∈ H, ∀ b ∈ H, ⁅a, b⁆ = 0 := fun a ha b hb =>
  congrArg Subtype.val (trivial_lie_zero H H ⟨a, ha⟩ ⟨b, hb⟩)

theorem semisimple_conjugate_of_regular_case (hc : RegularConjugatesIntoCartan) (hg : CartanIsEngelOfElement) : CartanConjugacy := by
  intro 𝔤 _ _ _ _ H _ x hx
  obtain ⟨K, hK, hxK⟩ := exists_cartan_containing_semisimple x hx
  haveI := hK
  obtain ⟨y, hYMem, hEngelEqK⟩ := hg 𝔤 K
  obtain ⟨w, hw, hwy⟩ := hc 𝔤 H y (hEngelEqK ▸ hK)
  set σ := expAdWordEquiv w hw
  have hSigmaYMemH : σ y ∈ H := by rw [expAdWordEquiv_apply]; exact hwy
  have hHK : ∀ h ∈ H, σ.symm h ∈ K := by
    intro h hh
    have h1 : h ∈ LieSubalgebra.engel ℂ (σ y) := by
      rw [LieSubalgebra.mem_engel_iff]
      exact ⟨1, by rw [pow_one, LieAlgebra.ad_apply]; exact cartan_bracket_eq_zero2 H _ hSigmaYMemH _ hh⟩
    have h2 := lieEquiv_map_mem_engel σ.symm (σ y) h h1
    rw [LieEquiv.symm_apply_apply, hEngelEqK] at h2
    exact h2
  have hSigmaMapsKToH : ∀ k ∈ K, σ k ∈ H := by
    intro k hk
    rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := H), LieSubalgebra.mem_normalizer_iff]
    intro h hh
    have h3 : ⁅k, σ.symm h⁆ = 0 := cartan_bracket_eq_zero2 K _ hk _ (hHK h hh)
    have h4 : ⁅σ k, h⁆ = σ ⁅k, σ.symm h⁆ := by rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply]
    rw [h4, h3, map_zero]
    exact H.zero_mem
  refine ⟨w, hw, ?_⟩
  change (w.map expAd2).prod x ∈ H
  rw [← expAdWordEquiv_apply w hw]
  exact hSigmaMapsKToH x hxK

theorem cartan_is_engel_of_element : CartanIsEngelOfElement := by
  intro 𝔤 _ _ _ _ K _
  classical
  have hex : ∃ hyPos : K, ∀ χ : {χ : LieModule.Weight ℂ K 𝔤 // χ.IsNonZero}, (χ.1 : K → ℂ) hyPos ≠ 0 := by
    obtain ⟨hyPos, hy0⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
      (fun χ : {χ : LieModule.Weight ℂ K 𝔤 // χ.IsNonZero} => (χ.1.toLinear : Module.Dual ℂ K))
      (fun χ => by
        by_contra hc
        push Not at hc
        exact χ.2 (by ext x; exact hc x))
    exact ⟨hyPos, fun χ => hy0 χ⟩
  obtain ⟨hyPos, hy0⟩ := hex
  refine ⟨(hyPos : 𝔤), hyPos.2, ?_⟩
  apply le_antisymm
  · intro z hz
    obtain ⟨n, hn⟩ := (LieSubalgebra.mem_engel_iff ℂ (hyPos : 𝔤) z).mp hz
    have hT : LieModule.toEnd ℂ K 𝔤 hyPos = LieAlgebra.ad ℂ 𝔤 (hyPos : 𝔤) := by
      ext v; simp
    have hZMemZeroWeight : z ∈ LieModule.genWeightSpaceOf 𝔤 (0 : ℂ) hyPos := by
      rw [LieModule.mem_genWeightSpaceOf]
      exact ⟨n, by simpa [hT] using hn⟩
    have htop : z ∈ ⨆ χ : K → ℂ, LieModule.genWeightSpace 𝔤 χ := by
      rw [LieModule.iSup_genWeightSpace_eq_top]; exact LieSubmodule.mem_top z
    rw [iSup_split_single _ (0 : K → ℂ)] at htop
    have hB : (⨆ (χ : K → ℂ) (_ : χ ≠ 0), LieModule.genWeightSpace 𝔤 χ) ≤
        ⨆ (μ : ℂ) (_ : μ ≠ 0), LieModule.genWeightSpaceOf 𝔤 μ hyPos := by
      refine iSup₂_le fun χ hχ => ?_
      by_cases hb : LieModule.genWeightSpace 𝔤 χ = ⊥
      · rw [hb]; exact bot_le
      · have hNonzero : χ hyPos ≠ 0 := hy0 ⟨⟨χ, hb⟩, fun h => hχ h⟩
        exact (LieModule.genWeightSpace_le_genWeightSpaceOf 𝔤 hyPos χ).trans
          (le_iSup₂_of_le (χ hyPos) hNonzero le_rfl)
    obtain ⟨a, ha, b, hb, hab⟩ := (LieSubmodule.mem_sup _ _ z).mp htop
    have ha0 : a ∈ LieModule.genWeightSpaceOf 𝔤 (0 : ℂ) hyPos := by
      have := LieModule.genWeightSpace_le_genWeightSpaceOf 𝔤 hyPos (0 : K → ℂ) ha
      simpa using this
    have hBMemZeroWeight : b ∈ LieModule.genWeightSpaceOf 𝔤 (0 : ℂ) hyPos := by
      have : b = z - a := by rw [← hab]; abel
      rw [this]; exact sub_mem hZMemZeroWeight ha0
    have hdis := (LieModule.iSupIndep_genWeightSpaceOf ℂ K 𝔤 hyPos) (0 : ℂ)
    have hb' : b = 0 := by
      have := hdis.le_bot ((LieSubmodule.mem_inf _ _ b).mpr ⟨hBMemZeroWeight, hB hb⟩)
      simpa using this
    have hza : z = a := by rw [← hab, hb', add_zero]
    rw [hza]
    have h0 := LieAlgebra.rootSpace_zero_eq ℂ 𝔤 K
    have : a ∈ LieAlgebra.rootSpace K (0 : K → ℂ) := ha
    rw [h0] at this
    exact this
  · intro h hh
    rw [LieSubalgebra.mem_engel_iff]
    exact ⟨1, by rw [pow_one, LieAlgebra.ad_apply]; exact cartan_bracket_eq_zero2 K _ hyPos.2 _ hh⟩

theorem semisimple_conjugate_of_regular (hc : RegularConjugatesIntoCartan) : CartanConjugacy := semisimple_conjugate_of_regular_case hc cartan_is_engel_of_element

section Analytic
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

def coordEquiv : 𝔤 ≃ₗ[ℂ] (Fin (Module.finrank ℂ 𝔤) → ℂ) := (Module.finBasis ℂ 𝔤).equivFun

def endToCLM (A : Module.End ℂ 𝔤) :
    (Fin (Module.finrank ℂ 𝔤) → ℂ) →L[ℂ] (Fin (Module.finrank ℂ 𝔤) → ℂ) :=
  LinearMap.toContinuousLinearMap
    ((coordEquiv.toLinearMap ∘ₗ A) ∘ₗ (coordEquiv (𝔤 := 𝔤)).symm.toLinearMap)

theorem endToCLM_apply (A : Module.End ℂ 𝔤) (v : Fin (Module.finrank ℂ 𝔤) → ℂ) :
    endToCLM A v = coordEquiv (A (coordEquiv.symm v)) := rfl

theorem endToCLM_mul (A B : Module.End ℂ 𝔤) : endToCLM (A * B) = endToCLM A * endToCLM B := by
  ext1 v; simp [endToCLM_apply]

theorem endToCLM_one : endToCLM (1 : Module.End ℂ 𝔤) = 1 := by
  ext1 v; simp [endToCLM_apply]

theorem endToCLM_list_prod (l : List (Module.End ℂ 𝔤)) : endToCLM l.prod = (l.map endToCLM).prod := by
  induction l with
  | nil => simp [endToCLM_one]
  | cons a l ih => simp [endToCLM_mul, ih]

theorem endToCLM_sum_smul (s : Finset ℕ) (c : ℕ → ℂ) (A : ℕ → Module.End ℂ 𝔤) :
    endToCLM (∑ j ∈ s, c j • A j) = ∑ j ∈ s, c j • endToCLM (A j) := by
  ext1 v; simp [endToCLM_apply, map_sum, map_smul]

end Analytic

theorem hasStrictDerivAt_truncated_exp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] (N : ℕ) (hN : 2 ≤ N)
    (A : ℕ → W) :
    HasStrictDerivAt (fun c : ℂ => ∑ j ∈ Finset.range N, (c ^ j * (j.factorial : ℂ)⁻¹) • A j)
      (A 1) 0 := by
  have h := HasStrictDerivAt.sum (u := Finset.range N) (x := (0 : ℂ))
    (A := fun j c => (c ^ j * (j.factorial : ℂ)⁻¹) • A j)
    (fun j _ => ((hasStrictDerivAt_pow j (0 : ℂ)).mul_const ((j.factorial : ℂ)⁻¹)).smul_const (A j))
  have hf : (∑ i ∈ Finset.range N, fun c : ℂ => (c ^ i * (i.factorial : ℂ)⁻¹) • A i) =
      fun c : ℂ => ∑ j ∈ Finset.range N, (c ^ j * (j.factorial : ℂ)⁻¹) • A j := by
    funext c; simp [Finset.sum_apply]
  rw [hf] at h
  refine h.congr_deriv ?_
  rw [Finset.sum_eq_single 1]
  · simp
  · intro j _ hj
    rcases j with _ | _ | j
    · simp
    · exact absurd rfl hj
    · simp
  · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1

theorem hasStrictFDerivAt_list_prod_at_one {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℂ 𝔸] {ι : Type*} (l : List ι) (f : ι → P → 𝔸) (f' : ι → P →L[ℂ] 𝔸) (x : P)
    (h1 : ∀ i, f i x = 1) (hd : ∀ i, HasStrictFDerivAt (f i) (f' i) x) :
    HasStrictFDerivAt (fun p => (l.map fun i => f i p).prod) (l.map f').sum x := by
  induction l with
  | nil => simpa using hasStrictFDerivAt_const (1 : 𝔸) x
  | cons i l ih =>
    have hg : (l.map fun i => f i x).prod = 1 := by
      rw [List.prod_eq_one]; intro a ha; obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha; exact h1 j
    have h := (hd i).mul' ih
    rw [h1 i, hg, one_smul] at h
    have hf : (fun p => ((i :: l).map fun i => f i p).prod) =
        (f i * fun p => (l.map fun i => f i p).prod) := by
      funext p; simp
    rw [hf]
    refine h.congr_fderiv ?_
    rw [List.map_cons, List.sum_cons, add_comm]
    congr 1
    ext1 v; simp

section Regularity
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

theorem expAd_smul_eq_sum (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) (c : ℂ) :
    expAd2 (c • e) = ∑ j ∈ Finset.range (Module.finrank ℂ 𝔤 + 1 + 1),
      (c ^ j * (j.factorial : ℂ)⁻¹) • LieAlgebra.ad ℂ 𝔤 e ^ j := by
  unfold expAd2
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have h0 := pow_finrank_eq_zero_of_isNilpotent2 _ he
  have h1 : LieAlgebra.ad ℂ 𝔤 e ^ (Module.finrank ℂ 𝔤 + 1) = 0 := by rw [pow_succ, h0, zero_mul]
  rw [h0, h1, smul_zero, smul_zero, add_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_pow, smul_smul, mul_comm]

omit [FiniteDimensional ℂ 𝔤] in
theorem isNilpotent_ad_smul2 (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) (c : ℂ) :
    IsNilpotent (LieAlgebra.ad ℂ 𝔤 (c • e)) := by
  obtain ⟨k, hk⟩ := he
  exact ⟨k, by rw [map_smul, smul_pow, hk, smul_zero]⟩

theorem coordEquiv_apply_end (A : Module.End ℂ 𝔤) (z : 𝔤) : coordEquiv (A z) = endToCLM A (coordEquiv z) := by
  rw [endToCLM_apply, LinearEquiv.symm_apply_apply]

set_option maxHeartbeats 1000000 in
theorem cartan_conjugates_mem_nhds [LieAlgebra.IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) [H.IsCartanSubalgebra]
    (h0 : 𝔤) (hMemH4 : h0 ∈ H) (hreg : LieSubalgebra.engel ℂ h0 = H) :
    coordEquiv '' {v : 𝔤 | ∃ w : List 𝔤, (∀ a ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 a)) ∧
      ∃ z ∈ H, v = (w.map expAd2).prod z} ∈ nhds (coordEquiv h0) := by
  classical
  let ι := {χ : LieModule.Weight ℂ H 𝔤 // χ.IsNonZero}
  let _ : Fintype ι := Fintype.ofFinite ι
  have hex : ∀ i : ι, ∃ x ∈ LieAlgebra.rootSpace H (i.1 : H → ℂ), x ≠ 0 :=
    fun i => i.1.exists_ne_zero
  choose e hBasisMem heNeZero using hex
  have hχ : ∀ i : ι, (i.1 : H → ℂ) ≠ 0 := fun i h => i.2 h
  have hnil : ∀ i, IsNilpotent (LieAlgebra.ad ℂ 𝔤 (e i)) := fun i =>
    LieAlgebra.isNilpotent_ad_of_mem_rootSpace (H := H) (hχ i) (hBasisMem i)
  have hBracketEH : ∀ i : ι, ⁅e i, h0⁆ = -((i.1 : H → ℂ) ⟨h0, hMemH4⟩) • e i := fun i => by
    have h := LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace (hBasisMem i) ⟨h0, hMemH4⟩
    change ⁅h0, e i⁆ = _ at h
    rw [← lie_skew, h, neg_smul]
  have hRootEvalNeZero : ∀ i : ι, (i.1 : H → ℂ) ⟨h0, hMemH4⟩ ≠ 0 := by
    intro i hi
    have h1 : e i ∈ LieSubalgebra.engel ℂ h0 := by
      rw [LieSubalgebra.mem_engel_iff]
      refine ⟨1, ?_⟩
      rw [pow_one, LieAlgebra.ad_apply, ← lie_skew, hBracketEH i, hi, neg_zero, zero_smul, neg_zero]
    rw [hreg] at h1
    have h2 : e i ∈ LieAlgebra.rootSpace H (0 : H → ℂ) := by
      rw [LieAlgebra.rootSpace_zero_eq ℂ 𝔤 H]; exact h1
    have hd : Disjoint (LieModule.genWeightSpace 𝔤 (i.1 : H → ℂ))
        (LieModule.genWeightSpace 𝔤 (0 : H → ℂ)) :=
      (LieModule.iSupIndep_genWeightSpace ℂ H 𝔤).pairwiseDisjoint (hχ i)
    have := hd.le_bot ((LieSubmodule.mem_inf _ _ _).mpr ⟨hBasisMem i, h2⟩)
    exact heNeZero i (by simpa using this)
  let n := Module.finrank ℂ 𝔤
  let l := (Finset.univ : Finset ι).toList
  let b := Module.finBasis ℂ H
  let m := Module.finrank ℂ H
  obtain ⟨charFun2, hCharFunEq⟩ : ∃ charFun2 : ι → ℂ → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)), charFun2 = fun i c =>
      ∑ j ∈ Finset.range (n + 1 + 1), (c ^ j * (j.factorial : ℂ)⁻¹) •
        endToCLM (LieAlgebra.ad ℂ 𝔤 (e i) ^ j) := ⟨_, rfl⟩
  have hfexp : ∀ i c, charFun2 i c = endToCLM (expAd2 (c • e i)) := fun i c => by
    rw [hCharFunEq, expAd_smul_eq_sum (e i) (hnil i) c, endToCLM_sum_smul]
  have hEvalZero11 : ∀ i, charFun2 i 0 = 1 := fun i => by
    rw [hCharFunEq]
    dsimp only
    rw [Finset.sum_eq_single 0]
    · simp [endToCLM_one]
    · intro j _ hj; simp [zero_pow hj]
    · intro h; simp at h
  let coordMap : (Fin m → ℂ) →L[ℂ] (Fin n → ℂ) := LinearMap.toContinuousLinearMap
    (coordEquiv.toLinearMap ∘ₗ H.toSubmodule.subtype ∘ₗ b.equivFun.symm.toLinearMap)
  let F : (ι → ℂ) × (Fin m → ℂ) → (Fin n → ℂ) := fun p =>
    (l.map fun i => charFun2 i (p.1 i)).prod (coordEquiv (h0 + ((b.equivFun.symm p.2 : H) : 𝔤)))
  have hFMemImage : ∀ p, F p ∈ coordEquiv '' {v : 𝔤 | ∃ w : List 𝔤, (∀ a ∈ w,
      IsNilpotent (LieAlgebra.ad ℂ 𝔤 a)) ∧ ∃ z ∈ H, v = (w.map expAd2).prod z} := by
    intro p
    refine ⟨((l.map fun i => p.1 i • e i).map expAd2).prod (h0 + ((b.equivFun.symm p.2 : H) : 𝔤)),
      ⟨l.map fun i => p.1 i • e i, ?_, _, H.add_mem hMemH4 (b.equivFun.symm p.2).2, rfl⟩, ?_⟩
    · intro a ha
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
      exact isNilpotent_ad_smul2 _ (hnil i) _
    · rw [coordEquiv_apply_end, endToCLM_list_prod, List.map_map, List.map_map]
      simp only [F, hfexp, Function.comp_def]
  obtain ⟨f', hf'⟩ : ∃ f' : ι → ((ι → ℂ) × (Fin m → ℂ)) →L[ℂ] ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)),
      f' = fun i =>
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (endToCLM (LieAlgebra.ad ℂ 𝔤 (e i) ^ 1))).comp
        ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ (ι → ℂ) (Fin m → ℂ))) :=
    ⟨_, rfl⟩
  have hFactorStrictDeriv : ∀ i, HasStrictFDerivAt (fun p : (ι → ℂ) × (Fin m → ℂ) => charFun2 i (p.1 i)) (f' i) 0 := by
    intro i
    have hg := hasStrictDerivAt_truncated_exp (W := (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (n + 1 + 1) (by omega)
      (fun j => endToCLM (LieAlgebra.ad ℂ 𝔤 (e i) ^ j))
    have hf : HasStrictFDerivAt (fun p : (ι → ℂ) × (Fin m → ℂ) => p.1 i)
        ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ (ι → ℂ) (Fin m → ℂ))) 0 :=
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ (ι → ℂ) (Fin m → ℂ))).hasStrictFDerivAt
    rw [hCharFunEq, hf']
    exact HasStrictFDerivAt.comp (0 : (ι → ℂ) × (Fin m → ℂ)) (hasStrictDerivAt_iff_hasStrictFDerivAt.mp hg) hf
  have hProdStrictDeriv : HasStrictFDerivAt (fun p : (ι → ℂ) × (Fin m → ℂ) => (l.map fun i => charFun2 i (p.1 i)).prod)
      (l.map f').sum 0 :=
    hasStrictFDerivAt_list_prod_at_one l (fun i p => charFun2 i (p.1 i)) f' (0 : (ι → ℂ) × (Fin m → ℂ)) (fun i => hEvalZero11 i) hFactorStrictDeriv
  have hu : HasStrictFDerivAt (fun p : (ι → ℂ) × (Fin m → ℂ) =>
      coordEquiv (h0 + ((b.equivFun.symm p.2 : H) : 𝔤)))
      (coordMap.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ))) 0 := by
    have : (fun p : (ι → ℂ) × (Fin m → ℂ) => coordEquiv (h0 + ((b.equivFun.symm p.2 : H) : 𝔤))) =
        fun p => coordEquiv h0 + (coordMap.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ))) p := by
      funext p; rw [map_add]; rfl
    rw [this]
    exact ((coordMap.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ))).hasStrictFDerivAt).const_add _
  have hF := hProdStrictDeriv.clm_apply hu
  have hc0 : ∀ i, charFun2 i ((0 : (ι → ℂ) × (Fin m → ℂ)).1 i) = 1 := fun i => hEvalZero11 i
  let G' : ((ι → ℂ) × (Fin m → ℂ)) →L[ℂ] (Fin n → ℂ) :=
    coordMap.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ)) +
      (∑ k, (ContinuousLinearMap.proj k).smulRight (coordEquiv ⁅e k, h0⁆)).comp
        (ContinuousLinearMap.fst ℂ (ι → ℂ) (Fin m → ℂ))
  have hGExpand : ∀ t s, G' (t, s) = coordMap s + ∑ k, t k • coordEquiv ⁅e k, h0⁆ := fun t s => by
    simp [G']
  have heq : ((fun p : (ι → ℂ) × (Fin m → ℂ) => (l.map fun i => charFun2 i (p.1 i)).prod) 0).comp
      (coordMap.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ))) +
      ((l.map f').sum).flip (coordEquiv (h0 + ((b.equivFun.symm (0 : (ι → ℂ) × (Fin m → ℂ)).2 : H) : 𝔤)))
      = G' := by
    refine ContinuousLinearMap.ext fun p => ?_
    obtain ⟨t, s⟩ := p
    rw [hGExpand]
    simp only [hc0, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, l, Finset.sum_map_toList, hf']
    simp
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [endToCLM_apply, LinearEquiv.symm_apply_apply, LieAlgebra.ad_apply]
  have hGStrictDeriv := hF.congr_fderiv heq
  have hH : ∀ z ∈ H, coordEquiv z ∈ LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ)) := fun z hz =>
    ⟨(0, b.equivFun ⟨z, hz⟩), by
      change G' (0, b.equivFun ⟨z, hz⟩) = coordEquiv z
      rw [hGExpand]; simp [coordMap]⟩
  have hE : ∀ i, coordEquiv (e i) ∈ LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ)) := fun i => by
    refine ⟨(Pi.single i (-((i.1 : H → ℂ) ⟨h0, hMemH4⟩))⁻¹, 0), ?_⟩
    change G' (Pi.single i (-((i.1 : H → ℂ) ⟨h0, hMemH4⟩))⁻¹, 0) = coordEquiv (e i)
    rw [hGExpand]
    simp only [map_zero, zero_add]
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, hBracketEH i, map_smul, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr (hRootEvalNeZero i)),
        one_smul]
    · intro k _ hk; rw [Pi.single_eq_of_ne hk, zero_smul]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hsurj : LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨g, rfl⟩ := coordEquiv.surjective v
    let rangePreimage : Submodule ℂ 𝔤 := (LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ))).comap (coordEquiv : 𝔤 ≃ₗ[ℂ] _).toLinearMap
    suffices g ∈ rangePreimage from this
    have hle : ∀ χ : LieModule.Weight ℂ H 𝔤, (LieModule.genWeightSpace 𝔤 χ : Submodule ℂ 𝔤) ≤ rangePreimage := by
      intro χ x hx
      by_cases hz : χ.IsZero
      · have hChiZero : (χ : H → ℂ) = 0 := hz
        have hx' : x ∈ LieAlgebra.rootSpace H (0 : H → ℂ) := by rw [← hChiZero]; exact hx
        rw [LieAlgebra.rootSpace_zero_eq ℂ 𝔤 H] at hx'
        exact hH x hx'
      · let i : ι := ⟨χ, hz⟩
        have hfr := LieAlgebra.IsKilling.finrank_rootSpace_eq_one χ hz
        obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨e i, hBasisMem i⟩ : LieAlgebra.rootSpace H χ)
          (fun h => heNeZero i (congrArg Subtype.val h))).mp hfr ⟨x, hx⟩
        have hxc : x = c • e i := (congrArg Subtype.val hc).symm
        show coordEquiv x ∈ LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ))
        rw [hxc, map_smul]
        exact Submodule.smul_mem _ c (hE i)
    have htop : (⨆ χ : LieModule.Weight ℂ H 𝔤, (LieModule.genWeightSpace 𝔤 χ : Submodule ℂ 𝔤)) = ⊤ :=
      LieSubmodule.iSup_toSubmodule_eq_top.mpr (LieModule.iSup_genWeightSpace_eq_top' ℂ H 𝔤)
    have : (⊤ : Submodule ℂ 𝔤) ≤ rangePreimage := htop ▸ iSup_le hle
    exact this Submodule.mem_top
  have hMapNhdsEq := hGStrictDeriv.map_nhds_eq_of_surj hsurj
  have hmem := Filter.image_mem_map (m := fun p : (ι → ℂ) × (Fin m → ℂ) =>
    (l.map fun i => charFun2 i (p.1 i)).prod (coordEquiv (h0 + ((b.equivFun.symm p.2 : H) : 𝔤))))
    (Filter.univ_mem (f := nhds (0 : (ι → ℂ) × (Fin m → ℂ))))
  rw [hMapNhdsEq] at hmem
  have hProdAtZero : (l.map fun i => charFun2 i ((0 : (ι → ℂ) × (Fin m → ℂ)).1 i)).prod
      (coordEquiv (h0 + ((b.equivFun.symm (0 : (ι → ℂ) × (Fin m → ℂ)).2 : H) : 𝔤))) = coordEquiv h0 := by
    simp [hEvalZero11]
  rw [hProdAtZero] at hmem
  refine Filter.mem_of_superset hmem ?_
  rintro _ ⟨p, -, rfl⟩
  exact hFMemImage p
end Regularity

section Core
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

theorem expAdWordEquiv_append (w₁ w₂ : List 𝔤) (h : ∀ e ∈ w₁ ++ w₂, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e))
    (x : 𝔤) : expAdWordEquiv (w₁ ++ w₂) h x = expAdWordEquiv w₁ (fun e he => h e (List.mem_append_left _ he))
      (expAdWordEquiv w₂ (fun e he => h e (List.mem_append_right _ he)) x) := by
  rw [expAdWordEquiv_apply, expAdWordEquiv_apply, expAdWordEquiv_apply, List.map_append, List.prod_append,
    Module.End.mul_apply]

def IsElementaryAutomorphism (σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) : Prop :=
  ∃ (w : List 𝔤) (h : ∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)), ∀ x, σ x = expAdWordEquiv w h x

theorem isElementary_congr {σ τ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤} (hσ : IsElementaryAutomorphism σ) (h : ∀ x, τ x = σ x) : IsElementaryAutomorphism τ := by
  obtain ⟨w, hw, e⟩ := hσ
  exact ⟨w, hw, fun x => (h x).trans (e x)⟩

theorem isElementary_trans {σ τ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤} (hσ : IsElementaryAutomorphism σ) (hτ : IsElementaryAutomorphism τ) : IsElementaryAutomorphism (σ.trans τ) := by
  obtain ⟨w₁, h₁, e₁⟩ := hσ
  obtain ⟨w₂, h₂, e₂⟩ := hτ
  refine ⟨w₂ ++ w₁, fun e he => (List.mem_append.mp he).elim (h₂ e) (h₁ e), fun x => ?_⟩
  rw [expAdWordEquiv_append, LieEquiv.trans_apply, e₁, e₂]

theorem expAdWordEquiv_symm_isElementary (w : List 𝔤) (h : ∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) :
    IsElementaryAutomorphism (expAdWordEquiv w h).symm := by
  induction w with
  | nil => exact ⟨[], fun e he => by simp at he, fun x => rfl⟩
  | cons e w ih =>
    have he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e) := h e List.mem_cons_self
    have hNonzero : IsNilpotent (LieAlgebra.ad ℂ 𝔤 (-e)) := by
      obtain ⟨k, hk⟩ := he; exact ⟨k, by rw [map_neg, neg_pow, hk, mul_zero]⟩
    have h1 : IsElementaryAutomorphism (expAdEquiv e he).symm :=
      ⟨[-e], fun a ha => by rw [List.mem_singleton.mp ha]; exact hNonzero, fun x => by
        rw [expAdEquiv_symm_apply e he hNonzero]; rfl⟩
    exact isElementary_congr (isElementary_trans h1 (ih _)) fun x => rfl

theorem isElementary_symm {σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤} (hσ : IsElementaryAutomorphism σ) : IsElementaryAutomorphism σ.symm := by
  obtain ⟨w, h, e⟩ := hσ
  have : σ = expAdWordEquiv w h := LieEquiv.ext e
  subst this
  exact expAdWordEquiv_symm_isElementary w h

def elementaryConjugates (L : LieSubalgebra ℂ 𝔤) : Set 𝔤 := {v | ∃ σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤, IsElementaryAutomorphism σ ∧ σ v ∈ L}

theorem mem_engel_iff_conj_mem_cartan [LieAlgebra.IsKilling ℂ 𝔤] (L : LieSubalgebra ℂ 𝔤) [L.IsCartanSubalgebra]
    (σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) (v : 𝔤) (hWitness : σ v ∈ L) (hc : (LieSubalgebra.engel ℂ v).IsCartanSubalgebra)
    (x : 𝔤) : x ∈ LieSubalgebra.engel ℂ v ↔ σ x ∈ L := by
  have hInvMemEngel : ∀ h ∈ L, σ.symm h ∈ LieSubalgebra.engel ℂ v := by
    intro h hh
    have h1 : h ∈ LieSubalgebra.engel ℂ (σ v) := by
      rw [LieSubalgebra.mem_engel_iff]
      exact ⟨1, by rw [pow_one, LieAlgebra.ad_apply]; exact cartan_bracket_eq_zero2 L _ hWitness _ hh⟩
    have h2 := lieEquiv_map_mem_engel σ.symm (σ v) h h1
    rwa [LieEquiv.symm_apply_apply] at h2
  constructor
  · intro hx
    rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := L), LieSubalgebra.mem_normalizer_iff]
    intro h hh
    have h3 : ⁅x, σ.symm h⁆ = 0 := by
      haveI := hc
      exact cartan_bracket_eq_zero2 (LieSubalgebra.engel ℂ v) _ hx _ (hInvMemEngel h hh)
    have h4 : ⁅σ x, h⁆ = σ ⁅x, σ.symm h⁆ := by rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply]
    rw [h4, h3, map_zero]; exact L.zero_mem
  · intro hx
    have := hInvMemEngel _ hx
    rwa [LieEquiv.symm_apply_apply] at this

theorem engel_isCartan_of_isRegular (x : 𝔤) (hx : LieAlgebra.IsRegular ℂ x) :
    (LieSubalgebra.engel ℂ x).IsCartanSubalgebra := by
  have h : (Module.finrank ℂ 𝔤 : Cardinal) ≤ Cardinal.mk ℂ :=
    Cardinal.natCast_le_aleph0.trans (Cardinal.infinite_iff.mp inferInstance)
  refine ⟨?_, LieSubalgebra.normalizer_engel _ _⟩
  apply LieSubalgebra.isNilpotent_of_forall_le_engel
  intro y hy
  set engelChoice : {LieSubalgebra.engel ℂ z | z ∈ LieSubalgebra.engel ℂ x} :=
    ⟨LieSubalgebra.engel ℂ x, x, LieSubalgebra.self_mem_engel _ _, rfl⟩
  suffices IsBot engelChoice from @this ⟨LieSubalgebra.engel ℂ y, y, hy, rfl⟩
  apply LieAlgebra.engel_isBot_of_isMin h (LieSubalgebra.engel ℂ x) engelChoice le_rfl
  rintro ⟨_, y, hy, rfl⟩ hyx
  suffices Module.finrank ℂ (LieSubalgebra.engel ℂ x) ≤ Module.finrank ℂ (LieSubalgebra.engel ℂ y) by
    suffices LieSubalgebra.engel ℂ y = LieSubalgebra.engel ℂ x from this.ge
    apply LieSubalgebra.toSubmodule_injective
    exact Submodule.eq_of_le_of_finrank_le hyx this
  rw [(LieAlgebra.isRegular_iff_finrank_engel_eq_rank ℂ x).mp hx]
  apply LieAlgebra.rank_le_finrank_engel

theorem elementaryConjugates_mem_nhds [LieAlgebra.IsKilling ℂ 𝔤] (L : LieSubalgebra ℂ 𝔤) [L.IsCartanSubalgebra] (v : 𝔤)
    (hWitness : v ∈ elementaryConjugates L) (hc : (LieSubalgebra.engel ℂ v).IsCartanSubalgebra) :
    coordEquiv '' elementaryConjugates L ∈ nhds (coordEquiv v) := by
  obtain ⟨σ, hσ, hSigmaEq12⟩ := hWitness
  have hz : LieSubalgebra.engel ℂ (σ v) = L := by
    ext x
    constructor
    · intro hx
      have h1 := lieEquiv_map_mem_engel σ.symm (σ v) x hx
      rw [LieEquiv.symm_apply_apply] at h1
      have := (mem_engel_iff_conj_mem_cartan L σ v hSigmaEq12 hc _).mp h1
      rwa [LieEquiv.apply_symm_apply] at this
    · intro hx
      rw [LieSubalgebra.mem_engel_iff]
      exact ⟨1, by rw [pow_one, LieAlgebra.ad_apply]; exact cartan_bracket_eq_zero2 L _ hSigmaEq12 _ hx⟩
  have h0 := cartan_conjugates_mem_nhds L (σ v) hSigmaEq12 hz
  have hsub : {v : 𝔤 | ∃ w : List 𝔤, (∀ a ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 a)) ∧
      ∃ z ∈ L, v = (w.map expAd2).prod z} ⊆ elementaryConjugates L := by
    rintro _ ⟨w, hw, z, hZMem, rfl⟩
    refine ⟨(expAdWordEquiv w hw).symm, expAdWordEquiv_symm_isElementary w hw, ?_⟩
    rw [← expAdWordEquiv_apply w hw, LieEquiv.symm_apply_apply]; exact hZMem
  have h1 : coordEquiv '' elementaryConjugates L ∈ nhds (coordEquiv (σ v)) :=
    Filter.mem_of_superset h0 (Set.image_mono hsub)
  let T : (Fin (Module.finrank ℂ 𝔤) → ℂ) ≃L[ℂ] (Fin (Module.finrank ℂ 𝔤) → ℂ) :=
    ((coordEquiv.symm.trans σ.symm.toLinearEquiv).trans coordEquiv).toContinuousLinearEquiv
  have hT : ∀ u, T (coordEquiv u) = coordEquiv (σ.symm u) := fun u => by
    simp [T]
  have h2 : T '' (coordEquiv '' elementaryConjugates L) ∈ nhds (T (coordEquiv (σ v))) :=
    T.toHomeomorph.isOpenMap.image_mem_nhds h1
  rw [hT, LieEquiv.symm_apply_apply] at h2
  refine Filter.mem_of_superset h2 ?_
  rintro _ ⟨_, ⟨u, ⟨τ, hτ, hTauMapsU⟩, rfl⟩, rfl⟩
  refine ⟨σ.symm u, ⟨σ.trans τ, isElementary_trans hσ hτ, ?_⟩, (hT u).symm⟩
  rw [LieEquiv.trans_apply, LieEquiv.apply_symm_apply]; exact hTauMapsU

end Core

section Line
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

theorem isRegular_iff_charpoly_coeff_ne_zero (x : 𝔤) : LieAlgebra.IsRegular ℂ x ↔
    (LieAlgebra.ad ℂ 𝔤 x).charpoly.coeff (LieAlgebra.rank ℂ 𝔤) ≠ 0 := by
  rw [LieAlgebra.isRegular_iff_natTrailingDegree_charpoly_eq_rank]
  have hle := LieAlgebra.rank_le_natTrailingDegree_charpoly_ad ℂ x
  constructor
  · intro h
    rw [← h]
    exact mt Polynomial.trailingCoeff_eq_zero.mp (LinearMap.charpoly_monic _).ne_zero
  · intro h
    exact le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero h) hle

theorem exists_poly_charpoly_coeff_on_line (a d : 𝔤) (k : ℕ) : ∃ q : Polynomial ℂ, ∀ τ : ℂ,
    q.eval τ = (LieAlgebra.ad ℂ 𝔤 (τ • d + a)).charpoly.coeff k := by
  classical
  let b := Module.finBasis ℂ 𝔤
  let A := LinearMap.toMatrix b b (LieAlgebra.ad ℂ 𝔤 a)
  let D := LinearMap.toMatrix b b (LieAlgebra.ad ℂ 𝔤 d)
  let MX : Matrix (Fin (Module.finrank ℂ 𝔤)) (Fin (Module.finrank ℂ 𝔤)) (Polynomial ℂ) :=
    A.map (Polynomial.C (R := ℂ)) + (Polynomial.X : Polynomial ℂ) • D.map (Polynomial.C (R := ℂ))
  refine ⟨MX.charpoly.coeff k, fun τ => ?_⟩
  have h1 : MX.map (Polynomial.evalRingHom τ) =
      LinearMap.toMatrix b b (LieAlgebra.ad ℂ 𝔤 (τ • d + a)) := by
    rw [map_add, map_smul, map_add (LinearMap.toMatrix b b), map_smul]
    ext i j
    simp [MX, A, D]
    ring
  rw [← LinearMap.charpoly_toMatrix (LieAlgebra.ad ℂ 𝔤 (τ • d + a)) b, ← h1, Matrix.charpoly_map,
    Polynomial.coeff_map]
  rfl

theorem exists_regular_on_line_near (a b : 𝔤) (hb : LieAlgebra.IsRegular ℂ b)
    (N : Set (Fin (Module.finrank ℂ 𝔤) → ℂ)) (hN : N ∈ nhds (coordEquiv a)) :
    ∃ τ : ℂ, LieAlgebra.IsRegular ℂ (τ • (b - a) + a) ∧ coordEquiv (τ • (b - a) + a) ∈ N := by
  obtain ⟨q, hQEq9⟩ := exists_poly_charpoly_coeff_on_line a (b - a) (LieAlgebra.rank ℂ 𝔤)
  have hEvalOne5 : q.eval 1 ≠ 0 := by
    rw [hQEq9, one_smul, sub_add_cancel]; exact (isRegular_iff_charpoly_coeff_ne_zero b).mp hb
  have hq : q ≠ 0 := by intro h; rw [h] at hEvalOne5; simp at hEvalOne5
  have hfin := Polynomial.finite_setOfPred_isRoot hq
  have hcont : Continuous fun τ : ℂ => coordEquiv a + τ • (coordEquiv b - coordEquiv a) := by fun_prop
  have h1 : ∀ᶠ τ in nhdsWithin (0 : ℂ) {0}ᶜ, coordEquiv a + τ • (coordEquiv b - coordEquiv a) ∈ N := by
    apply eventually_nhdsWithin_of_eventually_nhds
    apply hcont.continuousAt.preimage_mem_nhds
    simpa using hN
  have h2 : ∀ᶠ τ in nhdsWithin (0 : ℂ) {0}ᶜ, τ ∉ {x | q.IsRoot x} \ {0} := by
    apply eventually_nhdsWithin_of_eventually_nhds
    exact (hfin.subset Set.diff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  have h3 : ∀ᶠ τ in nhdsWithin (0 : ℂ) {0}ᶜ, τ ≠ 0 := self_mem_nhdsWithin
  obtain ⟨τ, hTauEq, hTauAux, hTauNonneg⟩ := (h1.and (h2.and h3)).exists
  refine ⟨τ, ?_, ?_⟩
  · rw [isRegular_iff_charpoly_coeff_ne_zero, ← hQEq9]
    intro h; exact hTauAux ⟨h, hTauNonneg⟩
  · have : coordEquiv (τ • (b - a) + a) = coordEquiv a + τ • (coordEquiv b - coordEquiv a) := by
      rw [map_add, map_smul, map_sub, add_comm]
    rw [this]; exact hTauEq

theorem regular_mem_elementaryConjugates [LieAlgebra.IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) [H.IsCartanSubalgebra] (u : 𝔤)
    (hu : LieAlgebra.IsRegular ℂ u) : u ∈ elementaryConjugates H := by
  have hrefl : IsElementaryAutomorphism (LieEquiv.refl : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) := ⟨[], fun e he => by simp at he, fun x => rfl⟩
  have hinj := (coordEquiv (𝔤 := 𝔤)).injective
  have hA1 : ∀ v, v ∈ elementaryConjugates H → LieAlgebra.IsRegular ℂ v →
      ∀ᶠ p' in nhds (coordEquiv v), ∀ v', coordEquiv v' = p' → v' ∈ elementaryConjugates H := by
    intro v hWitness hr
    refine Filter.mem_of_superset (elementaryConjugates_mem_nhds H v hWitness (engel_isCartan_of_isRegular v hr)) ?_
    rintro _ ⟨v'', hv'', rfl⟩ v' hv'
    rw [hinj hv']; exact hv''
  have hA2 : ∀ v, v ∉ elementaryConjugates H → LieAlgebra.IsRegular ℂ v →
      ∀ᶠ p' in nhds (coordEquiv v), ∀ v', coordEquiv v' = p' → LieAlgebra.IsRegular ℂ v' → v' ∉ elementaryConjugates H := by
    intro v hWitness hr
    haveI hL := engel_isCartan_of_isRegular v hr
    refine Filter.mem_of_superset (elementaryConjugates_mem_nhds (LieSubalgebra.engel ℂ v) v
      ⟨LieEquiv.refl, hrefl, LieSubalgebra.self_mem_engel ℂ v⟩ hL) ?_
    rintro _ ⟨v'', ⟨σ, hσ, hSigmaEq12⟩, rfl⟩ v' hv' hr' ⟨ψ, hψ, hPsi15⟩
    have he : v' = v'' := hinj hv'
    subst he
    have hc' := engel_isCartan_of_isRegular v' hr'
    have h1 : σ.symm v ∈ LieSubalgebra.engel ℂ v' :=
      (mem_engel_iff_conj_mem_cartan (LieSubalgebra.engel ℂ v) σ v' hSigmaEq12 hc' _).mpr
        (by rw [LieEquiv.apply_symm_apply]; exact LieSubalgebra.self_mem_engel ℂ v)
    have h2 : ψ (σ.symm v) ∈ H := (mem_engel_iff_conj_mem_cartan H ψ v' hPsi15 hc' _).mp h1
    exact hWitness ⟨σ.symm.trans ψ, isElementary_trans (isElementary_symm hσ) hψ, h2⟩
  obtain ⟨h0, hMemH4, hreg⟩ := cartan_is_engel_of_element 𝔤 H
  have hc0 : (LieSubalgebra.engel ℂ h0).IsCartanSubalgebra := by rw [hreg]; infer_instance
  obtain ⟨hOne, hr1, hm1⟩ := exists_regular_on_line_near h0 u hu _ (elementaryConjugates_mem_nhds H h0 ⟨LieEquiv.refl, hrefl, hMemH4⟩ hc0)
  set h1 := hOne • (u - h0) + h0
  have hOneMem : h1 ∈ elementaryConjugates H := by obtain ⟨v, hWitness, hValEqOfEq⟩ := hm1; rw [← hinj hValEqOfEq]; exact hWitness
  by_contra hnot
  obtain ⟨q, hQEq9⟩ := exists_poly_charpoly_coeff_on_line h1 (u - h1) (LieAlgebra.rank ℂ 𝔤)
  have hEvalOne5 : q.eval 1 ≠ 0 := by
    rw [hQEq9, one_smul, sub_add_cancel]; exact (isRegular_iff_charpoly_coeff_ne_zero u).mp hu
  have hq : q ≠ 0 := by intro h; rw [h] at hEvalOne5; simp at hEvalOne5
  have hRegular14 : ∀ τ, ¬ q.IsRoot τ → LieAlgebra.IsRegular ℂ (τ • (u - h1) + h1) := fun τ h => by
    rw [isRegular_iff_charpoly_coeff_ne_zero, ← hQEq9]; exact h
  have hℓ : ∀ τ : ℂ, coordEquiv (τ • (u - h1) + h1) = coordEquiv h1 + τ • (coordEquiv u - coordEquiv h1) :=
    fun τ => by rw [map_add, map_smul, map_sub, add_comm]
  have hcont : Continuous fun τ : ℂ => coordEquiv (τ • (u - h1) + h1) := by
    simp_rw [hℓ]; fun_prop
  have hT : IsPreconnected ({τ | q.IsRoot τ}ᶜ : Set ℂ) :=
    (Set.Countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) (Polynomial.finite_setOfPred_isRoot hq).countable
      ).isConnected.isPreconnected
  let A1 : Set (Fin (Module.finrank ℂ 𝔤) → ℂ) :=
    {p | ∀ᶠ p' in nhds p, ∀ v', coordEquiv v' = p' → v' ∈ elementaryConjugates H}
  let A2 : Set (Fin (Module.finrank ℂ 𝔤) → ℂ) :=
    {p | ∀ᶠ p' in nhds p, ∀ v', coordEquiv v' = p' → LieAlgebra.IsRegular ℂ v' → v' ∉ elementaryConjugates H}
  have hPreimageOpenLeft : IsOpen ((fun τ : ℂ => coordEquiv (τ • (u - h1) + h1)) ⁻¹' A1) :=
    isOpen_setOf_eventually_nhds.preimage hcont
  have hPreimageOpenRight : IsOpen ((fun τ : ℂ => coordEquiv (τ • (u - h1) + h1)) ⁻¹' A2) :=
    isOpen_setOf_eventually_nhds.preimage hcont
  have hcover : {τ | q.IsRoot τ}ᶜ ⊆ (fun τ : ℂ => coordEquiv (τ • (u - h1) + h1)) ⁻¹' A1 ∪
      (fun τ : ℂ => coordEquiv (τ • (u - h1) + h1)) ⁻¹' A2 := by
    intro τ hτ
    by_cases hWitness : τ • (u - h1) + h1 ∈ elementaryConjugates H
    · exact Or.inl (hA1 _ hWitness (hRegular14 τ hτ))
    · exact Or.inr (hA2 _ hWitness (hRegular14 τ hτ))
  have hne1 : ({τ | q.IsRoot τ}ᶜ ∩ (fun τ : ℂ => coordEquiv (τ • (u - h1) + h1)) ⁻¹' A1).Nonempty := by
    have hZeroNotRoot : ¬ q.IsRoot 0 := by
      intro h
      rw [Polynomial.IsRoot, hQEq9, zero_smul, zero_add] at h
      exact ((isRegular_iff_charpoly_coeff_ne_zero h1).mp hr1) h
    refine ⟨0, hZeroNotRoot, ?_⟩
    show (coordEquiv ((0 : ℂ) • (u - h1) + h1)) ∈ A1
    rw [zero_smul, zero_add]
    exact hA1 _ hOneMem hr1
  have hne2 : ({τ | q.IsRoot τ}ᶜ ∩ (fun τ : ℂ => coordEquiv (τ • (u - h1) + h1)) ⁻¹' A2).Nonempty := by
    refine ⟨1, fun h => hEvalOne5 h, ?_⟩
    show (coordEquiv ((1 : ℂ) • (u - h1) + h1)) ∈ A2
    rw [one_smul, sub_add_cancel]
    exact hA2 _ hnot hu
  obtain ⟨τ, hτ, hτ1, hτ2⟩ := hT _ _ hPreimageOpenLeft hPreimageOpenRight hcover hne1 hne2
  have hr := hRegular14 τ hτ
  exact (hτ2.self_of_nhds _ rfl hr) (hτ1.self_of_nhds _ rfl)

end Line

theorem regular_conjugates_into_cartan : RegularConjugatesIntoCartan := by
  intro 𝔤 _ _ _ _ H _ y hK
  have hrefl : IsElementaryAutomorphism (LieEquiv.refl : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) := ⟨[], fun e he => by simp at he, fun x => rfl⟩
  haveI := hK
  have hN := elementaryConjugates_mem_nhds (LieSubalgebra.engel ℂ y) y ⟨LieEquiv.refl, hrefl, LieSubalgebra.self_mem_engel ℂ y⟩ hK
  obtain ⟨b, hb⟩ := LieAlgebra.exists_isRegular ℂ 𝔤
  obtain ⟨τ, hr, hm⟩ := exists_regular_on_line_near y b hb _ hN
  obtain ⟨v, ⟨σ, hσ, hSigmaEq12⟩, hValEqOfEq⟩ := hm
  have hWitness : v = τ • (b - y) + y := coordEquiv.injective hValEqOfEq
  subst hWitness
  obtain ⟨ψ, hψ, hPsi15⟩ := regular_mem_elementaryConjugates H _ hr
  have hc' := engel_isCartan_of_isRegular _ hr
  have h1 : σ.symm y ∈ LieSubalgebra.engel ℂ (τ • (b - y) + y) :=
    (mem_engel_iff_conj_mem_cartan (LieSubalgebra.engel ℂ y) σ _ hSigmaEq12 hc' _).mpr
      (by rw [LieEquiv.apply_symm_apply]; exact LieSubalgebra.self_mem_engel ℂ y)
  have h2 : ψ (σ.symm y) ∈ H := (mem_engel_iff_conj_mem_cartan H ψ _ hPsi15 hc' _).mp h1
  obtain ⟨w, hw, hCompEq⟩ := isElementary_trans (isElementary_symm hσ) hψ
  refine ⟨w, hw, ?_⟩
  rw [← expAdWordEquiv_apply w hw, ← hCompEq]
  exact h2

theorem semisimple_conjugate_into_cartan : CartanConjugacy := semisimple_conjugate_of_regular regular_conjugates_into_cartan

end PureShimura2.BinaryPolynomial2
