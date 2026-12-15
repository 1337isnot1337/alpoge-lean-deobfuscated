/- Reading edition
Shows that an element in the maximal but not its square is irreducible and characterizes
basic open membership through prime ideals. These facts are used to prove that spread gain
at a node holds exactly up to its thickness.
-/

import P.SurfaceInequalities.C.ChartDifferentialsOnIntegralModels

noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential SmoothCurveData TopologicalSpace
open scoped TensorProduct

namespace spread_gain_iff_thickness_proof
open IsLocalRing

theorem irreducible {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {π : O}
    (h1 : π ∈ maximalIdeal O) (h2 : π ∉ maximalIdeal O ^ 2) : Irreducible π := by
  refine ⟨h1, fun a b hab => ?_⟩
  by_contra h
  push Not at h
  exact h2 (by rw [hab, pow_two]; exact Ideal.mul_mem_mul h.1 h.2)

theorem mem_basicOpen_iff_not_mem_prime {𝒳 : Scheme.{0}} {U : 𝒳.Opens} (hU : IsAffineOpen U) {y : 𝒳} (hy : y ∈ U) (s : Γ(𝒳, U)) :
    y ∈ 𝒳.basicOpen s ↔ s ∉ (hU.primeIdealOf ⟨y, hy⟩).asIdeal := by
  rw [← PrimeSpectrum.mem_basicOpen, ← hU.fromSpec_preimage_basicOpen]
  change _ ↔ hU.fromSpec (hU.primeIdealOf ⟨y, hy⟩) ∈ 𝒳.basicOpen s
  rw [hU.fromSpec_primeIdealOf]

end spread_gain_iff_thickness_proof

open spread_gain_iff_thickness_proof ChartDifferentials IsLocalRing in
theorem spread_gain_iff_thickness_proof : NodeChartInput := by
  rintro hBase hI hR F _ O _ 𝒳 _ f U θ y m k hθ ⟨V, h, g, hU, hV, δ, -, hN, hδ⟩ hy ⟨π, hPiFirst, hPiSecond, hn⟩
  have hπ := irreducible hPiFirst hPiSecond
  let := (f.appLE V U h).hom.toAlgebra
  let a1 : Algebra O Γ(𝒳, U) := (baseToSections2 f U).toAlgebra
  let a2 : Algebra O Γ(Spec (.of O), V) := (baseToSections2 (𝟙 _) V).toAlgebra
  have hScalarTower : @IsScalarTower O Γ(Spec (.of O), V) Γ(𝒳, U) a2.toSMul _ a1.toSMul :=
    IsScalarTower.of_algebraMap_eq fun a => by
      have e1 : V ≤ (𝟙 (Spec (.of O)) : _ ⟶ _) ⁻¹ᵁ ⊤ := le_top
      have e2 : U ≤ f ⁻¹ᵁ ⊤ := le_top
      change ((Scheme.ΓSpecIso (.of O)).inv ≫ f.appLE ⊤ U e2).hom a =
        ((Scheme.ΓSpecIso (.of O)).inv ≫ Scheme.Hom.appLE (𝟙 _) ⊤ V e1 ≫ f.appLE V U h).hom a
      rw [Scheme.Hom.appLE_comp_appLE]
      rfl
  have hEtale : @Algebra.Etale O Γ(Spec (.of O), V) _ _ a2 := by
    have : Etale (Spec.map (CommRingCat.ofHom (baseToSections2 (𝟙 (Spec (.of O))) V))) := by
      rw [spec_constMap_eq _ _ hV]
      infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp this
  let q := hU.primeIdealOf ⟨y, hy⟩
  obtain ⟨hq, hPowMem⟩ := @hI O Γ(Spec (.of O), V) Γ(𝒳, U) _ _ _ _ a2 a1 _ hScalarTower hEtale δ q.asIdeal q.isPrime hN (π ^ m)
    (pow_ne_zero m hπ.ne_zero) ((hR O 𝒳 f U hU ⟨y, hy⟩ _ (spec_constMap_eq f U hU).symm).mp hn)
  have hSpanLeQ : Ideal.span (Set.range δ) ≤ q.asIdeal := Ideal.span_le.mpr (by rintro _ ⟨x, rfl⟩; exact hq x)
  have hm : algebraMap O Γ(𝒳, U) (π ^ m) ∈ q.asIdeal := by
    by_contra hc
    obtain ⟨s, hs, hs'⟩ := (hPowMem 1).mpr ⟨π ^ m, hc, by simp⟩
    exact hs (by simpa using hSpanLeQ hs')
  have hm0 : 0 < m := by
    refine Nat.pos_of_ne_zero ?_
    rintro rfl
    exact q.isPrime.one_notMem (by simpa using hm)
  have hPiMemQ : algebraMap O Γ(𝒳, U) π ∈ q.asIdeal := q.isPrime.mem_of_pow_mem m (by rwa [map_pow] at hm)
  let γ : Γ(𝒳, U) →+* 𝒳.functionField := (𝒳.presheaf.germ U _ g).hom
  have hGammaInj : Function.Injective γ := germ_injective_of_isIntegral 𝒳 _ g
  have hAllS := fun s => (hBase.local_sections 𝒳).2.2 U g s y hy
  have hS := ((hBase.sections O 𝒳 f U g).2.2 hU).1 y hy
  have key : ∀ z, z ∈ Submodule.span (localRing2 y) {c | ∃ u ∈ regularFunctions U, D (Base f) _ u = c • θ} ↔
      ∃ s ∉ q.asIdeal, ∃ j ∈ Ideal.span (Set.range δ), γ s * z = γ j := by
    intro z
    constructor
    · intro hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨_, ⟨_, u, rfl⟩, hu⟩ := hx
        refine ⟨1, q.isPrime.one_notMem, δ u, Ideal.subset_span ⟨u, rfl⟩, ?_⟩
        rw [map_one, one_mul]
        exact smul_left_injective _ hθ (hu.symm.trans (hδ u))
      | zero => exact ⟨1, q.isPrime.one_notMem, 0, zero_mem _, by simp⟩
      | add x x' _ _ hx hx' =>
        obtain ⟨s, hs, j, hj, e⟩ := hx
        obtain ⟨s', hs', j', hj', e'⟩ := hx'
        refine ⟨s * s', q.isPrime.mul_notMem hs hs', s' * j + s * j',
          add_mem (Ideal.mul_mem_left _ _ hj) (Ideal.mul_mem_left _ _ hj'), ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, ← e, ← e']
        ring
      | smul r x _ hx =>
        obtain ⟨s, hs, j, hj, e⟩ := hx
        obtain ⟨_, ⟨_, s', rfl⟩, h0, h1, _, b, hb⟩ := hS r.1 r.2
        have hb' : γ b = γ s' * r.1 := hb
        refine ⟨s * s', q.isPrime.mul_notMem hs ((mem_basicOpen_iff_not_mem_prime hU hy s').mp ((hAllS s').2.mp ⟨h0, (hAllS s').1, h1⟩)),
          b * j, Ideal.mul_mem_left _ _ hj, ?_⟩
        change _ * (r.1 * x) = _
        rw [map_mul, map_mul, ← e, hb']
        ring
    · rintro ⟨s, hs, j, hj, e⟩
      obtain ⟨h0, -, h1⟩ : IsUnitAt2 y (γ s) := (hAllS s).2.mpr ((mem_basicOpen_iff_not_mem_prime hU hy s).mpr hs)
      have : z = (⟨_, h1⟩ : localRing2 y) • γ j := by
        change z = (γ s)⁻¹ * γ j
        rw [← e, inv_mul_cancel_left₀ h0]
      rw [this]
      refine Submodule.smul_mem _ _ ?_
      clear e this
      induction hj using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨u, rfl⟩ := hx
        exact Submodule.subset_span ⟨_, ⟨g, u, rfl⟩, hδ u⟩
      | zero => simp
      | add x x' _ _ hx hx' => rw [map_add]; exact add_mem hx hx'
      | smul r x _ hx =>
        rw [smul_eq_mul, map_mul]
        exact Submodule.smul_mem _ (⟨γ r, (hAllS r).1⟩ : localRing2 y) hx
  have hMemSpan : ∀ a : O, constants2 f a ∈ Submodule.span (localRing2 y)
      {c | ∃ u ∈ regularFunctions U, D (Base f) _ u = c • θ} ↔ π ^ m ∣ a := by
    intro a
    have hc : constants2 f a = γ (algebraMap O Γ(𝒳, U) a) := (germ_constMap f U g a).symm
    rw [key, hc]
    constructor
    · rintro ⟨s, hs, j, hj, e⟩
      rw [← map_mul] at e
      obtain ⟨c, hc, hd⟩ := (hPowMem a).mp ⟨s, hs, hGammaInj e ▸ hj⟩
      refine (IsUnit.dvd_mul_left ?_).mp hd
      by_contra hu
      have hu' : c ∈ maximalIdeal O := hu
      rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hu'
      obtain ⟨c', rfl⟩ := hu'
      exact hc (by rw [map_mul]; exact Ideal.mul_mem_right _ _ hPiMemQ)
    · intro hd
      obtain ⟨s, hs, hj⟩ := (hPowMem a).mpr ⟨1, by rw [map_one]; exact q.isPrime.one_notMem, by rwa [one_mul]⟩
      exact ⟨s, hs, _, hj, (map_mul _ _ _).symm⟩
  unfold DifferentialDivisibilityBound
  simp only [hMemSpan, hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro (rfl | H)
    · exact hm0
    · exact (pow_dvd_pow_iff hπ.ne_zero hπ.not_isUnit).mp (H _ dvd_rfl)
  · exact fun hk => Or.inr fun a ha => (pow_dvd_pow π hk).trans ha

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
