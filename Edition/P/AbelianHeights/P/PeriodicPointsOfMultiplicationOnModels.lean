/- Reading edition
Shows quasi-finite self-maps fixing fibers have periodic points, relates multiplication by
n to generic stalk maps on the function field, and tracks local rings along iterates on a
model.
-/

module
public import P.AbelianHeights.R.ReductionStepStatementsPart2
public import P.AbelianHeights.F.FiniteKrullDimensionOfSchemes
public import P.AbelianHeights.C.ChartsFromTranscendenceBases

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2
open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain Neron2 Topology

namespace MultiplicationPeriodicPoints

theorem eq_of_specializes_of_quasiFinite {X Y : Scheme.{0}} (f : X ⟶ Y) [LocallyQuasiFinite f] {x y : X} (h : x ⤳ y)
    (e : f x = f y) : x = y := by
  haveI : DiscreteTopology (f ⁻¹' {f y}) := (f.isDiscrete_preimage_singleton (f y)).to_subtype
  have hs : (⟨x, e⟩ : f ⁻¹' {f y}) ⤳ ⟨y, rfl⟩ := IsInducing.subtypeVal.specializes_iff.mp h
  exact congrArg Subtype.val hs.eq

theorem noetherian_finiteDim_of_finiteType (hD : FiniteTypeKrullDimFinite) {X : Scheme.{0}} {R : Type} [CommRing R] [IsNoetherianRing R]
    [Ring.DimensionLEOne R] (h : X ⟶ Spec (.of R)) [LocallyOfFiniteType h] [QuasiCompact h] :
    TopologicalSpace.NoetherianSpace X ∧ topologicalKrullDim X < ⊤ := by
  haveI : CompactSpace X :=
    ⟨by simpa using QuasiCompact.isCompact_preimage (f := h) Set.univ isOpen_univ isCompact_univ⟩
  haveI : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian h }
  exact ⟨inferInstance, hD X R h inferInstance inferInstance⟩

theorem genericPoint_fixed_of_fiber_injective (hPG : ExistsPeriodicGenericPoint) {X : Scheme.{0}} [IsIntegral X]
    [TopologicalSpace.NoetherianSpace X] (hX : topologicalKrullDim X < ⊤) (g : X ⟶ X)
    (hg : ∀ x y, x ⤳ y → g x = g y → x = y) : g (genericPoint X) = genericPoint X := by
  obtain ⟨x, m, hm, hx, hmax⟩ := hPG X g g.continuous hX hg
  obtain rfl : genericPoint X = x := hmax _ (genericPoint_specializes x)
  have key : ∀ k, g^[k + 1] (genericPoint X) = genericPoint X → g (genericPoint X) = genericPoint X := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      apply ih
      rw [Function.iterate_succ_apply] at hk
      have := (genericPoint_specializes (g (genericPoint X))).map (g.continuous.iterate (k + 1))
      rw [hk] at this
      exact (this.antisymm (genericPoint_specializes _)).eq
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact key k hx

variable {X : Scheme.{0}} [IsIntegral X]

def functionFieldEndomorphism (g : X ⟶ X) (hg : g (genericPoint X) = genericPoint X) : X.functionField ⟶ X.functionField :=
  X.presheaf.stalkSpecializes (by rw [hg] : g (genericPoint X) ⤳ genericPoint X) ≫ g.stalkMap (genericPoint X)

theorem genericStalkMap_germ (g : X ⟶ X) (hg : g (genericPoint X) = genericPoint X) (V : X.Opens) [Nonempty V]
    [Nonempty (g ⁻¹ᵁ V)] (t : Γ(X, V)) :
    functionFieldEndomorphism g hg (X.germToFunctionField V t) = X.germToFunctionField (g ⁻¹ᵁ V) (g.app V t) := by
  have e : X.germToFunctionField V ≫ functionFieldEndomorphism g hg = g.app V ≫ X.germToFunctionField (g ⁻¹ᵁ V) := by
    simp only [Scheme.germToFunctionField, functionFieldEndomorphism]
    rw [← Category.assoc, TopCat.Presheaf.germ_stalkSpecializes, Scheme.Hom.germ_stalkMap]
  have := congrArg (fun q => q t) e
  simpa only [CommRingCat.comp_apply] using this

theorem isPointOf_nsmul {K : Type} [Field K] {A : AbelianVariety2 K} {P : A.points2 (algebraMap K A.functionField2)}
    (hP : RepresentsGenericPoint P (RingHom.id _)) (N : ℕ)
    (hg : (𝟙 A.toOver ^ N).left (genericPoint A.toOver.left) = genericPoint A.toOver.left) :
    RepresentsGenericPoint (N • P) (functionFieldEndomorphism (𝟙 A.toOver ^ N).left hg).hom := by
  unfold RepresentsGenericPoint at hP ⊢
  have e1 : Additive.toMul (N • P) = Additive.toMul P ≫ 𝟙 A.toOver ^ N := by
    rw [MonObj.comp_pow, Category.comp_id]; rfl
  rw [e1, Over.comp_left, hP]
  simp [functionFieldEndomorphism, Spec.map_comp, Category.assoc]

theorem mulByMap_mul (hPL : GenericPointCorrespondence) {K : Type} [Field K] {A : AbelianVariety2 K} {a b : ℕ}
    {φ ψ : A.functionField2 →ₐ[K] A.functionField2} (ha : IsMulEndomorphism A a φ) (hb : IsMulEndomorphism A b ψ) :
    IsMulEndomorphism A (a * b) (φ * ψ) := by
  obtain ⟨P, hP, hPSpec⟩ := ha
  obtain ⟨Q, hQ, hQSpec⟩ := hb
  have L := hPL K A.functionField2 A (algebraMap K _)
  obtain rfl : Q = P := (L.1 _ (RingHom.id_comp _)).unique hQ hP
  have hφ : (φ : A.functionField2 →+* A.functionField2).comp (algebraMap K _) = algebraMap K _ := φ.comp_algebraMap
  have h1 := (L.2.2.2 A.functionField2 φ (algebraMap K _) hφ).2 _ _ hQ
  have h2 := (L.2.2.2 A.functionField2 φ (algebraMap K _) hφ).2 _ _ hQSpec
  rw [RingHom.comp_id] at h1
  have e : A.pointsMap2 (φ : A.functionField2 →+* A.functionField2) hφ Q = a • Q := (L.1 _ hφ).unique h1 hPSpec
  rw [map_nsmul, e, smul_smul, mul_comm b a] at h2
  exact ⟨Q, hQ, h2⟩

theorem mulByMap_pow (hPL : GenericPointCorrespondence) {K : Type} [Field K] {A : AbelianVariety2 K} {n : ℕ}
    {φ : A.functionField2 →ₐ[K] A.functionField2} (h : IsMulEndomorphism A n φ) (k : ℕ) : IsMulEndomorphism A (n ^ k) (φ ^ k) := by
  induction k with
  | zero =>
    obtain ⟨P, hP, -⟩ := h
    exact ⟨P, hP, by rw [pow_zero, one_smul]; exact hP⟩
  | succ k ih => rw [pow_succ', pow_succ']; exact mulByMap_mul hPL h ih

theorem genericStalkMap_mem_localRing {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : AbelianVariety2 L}
    (𝒩 : ImportedSmoothModel A R) (f : 𝒩.left ⟶ 𝒩.left) (g : A.toOver.left ⟶ A.toOver.left)
    (hg : g (genericPoint _) = genericPoint _) (e : 𝒩.generic2 ≫ f = g ≫ 𝒩.generic2) {y : 𝒩.left}
    {x : A.functionField2} (hx : x ∈ 𝒩.localSectionsAt (f y)) : functionFieldEndomorphism g hg x ∈ 𝒩.localSectionsAt y := by
  obtain ⟨U, hU, hNonzero, s, rfl⟩ := hx
  have gen : ∀ V : 𝒩.left.Opens, Nonempty (𝒩.generic2 ⁻¹ᵁ V) → 𝒩.generic2 (genericPoint _) ∈ V := fun V h =>
    ((genericPoint_spec _).mem_open_set_iff (𝒩.generic2 ⁻¹ᵁ V).isOpen).mpr (by simpa using h)
  have pt : f (𝒩.generic2 (genericPoint A.toOver.left)) = 𝒩.generic2 (genericPoint _) := by
    rw [← Scheme.Hom.comp_apply, e, Scheme.Hom.comp_apply, hg]
  have hne' : Nonempty (𝒩.generic2 ⁻¹ᵁ (f ⁻¹ᵁ U)) := ⟨⟨genericPoint _, by simpa [pt] using gen U hNonzero⟩⟩
  haveI := hNonzero
  haveI : Nonempty (g ⁻¹ᵁ (𝒩.generic2 ⁻¹ᵁ U)) := ⟨⟨genericPoint _, by simpa [hg] using gen U hNonzero⟩⟩
  refine ⟨f ⁻¹ᵁ U, hU, hne', f.app U s, ?_⟩
  rw [genericStalkMap_germ]
  have key : ∀ (a b : A.toOver.left ⟶ 𝒩.left) (_ : a = b) (ha : genericPoint _ ∈ a ⁻¹ᵁ U)
      (hb : genericPoint _ ∈ b ⁻¹ᵁ U), A.toOver.left.presheaf.germ (a ⁻¹ᵁ U) _ ha (a.app U s) =
        A.toOver.left.presheaf.germ (b ⁻¹ᵁ U) _ hb (b.app U s) := by
    rintro a _ rfl _ _; rfl
  exact key (g ≫ 𝒩.generic2) (𝒩.generic2 ≫ f) e.symm _ _

theorem pow_mem_localRing_iterate {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : AbelianVariety2 L}
    (𝒩 : ImportedSmoothModel A R) (f : 𝒩.left ⟶ 𝒩.left) (g : A.toOver.left ⟶ A.toOver.left)
    (hg : g (genericPoint _) = genericPoint _) (e : 𝒩.generic2 ≫ f = g ≫ 𝒩.generic2)
    (φ : A.functionField2 →ₐ[L] A.functionField2) (hφ : ∀ x, φ x = functionFieldEndomorphism g hg x) (k : ℕ) :
    ∀ {y : 𝒩.left} {x : A.functionField2}, x ∈ 𝒩.localSectionsAt (f^[k] y) → (φ ^ k) x ∈ 𝒩.localSectionsAt y := by
  induction k with
  | zero => intro y x hx; simpa using hx
  | succ k ih =>
    intro y x hx
    rw [Function.iterate_succ_apply] at hx
    rw [pow_succ', AlgHom.mul_apply, hφ]
    exact genericStalkMap_mem_localRing 𝒩 f g hg e (ih hx)

theorem endomorphism_mem_iff_of_smooth_place {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
    (w : HeightOneSpectrum (𝓞 K)) (O : Subalgebra (𝓞 K) F) (hO : IsSmoothPlace2 K O)
    (hw : ∀ c : K, algebraMap K F c ∈ O ↔ w.valuation K c ≤ 1) (φ : F →ₐ[K] F) (h : ∀ x ∈ O, φ x ∈ O) (x : F) :
    φ x ∈ O ↔ x ∈ O := by
  refine ⟨fun hx => ?_, h x⟩
  by_cases x0 : x = 0
  · rw [x0]; exact O.zero_mem
  obtain ⟨c, c0, h1, h2⟩ := faltingsComparisonAssembly.exists_constant_associate K F w O hO hw x x0
  have hCNe : algebraMap K F c ≠ 0 := (map_ne_zero _).mpr c0
  have hc : algebraMap K F c ∈ O := by
    have := O.mul_mem hx (h _ h2)
    rwa [← map_mul, mul_div_cancel₀ _ x0, AlgHom.commutes] at this
  have : x = algebraMap K F c * (x / algebraMap K F c) := by field_simp
  rw [this]
  exact O.mul_mem hc h1

theorem exists_periodic_point_in_fiber (hPG : ExistsPeriodicGenericPoint) {X S : Scheme.{0}} (p : X ⟶ S) (f : X ⟶ X)
    [LocallyQuasiFinite f] (hf : f ≫ p = p) [TopologicalSpace.NoetherianSpace X] (hX : topologicalKrullDim X < ⊤)
    (s : S) (hs : IsClosed ({s} : Set S)) (hNonzero : ∃ x, p x = s) :
    ∃ (z : X) (m : ℕ), p z = s ∧ 0 < m ∧ f^[m] z = z ∧ ∀ y, y ⤳ z → p y = p z → y = z := by
  have hY : IsClosed (p ⁻¹' {s}) := hs.preimage p.continuous
  haveI : QuasiSober (p ⁻¹' {s}) := hY.isClosedEmbedding_subtypeVal.quasiSober
  have hPFix : ∀ y, p (f y) = p y := fun y => by rw [← Scheme.Hom.comp_apply, hf]
  obtain ⟨z₀, hz₀⟩ := hNonzero
  haveI : Nonempty (p ⁻¹' {s}) := ⟨⟨z₀, hz₀⟩⟩
  let fiberMap : p ⁻¹' {s} → p ⁻¹' {s} := fun y => ⟨f y, (hPFix y).trans y.2⟩
  obtain ⟨⟨z, hz⟩, m, hm, hper, hmax⟩ := hPG (p ⁻¹' {s}) fiberMap
    ((f.continuous.comp continuous_subtype_val).subtype_mk _)
    ((topologicalKrullDim_subspace_le _ _).trans_lt hX)
    (fun x y hxy e => Subtype.ext (eq_of_specializes_of_quasiFinite f (hxy.map continuous_subtype_val) (congrArg Subtype.val e)))
  have iter : ∀ k (y : p ⁻¹' {s}), (fiberMap^[k] y).1 = f^[k] y.1 := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih => intro y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  refine ⟨z, m, hz, hm, by rw [← iter m ⟨z, hz⟩, hper], fun y hy e => ?_⟩
  exact congrArg Subtype.val (hmax ⟨y, e.trans hz⟩ (IsInducing.subtypeVal.specializes_iff.mp hy))

theorem exists_mulByMap_genericStalk (hPL : GenericPointCorrespondence) {K : Type} [Field K] (A : AbelianVariety2 K) (n : ℕ)
    (hξ : (𝟙 A.toOver ^ n).left (genericPoint A.toOver.left) = genericPoint A.toOver.left) :
    ∃ φ : A.functionField2 →ₐ[K] A.functionField2, IsMulEndomorphism A n φ ∧ ∀ x, φ x = functionFieldEndomorphism _ hξ x := by
  obtain ⟨P, hP, -⟩ := (hPL K A.functionField2 A (algebraMap K _)).1 (RingHom.id _) (RingHom.id_comp _)
  have hMem := isPointOf_nsmul hP n hξ
  have hcomp := ((hPL K A.functionField2 A (algebraMap K _)).2.1 _ _ hMem).1
  refine ⟨{ (functionFieldEndomorphism _ hξ).hom with commutes' := fun c => congrArg (· c) hcomp }, ⟨P, hP, hMem⟩, fun _ => rfl⟩

end MultiplicationPeriodicPoints

open MultiplicationPeriodicPoints in
public theorem multiplication_periodic_points_holds : MultiplicationPeriodicPointsStep := by
  intro _ hPL hPG hPG2 K _ _ A 𝒩 w n hn hss
  have hD : FiniteTypeKrullDimFinite := scheme_finite_dim_of_finite_type
  obtain ⟨f, hqf, hf, hgen⟩ := hss.2 n hn
  haveI := hqf
  haveI : IsPreimmersion 𝒩.generic2 := MorphismProperty.of_isPullback (P := @IsPreimmersion) 𝒩.isPullback.flip
    (IsPreimmersion.of_isLocalization (nonZeroDivisors (𝓞 K)))
  have sigma_complex_coordinates : ∀ x, f (𝒩.generic2 x) = 𝒩.generic2 ((𝟙 A.toOver ^ n).left x) := fun x => by
    rw [← Scheme.Hom.comp_apply, hgen, Scheme.Hom.comp_apply]
  obtain ⟨hAN, hFinDim⟩ := noetherian_finiteDim_of_finiteType hD A.toOver.hom
  haveI := hAN
  have hξ : (𝟙 A.toOver ^ n).left (genericPoint _) = genericPoint _ :=
    genericPoint_fixed_of_fiber_injective hPG hFinDim _ fun x y hxy e => 𝒩.generic2.isEmbedding.injective
      (eq_of_specializes_of_quasiFinite f (hxy.map 𝒩.generic2.continuous) (by rw [sigma_complex_coordinates, sigma_complex_coordinates, e]))
  haveI := 𝒩.smooth
  haveI := 𝒩.homQuasiCompact
  obtain ⟨hNoeth, hFinDim2⟩ := noetherian_finiteDim_of_finiteType hD 𝒩.hom
  haveI := hNoeth
  obtain ⟨z, m, hzs, hm, hzf, hmax⟩ := exists_periodic_point_in_fiber hPG 𝒩.hom f hf hFinDim2
    (⟨w.asIdeal, w.isPrime⟩ : PrimeSpectrum (𝓞 K))
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr (w.isPrime.isMaximal w.ne_bot)) (hss.1.surj _)
  obtain ⟨O, hO, hOSpec, hOBound⟩ := hPG2 K A 𝒩 w z (by rw [hzs]) hmax
  obtain ⟨φ, hmul, hφ⟩ := exists_mulByMap_genericStalk hPL A n hξ
  have maps : ∀ x ∈ O, (φ ^ m) x ∈ O := by
    intro x hx
    have hx' : x ∈ 𝒩.localSectionsAt (f^[m] z) := by rw [hzf, hO]; exact hx
    have := pow_mem_localRing_iterate 𝒩 f _ hξ hgen φ hφ m hx'
    rw [hO] at this
    exact this
  exact ⟨z, O, m, φ ^ m, hm, hO, hOSpec, hOBound, mulByMap_pow hPL hmul m, endomorphism_mem_iff_of_smooth_place w O hOSpec hOBound _ maps⟩

end ArithmeticCore.AbelianHeights2.Semistable2
