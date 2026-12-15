/- Reading edition
Characterizes regular functions by local ring membership, clears denominators on affine
opens and finds centres for valuation rings containing the affine coordinate ring.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace regular_functions_and_affine_centres

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

variable {X : Scheme.{0}} [IsIntegral X]

lemma genericPoint_mem_of_mem_open {V : X.Opens} {x : X} (hx : x ∈ V) : genericPoint X ∈ V :=
  ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr ⟨x, trivial, hx⟩

lemma algebraMap_germ_eq_generic_germ {V : X.Opens} {x : X} (hx : x ∈ V) (hη : genericPoint X ∈ V)
    (a : Γ(X, V)) : algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ V x hx a) =
      X.presheaf.germ V _ hη a := by
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  exact Scheme.algebraMap_germ_eq_germToFunctionField X hx a

lemma generic_germ_ne_zero_of_not_mem_prime {V : X.Opens} (hη : genericPoint X ∈ V) (y : PrimeSpectrum Γ(X, V))
    (s : Γ(X, V)) (hs : s ∉ y.asIdeal) : X.presheaf.germ V _ hη s ≠ 0 := by
  intro h0
  apply hs
  have : s = 0 := germ_injective_of_isIntegral X _ hη (by rw [h0, map_zero])
  rw [this]
  exact y.asIdeal.zero_mem

omit [IsIntegral X] in
lemma fromSpec_mem {V : X.Opens} (hV : IsAffineOpen V) (y : PrimeSpectrum Γ(X, V)) :
    hV.fromSpec y ∈ V := by
  show _ ∈ (V : Set X)
  rw [← hV.range_fromSpec]
  exact ⟨y, rfl⟩

lemma mem_localRing_iff_exists_fraction {V : X.Opens} (hV : IsAffineOpen V) (hη : genericPoint X ∈ V)
    (y : PrimeSpectrum Γ(X, V)) (hy : hV.fromSpec y ∈ V) (g : X.functionField) :
    g ∈ localRing2 (hV.fromSpec y) ↔ ∃ a s : Γ(X, V), s ∉ y.asIdeal ∧
      g = X.presheaf.germ V _ hη a * (X.presheaf.germ V _ hη s)⁻¹ := by
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨hV.fromSpec y, hy⟩ : V)
  have : IsLocalization y.asIdeal.primeCompl (X.presheaf.stalk (hV.fromSpec y)) :=
    hV.isLocalization_stalk' y hy
  have key : ∀ a : Γ(X, V), algebraMap (X.presheaf.stalk (hV.fromSpec y)) X.functionField
      (algebraMap Γ(X, V) _ a) = X.presheaf.germ V _ hη a := fun a => algebraMap_germ_eq_generic_germ hy hη a
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective y.asIdeal.primeCompl z
    refine ⟨a, s, s.2, ?_⟩
    rw [eq_mul_inv_iff_mul_eq₀ (generic_germ_ne_zero_of_not_mem_prime hη y s s.2), ← key, ← key, ← map_mul,
      IsLocalization.mk'_spec]
  · rintro ⟨a, s, hs, rfl⟩
    refine ⟨IsLocalization.mk' _ a (⟨s, hs⟩ : y.asIdeal.primeCompl), ?_⟩
    rw [eq_mul_inv_iff_mul_eq₀ (generic_germ_ne_zero_of_not_mem_prime hη y s hs), ← key, ← key, ← map_mul,
      IsLocalization.mk'_spec]

lemma exists_section_of_mem_localRings {V : X.Opens} (hV : IsAffineOpen V) (hη : genericPoint X ∈ V)
    (f : X.functionField) (hf : ∀ x ∈ V, f ∈ localRing2 x) :
    ∃ a : Γ(X, V), X.presheaf.germ V _ hη a = f := by
  have : Nonempty V := ⟨⟨_, hη⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen X V hV
  have hbot := PrimeSpectrum.iInf_localization_eq_bot Γ(X, V) X.functionField
  have : f ∈ (⊥ : Subalgebra Γ(X, V) X.functionField) := by
    rw [← hbot, Algebra.mem_iInf]
    intro y
    obtain ⟨a, s, hs, rfl⟩ := (mem_localRing_iff_exists_fraction hV hη y (fromSpec_mem hV y) f).1
      (hf _ (fromSpec_mem hV y))
    exact ⟨a, s, hs, rfl⟩
  obtain ⟨a, ha⟩ := Algebra.mem_bot.1 this
  exact ⟨a, ha⟩

lemma exists_lift_of_compatible {U : X.Opens} (hη : genericPoint X ∈ U) (f : X.functionField)
    (hf : ∀ x ∈ U, f ∈ localRing2 x) : f ∈ regularFunctions U := by
  have hV : ∀ x : U, ∃ V : X.Opens, IsAffineOpen V ∧ x.1 ∈ V ∧ V ≤ U := by
    intro x
    obtain ⟨_, ⟨A, hA, rfl⟩, hxA, hAU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open x.2 U.isOpen
    exact ⟨A, hA, hxA, hAU⟩
  choose V extended_coordinate_height_bounds hxV hVU using hV
  have hGenericMem : ∀ x, genericPoint X ∈ V x := fun x => genericPoint_mem_of_mem_open (hxV x)
  have ha : ∀ x, ∃ a : Γ(X, V x), X.presheaf.germ (V x) _ (hGenericMem x) a = f := fun x =>
    exists_section_of_mem_localRings (extended_coordinate_height_bounds x) (hGenericMem x) f (fun z hz => hf z (hVU x hz))
  choose a ha using ha
  have hcover : U ≤ iSup V := fun y hy => Opens.mem_iSup.2 ⟨⟨y, hy⟩, hxV _⟩
  have compat : TopCat.Presheaf.IsCompatible X.sheaf.1 V a := by
    intro i j
    have hij : genericPoint X ∈ V i ⊓ V j := Opens.mem_inf.2 ⟨hGenericMem i, hGenericMem j⟩
    apply germ_injective_of_isIntegral X (genericPoint X) hij
    exact ((X.presheaf.germ_res_apply _ _ hij (a i)).trans (ha i)).trans
      ((X.presheaf.germ_res_apply _ _ hij (a j)).trans (ha j)).symm
  obtain ⟨s, hs, -⟩ := X.sheaf.existsUnique_gluing' V U (fun x => homOfLE (hVU x)) hcover a
    compat
  let x₀ : U := ⟨_, hη⟩
  refine ⟨hη, s, ?_⟩
  exact (X.presheaf.germ_res_apply (homOfLE (hVU x₀)) _ (hGenericMem x₀) s).symm.trans
    ((congrArg (fun z => X.presheaf.germ (V x₀) _ (hGenericMem x₀) z) (hs x₀)).trans (ha x₀))

lemma exists_regular_denominator {U : X.Opens} (hU : IsAffineOpen U) (hη : genericPoint X ∈ U) (x : X)
    (hx : x ∈ U) (f : X.functionField) (hf : f ∈ localRing2 x) :
    ∃ s ∈ regularFunctions U, s ≠ 0 ∧ s⁻¹ ∈ localRing2 x ∧ s * f ∈ regularFunctions U := by
  have hp : hU.fromSpec (hU.primeIdealOf ⟨x, hx⟩) = x := hU.fromSpec_primeIdealOf ⟨x, hx⟩
  rw [← hp] at hf
  obtain ⟨a, s, hs, rfl⟩ := (mem_localRing_iff_exists_fraction hU hη _ (fromSpec_mem hU _) f).1 hf
  have hs0 := generic_germ_ne_zero_of_not_mem_prime hη _ s hs
  refine ⟨X.presheaf.germ U _ hη s, ⟨hη, s, rfl⟩, hs0, ?_, ?_⟩
  · rw [← hp]
    exact (mem_localRing_iff_exists_fraction hU hη _ (fromSpec_mem hU _) _).2 ⟨1, s, hs, by rw [map_one, one_mul]⟩
  · refine ⟨hη, a, ?_⟩
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ hs0, mul_one]

lemma exists_dominated_localRing {U : X.Opens} (hU : IsAffineOpen U) (hη : genericPoint X ∈ U)
    (W : ValuationSubring X.functionField) (hW : regularFunctions U ⊆ W) :
    ∃ x ∈ U, InvClosedOnUnits W (localRing2 x : Set X.functionField) := by
  let φ : Γ(X, U) →+* W :=
    (X.presheaf.germ U _ hη).hom.codRestrict W (fun a => hW ⟨hη, a, rfl⟩)
  let y : PrimeSpectrum Γ(X, U) := ⟨(IsLocalRing.maximalIdeal W).comap φ, inferInstance⟩
  have hMemIdealIff : ∀ a : Γ(X, U), a ∈ y.asIdeal ↔ W.valuation (X.presheaf.germ U _ hη a) < 1 :=
    fun a => W.valuation_lt_one_iff (φ a)
  have hle : ∀ a : Γ(X, U), W.valuation (X.presheaf.germ U _ hη a) ≤ 1 :=
    fun a => (W.valuation_le_one_iff _).2 (hW ⟨hη, a, rfl⟩)
  have hv1 : ∀ s : Γ(X, U), s ∉ y.asIdeal → W.valuation (X.presheaf.germ U _ hη s) = 1 :=
    fun s hs => le_antisymm (hle s) (not_lt.1 (fun h => hs ((hMemIdealIff s).2 h)))
  refine ⟨hU.fromSpec y, fromSpec_mem hU y, ?_, ?_⟩
  · intro g hg
    obtain ⟨a, s, hs, rfl⟩ := (mem_localRing_iff_exists_fraction hU hη y (fromSpec_mem hU y) g).1 hg
    show _ ∈ W
    rw [← W.valuation_le_one_iff, map_mul, map_inv₀, hv1 s hs, inv_one, mul_one]
    exact hle a
  · intro g hg h1
    obtain ⟨a, s, hs, rfl⟩ := (mem_localRing_iff_exists_fraction hU hη y (fromSpec_mem hU y) g).1 hg
    rw [map_mul, map_inv₀, hv1 s hs, inv_one, mul_one] at h1
    refine (mem_localRing_iff_exists_fraction hU hη y (fromSpec_mem hU y) _).2 ⟨s, a, fun ha => ?_, ?_⟩
    · exact absurd h1 ((hMemIdealIff a).1 ha).ne
    · rw [mul_inv, inv_inv, mul_comm]

lemma constant_mem_regularFunctions {R : Type} [CommRing R] (t : X ⟶ Spec (.of R)) {U : X.Opens}
    (hη : genericPoint X ∈ U) (a : R) : constants2 t a ∈ regularFunctions U :=
  ⟨hη, X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op (t.appTop ((Scheme.ΓSpecIso (.of R)).inv a)),
    (X.presheaf.germ_res_apply (homOfLE le_top : U ⟶ ⊤) _ hη _).trans rfl⟩

end regular_functions_and_affine_centres

theorem regular_functions_and_affine_centres : RegularFunctionsAndAffineCenters := by
  intro R _ X _ t U hη
  refine ⟨regular_functions_and_affine_centres.constant_mem_regularFunctions t hη, fun f => ⟨?_, regular_functions_and_affine_centres.exists_lift_of_compatible hη f⟩,
    fun hU => ⟨fun x hx f hf => regular_functions_and_affine_centres.exists_regular_denominator hU hη x hx f hf,
      fun W hW => regular_functions_and_affine_centres.exists_dominated_localRing hU hη W hW⟩⟩
  rintro ⟨h, a, rfl⟩ x hx
  exact ⟨X.presheaf.germ U x hx a, regular_functions_and_affine_centres.algebraMap_germ_eq_generic_germ hx h a⟩

end ArithmeticCore.SmoothCurveData
