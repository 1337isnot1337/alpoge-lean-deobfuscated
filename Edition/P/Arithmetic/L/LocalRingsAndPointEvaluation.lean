/- Reading edition
Establishes basic properties of local rings at scheme points, regularity on affine opens,
nonzero divisor equations, rational point evaluation homomorphisms, and integrality of
adjoined coordinates.
-/

module
public import P.Arithmetic.L.LocalAndAffineFrameStatements

@[expose] public section

namespace ArithmeticCore.Complete2
open AlgebraicGeometry CategoryTheory ArithmeticCore.V.SchemeSetting2

section Scheme
variable {X : Scheme.{0}} [IsIntegral X]

noncomputable def localRing2 (x : X) : Subring X.functionField := (algebraMap (X.presheaf.stalk x) X.functionField).range

theorem mem_local_ring_iff_is_regular_at {x : X} {f : X.functionField} : f ∈ localRing2 x ↔ IsRegularAt2 x f := Iff.rfl

theorem stalk_algebraMap_injective (x : X) : Function.Injective (algebraMap (X.presheaf.stalk x) X.functionField) :=
  IsFractionRing.injective _ _

theorem is_regular_at_generic_point (f : X.functionField) : IsRegularAt2 (genericPoint X) f := by
  refine ⟨f, ?_⟩
  change (X.presheaf.stalkSpecializes _).hom f = f
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

theorem genericPoint_mem_of_mem {U : X.Opens} {x : X} (hx : x ∈ U) : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).2 ⟨x, trivial, hx⟩

theorem exists_open_regular_of_regularAt {x : X} {f : X.functionField} (hf : IsRegularAt2 x f) :
    ∃ U : X.Opens, x ∈ U ∧ ∀ y ∈ U, IsRegularAt2 y f := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨U, hU, s, rfl⟩ := X.presheaf.exists_germ_eq a
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  exact ⟨U, hU, fun y hy => ⟨X.presheaf.germ U y hy s, (Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hy s).trans
    (Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hU s).symm⟩⟩

omit [IsIntegral X] in
theorem from_spec_mem {U : X.Opens} (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(X, U)) : hU.fromSpec p ∈ U := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec]
  exact ⟨p, rfl⟩

theorem is_regular_at_from_spec_iff {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] (p : PrimeSpectrum Γ(X, U))
    (y : X.functionField) : IsRegularAt2 (hU.fromSpec p) y ↔
      ∃ s ∉ p.asIdeal, X.germToFunctionField U s * y ∈ Set.range (X.germToFunctionField U) := by
  have hx : hU.fromSpec p ∈ U := from_spec_mem hU p
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec p, hx⟩
  have : IsLocalization p.asIdeal.primeCompl (X.presheaf.stalk (hU.fromSpec p)) :=
    hU.isLocalization_stalk' p hx
  have hcomp : ∀ f : Γ(X, U), algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField
      (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) f) = X.germToFunctionField U f :=
    fun f ↦ Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx f
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl z
    refine ⟨s, s.2, a, ?_⟩
    have h := congrArg (algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField)
      (IsLocalization.mk'_spec (X.presheaf.stalk (hU.fromSpec p)) a s)
    rw [map_mul, hcomp, hcomp] at h
    rw [mul_comm, h]
  · rintro ⟨s, hs, a, ha⟩
    let s' : p.asIdeal.primeCompl := ⟨s, hs⟩
    refine ⟨IsLocalization.mk' (X.presheaf.stalk (hU.fromSpec p)) a s', ?_⟩
    have h := congrArg (algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField)
      (IsLocalization.mk'_spec (X.presheaf.stalk (hU.fromSpec p)) a s')
    rw [map_mul, hcomp, hcomp] at h
    have hs0 : X.germToFunctionField U s ≠ 0 := by
      intro h0
      apply hs
      rw [(Scheme.germToFunctionField_injective X U).eq_iff' (map_zero _)] at h0
      rw [h0]
      exact p.asIdeal.zero_mem
    apply mul_right_cancel₀ hs0
    rw [h, ha, mul_comm]

theorem mem_range_germ_to_function_field_iff {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] (y : X.functionField) :
    y ∈ Set.range (X.germToFunctionField U) ↔ ∀ x ∈ U, IsRegularAt2 x y := by
  constructor
  · rintro ⟨f, rfl⟩ x hx
    exact ⟨X.presheaf.germ U x hx f,
      Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx f⟩
  · intro hy
    let I : Ideal Γ(X, U) :=
      { carrier := {a | X.germToFunctionField U a * y ∈ Set.range (X.germToFunctionField U)}
        add_mem' := by
          rintro a c ⟨a', ha⟩ ⟨c', hc⟩
          exact ⟨a' + c', by simp only [map_add, ha, hc, add_mul]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by
          rintro c a ⟨a', ha⟩
          exact ⟨c * a', by simp only [smul_eq_mul, map_mul, ha, mul_assoc]⟩ }
    have hI : I = ⊤ := by
      by_contra hNonzero
      obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hNonzero
      obtain ⟨s, hs, hsy⟩ := (is_regular_at_from_spec_iff hU ⟨m, hm.isPrime⟩ y).1
        (hy _ (from_spec_mem hU _))
      exact hs (hIm hsy)
    obtain ⟨c, hc⟩ : (1 : Γ(X, U)) ∈ I := hI ▸ Submodule.mem_top
    exact ⟨c, by simpa using hc⟩

end Scheme

namespace Variety2
variable {k : Type} [Field k] {V : Variety2 k} {x : V.X} {f g : V.K}

theorem isRegularAt_algebraMap (x : V.X) (c : k) : IsRegularAt2 x (algebraMap k V.K c) := by
  have : Nonempty (⊤ : V.X.Opens) := ⟨⟨x, trivial⟩⟩
  rw [V.algebraMap_eq]
  exact ⟨V.X.presheaf.germ ⊤ x trivial (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ V.toBase.appTop).hom c),
    Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) (U := ⊤) trivial _⟩

theorem isRegularAt_of_mem_adjoin {s : Set V.K} (hs : ∀ y ∈ s, IsRegularAt2 x y) (hf : f ∈ Algebra.adjoin k s) :
    IsRegularAt2 x f := by
  induction hf using Algebra.adjoin_induction with
  | mem y hy => exact hs y hy
  | algebraMap c => exact isRegularAt_algebraMap x c
  | add _ _ _ _ ha hb => exact (localRing2 x).add_mem ha hb
  | mul _ _ _ _ ha hb => exact (localRing2 x).mul_mem ha hb

theorem isUnitAt_algebraMap_iff {a : V.X.presheaf.stalk x} : IsUnitAt2 x (algebraMap _ V.K a) ↔ IsUnit a := by
  constructor
  · rintro ⟨h₀, -, b, hb⟩
    exact IsUnit.of_mul_eq_one b (stalk_algebraMap_injective x (by rw [map_mul, hb, mul_inv_cancel₀ h₀, map_one]))
  · rintro ⟨u, rfl⟩
    exact ⟨(u.isUnit.map _).ne_zero, ⟨_, rfl⟩, ↑u⁻¹, by simp⟩

theorem IsUnitAt2.mul (hf : IsUnitAt2 x f) (hg : IsUnitAt2 x g) : IsUnitAt2 x (f * g) :=
  ⟨mul_ne_zero hf.1 hg.1, (localRing2 x).mul_mem hf.2.1 hg.2.1, mul_inv f g ▸ (localRing2 x).mul_mem hf.2.2 hg.2.2⟩

theorem IsUnitAt2.inv2 (hf : IsUnitAt2 x f) : IsUnitAt2 x f⁻¹ := ⟨inv_ne_zero hf.1, hf.2.2, (inv_inv f).symm ▸ hf.2.1⟩

theorem Divisor2.eqn_ne_zero (D : V.Divisor2) (x : V.X) : D.eqn x ≠ 0 := by
  obtain ⟨U, hx, h⟩ := D.locally x
  exact fun h₀ => (h x hx).1 (by rw [h₀, zero_div])

namespace RationalPoint2
variable {F : Type} [Field F] [Algebra k F] (P : V.RationalPoint2 F)

theorem value_algebraMap_stalk (a : V.X.presheaf.stalk P.pt) : P.value2 (algebraMap _ V.K a) = P.eval a :=
  (stalk_algebraMap_injective P.pt).extend_apply _ _ a

theorem value_algebraMap (c : k) : P.value2 (algebraMap k V.K c) = algebraMap k F c := by
  obtain ⟨a, ha⟩ := isRegularAt_algebraMap P.pt c
  rw [← ha, value_algebraMap_stalk, P.eval_const c a ha]

theorem value_add5 (hf : IsRegularAt2 P.pt f) (hg : IsRegularAt2 P.pt g) : P.value2 (f + g) = P.value2 f + P.value2 g := by
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro hf hg
  rw [← map_add, value_algebraMap_stalk, value_algebraMap_stalk, value_algebraMap_stalk, map_add]

theorem value_mul7 (hf : IsRegularAt2 P.pt f) (hg : IsRegularAt2 P.pt g) : P.value2 (f * g) = P.value2 f * P.value2 g := by
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro hf hg
  rw [← map_mul, value_algebraMap_stalk, value_algebraMap_stalk, value_algebraMap_stalk, map_mul]

theorem value_ne_zero_iff_isUnitAt : P.value2 f ≠ 0 ↔ IsUnitAt2 P.pt f := by
  by_cases hf : IsRegularAt2 P.pt f
  · obtain ⟨a, rfl⟩ := hf
    have := P.isLocalHom
    rw [value_algebraMap_stalk, isUnitAt_algebraMap_iff, ← isUnit_iff_ne_zero, isUnit_map_iff]
  · exact ⟨fun h => absurd (Function.extend_apply' _ _ _ hf) h, fun h => absurd h.2.1 hf⟩

theorem value_inv2 (hf : IsUnitAt2 P.pt f) : P.value2 f⁻¹ = (P.value2 f)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← P.value_mul7 hf.2.2 hf.2.1, inv_mul_cancel₀ hf.1, ← map_one (algebraMap k V.K), value_algebraMap, map_one]
end RationalPoint2
end Variety2

theorem ContainsCoords.mem_of_mem_adjoin {k K ι : Type} [Field k] [NumberField k] [Field K] [Algebra k K]
    {O : ValuationSubring K} {t : ι → K} (h : ContainsCoords O t) {f : K} (hf : f ∈ Algebra.adjoin k (Set.range t)) :
    f ∈ O := by
  induction hf using Algebra.adjoin_induction with
  | mem y hy => obtain ⟨j, rfl⟩ := hy; exact h.2 j
  | algebraMap c =>
    let ρ : ℚ →+* O := ((algebraMap k K).comp (algebraMap ℚ k)).codRestrict O fun q => by simpa using h.1 q
    have hc : IsIntegral O (algebraMap k K c) :=
      (Algebra.IsIntegral.isIntegral (R := ℚ) c).map_of_comp_eq ρ (algebraMap k K) (RingHom.ext fun _ => rfl)
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hc
    exact hy ▸ y.2
  | add _ _ _ _ ha hb => exact O.add_mem _ _ ha hb
  | mul _ _ _ _ ha hb => exact O.mul_mem _ _ ha hb

end ArithmeticCore.Complete2
