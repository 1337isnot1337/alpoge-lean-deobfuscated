/- Reading edition
Builds a Cartier divisor from a locally principal normal crossings ideal sheaf by germs of
local generators, showing generator ratios are units and support matches non-invertibility
of the generator.
-/

module
public import P.Arithmetic.P.ProjectiveModelDivisorStatements
public import P.Arithmetic.L.LocalRingsAndPointEvaluation

@[expose] public section

namespace ArithmeticCore.Complete2
open AlgebraicGeometry CategoryTheory ArithmeticCore.V.SchemeSetting2 Variety2

namespace NormalCrossingDivisorReduction

section Scheme
variable {X : Scheme.{0}} [IsIntegral X] {D : X.IdealSheafData}

omit [IsIntegral X] in
private theorem exists_affine_principal_ideal (hD : IsStrictNormalCrossingsDivisor D) (x : X) :
    ∃ (U : X.affineOpens) (_ : x ∈ U.1) (g : Γ(X, U.1)), D.ideal U = Ideal.span {g} := by
  obtain ⟨-, U, hx, n, f, J, -, hIndexJ⟩ := hD x
  exact ⟨U, hx, _, hIndexJ⟩

private theorem genericPoint_not_mem_support (hD : IsStrictNormalCrossingsDivisor D) : genericPoint X ∉ D.support := by
  obtain ⟨-, U, hU, n, f, J, ⟨-, hdim⟩, hIndexJ⟩ := hD (genericPoint X)
  have hn : n = 0 := by
    have h0 : ringKrullDim (X.presheaf.stalk (genericPoint X)) = 0 :=
      ringKrullDim_eq_zero_of_field X.functionField
    rw [h0] at hdim
    exact_mod_cast hdim
  subst hn
  rw [Finset.eq_empty_of_isEmpty J, Finset.prod_empty, Ideal.span_singleton_one] at hIndexJ
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hU, Scheme.mem_zeroLocus_iff]
  intro h
  exact h 1 (by rw [SetLike.mem_coe, hIndexJ]; exact Submodule.mem_top)
    (by rwa [X.basicOpen_of_isUnit isUnit_one])

private theorem germ_generator_ne_zero (hD : IsStrictNormalCrossingsDivisor D) {U : X.affineOpens} {g : Γ(X, U.1)}
    (hg : D.ideal U = Ideal.span {g}) {x : X} (hx : x ∈ U.1) :
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U.1 x hx g) ≠ 0 := by
  have : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  intro h
  rw [Scheme.algebraMap_germ_eq_germToFunctionField] at h
  have hg0 : g = 0 := Scheme.germToFunctionField_injective X U.1 (by rw [h, map_zero])
  apply genericPoint_not_mem_support hD
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (genericPoint_mem_of_mem hx), Scheme.mem_zeroLocus_iff]
  intro f hf
  rw [SetLike.mem_coe, hg, hg0, Ideal.mem_span_singleton'] at hf
  obtain ⟨c, rfl⟩ := hf
  rw [mul_zero, Scheme.basicOpen_zero]
  exact id

private theorem germ_algebraMap_independent {U : X.Opens} (s : Γ(X, U)) {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx s) =
      algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.germ U y hy s) := by
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField, Scheme.algebraMap_germ_eq_germToFunctionField]

omit [IsIntegral X] in
private theorem germ_generator_dvd {U W : X.affineOpens} {g : Γ(X, U.1)} {h : Γ(X, W.1)}
    (hg : D.ideal U = Ideal.span {g}) (hh : D.ideal W = Ideal.span {h}) {x : X} (hxU : x ∈ U.1)
    (hxW : x ∈ W.1) :
    ∃ c : X.presheaf.stalk x, X.presheaf.germ U.1 x hxU g = c * X.presheaf.germ W.1 x hxW h := by
  obtain ⟨f, f', hff', hxf⟩ := exists_basicOpen_le_affine_inter U.2 W.2 x ⟨hxU, hxW⟩
  have hBasicLeU : X.affineBasicOpen f ≤ U := X.affineBasicOpen_le f
  have hBasicLeW : X.affineBasicOpen f ≤ W := by
    change X.basicOpen f ≤ W.1
    rw [hff']
    exact X.basicOpen_le f'
  have hU' := D.map_ideal hBasicLeU
  have hW' := D.map_ideal hBasicLeW
  rw [hg, Ideal.map_span, Set.image_singleton] at hU'
  rw [hh, Ideal.map_span, Set.image_singleton] at hW'
  have hmem := hU'.le.trans hW'.ge (Ideal.mem_span_singleton_self _)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hmem
  refine ⟨X.presheaf.germ (X.affineBasicOpen f).1 x hxf c, ?_⟩
  have := congrArg (X.presheaf.germ (X.affineBasicOpen f).1 x hxf) hc
  simp only [map_mul] at this
  convert this.symm using 2 <;> exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm

omit [IsIntegral X] in
private theorem mem_support_iff_not_isUnit_germ {U : X.affineOpens} {g : Γ(X, U.1)}
    (hg : D.ideal U = Ideal.span {g}) {x : X} (hx : x ∈ U.1) : x ∈ D.support ↔ ¬ IsUnit (X.presheaf.germ U.1 x hx g) := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hx, Scheme.mem_zeroLocus_iff, hg,
    ← X.mem_basicOpen g x hx]
  constructor
  · exact fun H => H g (Ideal.mem_span_singleton_self g)
  · intro H f hf hxf
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hf
    rw [X.basicOpen_mul] at hxf
    exact H hxf.2

end Scheme

private theorem generator_ratio_isUnit {k : Type} [Field k] {V : Variety2 k} {D : V.X.IdealSheafData}
    (hD : IsStrictNormalCrossingsDivisor D) {U W : V.X.affineOpens} {g : Γ(V.X, U.1)} {h : Γ(V.X, W.1)}
    (hg : D.ideal U = Ideal.span {g}) (hh : D.ideal W = Ideal.span {h}) {x : V.X} (hxU : x ∈ U.1)
    (hxW : x ∈ W.1) :
    IsUnitAt2 x (algebraMap _ V.K (V.X.presheaf.germ U.1 x hxU g) /
      algebraMap _ V.K (V.X.presheaf.germ W.1 x hxW h)) := by
  have ha := germ_generator_ne_zero hD hg hxU
  have hb := germ_generator_ne_zero hD hh hxW
  obtain ⟨c, hc⟩ := germ_generator_dvd hg hh hxU hxW
  obtain ⟨d, hd⟩ := germ_generator_dvd hh hg hxW hxU
  refine ⟨div_ne_zero ha hb, ⟨c, ?_⟩, ⟨d, ?_⟩⟩
  · rw [eq_div_iff hb, ← map_mul, ← hc]
  · rw [inv_div, eq_div_iff ha, ← map_mul, ← hd]

end NormalCrossingDivisorReduction

open NormalCrossingDivisorReduction in
theorem normal_crossing_divisor_exists : NormalCrossingDivisorReduction := by
  intro hLocalCover k _ V D hD
  choose U hU g hg using exists_affine_principal_ideal hD
  let D' : V.Divisor2 :=
    { eqn := fun x => algebraMap _ V.K (V.X.presheaf.germ (U x).1 x (hU x) (g x))
      locally := fun x => ⟨(U x).1, hU x, fun y hy => by
        rw [germ_algebraMap_independent (g x) (hU x) hy]
        exact generator_ratio_isUnit hD (hg x) (hg y) hy (hU y)⟩ }
  refine ⟨D', fun W h x hx hW => generator_ratio_isUnit hD hW (hg x) hx (hU x), ?_, ?_⟩
  · refine hLocalCover k V D' V.X (𝟙 V.X) D (fun y => ⟨y, rfl⟩) hD fun y =>
      ⟨V.X.presheaf.germ (U y).1 y (hU y) (g y), U y, hU y, rfl, ?_⟩
    rw [hg y, Ideal.map_span, Set.image_singleton, Scheme.Hom.stalkMap_id]
    rfl
  · ext x
    change ¬ IsUnitAt2 x (algebraMap _ V.K (V.X.presheaf.germ (U x).1 x (hU x) (g x))) ↔ _
    rw [isUnitAt_algebraMap_iff, SetLike.mem_coe, mem_support_iff_not_isUnit_germ (hg x) (hU x)]

end ArithmeticCore.Complete2
