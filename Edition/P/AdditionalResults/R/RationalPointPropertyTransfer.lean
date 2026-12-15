/- Reading edition
Shows that the property of finitely generated subalgebras admitting base-valued points
passes along algebra maps and towers, and derives relative algebraic closedness and
algebraicity results from it.
-/

import P.AdditionalResults.W.WronskianCertificatesAndFiberPowerCriteria

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.LangFieldBounds
open IntermediateField Set GT
variable {k Ω R : Type} [Field k] [Field Ω] [Field R]

theorem nonempty_point_of_hom_to_pointed [Algebra k Ω] [Algebra k R] (h : HasPointsOnFGSubalgebras k Ω) {S : Finset R} (ψ : Algebra.adjoin k (S : Set R) →ₐ[k] Ω) : Nonempty (Algebra.adjoin k (S : Set R) →ₐ[k] k) := by
  obtain ⟨T, e⟩ := ((Subalgebra.fg_top _).2 (Subalgebra.fg_adjoin_finset (R := k) S)).map ψ
  exact (h T).map fun χ => χ.comp (ψ.codRestrict _ fun x => e.ge ⟨x, trivial, rfl⟩)
theorem hasPoints_of_algHom [Algebra k Ω] [Algebra k R] (j : R →ₐ[k] Ω) (h : HasPointsOnFGSubalgebras k Ω) : HasPointsOnFGSubalgebras k R := fun _ => nonempty_point_of_hom_to_pointed h (j.comp (Subalgebra.val _))
theorem hasPoints_trans [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] (a : HasPointsOnFGSubalgebras k Ω) (b : HasPointsOnFGSubalgebras Ω R) : HasPointsOnFGSubalgebras k R := fun S => by
  obtain ⟨φ⟩ := b S
  have m : ∀ x : Algebra.adjoin k (S : Set R), algebraMap _ R x ∈ Algebra.adjoin Ω (S : Set R) := fun x =>
    (Algebra.adjoin_le Algebra.subset_adjoin : Algebra.adjoin k (S : Set R) ≤ (Algebra.adjoin Ω (S : Set R)).restrictScalars k) x.2
  obtain ⟨f, e⟩ : ∃ f : Algebra.adjoin k (S : Set R) →+* Algebra.adjoin Ω (S : Set R), ∀ c, f (algebraMap k _ c) = algebraMap Ω _ (algebraMap k Ω c) :=
    ⟨(algebraMap _ R).codRestrict _ m, fun c => Subtype.ext (IsScalarTower.algebraMap_apply k Ω R c)⟩
  exact nonempty_point_of_hom_to_pointed a ⟨φ.toRingHom.comp f, fun c => (congrArg φ (e c)).trans (φ.commutes _)⟩
theorem relAlgClosed_of_hasPoints [Algebra Ω R] (h : HasPointsOnFGSubalgebras Ω R) : FinitenessOverClosure Ω R := fun a al => by
  obtain ⟨φ⟩ := h {a}
  obtain ⟨b, e⟩ : ∃ b : Algebra.adjoin Ω (({a} : Finset R) : Set R), (Subalgebra.val _) b = a := ⟨⟨a, Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_singleton_self a))⟩, rfl⟩
  have z : Polynomial.aeval b (minpoly Ω a) = 0 := Subtype.ext ((Polynomial.aeval_algHom_apply (Subalgebra.val _) b _).symm.trans ((congrArg (Polynomial.aeval · (minpoly Ω a)) e).trans (minpoly.aeval Ω a)))
  have r : (minpoly Ω a).IsRoot (φ b) := by
    rw [Polynomial.IsRoot, ← Polynomial.coe_aeval_eq_eval, Polynomial.aeval_algHom_apply, z, map_zero]
  exact mem_bot.2 (minpoly.mem_range_of_degree_eq_one Ω a (Polynomial.degree_eq_one_of_irreducible_of_root (minpoly.irreducible al.isIntegral) r))

theorem isAlgebraic_transfer (pow : GenericCompositumExists) (highFiber : HighFiberPowerGeneralType) [CharZero k] [CharZero Ω] [Algebra k Ω] [Algebra Ω R]
    (holdsLocal : ∀ (W : Type) [Field W] [Algebra k W], GeneralType2 k W → HasPointsOnFGSubalgebras k W → Algebra.IsAlgebraic k W) (a : HasPointsOnFGSubalgebras k Ω) (b : HasPointsOnFGSubalgebras Ω R) (g : GeneralType2 Ω R) : Algebra.IsAlgebraic Ω R := by
  let _ : Algebra k R := ((algebraMap Ω R).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω R := .of_algebraMap_eq' rfl
  obtain ⟨n, h⟩ := highFiber k Ω R (relAlgClosed_of_hasPoints b) g
  obtain ⟨L, _, _, ι, p⟩ := pow.1 Ω R g.1 (Fin (n + 1))
  let _ : Algebra k L := ((algebraMap Ω L).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω L := .of_algebraMap_eq' rfl
  obtain ⟨W, hW, al⟩ := h (n + 1) n.le_succ L ι p
  have w := holdsLocal W hW (hasPoints_of_algHom W.val (hasPoints_trans a ((pow.2 Ω R g.1 (relAlgClosed_of_hasPoints b) L _ ι p).2.2.1 b)))
  have := isAlgebraic_adjoin (K := Ω) (S := (W : Set L)) fun x m => (((w.1 ⟨x, m⟩).algHom W.val).tower_top Ω).isIntegral
  have := Algebra.IsAlgebraic.trans Ω (adjoin Ω (W : Set L)) L
  exact .of_injective (ι 0) (ι 0).injective

theorem companion_and_general_type_eq_bot (pow : UniformBounds2.GenericCompositumExists) (highFiber : UniformBounds2.HighFiberPowerGeneralType) (holdsLocal : UniformBounds2.GeneralTypeWithPointsAlgebraic) : UniformBounds2.ChartFieldsNoGeneralTypeSubfields := by
  intro Ω R _ _ _ _ _ a b
  refine ⟨relAlgClosed_of_hasPoints b, fun C g => eq_bot_iff.2 fun x m => relAlgClosed_of_hasPoints b x (((isAlgebraic_transfer pow highFiber (fun W _ i => ?_) a (hasPoints_of_algHom C.val b) g).1 ⟨x, m⟩).algHom C.val)⟩
  have := charZero_of_injective_algebraMap (algebraMap ℚ W).injective
  obtain rfl := Subsingleton.elim i DivisionRing.toRatAlgebra
  exact holdsLocal W
end UniformBounds2.LangFieldBounds
