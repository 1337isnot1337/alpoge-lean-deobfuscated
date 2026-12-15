/- Reading edition
Identifies the centralizer algebra with period-compatible endomorphisms and constructs a
Galois action with finite image by transporting scaled endomorphisms through the torsion
parametrization.
-/

import P.AdditionalResults.L.LargeLibraryUmbrellaBundle
import P.AdditionalResults.C.ComplexMatrixRealizability
import P.AdditionalResults.P.PeriodMapDoubleCommutant
import P.AdditionalResults.F.FiniteOrbitsOfAlgebraicNumbers
import P.AdditionalResults.R.RationalProjectionsOfComplexStructures
import P.AdditionalResults.G.GaloisEquivarianceOfAlgebraicMaps
import P.AdditionalResults.L.LiftRationalMapsToMorphisms
import P.AdditionalResults.U.UniformizationScalarDescent
import P.AdditionalResults.T.TwoAdicRigidityFullLattice

open AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix Module
noncomputable section
namespace diagonalEqualizer.stepFiber

variable {K M : ComplexSubfield} {A B C : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {ε : ℚ → AlgNumbers} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : RatCharSpace (Fin g) →+ Hypotheses.GeometricPoint2 A}

def endAlgebra (Ω : Matrix (Fin g) (Fin g) ℂ) : Subalgebra ℚ (End ℚ (RatCharSpace (Fin g))) :=
  Subalgebra.centralizer ℚ {y | inPeriodMapCommutant Ω y}

theorem mem_centralizer_iff_period_compatible {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω) {u} : u ∈ endAlgebra Ω ↔ UniformizationHoms Ω u := by
  exact ⟨fun k => realizable_of_mem_double_commutant h fun y c => (k y c).symm, fun k y c => (c u k).symm⟩

theorem TorsionUniformization.isFullLattice_comap (h : TorsionUniformization A X π) {G : AddSubgroup (Hypotheses.GeometricPoint2 A)} [Finite G] : TwoAdicRigidity.IsFullLattice3 (G.comap π) := by
  obtain ⟨k, m, m₀, l⟩ := h.ker
  refine ⟨?_, fun a => ?_⟩
  · obtain ⟨-, b, -, hb⟩ := exists_compatible_integral_bases (n := Fin g)
    have c : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    refine (Submodule.fg_iff_addSubgroup_fg (AddSubgroup.toIntSubmodule (G.comap π))).1
      ((Submodule.fg_span (Set.finite_range fun i => (Nat.card G : ℚ)⁻¹ • b i)).of_le fun a p => ?_)
    choose z hz using hb (Nat.card G • a) (k (by
      rw [AddMonoidHom.mem_ker, map_nsmul]
      exact congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨π a, p⟩ : G)))))
    rw [← inv_smul_smul₀ c a, Nat.cast_smul_eq_nsmul, ← b.sum_repr (_ • a), Finset.smul_sum]
    refine sum_mem fun i _ => ?_
    rw [hz, smul_comm, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · obtain ⟨n, n₀, q⟩ := RationalLattice.exists_int_matrix_multiple a
    refine ⟨n * m, mul_ne_zero n₀ m₀, ?_⟩
    rw [AddSubgroup.mem_comap, mul_nsmul, l _ q]
    exact zero_mem G

def IsScaledGaloisConjugate (π : RatCharSpace (Fin g) →+ Hypotheses.GeometricPoint2 A) (σ : absoluteGaloisGroup K) (u u' : End ℚ (RatCharSpace (Fin g))) (N : ℕ) : Prop :=
  ∀ a a', σ • π a = π a' → σ • π (N • u a) = π (N • u' a')

section
variable {σ τ : absoluteGaloisGroup K} {u u' u'' v v' : End ℚ (RatCharSpace (Fin g))} {N N' : ℕ}

theorem IsScaledGaloisConjugate.left (h : IsScaledGaloisConjugate π σ u u' N) (n : ℕ) : IsScaledGaloisConjugate π σ u u' (N * n) := fun a a' e => by
  rw [mul_nsmul, mul_nsmul, map_nsmul, map_nsmul π n, smul_comm, h a a' e]

theorem IsScaledGaloisConjugate.right (h : IsScaledGaloisConjugate π σ u u' N) (n : ℕ) : IsScaledGaloisConjugate π σ u u' (n * N) := mul_comm N n ▸ h.left n

theorem IsScaledGaloisConjugate.add (h : IsScaledGaloisConjugate π σ u u' N) (k : IsScaledGaloisConjugate π σ v v' N) : IsScaledGaloisConjugate π σ (u + v) (u' + v') N := fun a a' e => by
  simp only [LinearMap.add_apply, map_add, smul_add, h a a' e, k a a' e]

theorem IsScaledGaloisConjugate.mul (h : IsScaledGaloisConjugate π σ u u' N) (k : IsScaledGaloisConjugate π σ v v' N') : IsScaledGaloisConjugate π σ (u * v) (u' * v') (N' * N) :=
  fun a a' e => by simpa only [End.mul_apply, mul_nsmul, map_nsmul u, map_nsmul u'] using h _ _ (k a a' e)

theorem TorsionUniformization.exists_galois_image_lift (h : TorsionUniformization A X π) (σ : absoluteGaloisGroup K) (a : RatCharSpace (Fin g)) : ∃ a', σ • π a = π a' := by
  obtain ⟨m, m₀, k⟩ := (h.isFullLattice_comap (G := ⊥)).full a
  refine (h.jet_block_map_eq_top _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, m₀.bot_lt, ?_⟩)).imp fun _ => Eq.symm
  rw [smul_comm, ← map_nsmul, show π (m • a) = 0 from k, smul_zero]

theorem TorsionUniformization.scaled_conjugate_comp (h : TorsionUniformization A X π) (p : IsScaledGaloisConjugate π σ u u' N) (q : IsScaledGaloisConjugate π τ u' u'' N) : IsScaledGaloisConjugate π (τ * σ) u u'' N :=
  fun a a' e => by
    obtain ⟨b, f⟩ := h.exists_galois_image_lift σ a
    rw [mul_smul, p a b f, q b a' (by rw [← f, ← mul_smul, e])]

theorem TorsionUniformization.scaled_conjugate_unique (h : TorsionUniformization A X π) (n : N ≠ 0) (n' : N' ≠ 0) (p : IsScaledGaloisConjugate π σ u u' N) (q : IsScaledGaloisConjugate π σ u u'' N') :
    u' = u'' := by
  have k (a) : (N * N') • (u' - u'') a ∈ intLattice (Fin g) := h.ker.1 (by
    obtain ⟨b, f⟩ := h.exists_galois_image_lift σ⁻¹ a
    have f : σ • π b = π a := by rw [← f, smul_inv_smul]
    rw [AddMonoidHom.mem_ker, LinearMap.sub_apply, nsmul_sub, map_sub, ← p.left N' b a f, q.right N b a f,
      sub_self])
  obtain ⟨-, b, -, hb⟩ := exists_compatible_integral_bases (n := Fin g)
  refine sub_eq_zero.1 (LinearMap.ext fun a => b.ext_elem fun i => by_contra fun z => ?_)
  rw [LinearMap.zero_apply, map_zero, Finsupp.zero_apply] at z
  obtain ⟨w, e⟩ := hb _ (k ((2 * (N * N' : ℕ) * b.repr ((u' - u'') a) i : ℚ)⁻¹ • a)) i
  have c : ((N * N' : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero n n')
  rw [map_nsmul, map_smul (u' - u''), map_smul b.repr, Finsupp.smul_apply, Finsupp.smul_apply, nsmul_eq_mul, smul_eq_mul] at e
  have : (2 * w : ℚ) = 1 := by
    rw [← e]
    field_simp
  have : 2 * w = 1 := by exact_mod_cast this
  omega

theorem TorsionUniformization.exists_scale_preserving_kernel (h : TorsionUniformization A X π) (u : End ℚ (RatCharSpace (Fin g))) : ∃ N : ℕ, N ≠ 0 ∧ ∀ a, π a = 0 → π (N • u a) = 0 := by
  obtain ⟨k, m, m₀, l⟩ := h.ker
  obtain ⟨n, n₀, q⟩ := exists_int_matrix_multiple u
  exact ⟨n * m, mul_ne_zero n₀ m₀, fun a e => by rw [mul_nsmul, l _ (q a (k e))]⟩

theorem TorsionUniformization.exists_conjugates_and_finite_support (h : TorsionUniformization A X π) (l : u ∈ endAlgebra X.Ω) (n : N ≠ 0) (k : ∀ a, π a = 0 → π (N • u a) = 0) :
    (∀ σ, ∃ u' ∈ endAlgebra X.Ω, IsScaledGaloisConjugate π σ u u' N) ∧ ∃ S : Finset AlgNumbers, ∀ σ : absoluteGaloisGroup K, (∀ z ∈ S, σ.1 z = z) →
      IsScaledGaloisConjugate π σ u u N := by
  obtain ⟨φ, p, q⟩ := h.curve_valuation_ratio_cases h (ψ := N • u) ((mem_centralizer_iff_period_compatible X.hFinMod.sg).1 (nsmul_mem l N)) k
  refine ⟨fun σ => ?_, (GaloisDescent2.exists_finset_galois_equivariant p).imp fun S r σ f a a' e => ?_⟩
  · obtain ⟨ψ, r, t⟩ := h.ratio_scalar_descends h (GaloisDescent2.isAlgebraic_galois_conjugate p σ)
    refine ⟨(N : ℚ)⁻¹ • ψ, (endAlgebra X.Ω).smul_mem ((mem_centralizer_iff_period_compatible X.hFinMod.sg).2 r) _, fun a a' e => ?_⟩
    rw [LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℚ N (_ • _), smul_inv_smul₀ (Nat.cast_ne_zero.2 n), ← t,
      ← e]
    change _ = σ • φ (σ⁻¹ • σ • π a)
    rw [inv_smul_smul, q]
    rfl
  · change σ • π ((N • u) a) = π ((N • u) a')
    rw [← q, ← q, ← e, r σ f]

end

theorem TorsionUniformization.act2 (h : TorsionUniformization A X π) : ∃ α : absoluteGaloisGroup K →* (endAlgebra X.Ω ≃ₐ[ℚ] endAlgebra X.Ω), Finite α.range ∧
    ∀ σ (u : endAlgebra X.Ω), (∀ a, π a = 0 → π (u.1 a) = 0) →
      ∀ a a', σ • π a = π a' → σ • π (u.1 a) = π ((α σ u).1 a') := by
  choose N n k using fun u : endAlgebra X.Ω => h.exists_scale_preserving_kernel u.1
  choose f m r using fun σ (u : endAlgebra X.Ω) => (h.exists_conjugates_and_finite_support u.2 (n u) (k u)).1 σ
  have eq {σ} {u u' : endAlgebra X.Ω} {N'} (n' : N' ≠ 0) (p : IsScaledGaloisConjugate π σ u.1 u'.1 N') : (⟨f σ u, m σ u⟩ : endAlgebra X.Ω) = u' :=
    Subtype.ext (h.scaled_conjugate_unique (n u) n' (r σ u) p)
  let F (σ) : endAlgebra X.Ω →+* endAlgebra X.Ω :=
    { toFun := fun u => ⟨f σ u, m σ u⟩
      map_one' := eq one_ne_zero fun a a' e => by simpa using e
      map_zero' := eq one_ne_zero fun a a' _ => by simp
      map_mul' := fun u v => eq (mul_ne_zero (n v) (n u)) ((r σ u).mul (r σ v))
      map_add' := fun u v => eq (mul_ne_zero (n u) (n v)) (((r σ u).left _).add ((r σ v).right _)) }
  let F' : absoluteGaloisGroup K →* endAlgebra X.Ω →ₐ[ℚ] endAlgebra X.Ω :=
    { toFun := fun σ => (F σ).toRatAlgHom
      map_one' := AlgHom.ext fun u => eq (n u) fun a a' e => by
        have := k u (a - a') (by rw [map_sub, ← e, one_smul, sub_self])
        rwa [map_sub, nsmul_sub, map_sub, sub_eq_zero, ← one_smul (absoluteGaloisGroup K) (π _)] at this
      map_mul' := fun σ τ => AlgHom.ext fun u => eq (mul_ne_zero (n u) (n (F τ u)))
        (h.scaled_conjugate_comp ((r τ u).left _) ((r σ (F τ u)).right _)) }
  let α := (AlgEquiv.algHomUnitsEquiv ℚ (endAlgebra X.Ω)).toMonoidHom.comp F'.toHomUnits
  refine ⟨α, ?_, fun σ u i a a' e => ?_⟩
  · classical
    let b := Module.finBasis ℚ (endAlgebra X.Ω)
    choose S hS using fun i => (h.exists_conjugates_and_finite_support (b i).2 (n _) (k _)).2
    let T := Finset.univ.biUnion S
    let ρ (σ : absoluteGaloisGroup K) (z : T) : AlgNumbers := σ.1 z
    have hFactors : Function.FactorsThrough α ρ := fun σ τ e => by
      rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
      refine AlgEquiv.toLinearMap_injective (b.ext fun i => eq (n _) (hS i _ fun z p => ?_))
      exact σ.1.symm_apply_eq.2 (congrFun e ⟨z, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, p⟩⟩).symm
    refine (((Set.Finite.pi' fun z : T => AlgebraicDynamics.W.AlgebraicOrbits.finite_orbit_of_algebraic (K := K) z).image (Function.extend ρ α 1)).subset ?_).to_subtype
    rintro _ ⟨σ, rfl⟩
    exact ⟨ρ σ, fun z => ⟨σ, rfl⟩, hFactors.extend_apply _ σ⟩
  · obtain ⟨u', p, q⟩ := (h.exists_conjugates_and_finite_support (N := 1) u.2 one_ne_zero (by simpa using i)).1 σ
    rw [show α σ u = ⟨u', p⟩ from eq one_ne_zero q]
    simpa using q a a' e

end diagonalEqualizer.stepFiber

end
