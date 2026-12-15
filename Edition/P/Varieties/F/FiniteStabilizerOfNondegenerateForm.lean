/- Reading edition
Builds a field quotient of sequences detecting infinitely many zeros and shows that a form
with nonzero transversal determinant has only finitely many linear symmetries in
characteristic zero.
-/

import P.Varieties.B.BoundedHeightStabilizingMatrix

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.D.StabilizerFiniteness
open MvPolynomial hiding funext

theorem exists_ultraproduct_hom (L : Type) [Field L] : ∃ (K : Type) (_ : Field K) (π : (ℕ → L) →+* K), ∀ a, π a = 0 → {n | a n = 0}.Infinite :=
  ⟨Filter.Germ (Filter.hyperfilter ℕ : Filter ℕ) L, inferInstance, Filter.Germ.coeRingHom _, fun _ h f => f.notMem_hyperfilter (Filter.Germ.coe_eq.1 h)⟩

theorem finite_stabilizer_of_det_ne_zero (hAction13 : ActionLaws) (hSmoothHyp2 : SmoothHypersurfaces2.DerivationCriteria) {s N : ℕ} {L : Type} [Field L] [CharZero L] {F : MultiForm s N L} {I : Fin N × Fin N → CoordIndex s N →₀ ℕ} (t : (jacobianCoeffMatrix I F).det ≠ 0) :
    {g : GL (Fin N) L | linearSubst4 g.val F = F}.Finite := by
  suffices ∀ i j, ((fun g : GL (Fin N) L => g.val i j) '' {g | linearSubst4 g.val F = F}).Finite from .of_finite_image (f := Units.val)
    ((Set.Finite.pi' fun i => Set.Finite.pi' (this i)).subset (Set.forall_mem_image.2 fun g m i j => ⟨g, m, rfl⟩)) Units.val_injective.injOn
  intro i j
  by_contra inf
  choose g g1 g2 using fun n => (Set.Infinite.natEmbedding _ inf n).2
  have inj : Function.Injective fun n => (g n).val i j := fun a b e => (Set.Infinite.natEmbedding _ inf).injective (Subtype.ext ((g2 a).symm.trans (e.trans (g2 b))))
  obtain ⟨K, _, π, hπ⟩ := exists_ultraproduct_hom L
  obtain ⟨G, hG⟩ : ∃ G : Matrix (Fin N) (Fin N) (ℕ → L), ∀ n, G.map (Pi.evalRingHom (fun _ => L) n) = (g n).val := ⟨fun a b n => (g n).val a b, fun _ => rfl⟩
  let _ := (π.comp (algebraMap L (ℕ → L))).toAlgebra
  have := charZero_of_injective_algebraMap (algebraMap L K).injective
  have e1 : linearSubst4 G (map (algebraMap L (ℕ → L)) F) = map (algebraMap L (ℕ → L)) F := MvPolynomial.ext _ _ fun α => funext fun n => by
    have := ((hAction13 s N _ (map (algebraMap L (ℕ → L)) F)).2.2.2.2.2.1 L (Pi.evalRingHom (fun _ => L) n)).1 G
    rw [hG, map_map, show (Pi.evalRingHom (fun _ => L) n).comp (algebraMap L (ℕ → L)) = RingHom.id L from rfl, map_id, show linearSubst4 (g n).val F = F from g1 n] at this
    rw [coeff_map]
    exact (coeff_map (Pi.evalRingHom (fun _ => L) n) _ α).symm.trans (congrArg (·.coeff α) this)
  obtain ⟨γ, hγ⟩ := (Matrix.isUnit_iff_isUnit_det (G.map π)).2 (Ne.isUnit fun z => (hπ _ ((π.map_det G).trans z)).nonempty.elim fun n q =>
    (g n).det_ne_zero (hG n ▸ ((Pi.evalRingHom (fun _ => L) n).map_det G).symm.trans q))
  have e2 := ((hAction13 s N _ (map (algebraMap L (ℕ → L)) F)).2.2.2.2.2.1 K π).1 G
  rw [e1, map_map, ← hγ] at e2
  have al := ((hSmoothHyp2 L K).1 ∅ (γ.val i j)).2 fun D _ => by
    have z : derivCoeffs2 (D.restrictScalars ℚ) (map (π.comp (algebraMap L (ℕ → L))) F) = 0 := MvPolynomial.ext _ _ fun α =>
      (((hAction13 s N K _).2.2.2.2.2.2.2.2.2 ℚ _).1 α).trans ((congrArg _ (coeff_map _ _ _)).trans (D.map_algebraMap _))
    exact congrFun (congrFun (BoundedStabilizingMatrixProof.map_derivation_eq_zero_of_coeffs hAction13 γ (I := I) (by
      rw [((hAction13 s N L F).2.2.2.2.2.1 K _).2.2.1]
      exact (RingHom.map_det _ _).symm.trans_ne ((map_ne_zero _).2 t)) _ z (e2 ▸ z)) i) j
  rw [IntermediateField.adjoin_empty, hγ] at al
  obtain ⟨P, p0, hP⟩ := al.restrictScalars L
  refine hπ (P.aeval (G i j)) ((Polynomial.hom_eval₂ P _ π _).trans hP) ((P.finite_setOf_isRoot p0).preimage inj.injOn |>.subset fun n q => ?_)
  have := Polynomial.hom_eval₂ P (algebraMap L (ℕ → L)) (Pi.evalRingHom (fun _ => L) n) (G i j)
  rw [show Pi.evalRingHom (fun _ => L) n (G i j) = (g n).val i j from congrFun (congrFun (hG n) i) j] at this
  exact this.symm.trans q

end ProjectiveVarieties2.D.StabilizerFiniteness
