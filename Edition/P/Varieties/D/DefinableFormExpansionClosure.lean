/- Reading edition
Proves scaled homogeneous expansions are stable under congruence, variables, constants,
sums and substitution, then extends them to determinant forms, coordinate specializations,
linear changes and derivation actions.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Hypersurfaces.D.DefinabilityApiReexports

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.E.degreeData2
open MvPolynomial Complexes Complexes.FirstOrder3 Complexes.IndexedDefinability SmoothHypersurfaces2.Vojta.DefinabilityApi
section
variable (K : GaloisBasis) (P : PolynomialClosureLaws) {Γ Δ : EncodedContext} {V J : Γ.α → Type} [∀ a, NatCoded (V a)] [∀ a, NatCoded (J a)]
  {A B : ∀ a, MvPolynomial (V a) ℂ} {G : ∀ a, J a → MvPolynomial (V a) ℂ}

theorem expansion_congr (h : IsDefinablePolynomialFamily Γ A) (e : ∀ a, B a = A a) : IsDefinablePolynomialFamily Γ B := (funext e : B = A) ▸ h
theorem rename_eq_aeval_X2 {σ τ : Type} (f : σ → τ) (p : MvPolynomial σ ℂ) : rename f p = aeval (fun i => (X (f i) : MvPolynomial τ ℂ)) p :=
  DFunLike.congr_fun (algHom_ext fun i => by rw [rename_X, aeval_X] : rename f = aeval fun i => (X (f i) : MvPolynomial τ ℂ)) p
include K in
theorem isWindowWeight_of_pullbacks (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ j : ∀ b, J (σ b), Datum2 Δ j → IsDefinablePolynomialFamily Δ fun b => G (σ b) (j b)) : HasScaledHomogeneousFamily Γ G :=
  h _ _ (index_projection_morphism K Γ J) _ (isIndex_snd K Γ J)
include K in
theorem expansion_comp_selfMap {σ : Δ.α → Γ.α} (m : HomogeneousSelfMap Γ Δ σ) (h : HasScaledHomogeneousFamily Γ G) {j : ∀ b, J (σ b)} (hj : Datum2 Δ j) : IsDefinablePolynomialFamily Δ fun b => G (σ b) (j b) :=
  (isPolynomial_pullback K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
variable [∀ a, Fintype (V a)] (t : IsPrimrecBoundedIndex Γ V)
include P t
theorem expansion_X {i : ∀ a, V a} (h : Datum2 Γ i) : IsDefinablePolynomialFamily Γ fun a => (X (i a) : MvPolynomial (V a) ℂ) := (P.1 Γ V t).1 i h
theorem hasScaledHomogeneousExpansion_C {F : Γ.α → ℂ} (h : AdmissibleSubspaceSequence Γ F) : IsDefinablePolynomialFamily Γ fun a => (C (F a) : MvPolynomial (V a) ℂ) := (P.1 Γ V t).2.1 F h
theorem hasScaledHomogeneousExpansion_add (h : IsDefinablePolynomialFamily Γ A) (h' : IsDefinablePolynomialFamily Γ B) : IsDefinablePolynomialFamily Γ fun a => A a + B a := ((P.1 Γ V t).2.2.1 A B h h').1
variable [∀ a, Fintype (J a)] (t' : IsPrimrecBoundedIndex Γ J)
include t'
theorem expansion_sum (h : HasScaledHomogeneousFamily Γ G) : IsDefinablePolynomialFamily Γ fun a => ∑ j, G a j := ((P.1 Γ V t).2.2.2.2 J G t' h).1
theorem expansion_aeval (h : HasScaledHomogeneousFamily Γ G) {f : ∀ a, MvPolynomial (J a) ℂ} (hf : IsDefinablePolynomialFamily Γ f) : IsDefinablePolynomialFamily Γ fun a => aeval (G a) (f a) :=
  ((P.1 Γ V t).2.2.2.2 J G t' h).2.2.1 f hf
end

variable (K : GaloisBasis) (P : PolynomialClosureLaws) {Γ : EncodedContext} {s N : Γ.α → ℕ} (hs : bigN Γ s) (hN : bigN Γ N)
include K hs hN
theorem wittCoordIdx_definable : IsPrimrecBoundedIndex Γ fun a => CoordIndex (s a) (N a) := lift6 K (sort_fin2 K (isNat_add2 K hs (constants6 1))) (sort_fin2 K hN)
include P

theorem expansion_det_form {G : ∀ a, Fin (s a + 1) → Poly2 (N a) ℂ} (hG : HasScaledHomogeneousFamily Γ G) : IsDefinablePolynomialFamily Γ fun a => determinantForm (G a) :=
  (P.1 Γ _ (wittCoordIdx_definable K hs hN)).2.2.2.1 (fun a => s a + 1) (fun a u => rename (fun i => (u.2, i)) (G a u.1)) (isNat_add2 K hs (constants6 1))
    (isWindowWeight_of_pullbacks K fun Δ σ m u hu => expansion_congr (expansion_aeval P (hOrth3 K m (wittCoordIdx_definable K hs hN)) (hOrth3 K m (sort_fin2 K hN)) (G := fun b i => X ((u b).2, i))
      (isWindowWeight_of_pullbacks K fun _ _ m' _ hi => expansion_X P (hOrth3 K (computable_comp3 K m m') (wittCoordIdx_definable K hs hN)) (hCofWeight K (hSizeBound17 K m' (isIndex_prod_components K hu).2) hi))
      (expansion_comp_selfMap K m hG (isIndex_prod_components K hu).1)) fun _ => rename_eq_aeval_X2 _ _)

attribute [local irreducible] matrixAction2 linearSubst4 specializeForm IsDefinablePolynomialFamily AdmissibleSubspaceSequence IsFormula Datum2 IsPrimrecBoundedIndex
variable {F : ∀ a, MultiForm (s a) (N a) ℂ} (hF : IsDefinablePolynomialFamily Γ F)
include hF

theorem expansion_coord_specialization {z : ∀ a, CoordIndex (s a) (N a) → ℂ} (hz : Vec2 Γ z) : IsDefinablePolynomialFamily Γ fun a => specializeForm (F a) (z a) := by
  refine expansion_congr (expansion_aeval P (sort_fin2 K hN) (wittCoordIdx_definable K hs hN) (G := fun a q => if q.1 = 0 then X q.2 else C (z a q)) (isWindowWeight_of_pullbacks K fun Δ σ m q hq => ?_) hF)
    fun a => by rw [specializeForm]
  have c : IsFormula Δ fun b => (q b).1 = 0 := isFormula_congr (hLogNorm3 K (hSplitBound K (isIndex_prod_components K hq).1) (constants6 0)) fun b => by
    rw [Nat.le_zero, Fin.ext_iff]
    rfl
  have t := hOrth3 K m (sort_fin2 K hN)
  refine expansion_congr (hasScaledHomogeneousExpansion_add P t (isPolynomial_mul K (hasScaledHomogeneousExpansion_C P t ((K.termClosure_of_core.1 Δ _ _ (definable_one2 K Δ) (definable_zero2 K Δ)).2.2.2.2.2 _ c)) (expansion_X P t (isIndex_prod_components K hq).2))
    (hasScaledHomogeneousExpansion_C P t ((K.termClosure_of_core.1 Δ _ _ (definable_zero2 K Δ) (definable_comp_apply2 K m hz hq)).2.2.2.2.2 _ c))) fun b => ?_
  split_ifs <;> simp

variable {g : ∀ a, Matrix (Fin (N a)) (Fin (N a)) ℂ} (hg : Vec2 Γ fun a (u : Fin (N a) × Fin (N a)) => g a u.1 u.2)
include hg

theorem expansion_linear_change : IsDefinablePolynomialFamily Γ fun a => linearSubst4 (g a) (F a) := by
  refine expansion_congr (expansion_aeval P (wittCoordIdx_definable K hs hN) (wittCoordIdx_definable K hs hN) (G := fun a q => ∑ j, C (g a q.2 j) * X (q.1, j)) (isWindowWeight_of_pullbacks K fun Δ σ m q hq => ?_) hF)
    fun a => by rw [linearSubst4]
  refine expansion_sum P (hOrth3 K m (wittCoordIdx_definable K hs hN)) (hOrth3 K m (sort_fin2 K hN)) (G := fun b j => C (g (σ b) (q b).2 j) * X ((q b).1, j))
    (isWindowWeight_of_pullbacks K fun Θ τ m' j hj => ?_)
  have t := hOrth3 K (computable_comp3 K m m') (wittCoordIdx_definable K hs hN)
  have a := hasScaledHomogeneousExpansion_C P t (definable_comp_apply2 K (computable_comp3 K m m') hg (hCofWeight K (hSizeBound17 K m' (isIndex_prod_components K hq).2) hj))
  have b := expansion_X P t (hCofWeight K (hSizeBound17 K m' (isIndex_prod_components K hq).1) hj)
  exact isPolynomial_mul K a b

theorem expansion_derivation_action : IsDefinablePolynomialFamily Γ fun a => matrixAction2 (g a) (F a) := by
  refine expansion_congr (expansion_sum P (wittCoordIdx_definable K hs hN) (lift6 K (wittCoordIdx_definable K hs hN) (sort_fin2 K hN))
    (G := fun a u => C (g a u.1.2 u.2) * (X (u.1.1, u.2) * pderiv u.1 (F a))) (isWindowWeight_of_pullbacks K fun Δ σ m u hu => ?_)) fun a => ?_
  · have t := hOrth3 K m (wittCoordIdx_definable K hs hN)
    have h1 := (isIndex_prod_components K hu).1
    have a := hasScaledHomogeneousExpansion_C P t (definable_comp_apply2 K m hg (hCofWeight K (isIndex_prod_components K h1).2 (isIndex_prod_components K hu).2))
    have b := expansion_X P t (hCofWeight K (isIndex_prod_components K h1).1 (isIndex_prod_components K hu).2)
    have c := isPolynomial_pderiv K t (isPolynomial_pullback K m hF) h1
    exact isPolynomial_mul K a (isPolynomial_mul K b c)
  · simp only [matrixAction2, Fintype.sum_prod_type]

omit hg in
theorem inj : IsFormula Γ fun a => ∀ Y, matrixAction2 Y (F a) = 0 → Y = 0 := by
  have t := lift6 K (sort_fin2 K hN) (sort_fin2 K hN)
  refine isFormula_congr (is_formula_forall_vector K t (Φ := fun a y => (∀ x, eval x (matrixAction2 (Matrix.of fun i j => y (i, j)) (F a)) = 0) → ∀ u, y u = 0)
    fun Δ σ m y hy => isFormula_imp K ?_ ?_) fun a => ⟨fun h y e u => ?_, fun h Y e => ?_⟩
  · have q := expansion_derivation_action K P (is_nat_comp K m hs) (is_nat_comp K m hN) (F := fun b => F (σ b)) (isPolynomial_pullback K m hF) (g := fun b => Matrix.of fun i j => y b (i, j)) hy
    refine is_formula_forall_vector K (hOrth3 K m (wittCoordIdx_definable K hs hN)) (Φ := fun b x => eval x (matrixAction2 (Matrix.of fun i j => y b (i, j)) (F (σ b))) = 0)
      fun Θ τ m' x hx => ?_
    exact eq K (definable_eval K (hOrth3 K (computable_comp3 K m m') (wittCoordIdx_definable K hs hN)) (isPolynomial_pullback K m' q) hx) (definable_zero2 K Θ)
  · exact hActive K (hOrth3 K m t) (Φ := fun b u => y b u = 0) fun Θ τ m' u hu => eq K (definable_comp_apply2 K m' hy hu) (definable_zero2 K Θ)
  · exact congrFun (congrFun (h _ (MvPolynomial.funext fun x => (e x).trans (map_zero _).symm)) u.1) u.2
  · exact Matrix.ext fun i j => h (fun u => Y u.1 u.2) (fun x => (congrArg (eval x) e).trans (map_zero _)) (i, j)
end ProjectiveVarieties2.E.degreeData2

namespace ProjectiveVarieties2.E
theorem definable_forms_closure_assembly : DefinabilityToolkit → PolynomialClosureLaws → FormOperationLaws := fun f P _ _ _ hs hN =>
  ⟨fun _ h => degreeData2.expansion_det_form f.toGaloisBasis P hs hN h, fun _ h => ⟨fun _ g => ⟨degreeData2.expansion_linear_change f.toGaloisBasis P hs hN h g, degreeData2.expansion_derivation_action f.toGaloisBasis P hs hN h g⟩,
    fun _ z => degreeData2.expansion_coord_specialization f.toGaloisBasis P hs hN h z, degreeData2.inj f.toGaloisBasis P hs hN h⟩⟩
end ProjectiveVarieties2.E
