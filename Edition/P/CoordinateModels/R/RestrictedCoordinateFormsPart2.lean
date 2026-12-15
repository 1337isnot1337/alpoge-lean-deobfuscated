/- Reading edition
Defines coordinate forms on submodules over ℤ/pᵐ⁺¹ℤ and establishes their dependence on
initial coordinates, nondegeneracy for primitive vectors, and kernel identities for
intersections.
-/

module
public import P.CoordinateModels.S.SplitSubmoduleNormalFormPart2
import P.CoordinateModels.I.IndependentSubgroupIndices
import P.CoordinateModels.B.BaerCriterionModularForms

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates
variable {p m : ℕ} (ι : ℕ ↪ ℕ)

abbrev coordForm (a : LevelVector p m) : SampleDomain → ZMod (p ^ (m + 1)) := tripleForm _ ι a
def restrictedCoords (N : Condition p m) : SampleDomain → N → ZMod (p ^ (m + 1)) := fun ω a => coordForm ι a.1 ω

private def evalForm (ω : SampleDomain) : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) where
  toFun a := coordForm ι a ω
  map_add' a b := congrFun (linear_form_add ι a b) ω
  map_smul' c a := congrFun (linear_form_smul ι c a) ω

private def coordinateLinearForm {d : ℕ} (x : Fin d → ZMod (p ^ (m + 1))) :
    LevelVector p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) :=
  ∑ l : Fin d, x l • Finsupp.lapply (l : ℕ)

private def coefficientHom (N : Condition p m) (d : ℕ) :
    (Fin d → ZMod (p ^ (m + 1))) →+ N → ZMod (p ^ (m + 1)) :=
  .mk' (fun x a => coordinateLinearForm x a.1) fun x y => funext fun a => by
    simp [coordinateLinearForm, add_mul, Finset.sum_add_distrib]

variable {ι} [Fact p.Prime] {N N' : Condition p m} {g : LinearGroup p m} {d : ℕ} {j : Fin d → ℕ}

private theorem two_le_prime_pow_succ : 2 ≤ p ^ (m + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow m.succ_ne_zero p)

private theorem restrictedCoords_eq_iff {ω ω' : SampleDomain} :
    restrictedCoords ι N ω = restrictedCoords ι N ω' ↔ N ≤ (evalForm ι ω).eqLocus (evalForm ι ω') :=
  ⟨fun h a ha => congrFun h ⟨a, ha⟩,
    fun h => funext fun a => LinearMap.mem_eqLocus.1 (h a.2)⟩

private theorem differential_basis_eq (ψ : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1))) {a : LevelVector p m}
    (ha : a ∈ low p m d) : coordinateLinearForm (fun l : Fin d => ψ (basisVector l)) a = ψ a := by
  rw [low, Finsupp.supported_eq_span_single] at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [coordinateLinearForm, LinearMap.sum_apply, Finset.sum_eq_single (⟨i, hi⟩ : Fin d)]
    · simp [basisVector]
    · intro l _ hl
      simp [show i ≠ l from fun e => hl (Fin.ext e.symm)]
    · simp
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

private theorem mem_ker_coefficientHom {x : Fin d → ZMod (p ^ (m + 1))} :
    x ∈ (coefficientHom N d).ker ↔ ∀ a ∈ N, coordinateLinearForm x a = 0 := by
  simp [AddMonoidHom.mem_ker, coefficientHom, funext_iff]

private theorem restrictedCoords_eq_comp (h : N ≤ low p m d) :
    restrictedCoords ι N = coefficientHom N d ∘ fun ω (l : Fin d) => coord2 (p ^ (m + 1)) (ι l) ω := by
  funext ω a
  refine (differential_basis_eq (evalForm ι ω) (h a.2)).symm.trans ?_
  exact congrArg (fun x => coordinateLinearForm x a.1) (funext fun l => congrFun (linear_form_single_one ι l) ω)

private theorem ker_inf_eq_sup (h : N ≤ low p m d) (h' : N' ≤ low p m d) :
    (coefficientHom (N ⊓ N') d).ker = (coefficientHom N d).ker ⊔ (coefficientHom N' d).ker := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => mem_ker_coefficientHom.2 fun a ha =>
    mem_ker_coefficientHom.1 hx a ha.1) fun x hx => mem_ker_coefficientHom.2 fun a ha => mem_ker_coefficientHom.1 hx a ha.2)
  obtain ⟨ψ, hN, hN'⟩ := Lifting3.exists_homogeneous_chart_numerator (coordinateLinearForm x) (mem_ker_coefficientHom.1 hx)
  have hy : _ ∈ (coefficientHom N' d).ker :=
    mem_ker_coefficientHom.2 fun a ha => (differential_basis_eq ψ (h' ha)).trans (hN' a ha)
  have hxy : x - (fun l : Fin d => ψ (basisVector l)) ∈ (coefficientHom N d).ker := by
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    funext a
    exact (hN a a.2).symm.trans (differential_basis_eq ψ (h a.2)).symm
  simpa using AddSubgroup.add_mem_sup hxy hy

private theorem pow_mul_eq_iff_decomp {i : ℕ} (hi : i ≤ m + 1) (x y : ZMod (p ^ (m + 1))) :
    (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * x = (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * y ↔
      reduce2 p i x = reduce2 p i y := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y]
  rw [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul, reduce2, reduce2, ZMod.natCast_eq_natCast_iff,
    ZMod.natCast_eq_natCast_iff]
  have h := Nat.ModEq.mul_left_cancel_iff' (a := x.val) (b := y.val) (m := p ^ i)
    (pow_ne_zero (m + 1 - i) (Fact.out : p.Prime).ne_zero)
  rwa [← pow_add, Nat.sub_add_cancel hi] at h

private theorem diagonal_coords_eq_iff (hj : ∀ l, j l ≤ m + 1) {ω ω' : SampleDomain} :
    restrictedCoords ι (diagonal2 g j) ω = restrictedCoords ι (diagonal2 g j) ω' ↔
      ∀ l, reduce2 p (j l) (coordForm ι (PrimeCoordinates.survives g l) ω) =
        reduce2 p (j l) (coordForm ι (PrimeCoordinates.survives g l) ω') := by
  rw [restrictedCoords_eq_iff, diagonal2, iSup_le_iff]
  refine forall_congr' fun l => ?_
  rw [linearCombo, Submodule.span_singleton_le_iff_mem, LinearMap.mem_eqLocus, map_smul, map_smul]
  exact pow_mul_eq_iff_decomp (hj l) _ _

theorem rename_coordForm (g : LinearGroup p m) (a : LevelVector p m) : rename2 (rho2 _ ι g) (coordForm ι a) = coordForm ι (g.1 a) :=
  rho_apply_linear_form ι two_le_prime_pow_succ g a

theorem coord_forms_nondegenerate (g : LinearGroup p m) (d : ℕ) :
    Uniform2 fun ω (l : Fin d) => coordForm ι (PrimeCoordinates.survives g l) ω := by
  convert (nondegenerate_coord_family (q := p ^ (m + 1)) two_le_prime_pow_succ (Fin.valEmbedding.trans ι : Fin d ↪ ℕ)).rename2
    (rho2 _ ι g) using 1
  funext ω l
  rw [coordForm, PrimeCoordinates.survives, ← rho_apply_linear_form ι two_le_prime_pow_succ]
  exact congrFun (linear_form_single_one ι l) _

theorem nondegenerate_of_primitive {a : LevelVector p m} (h : IsPrimitive2 a) : Uniform2 (coordForm ι a) := by
  obtain ⟨g, rfl⟩ := h
  exact (nondegenerate_family_iff.1 (coord_forms_nondegenerate g 1)).1 0

theorem dependsOn_initial (h : N ≤ low p m d) :
    DependsOn (restrictedCoords ι N) (initialCoordSet (p ^ (m + 1)) ι d : Set CoordSlot) := by
  intro ω ω' agree
  rw [restrictedCoords_eq_comp h]
  refine congrArg (coefficientHom N d) (funext fun l => ?_)
  simp only [coord2, agree _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 l.2))]

theorem determinedBy_of_le (h : N ≤ N') : determinedBy (restrictedCoords ι N) (restrictedCoords ι N') :=
  fun _ _ e => restrictedCoords_eq_iff.2 (h.trans (restrictedCoords_eq_iff.1 e))

theorem diagonal_determinedBy_iff (hj : ∀ l, j l ≤ m + 1) :
    determinedBy (restrictedCoords ι (diagonal2 g j)) (fun ω (l : Fin d) => reduce2 p (j l) (coordForm ι (PrimeCoordinates.survives g l) ω)) ∧
    determinedBy (fun ω (l : Fin d) => reduce2 p (j l) (coordForm ι (PrimeCoordinates.survives g l) ω)) (restrictedCoords ι (diagonal2 g j)) :=
  ⟨fun _ _ e => (diagonal_coords_eq_iff hj).2 (congrFun e),
    fun _ _ e => funext ((diagonal_coords_eq_iff hj).1 e)⟩

private theorem exists_le_low_of_fg (h : N.FG) : ∃ d, N ≤ low p m d := by
  obtain ⟨s, rfl⟩ := h
  refine ⟨s.sup (·.support.sup id) + 1, Submodule.span_le.2 fun a ha l hl => ?_⟩
  exact Nat.lt_add_one_of_le
    ((Finset.le_sup (f := id) hl).trans (Finset.le_sup (f := (·.support.sup id)) ha))

theorem condIndep_inf (h : N.FG) (h' : N'.FG) :
    condIndep (restrictedCoords ι N) (restrictedCoords ι N') (restrictedCoords ι (N ⊓ N')) := by
  obtain ⟨d, hd⟩ := exists_le_low_of_fg (h.sup h')
  obtain ⟨hN, hN'⟩ := sup_le_iff.1 hd
  rw [restrictedCoords_eq_comp hN, restrictedCoords_eq_comp hN', restrictedCoords_eq_comp (inf_le_left.trans hN)]
  exact Lifting3.condIndep_of_ker_eq_sup (nondegenerate_coord_family two_le_prime_pow_succ (Fin.valEmbedding.trans ι)) _ _ _
    (ker_inf_eq_sup hN hN')

end AuxiliaryTheory.CoordinateModels
