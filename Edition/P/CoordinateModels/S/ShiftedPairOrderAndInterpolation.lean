/- Reading edition
Transfers equivariance and order comparisons to shifted pairs by additive coordinate
changes and establishes an order comparison for weight cutoffs of interpolated families.
-/

module

public import P.CoordinateModels.P.ProductFiltrationOrderCancellation

@[expose] public section

open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.LevelFunctionOrder
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {Γ : Type} [Fintype Γ] {n : ℕ}

omit [Fintype Γ] in
theorem fixedByStabilizer_fibreInterp {Z : SampleDomain → Γ} {C : Finset (OnePoint (ZMod p))} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, Invariant2 Z (y v)) (s) : Invariant2 Z (fibreInterp p C y s) := fun g hg => by
  rw [smul_projective_op]
  exact VectorHyperplaneConstruction.projective_op_congr C (fun v hWitness => hy v hWitness g hg) s

def importedPlaneHeightTheorem (x y : LevelFunction W n) (s : OnePoint (ZMod p)) (E : SampleDomain → ZMod (p ^ n) × ZMod (p ^ n)) : W.M.F :=
  component2 x y (fun ω => (E ω).1) (fun ω => (E ω).2) s

theorem exists_model_for_weighted_support (n : ℕ) (s : OnePoint (ZMod p)) :
    ∃ e : ZMod (p ^ n) × ZMod (p ^ n) ≃+ ZMod (p ^ n) × ZMod (p ^ n),
      ∀ x y : LevelFunction W n, importedPlaneHeightTheorem x y s = fun E => eq_zero_of_zsmul_eq_zero x y (e ∘ E) := by
  cases s with
  | infty => exact ⟨AddEquiv.prodComm, fun _ _ => rfl⟩
  | coe s =>
    refine ⟨{ Equiv.prodCongrLeft fun b => Equiv.addRight ((s.val : ZMod (p ^ n)) * b) with map_add' := ?_ },
      fun _ _ => rfl⟩
    intro a b
    refine Prod.ext ?_ rfl
    change a.1 + b.1 + s.val * (a.2 + b.2) = a.1 + s.val * a.2 + (b.1 + s.val * b.2)
    ring

variable {x y x' y' : LevelFunction W n}
theorem eqv_shiftedPair (hx : Eqv x) (hy : Eqv y) (s) : Eqv (importedPlaneHeightTheorem x y s) := by
  obtain ⟨e, he⟩ := exists_model_for_weighted_support (W := W) n s
  rw [he]
  exact (eqv_product hx hy).comp (uniform_fibers_equiv e.toEquiv)

variable [W.IsDense]
theorem inFixedPolar_shiftedPair (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) (s) {E} (hE : Uniform2 E) : InFixedPolar (importedPlaneHeightTheorem x y s E) := by
  obtain ⟨e, he⟩ := exists_model_for_weighted_support (W := W) n s
  rw [he]
  exact (symmetric_product hx hy).outputNode _ (hE.comp (uniform_fibers_equiv e.toEquiv))
theorem shiftedPair_mono (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x') (h₂ : Le y y') (s) :
    Le (importedPlaneHeightTheorem x y s) (importedPlaneHeightTheorem x' y' s) := by
  obtain ⟨e, he⟩ := exists_model_for_weighted_support (W := W) n s
  rw [he, he]
  exact le_comp_addEquiv e (product_mono hx hy hx' hy' h₁ h₂)
theorem le_left_of_shiftedPair_le (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) (hx' : Eqv x') (hy' : EquivariantPolarFamily y') {s}
    (h : Le (importedPlaneHeightTheorem x y s) (importedPlaneHeightTheorem x' y' s)) : Le x x' := by
  obtain ⟨e, he⟩ := exists_model_for_weighted_support (W := W) n s
  rw [he, he] at h
  exact le_left_of_product_le hx hy hx' hy' (le_of_comp_addEquiv e h)

theorem trace_zero_on_orthogonal_center [AddCommGroup Γ] {θ : ℝ≥0} {C : Finset (OnePoint (ZMod p))} {s}
    {X Y : OnePoint (ZMod p) → (SampleDomain → Γ) → W.M.F} (hX : ∀ v, Eqv (X v)) (hY : ∀ v, Eqv (Y v))
    (add : ∀ E E', Uniform2 (pair2 E E') →
      fibreInterp p C (fun v => X v E ⊞₂ Y v E') s = fibreInterp p C (fun v => X v E) s ⊞₂ fibreInterp p C (fun v => Y v E') s)
    {Φ Ψ : (SampleDomain → Γ) → W.M.F} (hPhiControl : ∀ E, Uniform2 E → InFixedPolar (Φ E)) (hPsi3 : ∀ E, Uniform2 E → InFixedPolar (Ψ E))
    (hBase5 : ∀ E, Uniform2 E → InFixedPolar (fibreInterp p C (fun v => X v E) s) ∧ cut2 W θ (fibreInterp p C (fun v => X v E) s) = Φ E)
    (hFixedCone : ∀ E, Uniform2 E → cut2 W θ (fibreInterp p C (fun v => Y v E) s) = Ψ E) (le : ∀ v, Le (X v) (Y v)) : Le Φ Ψ := by
  have split : ∀ E E', Uniform2 (pair2 E E') →
      cut2 W θ (fibreInterp p C (fun v => X v E ⊞₂ Y v E') s) = Φ E ⊞₂ Ψ E' := fun E E' hE => by
    obtain ⟨outputNode, hCutEq⟩ := hBase5 E hE.toPaired
    have controlled_approx_of_same_point := weight_cut_box_defect_le hE.toPaired hE.linear_independent_of_cover (fixedByStabilizer_fibreInterp (fun v _ => (hX v).perm_apply_eq_of_fixes_torsion hE.toPaired) s)
      (fixedByStabilizer_fibreInterp (C := C) (fun v _ => (hY v).perm_apply_eq_of_fixes_torsion hE.snd) s) θ outputNode (hCutEq ▸ hPhiControl E hE.toPaired)
    rw [hCutEq, hFixedCone E' hE.snd, (fixed_polar_iff_fixed_proj_eq_zero _).1 (hPsi3 E' hE.snd), normOf_zero, mul_zero, ← add E E' hE] at controlled_approx_of_same_point
    exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm controlled_approx_of_same_point (sq_nonneg _)))
  intro E E' hE
  rw [← split E E' hE, ← split _ E' (hE.pair_add_function_of_snd fun c => c)]
  exact congrArg (fun z => cut2 W θ (fibreInterp p C z s)) (funext fun v => le v E E' hE)

end AuxiliaryTheory.CoordinateModels.LevelFunctionOrder
