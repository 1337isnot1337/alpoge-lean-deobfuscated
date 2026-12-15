/- Reading edition
Studies shifted coordinate combinations of nondegenerate independent variables and the
constrained values built from them. It combines renaming-group displacement bounds to
prove approximate shift invariance for tower functions under split hypotheses.
-/

module

public import P.PrimeCoordinates.S.ShiftedCoordinateApproxOrderPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.EventMeasure
open MetricCone

variable {Γ Δ Θ : Type}

theorem pair_determinedBy_restrict_union {Γ' : Type} {A : SampleDomain → Γ} {B : SampleDomain → Δ} {Z : SampleDomain → Γ'} (hA : determinedBy A Z)
    (hB : determinedBy B Z) : determinedBy (pair2 A B) Z :=
  fun _ _ e => Prod.ext (hA _ _ e) (hB _ _ e)

theorem box_interchange_of_independence {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense] {A : SampleDomain → Γ}
    {B : SampleDomain → Δ} {Z : SampleDomain → Θ} (hA : Indep A (pair2 B Z)) (hB : Indep B Z) {a b y d : W.M.F}
    (hInPolar : InFixedPolar a) (fa : Invariant2 A a) (nb : InFixedPolar b) (fb : Invariant2 B b) (compatibility_of_successive_data : Invariant2 Z y) (fd : Invariant2 Z d) :
    (a ⊞₂ b) ⊞₂ (y ⊞₂ d) = (a ⊞₂ y) ⊞₂ (b ⊞₂ d) := by
  have hAB : Indep A B := hA.mono factors_through_self fun _ _ e => (Prod.mk.inj e).1
  exact (indep_product_formulas (hA.box_assoc2 hB).1 hInPolar nb ((invariantPart_and_polar_box_of_indep hAB hInPolar fa fb).2 nb)
    (fa.mono fun _ _ e => (Prod.mk.inj e).1) (fb.mono fun _ _ e => (Prod.mk.inj e).2) compatibility_of_successive_data
    fd).2.2.symm

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {n : ℕ} {lam η : ℝ}
  {T : TowerConstants2 W n lam η} {j : ℕ} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

abbrev constrainedValue (T : TowerConstants2 W n lam η) (j : ℕ) (E₁ E₂ : SampleDomain → ZMod (p ^ n)) (s : ℤ) : W.M.F :=
  T.q j (linearCombo E₁ E₂ s) ⊞₂ upperScaleNN η lam • T.G j E₂

omit [Fact p.Prime] in
theorem line_point_nondegenerate_indep {Z : SampleDomain → Θ} (h₁ : Uniform2 E₁) (hi : Indep E₁ (pair2 E₂ Z)) (s : ℤ) :
    Uniform2 (linearCombo E₁ E₂ s) ∧ Indep (linearCombo E₁ E₂ s) (pair2 E₂ Z) :=
  hi.shearMatrix h₁ fun c => Equiv.addRight ((s : ZMod (p ^ n)) * c.1)

theorem nondegenerate_line_point_pair (h : Uniform2 (pair2 E₁ E₂)) (s : ℤ) : Uniform2 (pair2 (linearCombo E₁ E₂ s) E₂) :=
  Locality.nondegenerate_comp_equiv h
    { toFun := fun x => (x.1 + (s : ZMod (p ^ n)) * x.2, x.2)
      invFun := fun x => (x.1 - (s : ZMod (p ^ n)) * x.2, x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }

theorem constrained_value_polar_and_fixed (hj : j < n) (h : Uniform2 (pair2 E₁ E₂)) (s : ℤ) :
    InFixedPolar (constrainedValue T j E₁ E₂ s) ∧ Invariant2 (pair2 E₁ E₂) (constrainedValue T j E₁ E₂ s) := by
  obtain ⟨hL, h₂, hi⟩ := nondegenerate_pair_iff.1 (nondegenerate_line_point_pair h s)
  have hFixedQ := (T.q_equivariant j hj).eqv.perm_apply_eq_of_fixes_torsion hL
  have hFixedSmul4 := fixed_smul ((T.up_symmetric j hj.le).eqv.perm_apply_eq_of_fixes_torsion h₂) (upperScaleNN η lam)
  refine ⟨(invariantPart_and_polar_box_of_indep hi ((T.q_equivariant j hj).outputNode _ hL) hFixedQ hFixedSmul4).2 (((T.up_symmetric j hj.le).outputNode _ h₂).smul _),
    fixed_box (hFixedQ.mono fun _ _ e => ?_) (hFixedSmul4.mono fun _ _ e => (Prod.mk.inj e).2)⟩
  simp only [linearCombo, (Prod.mk.inj e).1, (Prod.mk.inj e).2]

variable {q : ℕ} [NeZero q] {δ : ℝ} {yo : (SampleDomain → ZMod q) → W.M.F} {X : SampleDomain → ZMod q} {Z : SampleDomain → Θ}

abbrev upper_companion (p n : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ n) := (x.val : ZMod (p ^ n))

theorem constrained_shift_displacement_le (hj : j < n) (h : TaggedSlotIndex T j δ yo) (hX : Uniform2 X) (hi : Indep X Z)
    {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) (evenLinearForm : determinedBy E Z) (h₁ : Uniform2 E₁) (h₂ : Uniform2 E₂)
    (i₁ : Indep E₁ (pair2 E₂ (pair2 X Z))) (i₂ : Indep E₂ (pair2 X Z)) {g : RenamingGroup}
    (g₁ : rename2 g E₁ = fun ω => E₁ ω + upper_companion p n (X ω))
    (g₂ : rename2 g E₂ = fun ω => E₂ ω + E ω) (hRenameZ5 : rename2 g (pair2 X Z) = pair2 X Z) (s : ℤ) (f : Θ → ℤ)
    {τ κ : ℝ}
    (wrap : prob (fun ω => upper_companion p n (X ω) + s * E ω ≠ upper_companion p n (shift2 X (fun ω => f (Z ω)) ω)) ≤ τ)
    (mod : ∀ L L', Uniform2 L → Uniform2 L' → prob (fun ω => L ω ≠ L' ω) ≤ τ →
      dist (T.q j L) (T.q j L') ≤ κ) :
    dist (g • (constrainedValue T j E₁ E₂ s ⊞₂ (yo (shift2 X fun ω => f (Z ω)) ⊞₂ upperScaleNN η lam • T.G j E)))
      (constrainedValue T j E₁ E₂ s ⊞₂ (yo (shift2 X fun ω => f (Z ω)) ⊞₂ upperScaleNN η lam • T.G j E)) ≤ δ + κ := by
  set V := shift2 X fun ω => f (Z ω)
  set L := linearCombo E₁ E₂ s
  set L' : SampleDomain → ZMod (p ^ n) := fun ω => L ω + upper_companion p n (V ω)
  set c := upperScaleNN η lam
  have hq := T.q_equivariant j hj
  have hG := T.up_symmetric j hj.le
  have hEDeterminedByPair : determinedBy E (pair2 X Z) := fun _ _ e => evenLinearForm _ _ (Prod.mk.inj e).2
  obtain ⟨hL, iL⟩ := line_point_nondegenerate_indep (s := s) h₁ i₁
  obtain ⟨hV, -⟩ := shift_nondegenerate_indep hX hi f
  have hShiftFixed := (h.eqv.perm_apply_eq_of_fixes_torsion hV).mono (shift_determined_by_pair f)
  have hSmulFixed := fixed_smul ((hG.eqv.perm_apply_eq_of_fixes_torsion hE).mono hEDeterminedByPair) c
  have hLVIndep : Indep L V := iL.mono factors_through_self fun _ _ e => shift_determined_by_pair f _ _ (Prod.mk.inj e).2
  have controlled_approx_of_same_point : dist (T.q j (rename2 g L)) (T.q j L') ≤ κ := by
    obtain ⟨hL', -⟩ := hLVIndep.shearMatrix hL fun v => Equiv.addRight (upper_companion p n v)
    refine mod _ _ (hL.rename2 g) hL' (le_of_eq_of_le (congrArg prob (funext fun ω => propext ?_)) wrap)
    rw [show rename2 g L = linearCombo (rename2 g E₁) (rename2 g E₂) s from rfl, g₁, g₂]
    simp only [L', L, linearCombo]
    exact not_congr ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  rw [constrainedValue, smul_box2, smul_box2, smul_box2, hShiftFixed g hRenameZ5, hSmulFixed g hRenameZ5, hq.eqv g L hL, smul_comm, hG.eqv g E₂ h₂,
    box_interchange_of_independence (hRenameZ5 ▸ iL.rename2 g) (hRenameZ5 ▸ i₂.rename2 g) (hq.outputNode _ (hL.rename2 g)) (hq.eqv.perm_apply_eq_of_fixes_torsion (hL.rename2 g))
      ((hG.outputNode _ (h₂.rename2 g)).smul c) (fixed_smul (hG.eqv.perm_apply_eq_of_fixes_torsion (h₂.rename2 g)) c) hShiftFixed hSmulFixed,
    box_interchange_of_independence iL i₂ (hq.outputNode _ hL) (hq.eqv.perm_apply_eq_of_fixes_torsion hL) ((hG.outputNode _ h₂).smul c)
      (fixed_smul (hG.eqv.perm_apply_eq_of_fixes_torsion h₂) c) hShiftFixed hSmulFixed, g₂,
    (T.G_le_self j hj.le).smul c E₂ E (nondegenerate_pair_iff.2 ⟨h₂, hE, i₂.mono factors_through_self hEDeterminedByPair⟩)]
  refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  linarith [dist_triangle (T.q j (rename2 g L) ⊞₂ yo V) (T.q j L' ⊞₂ yo V) (T.q j L ⊞₂ yo V),
    dist_box_eq_of_compatible (T.q j (rename2 g L)) (yo V) (T.q j L') (yo V), dist_self (yo V), h.down2 V hV L hL hLVIndep]

omit [NeZero q] in
theorem projected_shift_dist_le_displacement (hj : j < n) (h₁ : Uniform2 E₁) (h₂ : Uniform2 E₂)
    (i₁ : Indep E₁ (pair2 E₂ (pair2 X Z))) (i₂ : Indep E₂ (pair2 X Z)) {g : RenamingGroup}
    (g₁ : rename2 g E₁ = fun ω => E₁ ω + upper_companion p n (X ω))
    (hRenameShift : rename2 g X = X) {u : W.M.F} (hu : Invariant2 (pair2 X Z) u) :
    dist (T.q j (fun ω => E₁ ω + upper_companion p n (X ω)) ⊞₂ stabilizerProj X u) (T.q j E₁ ⊞₂ stabilizerProj X u) ≤
      dist (g • (constrainedValue T j E₁ E₂ 0 ⊞₂ u)) (constrainedValue T j E₁ E₂ 0 ⊞₂ u) := by
  have hq := T.q_equivariant j hj
  have hG := T.up_symmetric j hj.le
  have hFixedQ := hq.eqv.perm_apply_eq_of_fixes_torsion h₁
  have hFixedSmul4 := fixed_smul (hG.eqv.perm_apply_eq_of_fixes_torsion h₂) (upperScaleNN η lam)
  have hScaledGeneratorFixed : Invariant2 (pair2 E₂ (pair2 X Z)) (upperScaleNN η lam • T.G j E₂) :=
    hFixedSmul4.mono fun _ _ e => (Prod.mk.inj e).1
  have hUFixedByPair : Invariant2 (pair2 E₂ (pair2 X Z)) u := hu.mono fun _ _ e => (Prod.mk.inj e).2
  have hLinearComboZero : linearCombo E₁ E₂ 0 = E₁ := funext fun ω => by simp [linearCombo]
  have split : stabilizerProj (pair2 E₁ X) (constrainedValue T j E₁ E₂ 0 ⊞₂ u) = T.q j E₁ ⊞₂ stabilizerProj X u := by
    rw [constrainedValue, hLinearComboZero, ← (dist_box_and_assoc_of_indep i₁ (hq.outputNode _ h₁) hFixedQ hScaledGeneratorFixed hUFixedByPair).2,
      pair_proj_box_of_indep i₁ (fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1) (hq.outputNode _ h₁) hFixedQ
        (fixed_box hScaledGeneratorFixed hUFixedByPair),
      proj_box_eq_of_indep i₂ (fun _ _ e => (Prod.mk.inj e).1) ((hG.outputNode _ h₂).smul _) hFixedSmul4 hu]
  have hTransformPairEq : rename2 g (pair2 E₁ X) = pair2 (fun ω => E₁ ω + upper_companion p n (X ω)) X :=
    funext fun ω => Prod.ext (congrFun g₁ ω) (congrFun hRenameShift ω)
  have hPairDeterminedByRename : determinedBy (pair2 E₁ X) (rename2 g (pair2 E₁ X)) := by
    rw [hTransformPairEq]; intro ω ω' e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (by simpa only [e₂, add_left_inj] using e₁) e₂
  have back : determinedBy (rename2 g (pair2 E₁ X)) (pair2 E₁ X) := by rw [hTransformPairEq]; intro ω ω' e; simp_all
  have hRenamedSum := stabilizer_proj_displacement_le hPairDeterminedByRename back (constrainedValue T j E₁ E₂ 0 ⊞₂ u)
  rwa [split, smul_box2, hq.eqv g E₁ h₁, g₁, fixed_proj X u g hRenameShift] at hRenamedSum

theorem approx_shift_invariant_of_transfer (hj : j < n) (h : TaggedSlotIndex T j δ yo) (hX : Uniform2 X) (hi : Indep X Z)
    {ε : Θ → ZMod (p ^ n)} (hE : Uniform2 fun ω => ε (Z ω)) {ι : Type} [Fintype ι] (c : ι → ℤ)
    (f : ι → Θ → ℤ) {y : W.M.F}
    {L : EvaluationTransfer W.M W.mass} {ν : ι → AlgebraicClosure (ZMod p)} (hν : ∀ i, ν i = c i)
    {ϑ R τ τ' κ D : ℝ} {u : W.M.F} (hu : Invariant2 (pair2 X Z) u)
    (hs : IsSplitAlong L ν ϑ R τ D (pair2 X Z) (fun i => yo (shift2 X fun ω => f i (Z ω)) ⊞₂ y) u)
    (hy : dist y (upperScaleNN η lam • T.G j fun ω => ε (Z ω)) ≤ τ) {a : ℝ≥0} (ha : (a : ℝ) ≤ R)
    (clip : ∀ E₁ E₂ s, Uniform2 (pair2 E₁ E₂) → dist (constrainedValue T j E₁ E₂ s) ((constrainedValue T j E₁ E₂ s).truncate2 a) ≤ τ)
    (saturated_of_lift_base : ∀ E₁ E₂, Uniform2 (pair2 E₁ E₂) → ∃ χ : Filtration2 L.S, IsBoundedBy χ R ∧ L.totalDegree2 χ ≠ ∞ ∧
      ϑ * (L.totalDegree2 χ).toReal ≤ 1 ∧
      ∀ s : ℤ, dist (L.evalAt (s : AlgebraicClosure (ZMod p)) χ) (constrainedValue T j E₁ E₂ s) ≤ 3)
    (wrap : ∀ i, prob (fun ω => upper_companion p n (X ω) + c i * ε (Z ω) ≠
      upper_companion p n (shift2 X (fun ω => f i (Z ω)) ω)) ≤ τ')
    (mod : ∀ L L', Uniform2 L → Uniform2 L' → prob (fun ω => L ω ≠ L' ω) ≤ τ' →
      dist (T.q j L) (T.q j L') ≤ κ) (X' : SampleDomain → ZMod q) (hX' : Uniform2 X') :
    ApproxShiftInvariant (δ + κ + 4 * τ + D) (T.q j) X' (upper_companion p n) (orbitExtension X (stabilizerProj X u) X') := by
  obtain ⟨F, hF, hFIndep⟩ := exists_nondegenerate_indep (ZMod (p ^ n) × ZMod (p ^ n)) (hX.1.pair2 hi.2.1)
  set F₁ : SampleDomain → ZMod (p ^ n) := fun ω => (F ω).1
  set F₂ : SampleDomain → ZMod (p ^ n) := fun ω => (F ω).2
  have hF' : Uniform2 (pair2 F₁ F₂) := hF
  have hPairIndep : Indep (pair2 F₁ F₂) (pair2 X Z) := hFIndep
  obtain ⟨h₁, h₂, h₁₂⟩ := nondegenerate_pair_iff.1 hF'
  have i₁ : Indep F₁ (pair2 F₂ (pair2 X Z)) := (hPairIndep.symm.box_assoc2 h₁₂).2.mono factors_through_self
    fun _ _ e => Prod.ext (Prod.mk.inj e).2 (Prod.mk.inj e).1
  have i₂ : Indep F₂ (pair2 X Z) := hPairIndep.mono (fun _ _ e => (Prod.mk.inj e).2) factors_through_self
  obtain ⟨g, hGSpec, hRenameZ5⟩ := exists_renaming_conditional_perm hF' hPairIndep fun v => Equiv.addRight (upper_companion p n v.1, ε v.2)
  have g₁ : rename2 g F₁ = fun ω => F₁ ω + upper_companion p n (X ω) :=
    funext fun ω => congrArg Prod.fst (congrFun hGSpec ω)
  have g₂ : rename2 g F₂ = fun ω => F₂ ω + ε (Z ω) := funext fun ω => congrArg Prod.snd (congrFun hGSpec ω)
  obtain ⟨χ, hχ, fin, dg, controlled_approx_of_same_point⟩ := saturated_of_lift_base F₁ F₂ hF'
  set G := upperScaleNN η lam • T.G j fun ω => ε (Z ω)
  have move := hs F (fun i => constrainedValue T j F₁ F₂ (c i)) (fun i => (constrainedValue T j F₁ F₂ (c i)).truncate2 a)
    (constrainedValue T j F₁ F₂ 0) χ g (δ + κ + 4 * τ) hF hFIndep
    (fun i => ⟨(constrained_value_polar_and_fixed hj hF' _).1, (constrained_value_polar_and_fixed hj hF' _).2, (isBoundedBy_truncate a _).mono ha,
      by rw [dist_comm]; exact clip F₁ F₂ (c i) hF'⟩)
    (constrained_value_polar_and_fixed hj hF' 0).1 (constrained_value_polar_and_fixed hj hF' 0).2 hχ fin dg (fun i => by rw [hν]; exact controlled_approx_of_same_point (c i))
    (by have := controlled_approx_of_same_point 0; rwa [Int.cast_zero] at this) fun i => by
      beta_reduce
      set V := yo (shift2 X fun ω => f i (Z ω))
      set x := constrainedValue T j F₁ F₂ (c i)
      linarith [displacement_le_add_two_mul_dist g (x.truncate2 a ⊞₂ (V ⊞₂ y)) (x ⊞₂ (V ⊞₂ G)), dist_self V,
        dist_box_eq_of_compatible (x.truncate2 a) (V ⊞₂ y) x (V ⊞₂ G), dist_box_eq_of_compatible V y V G, dist_comm x (x.truncate2 a),
        clip F₁ F₂ (c i) hF', constrained_shift_displacement_le hj h hX hi hE (fun _ _ e => congrArg ε e) h₁ h₂ i₁ i₂ g₁ g₂
          hRenameZ5 (c i) (f i) (wrap i) mod]
  obtain ⟨eqv, self⟩ := orbit_extension_eqv_and_base hX (fixed_proj X u)
  refine approx_shift_of_one_nondegenerate_pair (T.q_equivariant j hj).eqv eqv (E := F₁)
    (nondegenerate_pair_iff.2 ⟨h₁, hX, i₁.mono factors_through_self fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1⟩)
    ?_ X' hX'
  rw [self]
  linarith [projected_shift_dist_le_displacement (T := T) hj h₁ h₂ i₁ i₂ g₁ (congrArg (Prod.fst ∘ ·) hRenameZ5) hu]

end AuxiliaryTheory.PrimeCoordinates.EventMeasure
