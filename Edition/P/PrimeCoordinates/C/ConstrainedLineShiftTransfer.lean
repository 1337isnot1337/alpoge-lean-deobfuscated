/- Reading edition
Combines independence of shifted line points, stabilizer projections and displacement
estimates to obtain approximate shift invariance for tower evaluations under lifted
shifts.
-/

module

public import P.PrimeCoordinates.S.ShiftedPartitionOrderTransfer

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.EventMeasure
open MetricCone

variable {Γ Δ Θ : Type}

theorem pair_determinedBy_restrict_union {Γ' : Type} {A : SampleDomain → Γ} {B : SampleDomain → Δ} {Z : SampleDomain → Γ'} (hA : determinedBy A Z) (hB : determinedBy B Z) :
    determinedBy (pair2 A B) Z := fun _ _ e => Prod.ext (hA _ _ e) (hB _ _ e)

theorem box_interchange_of_independence {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense] {A : SampleDomain → Γ} {B : SampleDomain → Δ} {Z : SampleDomain → Θ}
    (hA : Indep A (pair2 B Z)) (hB : Indep B Z) {a b y d : W.M.F} (hInPolar : InFixedPolar a) (fa : Invariant2 A a) (nb : InFixedPolar b)
    (fb : Invariant2 B b) (compatibility_of_successive_data : Invariant2 Z y) (fd : Invariant2 Z d) : (a ⊞₂ b) ⊞₂ (y ⊞₂ d) = (a ⊞₂ y) ⊞₂ (b ⊞₂ d) := by
  have hPairFixesB : Invariant2 (pair2 B Z) b := fb.mono fst_factors_through_pair
  have hPairFixesY : Invariant2 (pair2 B Z) y := compatibility_of_successive_data.mono snd_factors_through_pair
  have hPairFixesD : Invariant2 (pair2 B Z) d := fd.mono snd_factors_through_pair
  rw [← (dist_box_and_assoc_of_indep hA hInPolar fa hPairFixesB (fixed_box hPairFixesY hPairFixesD)).2, ← (dist_box_and_assoc_of_indep hA hInPolar fa hPairFixesY (fixed_box hPairFixesB hPairFixesD)).2,
    box_comm y (b ⊞₂ d), ← (dist_box_and_assoc_of_indep hB nb fb fd compatibility_of_successive_data).2, box_comm d]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : TowerConstants2 W n lam η}
  {j : ℕ} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

abbrev constrainedValue (T : TowerConstants2 W n lam η) (j : ℕ) (E₁ E₂ : SampleDomain → ZMod (p ^ n)) (s : ℤ) : W.M.F :=
  T.q j (linearCombo E₁ E₂ s) ⊞₂ upperScaleNN η lam • T.G j E₂

omit [Fact p.Prime] in
theorem line_point_nondegenerate_indep {Z : SampleDomain → Θ} (h₁ : Uniform2 E₁) (hi : Indep E₁ (pair2 E₂ Z)) (s : ℤ) :
    Uniform2 (linearCombo E₁ E₂ s) ∧ Indep (linearCombo E₁ E₂ s) (pair2 E₂ Z) :=
  hi.shearMatrix h₁ fun c => Equiv.addRight ((s : ZMod (p ^ n)) * c.1)

theorem nondegenerate_line_point_pair (h : Uniform2 (pair2 E₁ E₂)) (s : ℤ) : Uniform2 (pair2 (linearCombo E₁ E₂ s) E₂) := by
  obtain ⟨h₁, h₂, hi⟩ := nondegenerate_pair_iff.1 h
  obtain ⟨u, i⟩ := line_point_nondegenerate_indep h₁ (hi.mono factors_through_self (pair_determinedBy_restrict_union factors_through_self factors_through_self)) s
  exact nondegenerate_pair_iff.2 ⟨u, h₂, i.mono factors_through_self fst_factors_through_pair⟩

theorem constrained_value_polar_and_fixed (hj : j < n) (h : Uniform2 (pair2 E₁ E₂)) (s : ℤ) :
    InFixedPolar (constrainedValue T j E₁ E₂ s) ∧ Invariant2 (pair2 E₁ E₂) (constrainedValue T j E₁ E₂ s) := by
  obtain ⟨u, h₂, i⟩ := nondegenerate_pair_iff.1 (nondegenerate_line_point_pair h s)
  have hEquivU := (T.q_equivariant j hj).eqv.perm_apply_eq_of_fixes_torsion u
  have hScaledFixed := fixed_smul ((T.up_symmetric j hj.le).eqv.perm_apply_eq_of_fixes_torsion h₂) (upperScaleNN η lam)
  refine ⟨(invariantPart_and_polar_box_of_indep i ((T.q_equivariant j hj).outputNode _ u) hEquivU hScaledFixed).2 (((T.up_symmetric j hj.le).outputNode _ h₂).smul _),
    fixed_box (hEquivU.mono fun _ _ e => ?_) (hScaledFixed.mono snd_factors_through_pair)⟩
  simp only [linearCombo, (Prod.mk.inj e).1, (Prod.mk.inj e).2]

variable {q : ℕ} [NeZero q] {δ : ℝ} {yo : (SampleDomain → ZMod q) → W.M.F} {X : SampleDomain → ZMod q} {Z : SampleDomain → Θ}

abbrev upper_companion (p n : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ n) := (x.val : ZMod (p ^ n))

theorem constrained_shift_displacement_le (hj : j < n) (h : TaggedSlotIndex T j δ yo) (hX : Uniform2 X) (hi : Indep X Z) {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E)
    (hDeterminedByZ : determinedBy E Z) (h₁ : Uniform2 E₁) (h₂ : Uniform2 E₂) (i₁ : Indep E₁ (pair2 E₂ (pair2 X Z))) (i₂ : Indep E₂ (pair2 X Z))
    {g : RenamingGroup} (g₁ : rename2 g E₁ = fun ω => E₁ ω + upper_companion p n (X ω)) (g₂ : rename2 g E₂ = fun ω => E₂ ω + E ω)
    (hRenameZ : rename2 g (pair2 X Z) = pair2 X Z) (s : ℤ) (f : Θ → ℤ) {τ κ : ℝ}
    (wrap : prob (fun ω => upper_companion p n (X ω) + s * E ω ≠ upper_companion p n (shift2 X (fun ω => f (Z ω)) ω)) ≤ τ)
    (mod : ∀ L L', Uniform2 L → Uniform2 L' → prob (fun ω => L ω ≠ L' ω) ≤ τ → dist (T.q j L) (T.q j L') ≤ κ) :
    dist (g • (constrainedValue T j E₁ E₂ s ⊞₂ (yo (shift2 X fun ω => f (Z ω)) ⊞₂ upperScaleNN η lam • T.G j E)))
      (constrainedValue T j E₁ E₂ s ⊞₂ (yo (shift2 X fun ω => f (Z ω)) ⊞₂ upperScaleNN η lam • T.G j E)) ≤ δ + κ := by
  obtain ⟨hV, -⟩ := shift_nondegenerate_indep hX hi f
  obtain ⟨hL, iL⟩ := line_point_nondegenerate_indep h₁ i₁ s
  set V := shift2 X fun ω => f (Z ω)
  have hVDeterminedByPair : determinedBy V (pair2 X Z) := shift_determined_by_pair f
  have hEDeterminedByPair : determinedBy E (pair2 X Z) := fun _ _ e => hDeterminedByZ _ _ (Prod.mk.inj e).2
  have hComboIndepV : Indep (linearCombo E₁ E₂ s) V := iL.mono factors_through_self fun _ _ e => hVDeterminedByPair _ _ (Prod.mk.inj e).2
  have q := T.q_equivariant j hj
  have G := T.up_symmetric j hj.le
  have compatibility_of_successive_data : Invariant2 (pair2 X Z) (yo V) := (h.eqv.perm_apply_eq_of_fixes_torsion hV).mono hVDeterminedByPair
  have fd : Invariant2 (pair2 X Z) (upperScaleNN η lam • T.G j E) := fixed_smul ((G.eqv.perm_apply_eq_of_fixes_torsion hE).mono hEDeterminedByPair) _
  have flat := (T.G_le_self j hj.le).smul (upperScaleNN η lam) E₂ E (nondegenerate_pair_iff.2 ⟨h₂, hE, i₂.mono factors_through_self hEDeterminedByPair⟩)
  rw [box_interchange_of_independence iL i₂ (q.outputNode _ hL) (q.eqv.perm_apply_eq_of_fixes_torsion hL) ((G.outputNode _ h₂).smul _) (fixed_smul (G.eqv.perm_apply_eq_of_fixes_torsion h₂) _) compatibility_of_successive_data fd,
    smul_box2, smul_box2, smul_box2, compatibility_of_successive_data g hRenameZ, fd g hRenameZ, q.eqv g _ hL, smul_comm g, G.eqv g _ h₂, g₂, flat]
  refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
  have shift := h.down2 V hV _ hL hComboIndepV
  have hL' : Uniform2 fun ω => linearCombo E₁ E₂ s ω + upper_companion p n (V ω) := (hComboIndepV.shearMatrix hL fun c => Equiv.addRight (upper_companion p n c)).1
  have controlled_approx_of_same_point := mod _ _ (hL.rename2 g) hL' (le_of_eq_of_le (congrArg prob (funext fun ω => ?_)) wrap)
  · have hComboComparison := dist_box_eq_of_compatible (T.q j (rename2 g (linearCombo E₁ E₂ s))) (yo V) (T.q j fun ω => linearCombo E₁ E₂ s ω + upper_companion p n (V ω)) (yo V)
    rw [dist_self] at hComboComparison ⊢
    linarith [dist_triangle (T.q j (rename2 g (linearCombo E₁ E₂ s)) ⊞₂ yo V)
      ((T.q j fun ω => linearCombo E₁ E₂ s ω + upper_companion p n (V ω)) ⊞₂ yo V) (T.q j (linearCombo E₁ E₂ s) ⊞₂ yo V)]
  · have e₁ : E₁ (g.1.symm ω) = E₁ ω + upper_companion p n (X ω) := congrFun g₁ ω
    have e₂ : E₂ (g.1.symm ω) = E₂ ω + E ω := congrFun g₂ ω
    have e : rename2 g (linearCombo E₁ E₂ s) ω = linearCombo E₁ E₂ s ω + (upper_companion p n (X ω) + s * E ω) := by
      simp only [linearCombo, Function.comp, e₁, e₂]
      ring
    rw [e, ne_eq, add_right_inj]

omit [NeZero q] in
theorem projected_shift_dist_le_displacement (hj : j < n) (h₁ : Uniform2 E₁) (h₂ : Uniform2 E₂) (i₁ : Indep E₁ (pair2 E₂ (pair2 X Z)))
    (i₂ : Indep E₂ (pair2 X Z)) {g : RenamingGroup} (g₁ : rename2 g E₁ = fun ω => E₁ ω + upper_companion p n (X ω)) (hRenameShift : rename2 g X = X)
    {u : W.M.F} (hu : Invariant2 (pair2 X Z) u) :
    dist (T.q j (fun ω => E₁ ω + upper_companion p n (X ω)) ⊞₂ stabilizerProj X u) (T.q j E₁ ⊞₂ stabilizerProj X u) ≤
      dist (g • (constrainedValue T j E₁ E₂ 0 ⊞₂ u)) (constrainedValue T j E₁ E₂ 0 ⊞₂ u) := by
  have q := T.q_equivariant j hj
  have G := T.up_symmetric j hj.le
  have hScaledFixed : Invariant2 E₂ (upperScaleNN η lam • T.G j E₂) := fixed_smul (G.eqv.perm_apply_eq_of_fixes_torsion h₂) _
  have zero : linearCombo E₁ E₂ 0 = E₁ := funext fun ω => by simp [linearCombo]
  have hTransformPairEq : rename2 g (pair2 E₁ X) = pair2 (fun ω => E₁ ω + upper_companion p n (X ω)) X :=
    funext fun ω => Prod.ext (congrFun g₁ ω) (congrFun hRenameShift ω)
  have proj := stabilizer_proj_displacement_le (g := g) (Z := pair2 E₁ X) (hTransformPairEq ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (add_right_cancel (e₁.trans (congrArg _ (congrArg _ e₂.symm)))) e₂) (hTransformPairEq ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (congrArg₂ _ e₁ (congrArg _ e₂)) e₂) (constrainedValue T j E₁ E₂ 0 ⊞₂ u)
  refine le_of_eq_of_le ?_ proj
  rw [constrainedValue, zero, ← (dist_box_and_assoc_of_indep i₁ (q.outputNode _ h₁) (q.eqv.perm_apply_eq_of_fixes_torsion h₁) (hScaledFixed.mono fst_factors_through_pair) (hu.mono snd_factors_through_pair)).2,
    pair_proj_nested_box_of_indep i₁ i₂ fst_factors_through_pair (q.outputNode _ h₁) (q.eqv.perm_apply_eq_of_fixes_torsion h₁) ((G.outputNode _ h₂).smul _) hScaledFixed hu, smul_box2, q.eqv g _ h₁, g₁,
    fixed_proj X u g hRenameShift]

theorem approx_shift_invariant_of_transfer (hj : j < n) (h : TaggedSlotIndex T j δ yo) (hX : Uniform2 X) (hi : Indep X Z) {ε : Θ → ZMod (p ^ n)}
    (hE : Uniform2 fun ω => ε (Z ω)) {ι : Type} [Fintype ι] (c : ι → ℤ) (f : ι → Θ → ℤ) {y : W.M.F}
    {L : EvaluationTransfer W.M W.mass} {ν : ι → AlgebraicClosure (ZMod p)} (hν : ∀ i, ν i = c i) {ϑ R τ τ' κ D : ℝ}
    {u : W.M.F} (hu : Invariant2 (pair2 X Z) u)
    (hs : IsSplitAlong L ν ϑ R τ D (pair2 X Z) (fun i => yo (shift2 X fun ω => f i (Z ω)) ⊞₂ y) u)
    (hy : dist y (upperScaleNN η lam • T.G j fun ω => ε (Z ω)) ≤ τ) {a : ℝ≥0} (ha : (a : ℝ) ≤ R)
    (clip : ∀ E₁ E₂ s, Uniform2 (pair2 E₁ E₂) → dist (constrainedValue T j E₁ E₂ s) ((constrainedValue T j E₁ E₂ s).truncate2 a) ≤ τ)
    (saturated_of_lift_base : ∀ E₁ E₂, Uniform2 (pair2 E₁ E₂) → ∃ χ : Filtration2 L.S, IsBoundedBy χ R ∧ L.totalDegree2 χ ≠ ∞ ∧ ϑ * (L.totalDegree2 χ).toReal ≤ 1 ∧
      ∀ s : ℤ, dist (L.evalAt (s : AlgebraicClosure (ZMod p)) χ) (constrainedValue T j E₁ E₂ s) ≤ 3)
    (wrap : ∀ i, prob (fun ω => upper_companion p n (X ω) + c i * ε (Z ω) ≠ upper_companion p n (shift2 X (fun ω => f i (Z ω)) ω)) ≤ τ')
    (mod : ∀ L L', Uniform2 L → Uniform2 L' → prob (fun ω => L ω ≠ L' ω) ≤ τ' → dist (T.q j L) (T.q j L') ≤ κ)
    (X' : SampleDomain → ZMod q) (hX' : Uniform2 X') :
    ApproxShiftInvariant (δ + κ + 4 * τ + D) (T.q j) X' (upper_companion p n) (orbitExtension X (stabilizerProj X u) X') := by
  obtain ⟨E₂, h₂, i₂⟩ := exists_nondegenerate_indep (ZMod (p ^ n)) (hX.1.pair2 hi.2.1)
  obtain ⟨E₁, h₁, i₁⟩ := exists_nondegenerate_indep (ZMod (p ^ n)) (h₂.1.pair2 i₂.2.1)
  have h₁₂ : Uniform2 (pair2 E₁ E₂) := nondegenerate_pair_iff.2 ⟨h₁, h₂, i₁.mono factors_through_self fst_factors_through_pair⟩
  have i₁₂ := (i₁.box_assoc2 i₂).1
  obtain ⟨g, hGSpec, hRenameZ⟩ := exists_renaming_conditional_perm h₁₂ i₁₂ fun z => Equiv.addRight (upper_companion p n z.1, ε z.2)
  have g₁ : rename2 g E₁ = fun ω => E₁ ω + upper_companion p n (X ω) := congrArg (Prod.fst ∘ ·) hGSpec
  have g₂ : rename2 g E₂ = fun ω => E₂ ω + ε (Z ω) := congrArg (Prod.snd ∘ ·) hGSpec
  obtain ⟨χ, range, fin, dg, controlled_approx_of_same_point⟩ := saturated_of_lift_base E₁ E₂ h₁₂
  have hConstrainedFamily := hs (pair2 E₁ E₂) (fun i => constrainedValue T j E₁ E₂ (c i)) (fun i => (constrainedValue T j E₁ E₂ (c i)).truncate2 a)
    (constrainedValue T j E₁ E₂ 0) χ g (δ + κ + 4 * τ) h₁₂ i₁₂ (fun i => ⟨(constrained_value_polar_and_fixed hj h₁₂ _).1, (constrained_value_polar_and_fixed hj h₁₂ _).2,
      (isBoundedBy_truncate a _).mono ha, dist_comm _ _ |>.trans_le (clip E₁ E₂ _ h₁₂)⟩) (constrained_value_polar_and_fixed hj h₁₂ 0).1
    (constrained_value_polar_and_fixed hj h₁₂ 0).2 range fin dg (fun i => hν i ▸ controlled_approx_of_same_point (c i)) (by simpa using controlled_approx_of_same_point 0) fun i => by
      set v := yo (shift2 X fun ω => f i (Z ω))
      have inner := dist_box_eq_of_compatible v y v (upperScaleNN η lam • T.G j fun ω => ε (Z ω))
      have hConstrainedComparison := dist_box_eq_of_compatible ((constrainedValue T j E₁ E₂ (c i)).truncate2 a) (v ⊞₂ y) (constrainedValue T j E₁ E₂ (c i))
        (v ⊞₂ upperScaleNN η lam • T.G j fun ω => ε (Z ω))
      rw [dist_self] at inner
      rw [dist_comm (Filtration2.truncate2 _ _)] at hConstrainedComparison
      linarith [displacement_le_add_two_mul_dist g ((constrainedValue T j E₁ E₂ (c i)).truncate2 a ⊞₂ (v ⊞₂ y))
        (constrainedValue T j E₁ E₂ (c i) ⊞₂ (v ⊞₂ upperScaleNN η lam • T.G j fun ω => ε (Z ω))), clip E₁ E₂ (c i) h₁₂,
        constrained_shift_displacement_le hj h hX hi hE (fun _ _ e => congrArg ε e) h₁ h₂ i₁ i₂ g₁ g₂ hRenameZ (c i) (f i) (wrap i) mod]
  obtain ⟨eqv, self⟩ := orbit_extension_eqv_and_base hX (fixed_proj X u)
  refine approx_shift_of_one_nondegenerate_pair (T.q_equivariant j hj).eqv eqv (E := E₁) (X := X) (nondegenerate_pair_iff.2 ⟨h₁, hX, i₁.mono factors_through_self
    fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1⟩) ?_ X' hX'
  rw [self]
  exact (projected_shift_dist_le_displacement hj h₁ h₂ i₁ i₂ g₁ (congrArg (Prod.fst ∘ ·) hRenameZ) hu).trans hConstrainedFamily

end AuxiliaryTheory.PrimeCoordinates.EventMeasure
