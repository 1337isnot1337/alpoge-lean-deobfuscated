/- Reading edition
Shows every place lies under a place of the constant field extension, coefficients in a
basis control lifted orders, and the extension is unramified so lifted orders agree with
base orders.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

namespace ConstantExtensionPlaces

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem exists_eq_algebraMap_of_isAlgebraic [IsAlgClosed k] {g : F}
    (h : IsAlgebraic k g) : ∃ c : k, g = algebraMap k F c := by
  have hi := h.isIntegral
  have hd := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi)
  obtain ⟨c, hc⟩ := (minpoly.natDegree_eq_one_iff (A := k) (x := g)).mp
    (Polynomial.natDegree_eq_of_degree_eq_some hd)
  exact ⟨c, hc.symm⟩

private theorem isAlgebraic_over_adjoin_transcendental2 [IsCurveFunctionField k F] {g : F} (hg : Transcendental k g) :
    Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun _ : Unit => g)) F := by
  obtain ⟨x, -, hfin⟩ := (inferInstance : IsCurveFunctionField k F).exists_transcendental5
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin k ({x} : Set F)) F := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  have h2 : Algebra.trdeg k F ≤ Cardinal.mk ({x} : Set F) :=
    Algebra.IsAlgebraic.trdeg_le_cardinalMk k ({x} : Set F)
  have hind : AlgebraicIndependent k (fun _ : Unit => g) :=
    algebraicIndependent_unique_type_iff.mpr hg
  refine (hind.isTranscendenceBasis_of_trdeg_le_of_finite ?_).isAlgebraic
  simpa using h2

private theorem aeval_order_zero_of_no_const [IsCurveFunctionField k F] [IsAlgClosed k] (hM : OrderMul) (hC : orderConstZero)
    (P : Place5 k F) {g : F}
    (hg : ∀ c : k, g - algebraMap k F c ≠ 0 ∧ P.order3 (g - algebraMap k F c) = 0) :
    ∀ (n : ℕ) (q : Polynomial k), q.natDegree = n → q ≠ 0 →
      Polynomial.aeval g q ≠ 0 ∧ P.order3 (Polynomial.aeval g q) = 0 := by
  intro n
  induction n with
  | zero =>
    intro q hn hq
    have hc : q.coeff 0 ≠ 0 := by
      intro h0
      apply hq
      rw [Polynomial.eq_C_of_natDegree_eq_zero hn, h0, map_zero]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hn, Polynomial.aeval_C]
    exact ⟨(map_ne_zero _).mpr hc, hC k F P _ hc⟩
  | succ n ih =>
    intro q hn hq
    have hDegNe : q.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hq]
      exact_mod_cast (by omega : q.natDegree ≠ 0)
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q hDegNe
    have hMulDiv := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hc
    have hq' : q /ₘ (Polynomial.X - Polynomial.C c) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hMulDiv
      exact hq hMulDiv.symm
    have hDegDiv : (q /ₘ (Polynomial.X - Polynomial.C c)).natDegree = n := by
      have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hq'
      rw [hMulDiv, Polynomial.natDegree_X_sub_C] at this
      omega
    obtain ⟨h1, h2⟩ := ih _ hDegDiv hq'
    rw [← hMulDiv, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    refine ⟨mul_ne_zero (hg c).1 h1, ?_⟩
    rw [hM k F P _ _ (hg c).1 h1, (hg c).2, h2, add_zero]

private theorem exists_const_sub_order_pos [IsCurveFunctionField k F] (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero)
    (hP : existsUniformizer) (P : Place5 k F) {g : F} (hg : P.OrderAtLeast3 0 g) :
    ∃ c : k, P.OrderAtLeast3 1 (g - algebraMap k F c) := by
  have : IsAlgClosed k := (inferInstance : IsCurveFunctionField k F).isAlgClosed2
  by_cases halg : IsAlgebraic k g
  · obtain ⟨c, rfl⟩ := exists_eq_algebraMap_of_isAlgebraic halg
    exact ⟨c, Or.inl (sub_self _)⟩
  by_contra hno
  push Not at hno
  have hTranscend : ∀ c : k, g - algebraMap k F c ≠ 0 ∧ P.order3 (g - algebraMap k F c) = 0 := by
    intro c
    have h1 := hno c
    have hNonzero : g - algebraMap k F c ≠ 0 := fun h => h1 (Or.inl h)
    have h0 : P.OrderAtLeast3 0 (g - algebraMap k F c) := P.bounded_sub8 hM hA hg (P.ordGe_zero_algebraMap hC c)
    have h2 := (P.upperTail_iff_of_ne_zero hNonzero).mp h0
    have h3 : ¬ 1 ≤ P.order3 (g - algebraMap k F c) := fun h => h1 (Or.inr h)
    exact ⟨hNonzero, by omega⟩
  have := isAlgebraic_over_adjoin_transcendental2 (k := k) (F := F) (g := g) halg
  obtain ⟨p, hp0, hpz⟩ :=
    Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin k (Set.range fun _ : Unit => g)) P.uniformizer5
  have hNonzero2 : ∀ a : Algebra.adjoin k (Set.range fun _ : Unit => g), a ≠ 0 →
      algebraMap _ F a ≠ 0 ∧ P.order3 (algebraMap _ F a) = 0 := by
    intro a ha
    have hmem : (a : F) ∈ Algebra.adjoin k ({g} : Set F) := by
      simpa [Set.range_const] using a.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨q, hq⟩ := hmem
    have hQNeZero : q ≠ 0 := by
      rintro rfl
      apply ha
      ext
      simpa using hq.symm
    change (a : F) ≠ 0 ∧ P.order3 (a : F) = 0
    rw [← hq]
    exact aeval_order_zero_of_no_const hM hC P hTranscend _ q rfl hQNeZero
  have hz := P.order_uniformizer hP
  have hParamNeZero2 := P.uniformizer_ne_zero4 hP
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hpz
  have hj : p.natTrailingDegree ∈ p.support := Polynomial.natTrailingDegree_mem_support_of_nonzero hp0
  rw [← Finset.add_sum_erase _ _ hj] at hpz
  have hTrail : P.OrderAtLeast3 (p.natTrailingDegree + 1) (∑ i ∈ p.support.erase p.natTrailingDegree,
      algebraMap _ F (p.coeff i) * P.uniformizer5 ^ i) := by
    apply P.bounded_sum27 hA
    intro i hi
    have hij : p.natTrailingDegree < i :=
      lt_of_le_of_ne (Polynomial.natTrailingDegree_le_of_mem_supp i (Finset.mem_of_mem_erase hi))
        (Ne.symm (Finset.ne_of_mem_erase hi))
    have hci := hNonzero2 (p.coeff i) (Polynomial.mem_support_iff.mp (Finset.mem_of_mem_erase hi))
    right
    rw [hM k F P _ _ hci.1 (pow_ne_zero _ hParamNeZero2), hci.2, P.order_pow18 hM hParamNeZero2, hz]
    omega
  have hcj := hNonzero2 (p.coeff p.natTrailingDegree) (Polynomial.mem_support_iff.mp hj)
  have hlead := eq_neg_of_add_eq_zero_left hpz
  have hneg := P.bounded_neg7 hM hTrail
  rw [← hlead] at hneg
  rcases hneg with h | h
  · exact mul_ne_zero hcj.1 (pow_ne_zero _ hParamNeZero2) h
  · rw [hM k F P _ _ hcj.1 (pow_ne_zero _ hParamNeZero2), hcj.2, P.order_pow18 hM hParamNeZero2, hz] at h
    omega

variable {k' F' : Type} [Field k'] [Field F'] [Algebra k k'] [Algebra k F'] [Algebra k' F']
  [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']

private theorem linearIndependent_basis_algebraMap (hE : isBaseExtension k F k' F') {ι : Type} (b : Module.Basis ι k k') :
    LinearIndependent F (fun i => algebraMap k' F' (b i)) := by
  rw [linearIndependent_iff]
  intro l hl
  apply TensorProduct.sum_tmul_basis_left_eq_zero b l
  apply hE.2
  rw [map_zero]
  rw [Finsupp.linearCombination_apply] at hl
  simpa [Finsupp.sum, map_sum, Algebra.TensorProduct.productMap_apply_tmul, Algebra.smul_def,
    mul_comm] using hl

private theorem exists_basis_combination {ι : Type} (b : Module.Basis ι k k') {r : F'}
    (hr : r ∈ Algebra.adjoin k' (Set.range (algebraMap F F'))) :
    ∃ φ : ι →₀ F, r = Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ := by
  let f := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
    (IsScalarTower.toAlgHom k F F')
  have hrange : r ∈ Set.range f := by
    refine Algebra.adjoin_induction (p := fun x _ => x ∈ Set.range f) ?_ ?_ ?_ ?_ hr
    · rintro _ ⟨a, rfl⟩
      exact ⟨1 ⊗ₜ a, by simp [f]⟩
    · intro c
      exact ⟨c ⊗ₜ 1, by simp [f]⟩
    · rintro x y - - ⟨u, rfl⟩ ⟨v, rfl⟩
      exact ⟨u + v, map_add f u v⟩
    · rintro x y - - ⟨u, rfl⟩ ⟨v, rfl⟩
      exact ⟨u * v, map_mul f u v⟩
  obtain ⟨x, rfl⟩ := hrange
  obtain ⟨φ, rfl⟩ := TensorProduct.eq_repr_basis_left b x
  refine ⟨φ, ?_⟩
  rw [Finsupp.linearCombination_apply]
  simp [f, Finsupp.sum, map_sum, Algebra.TensorProduct.productMap_apply_tmul, Algebra.smul_def,
    mul_comm]

private theorem exists_quotient_linearCombination (hE : isBaseExtension k F k' F') {ι : Type} (b : Module.Basis ι k k') (y : F') :
    ∃ φ ψ : ι →₀ F, y = Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ /
      Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) ψ := by
  have hy : y ∈ IntermediateField.adjoin k' (Set.range (algebraMap F F')) := by
    rw [hE.1]; exact IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hy
  obtain ⟨φ, rfl⟩ := exists_basis_combination b hr
  obtain ⟨ψ, rfl⟩ := exists_basis_combination b hs
  exact ⟨φ, ψ, rfl⟩

private def placeSubalgebra2 (P : Place5 k F) : Subalgebra k F :=
  { P.R.toSubring with algebraMap_mem' := P.algebraMapMem }

private theorem linearCombination_mapRange_const {ι : Type} (b : Module.Basis ι k k') (c : ι →₀ k) :
    Finsupp.linearCombination F (fun i => algebraMap k' F' (b i))
      (c.mapRange (algebraMap k F) (map_zero _)) =
    algebraMap k' F' (Finsupp.linearCombination k b c) := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (h := fun i a => a • algebraMap k' F' (b i)) (fun _ => zero_smul _ _), map_finsuppSum]
  refine Finsupp.sum_congr fun i _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply k k' F']

private theorem exists_place_above2 [IsCurveFunctionField k F] [IsCurveFunctionField k' F'] (hM : OrderMul)
    (hC : orderConstZero) (hMemRingIff : memRingIffUpperTail) (hP : existsUniformizer) (hE : isBaseExtension k F k' F')
    (P : Place5 k F) : ∃ P' : Place5 k' F', P'.R.comap (algebraMap F F') = P.R := by
  let b := Module.Basis.ofVectorSpace k k'
  have hli := linearIndependent_basis_algebraMap (F := F) (F' := F') hE b
  let f := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
    ((IsScalarTower.toAlgHom k F F').comp (placeSubalgebra2 P).val)
  let A : Subring F' := f.range.toSubring
  have hfA : ∀ x, f x ∈ A := fun x => ⟨x, rfl⟩
  have hRA : ∀ g ∈ P.R, algebraMap F F' g ∈ A := fun g hg => by
    have := hfA (1 ⊗ₜ ⟨g, hg⟩)
    simpa [f, Algebra.TensorProduct.productMap_apply_tmul] using this
  have hMemA : ∀ c : k', algebraMap k' F' c ∈ A := fun c => by
    have := hfA (c ⊗ₜ 1)
    simpa [f, Algebra.TensorProduct.productMap_apply_tmul] using this
  have hSecondJoint2 : P.order3 P.uniformizer5 = 1 := P.order_uniformizer hP
  have hParamNeZero2 : P.uniformizer5 ≠ 0 := P.uniformizer_ne_zero4 hP
  have hParamMem : P.uniformizer5 ∈ P.R := (hMemRingIff k F P _).mpr (Or.inr (by omega))
  have hI : Ideal.span {(⟨algebraMap F F' P.uniformizer5, hRA _ hParamMem⟩ : A)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    rintro ⟨u, hu⟩
    have hmem : ((↑(u⁻¹ : Aˣ) : A) : F') ∈ f.range := ((u⁻¹ : Aˣ) : A).2
    obtain ⟨x, hx⟩ := (AlgHom.mem_range f).mp hmem
    have hInv : algebraMap F F' P.uniformizer5 * f x = 1 := by
      have h1 := congrArg Subtype.val u.mul_inv
      rw [hu] at h1
      rw [hx]
      exact h1
    obtain ⟨φ, hφ⟩ := TensorProduct.eq_repr_basis_left b x
    let φ' := φ.mapRange (fun n : placeSubalgebra2 P => (n : F)) rfl
    have hfx : f x = φ.sum fun i n => algebraMap k' F' (b i) * algebraMap F F' (n : F) := by
      rw [← hφ, map_finsuppSum]
      rfl
    have hlc : Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) (P.uniformizer5 • φ') =
        Finsupp.linearCombination F (fun i => algebraMap k' F' (b i))
          ((b.repr 1).mapRange (algebraMap k F) (map_zero _)) := by
      rw [linearCombination_mapRange_const, b.linearCombination_repr, map_one, map_smul, ← hInv, hfx,
        Finsupp.linearCombination_apply,
        Finsupp.sum_mapRange_index (h := fun i a => a • algebraMap k' F' (b i))
          (fun _ => zero_smul _ _), Algebra.smul_def, Finsupp.mul_sum, Finsupp.mul_sum]
      unfold Finsupp.sum
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Algebra.smul_def]
      ring
    have heq := hli hlc
    obtain ⟨i, hi⟩ : ∃ i, b.repr 1 i ≠ 0 := by
      by_contra h
      push Not at h
      have : b.repr 1 = 0 := Finsupp.ext h
      exact one_ne_zero ((b.repr.map_eq_zero_iff).mp this)
    have hzi := congrArg (fun ψ => ψ i) heq
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply, φ'] at hzi
    have hPhiMem : ((φ i : placeSubalgebra2 P) : F) ∈ P.R := (φ i).2
    by_cases h0 : ((φ i : placeSubalgebra2 P) : F) = 0
    · rw [h0, mul_zero] at hzi
      exact hi ((map_eq_zero_iff _ (algebraMap k F).injective).mp hzi.symm)
    · have hUpperTail11 := (hMemRingIff k F P _).mp hPhiMem
      have h1 := hM k F P _ _ hParamNeZero2 h0
      rw [hzi, hC k F P _ hi] at h1
      rcases hUpperTail11 with h | h
      · exact h0 h
      · omega
  obtain ⟨V, hRangeLe, hV⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have hAMemV : ∀ y ∈ A, y ∈ V := fun y hy => hRangeLe hy
  have hzV : algebraMap F F' P.uniformizer5 ∈ V.nonunits :=
    hV ⟨_, Ideal.mem_span_singleton_self _, rfl⟩
  have hInvNotMem : (algebraMap F F' P.uniformizer5)⁻¹ ∉ V := by
    rcases (ValuationSubring.mem_nonunits_iff_or (A := V)).mp hzV with h | h
    · exact absurd h ((map_ne_zero _).mpr hParamNeZero2)
    · exact h
  refine ⟨⟨V, fun c => hAMemV _ (hMemA c), fun h => hInvNotMem (h ▸ ValuationSubring.mem_top _)⟩, ?_⟩
  ext g
  rw [ValuationSubring.mem_comap]
  change algebraMap F F' g ∈ V ↔ g ∈ P.R
  refine ⟨fun hg => ?_, fun hg => hAMemV _ (hRA g hg)⟩
  by_contra hNotMem84
  have hNotUpperTail2 : ¬ P.OrderAtLeast3 0 g := fun h => hNotMem84 ((hMemRingIff k F P g).mpr h)
  have hg0 : g ≠ 0 := fun h => hNotUpperTail2 (Or.inl h)
  have hneg : P.order3 g < 0 := by
    by_contra h
    exact hNotUpperTail2 (Or.inr (by omega))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, P.order3 g = -((m : ℤ) + 1) := ⟨(-P.order3 g - 1).toNat, by omega⟩
  have hu0 : g * P.uniformizer5 ^ (m + 1) ≠ 0 := mul_ne_zero hg0 (pow_ne_zero _ hParamNeZero2)
  have hu : P.order3 (g * P.uniformizer5 ^ (m + 1)) = 0 := by
    rw [hM k F P _ _ hg0 (pow_ne_zero _ hParamNeZero2), P.order_pow18 hM hParamNeZero2, hm, hSecondJoint2]
    push_cast
    ring
  have hInvMem : (g * P.uniformizer5 ^ (m + 1))⁻¹ ∈ P.R :=
    (hMemRingIff k F P _).mpr (Or.inr (by rw [P.valuation_order_inv hM hu0, hu]; norm_num))
  have hInvEq : (P.uniformizer5)⁻¹ = g * P.uniformizer5 ^ m * (g * P.uniformizer5 ^ (m + 1))⁻¹ := by
    field_simp
    ring
  apply hInvNotMem
  rw [← map_inv₀, hInvEq, map_mul, map_mul, map_pow]
  exact mul_mem (mul_mem hg (pow_mem (hAMemV _ (hRA _ hParamMem)) m)) (hAMemV _ (hRA _ hInvMem))



section ParamSection

variable [IsCurveFunctionField k F] [IsCurveFunctionField k' F']

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] [IsCurveFunctionField k F]
  [IsCurveFunctionField k' F'] in
private theorem algebraMap_mem_iff_of_comap_eq {P' : Place5 k' F'} {P : Place5 k F}
    (h : P'.R.comap (algebraMap F F') = P.R) {f : F} : algebraMap F F' f ∈ P'.R ↔ f ∈ P.R := by
  rw [← h, ValuationSubring.mem_comap]

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] in
private theorem lift_order_zero_of_unit (hM : OrderMul) (hMemRingIff : memRingIffUpperTail) {P' : Place5 k' F'}
    {P : Place5 k F} (h : P'.R.comap (algebraMap F F') = P.R) {u : F} (hu : u ≠ 0)
    (h0 : P.order3 u = 0) : P'.order3 (algebraMap F F' u) = 0 := by
  have hu1 : u ∈ P.R := (hMemRingIff k F P u).mpr (Or.inr h0.ge)
  have hu2 : u⁻¹ ∈ P.R := (hMemRingIff k F P _).mpr (Or.inr (by rw [P.valuation_order_inv hM hu, h0]; simp))
  have hu' : algebraMap F F' u ≠ 0 := (map_ne_zero _).mpr hu
  have h1 := ((hMemRingIff k' F' P' _).mp ((algebraMap_mem_iff_of_comap_eq h).mpr hu1)).resolve_left hu'
  have h2 := ((hMemRingIff k' F' P' _).mp ((algebraMap_mem_iff_of_comap_eq h).mpr hu2))
  rw [map_inv₀] at h2
  have h2 := h2.resolve_left (inv_ne_zero hu')
  rw [P'.valuation_order_inv hM hu'] at h2
  omega

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] in
private theorem lift_order_eq_ramification_mul (hM : OrderMul) (hMemRingIff : memRingIffUpperTail) (hP : existsUniformizer) {P' : Place5 k' F'}
    {P : Place5 k F} (h : P'.R.comap (algebraMap F F') = P.R) {f : F} (hf : f ≠ 0) :
    P'.order3 (algebraMap F F' f) = P'.order3 (algebraMap F F' P.uniformizer5) * P.order3 f := by
  have hz := P.uniformizer_ne_zero4 hP
  have hSecondJoint2 := P.order_uniformizer hP
  set m := P.order3 f
  have hu : f * P.uniformizer5 ^ (-m) ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ hz)
  have hu0 : P.order3 (f * P.uniformizer5 ^ (-m)) = 0 := by
    rw [hM k F P _ _ hf (zpow_ne_zero _ hz), P.order_zpow2 hM hz, hSecondJoint2]; ring
  have hfe : f = (f * P.uniformizer5 ^ (-m)) * P.uniformizer5 ^ m := by
    rw [mul_assoc, ← zpow_add₀ hz]; simp
  have hz' : algebraMap F F' P.uniformizer5 ≠ 0 := (map_ne_zero _).mpr hz
  rw [hfe, map_mul, hM k' F' P' _ _ ((map_ne_zero _).mpr hu) (by simpa using zpow_ne_zero m hz'),
    lift_order_zero_of_unit hM hMemRingIff h hu hu0, map_zpow₀, P'.order_zpow2 hM hz']
  ring

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] in
private theorem one_le_ramification (hM : OrderMul) (hMemRingIff : memRingIffUpperTail) (hP : existsUniformizer) {P' : Place5 k' F'}
    {P : Place5 k F} (h : P'.R.comap (algebraMap F F') = P.R) :
    1 ≤ P'.order3 (algebraMap F F' P.uniformizer5) := by
  have hz := P.uniformizer_ne_zero4 hP
  have hSecondJoint2 := P.order_uniformizer hP
  have hz' : algebraMap F F' P.uniformizer5 ≠ 0 := (map_ne_zero _).mpr hz
  have hmem : P.uniformizer5 ∈ P.R := (hMemRingIff k F P _).mpr (Or.inr (by rw [hSecondJoint2]; norm_num))
  have h0 := ((hMemRingIff k' F' P' _).mp ((algebraMap_mem_iff_of_comap_eq h).mpr hmem)).resolve_left hz'
  by_contra hlt
  have he : P'.order3 (algebraMap F F' P.uniformizer5) = 0 := by omega
  have hinv : algebraMap F F' P.uniformizer5⁻¹ ∈ P'.R := by
    refine (hMemRingIff k' F' P' _).mpr (Or.inr ?_)
    rw [map_inv₀, P'.valuation_order_inv hM hz', he]; simp
  have := ((hMemRingIff k F P _).mp ((algebraMap_mem_iff_of_comap_eq h).mp hinv)).resolve_left (inv_ne_zero hz)
  rw [P.valuation_order_inv hM hz, hSecondJoint2] at this
  omega

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] in
private theorem lift_order_pos_of_order_pos (hM : OrderMul) (hMemRingIff : memRingIffUpperTail) (hP : existsUniformizer) {P' : Place5 k' F'}
    {P : Place5 k F} (h : P'.R.comap (algebraMap F F') = P.R) {f : F} (hf : P.OrderAtLeast3 1 f) :
    P'.OrderAtLeast3 1 (algebraMap F F' f) := by
  rcases hf with hf | hf
  · left; simp [hf]
  by_cases h0 : f = 0
  · left; simp [h0]
  right
  rw [lift_order_eq_ramification_mul hM hMemRingIff hP h h0]
  have := one_le_ramification hM hMemRingIff hP h
  nlinarith

variable {ι : Type} (b : Module.Basis ι k k')

private theorem combination_unit_of_unit_coeff (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) (hMemRingIff : memRingIffUpperTail)
    (hP : existsUniformizer) {P' : Place5 k' F'} {P : Place5 k F}
    (h : P'.R.comap (algebraMap F F') = P.R) (φ : ι →₀ F) (hφ : ∀ i, P.OrderAtLeast3 0 (φ i)) (j : ι)
    (hj : φ j ≠ 0) (hj0 : P.order3 (φ j) = 0) :
    Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ ≠ 0 ∧
      P'.order3 (Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ) = 0 := by
  choose a ha using fun i => exists_const_sub_order_pos hM hA hC hP P (hφ i)
  set y := Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ
  set C : k' := ∑ i ∈ φ.support, a i • b i
  set D : F' := ∑ i ∈ φ.support, (φ i - algebraMap k F (a i)) • algebraMap k' F' (b i)
  have hy : y = algebraMap k' F' C + D := by
    simp only [y, C, D, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def (a i) (b i), map_mul, ← IsScalarTower.algebraMap_apply k k' F',
      IsScalarTower.algebraMap_apply k F F', Algebra.smul_def, Algebra.smul_def, map_sub]
    ring
  have haj : a j ≠ 0 := by
    intro h0
    have := ha j
    rw [h0, map_zero, sub_zero] at this
    have := this.resolve_left hj
    omega
  have hCNe : C ≠ 0 := by
    intro h0
    have := (linearIndependent_iff'.mp b.linearIndependent) φ.support a h0 j
      (Finsupp.mem_support_iff.mpr hj)
    exact haj this
  have hD : P'.OrderAtLeast3 1 D := by
    refine P'.bounded_sum27 hA _ _ _ fun i _ => ?_
    rw [Algebra.smul_def]
    simpa using P'.bounded_mul67 hM (lift_order_pos_of_order_pos hM hMemRingIff hP h (ha i)) (P'.ordGe_zero_algebraMap hC (b i))
  have hnot : ¬ P'.OrderAtLeast3 1 y := by
    intro hy1
    have h2 : P'.OrderAtLeast3 1 (algebraMap k' F' C) := by
      have := P'.bounded_sub8 hM hA hy1 hD
      rwa [hy, add_sub_cancel_right] at this
    exact hCNe (P'.eq_zero_of_const_upperTail_one hC h2)
  have hy0 : y ≠ 0 := fun h0 => hnot (Or.inl h0)
  refine ⟨hy0, ?_⟩
  have hUpperTail11 : P'.OrderAtLeast3 0 y := by
    rw [hy]; exact hA k' F' P' 0 _ _ (P'.ordGe_zero_algebraMap hC C) (P'.bounded_mono232 (by norm_num) hD)
  have h1 := hUpperTail11.resolve_left hy0
  have h2 : ¬ 1 ≤ P'.order3 y := fun h' => hnot (Or.inr h')
  omega

private theorem combination_order_eq_min_coeff (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) (hMemRingIff : memRingIffUpperTail)
    (hP : existsUniformizer) {P' : Place5 k' F'} {P : Place5 k F}
    (h : P'.R.comap (algebraMap F F') = P.R) (φ : ι →₀ F) (hφ : φ ≠ 0) :
    ∃ m : ℤ, (∀ i, P.OrderAtLeast3 m (φ i)) ∧ (∃ j, φ j ≠ 0 ∧ P.order3 (φ j) = m) ∧
      Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ ≠ 0 ∧
      P'.order3 (Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ) =
        P'.order3 (algebraMap F F' P.uniformizer5) * m := by
  have hNonzero : φ.support.Nonempty := Finsupp.support_nonempty_iff.mpr hφ
  obtain ⟨j, hj, hMin⟩ := φ.support.exists_min_image (fun i => P.order3 (φ i)) hNonzero
  have hj0 : φ j ≠ 0 := Finsupp.mem_support_iff.mp hj
  set m := P.order3 (φ j)
  have hUpperTail11 : ∀ i, P.OrderAtLeast3 m (φ i) := by
    intro i
    by_cases hi : φ i = 0
    · exact Or.inl hi
    · exact Or.inr (hMin i (Finsupp.mem_support_iff.mpr hi))
  have hz := P.uniformizer_ne_zero4 hP
  have hSecondJoint2 := P.order_uniformizer hP
  have hValPow : P.order3 (P.uniformizer5 ^ (-m)) = -m := by rw [P.order_zpow2 hM hz, hSecondJoint2]; ring
  set ψ := (P.uniformizer5 ^ (-m)) • φ
  have hψ : ∀ i, P.OrderAtLeast3 0 (ψ i) := by
    intro i
    have := P.bounded_mul67 hM (Or.inr hValPow.ge : P.OrderAtLeast3 (-m) (P.uniformizer5 ^ (-m))) (hUpperTail11 i)
    simpa [ψ] using this
  have hPsiNe : ψ j ≠ 0 := by
    simp only [ψ, Finsupp.smul_apply, smul_eq_mul]
    exact mul_ne_zero (zpow_ne_zero _ hz) hj0
  have hPsiOrderZero : P.order3 (ψ j) = 0 := by
    simp only [ψ, Finsupp.smul_apply, smul_eq_mul]
    rw [hM k F P _ _ (zpow_ne_zero _ hz) hj0, hValPow]; ring
  obtain ⟨hy0, hy⟩ := combination_unit_of_unit_coeff b hM hA hC hMemRingIff hP h ψ hψ j hPsiNe hPsiOrderZero
  have hrel : Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ =
      algebraMap F F' (P.uniformizer5 ^ m) *
        Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) ψ := by
    rw [map_smul, ← Algebra.smul_def, smul_smul, ← zpow_add₀ hz]; simp
  have hPowNe : P.uniformizer5 ^ m ≠ 0 := zpow_ne_zero _ hz
  refine ⟨m, hUpperTail11, ⟨j, hj0, rfl⟩, ?_, ?_⟩
  · rw [hrel]; exact mul_ne_zero ((map_ne_zero _).mpr hPowNe) hy0
  · rw [hrel, hM k' F' P' _ _ ((map_ne_zero _).mpr hPowNe) hy0, hy,
      lift_order_eq_ramification_mul hM hMemRingIff hP h hPowNe, P.order_zpow2 hM hz, hSecondJoint2]
    ring

omit [IsCurveFunctionField k F] in
private theorem min_coeff_order_unique {φ : ι →₀ F} {P : Place5 k F} {m n : ℤ}
    (hm : (∀ i, P.OrderAtLeast3 m (φ i)) ∧ ∃ j, φ j ≠ 0 ∧ P.order3 (φ j) = m)
    (hn : (∀ i, P.OrderAtLeast3 n (φ i)) ∧ ∃ j, φ j ≠ 0 ∧ P.order3 (φ j) = n) : m = n := by
  obtain ⟨hm1, j, hj, hjm⟩ := hm
  obtain ⟨hn1, l, hl, hln⟩ := hn
  have h1 := (hm1 l).resolve_left hl
  have h2 := (hn1 j).resolve_left hj
  omega

private theorem ramification_eq_one (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) (hMemRingIff : memRingIffUpperTail)
    (hP : existsUniformizer) (hE : isBaseExtension k F k' F') {P' : Place5 k' F'} {P : Place5 k F}
    (h : P'.R.comap (algebraMap F F') = P.R) : P'.order3 (algebraMap F F' P.uniformizer5) = 1 := by
  let b := Module.Basis.ofVectorSpace k k'
  obtain ⟨t, ht⟩ := hP k' F' P'
  obtain ⟨φ, ψ, hφψ⟩ := exists_quotient_linearCombination hE b t
  have hTNe : t ≠ 0 := by
    intro h0; rw [h0, Place5.valuation_order_zero] at ht; exact absurd ht (by norm_num)
  have hφ : φ ≠ 0 := by intro h0; rw [h0, map_zero, zero_div] at hφψ; exact hTNe hφψ
  have hψ : ψ ≠ 0 := by intro h0; rw [h0, map_zero, div_zero] at hφψ; exact hTNe hφψ
  obtain ⟨m, -, -, h1, hSpec⟩ := combination_order_eq_min_coeff b hM hA hC hMemRingIff hP h φ hφ
  obtain ⟨n, -, -, h2, h2'⟩ := combination_order_eq_min_coeff b hM hA hC hMemRingIff hP h ψ hψ
  rw [hφψ, P'.order_div9 hM h1 h2, hSpec, h2', ← mul_sub] at ht
  exact Int.eq_one_of_mul_eq_one_right (by have := one_le_ramification hM hMemRingIff hP h; omega) ht

end ParamSection

private theorem ord_algebraMap_of_comap_eq2 [IsCurveFunctionField k F] [IsCurveFunctionField k' F'] (hM : OrderMul) (hA : upperTailAdd)
    (hC : orderConstZero) (hMemRingIff : memRingIffUpperTail) (hP : existsUniformizer) (hE : isBaseExtension k F k' F')
    (P' : Place5 k' F') (P : Place5 k F) (h : P'.R.comap (algebraMap F F') = P.R) (f : F) :
    P'.order3 (algebraMap F F' f) = P.order3 f := by
  by_cases hf : f = 0
  · simp [hf, Place5.valuation_order_zero]
  rw [lift_order_eq_ramification_mul hM hMemRingIff hP h hf, ramification_eq_one hM hA hC hMemRingIff hP hE h, one_mul]

private theorem eq_of_comap_eq [IsCurveFunctionField k F] [IsCurveFunctionField k' F'] (hM : OrderMul) (hA : upperTailAdd)
    (hC : orderConstZero) (hMemRingIff : memRingIffUpperTail) (hP : existsUniformizer) (hE : isBaseExtension k F k' F')
    (P₁ P₂ : Place5 k' F') (P : Place5 k F) (h₁ : P₁.R.comap (algebraMap F F') = P.R)
    (h₂ : P₂.R.comap (algebraMap F F') = P.R) : P₁ = P₂ := by
  let b := Module.Basis.ofVectorSpace k k'
  apply Place5.ext_of_valuation_subring_eq
  ext y
  rw [hMemRingIff k' F' P₁ y, hMemRingIff k' F' P₂ y]
  by_cases hy : y = 0
  · simp [hy, Place5.OrderAtLeast3]
  obtain ⟨φ, ψ, hφψ⟩ := exists_quotient_linearCombination hE b y
  have hφ : φ ≠ 0 := by intro h0; rw [h0, map_zero, zero_div] at hφψ; exact hy hφψ
  have hψ : ψ ≠ 0 := by intro h0; rw [h0, map_zero, div_zero] at hφψ; exact hy hφψ
  obtain ⟨m₁, hm₁, hmFirstSpec, hmFirstAux, hmFirstResult⟩ := combination_order_eq_min_coeff b hM hA hC hMemRingIff hP h₁ φ hφ
  obtain ⟨n₁, hn₁, hn₁', hnFirstAux, hnFirstResult⟩ := combination_order_eq_min_coeff b hM hA hC hMemRingIff hP h₁ ψ hψ
  obtain ⟨m₂, hm₂, hBound, -, hmSecondResult⟩ := combination_order_eq_min_coeff b hM hA hC hMemRingIff hP h₂ φ hφ
  obtain ⟨n₂, hn₂, hn₂', -, hnSecondResult⟩ := combination_order_eq_min_coeff b hM hA hC hMemRingIff hP h₂ ψ hψ
  have hm := min_coeff_order_unique ⟨hm₁, hmFirstSpec⟩ ⟨hm₂, hBound⟩
  have hn := min_coeff_order_unique ⟨hn₁, hn₁'⟩ ⟨hn₂, hn₂'⟩
  have o₁ : P₁.order3 y = m₁ - n₁ := by
    rw [hφψ, P₁.order_div9 hM hmFirstAux hnFirstAux, hmFirstResult, hnFirstResult, ramification_eq_one hM hA hC hMemRingIff hP hE h₁]; ring
  have o₂ : P₂.order3 y = m₂ - n₂ := by
    rw [hφψ, P₂.order_div9 hM hmFirstAux hnFirstAux, hmSecondResult, hnSecondResult, ramification_eq_one hM hA hC hMemRingIff hP hE h₂]; ring
  simp only [Place5.OrderAtLeast3, hy, false_or, o₁, o₂, hm, hn]

end ConstantExtensionPlaces

theorem constant_extension_places_unramified : ConstantExtensionStep := by
  intro _ hM hA hC hMemRingIff hP _ _ _ k F k' F' _ _ _ _ _ _ _ _ _ _ _ hF hF' hE
  refine ⟨fun P' => ?_, fun P => ?_⟩
  · by_cases htop : P'.R.comap (algebraMap F F') = ⊤
    · right
      intro f
      refine (hMemRingIff k' F' P' _).mp ?_
      have : f ∈ P'.R.comap (algebraMap F F') := by rw [htop]; exact ValuationSubring.mem_top f
      exact ValuationSubring.mem_comap.mp this
    · left
      let P : Place5 k F :=
        { R := P'.R.comap (algebraMap F F')
          algebraMapMem := fun c => by
            rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
              IsScalarTower.algebraMap_apply k k' F']
            exact P'.algebraMapMem _
          ne_top := htop }
      exact ⟨P, rfl, ConstantExtensionPlaces.ord_algebraMap_of_comap_eq2 hM hA hC hMemRingIff hP hE P' P rfl⟩
  · obtain ⟨P', hP'⟩ := ConstantExtensionPlaces.exists_place_above2 hM hC hMemRingIff hP hE P
    exact ⟨P', hP', fun Q hQ => ConstantExtensionPlaces.eq_of_comap_eq hM hA hC hMemRingIff hP hE Q P' P hQ hP'⟩

end ArithmeticCore.ValuedFunctionFields
