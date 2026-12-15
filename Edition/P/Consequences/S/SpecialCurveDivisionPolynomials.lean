/- Reading edition
For the j = 0 and j = 1728 model curves, proves nonzero discriminant, separability of
division polynomials, and that their derivative at a p-torsion x-coordinate is nonzero and
a unit away from 6p.
-/

module
public import P.Consequences.S.SpecialJInvariantTorsionLifts

@[expose] public section

namespace ArithmeticResults

open IsDedekindDomain NumberField WeierstrassCurve Polynomial

open Classical in
private theorem familyCurve_map2 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ)
    (t : R) : (specialJFamily j₀ t).map f = specialJFamily j₀ (f t) := by
  unfold specialJFamily
  split_ifs <;> ext <;> simp [map_ofNat]

open Classical in
private theorem familyCurve_zero_baseChange {R S : Type} [Field R] [Field S] [Algebra R S]
    (j₀ : ℤ) : (specialJFamily j₀ (0 : R)).baseChange S = specialJFamily j₀ (0 : S) := by
  rw [baseChange, familyCurve_map2, map_zero]

open Classical in
private theorem specialCurve_disc_ne_zero {K : Type} [Field K] [CharZero K] {j₀ : ℤ}
    (hj : j₀ = 0 ∨ j₀ = 1728) : (specialJFamily j₀ (0 : K)).Δ ≠ 0 := by
  rcases hj with rfl | rfl <;>
    simp [specialJFamily, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]

open Classical in
private theorem eq_or_eq_neg_of_xRep_eq {F : Type} [Field F] {W : WeierstrassCurve F}
    {P Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) :
    P = Q ∨ P = -Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact absurd rfl hQ
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at h
  rcases Affine.Y_eq_of_X_eq h₁.1 h₂.1 h with hy | hy
  · left
    subst h hy
    rfl
  · right
    subst h hy
    rfl

open Classical in
private theorem card_smul_vec_eq_zero {p : ℕ} (v : Fin 2 → ZMod p) : p • v = 0 := by
  ext i
  simp [nsmul_eq_mul]

open Classical in
private theorem prePsi_separable_of_special_j (hB : GeometricTorsionProductIdentity) (hR : OddDivisionPolynomialCriterion) {j₀ : ℤ}
    {p : ℕ} (hj : j₀ = 0 ∨ j₀ = 1728) (hp : p.Prime) (h5 : 5 ≤ p) :
    ((specialJFamily j₀ (0 : ℚ)).preΨ p).Separable := by
  have := Fact.mk hp
  set W := specialJFamily j₀ (0 : ℚ) with hW
  obtain ⟨e, ⟨hinj, -⟩, -⟩ := hB ℚ W p (specialCurve_disc_ne_zero hj) (by omega)
  set PrimeFieldClosure := AlgebraicClosure ℚ
  have : CharZero PrimeFieldClosure := (RingHom.charZero_iff (algebraMap ℚ PrimeFieldClosure).injective).1 inferInstance
  set f := (W.baseChange PrimeFieldClosure).preΨ p with hf
  have hMapPrePsi : f = (W.preΨ p).map (algebraMap ℚ PrimeFieldClosure) := map_preΨ _ _ _
  have hp0 : ((p : ℤ) : PrimeFieldClosure) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hfNeZero2 : f ≠ 0 := preΨ_ne_zero _ hp0
  have hdeg : f.natDegree = (p ^ 2 - 1) / 2 := by
    rw [hf, natDegree_preΨ _ hp0]
    have : ¬ Even (p : ℤ) := by
      rw [Int.not_even_iff_odd]
      exact_mod_cast hodd
    simp [this]
  have hΔ : (W.baseChange PrimeFieldClosure).Δ ≠ 0 := by
    rw [hW, familyCurve_zero_baseChange]
    exact specialCurve_disc_ne_zero hj
  have hRoot5 : ∀ v : Fin 2 → ZMod p, v ≠ 0 → (e v).xRep 0 ∈ f.roots.toFinset := by
    intro v hWitness
    have hNonzero : e v ≠ 0 := fun h => hWitness (hinj (h.trans (map_zero e).symm))
    have hVanish2 : p • e v = 0 := by rw [← map_nsmul, card_smul_vec_eq_zero, map_zero]
    have := (hR PrimeFieldClosure (W.baseChange PrimeFieldClosure) (e v) p hΔ hodd (by exact_mod_cast hp0) hNonzero).1 hVanish2
    rw [Multiset.mem_toFinset, mem_roots hfNeZero2]
    exact this
  set s := (Finset.univ : Finset (Fin 2 → ZMod p)).erase 0
  have hs : s.card = p ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    simp
  have hFiberSum : ∀ b ∈ s.image (fun v => (e v).xRep 0),
      (s.filter (fun a => (e a).xRep 0 = b)).card ≤ 2 := by
    intro b hb
    obtain ⟨v, hWitness, rfl⟩ := Finset.mem_image.1 hb
    have hNz2 : v ≠ 0 := (Finset.mem_erase.1 hWitness).1
    have hsub : s.filter (fun a => (e a).xRep 0 = (e v).xRep 0) ⊆ {v, -v} := by
      intro u hu
      obtain ⟨hus, huSpec⟩ := Finset.mem_filter.1 hu
      have hu0 : u ≠ 0 := (Finset.mem_erase.1 hus).1
      have hNonzero : ∀ z : Fin 2 → ZMod p, z ≠ 0 → e z ≠ 0 :=
        fun z hz h => hz (hinj (h.trans (map_zero e).symm))
      rcases eq_or_eq_neg_of_xRep_eq (hNonzero u hu0) (hNonzero v hNz2) huSpec with h | h
      · simp [hinj h]
      · rw [← map_neg] at h
        simp [hinj h]
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  have hCount := Finset.card_le_mul_card_image s 2 hFiberSum
  have hCompat : (s.image (fun v => (e v).xRep 0)).card ≤ f.roots.toFinset.card := by
    refine Finset.card_le_card fun b hb => ?_
    obtain ⟨v, hWitness, rfl⟩ := Finset.mem_image.1 hb
    exact hRoot5 v (Finset.mem_erase.1 hWitness).1
  have h1 := Multiset.toFinset_card_le f.roots
  have h2 := card_roots' f
  have heq : f.roots.toFinset.card = f.roots.card := by omega
  have hNodup2 := Multiset.toFinset_card_eq_card_iff_nodup.1 heq
  have hsep := (nodup_roots_iff_of_splits hfNeZero2 (IsAlgClosed.splits f)).1 hNodup2
  rw [hMapPrePsi] at hsep
  exact (separable_map (algebraMap ℚ PrimeFieldClosure)).1 hsep

open Classical in
private theorem prePsi_eq_map_rat {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (n : ℤ) :
    (specialJFamily j₀ (0 : K)).preΨ n =
      ((specialJFamily j₀ (0 : ℚ)).preΨ n).map (algebraMap ℚ K) := by
  rw [← map_preΨ, ← baseChange, familyCurve_zero_baseChange]

open Classical in
private theorem eval_derivative_ne_zero (hB : GeometricTorsionProductIdentity) (hR : OddDivisionPolynomialCriterion)
    {K : Type} [Field K] [CharZero K] {j₀ : ℤ} {p : ℕ}
    {P : (specialJFamily j₀ (0 : K)).toAffine.Point} (hj : j₀ = 0 ∨ j₀ = 1728) (hp : p.Prime)
    (h5 : 5 ≤ p) (hP : addOrderOf P = p) :
    ((specialJFamily j₀ (0 : K)).preΨ p).derivative.eval (P.xRep 0) ≠ 0 := by
  have hNonzero : P ≠ 0 := by
    rintro rfl
    rw [addOrderOf_zero] at hP
    exact hp.one_lt.ne hP
  have hVanish2 : p • P = 0 := hP ▸ addOrderOf_nsmul_eq_zero P
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hx := (hR K _ P p (specialCurve_disc_ne_zero hj) hodd (by exact_mod_cast hp.ne_zero)
    hNonzero).1 hVanish2
  have hsep : ((specialJFamily j₀ (0 : K)).preΨ p).Separable := by
    rw [prePsi_eq_map_rat]
    exact (prePsi_separable_of_special_j hB hR hj hp h5).map
  exact hsep.eval₂_derivative_ne_zero (RingHom.id K) hx

open Classical in
private noncomputable def coordSet2 {E : Type} [Field E] {W : WeierstrassCurve E} :
    W.toAffine.Point → Finset E
  | .zero => ∅
  | .some x y _ => {x, y}

open Classical in
private theorem exists_point_of_coords_mem {K : Type} [Field K] (W : WeierstrassCurve K)
    (M : IntermediateField K (AlgebraicClosure K))
    (T : (W.baseChange (AlgebraicClosure K)).toAffine.Point)
    (hT : ∀ z ∈ coordSet2 T, z ∈ M) :
    ∃ Q : (W.baseChange M).toAffine.Point, Affine.Point.map (W' := W) M.val Q = T := by
  rcases T with _ | ⟨x, y, h⟩
  · exact ⟨0, rfl⟩
  · have hx : x ∈ M := hT x (by simp [coordSet2])
    have hy : y ∈ M := hT y (by simp [coordSet2])
    exact ⟨.some ⟨x, hx⟩ ⟨y, hy⟩
      ((Affine.baseChange_nonsingular (W := W) (f := M.val) M.val.injective ⟨x, hx⟩
        ⟨y, hy⟩).1 h),
      rfl⟩

open Classical in
private theorem eq_one_of_pow_eq_one {x : WithZero (Multiplicative ℤ)} {n : ℕ} (hn : n ≠ 0)
    (h : x ^ n = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with hx | hx | hx
  · exact absurd h (pow_lt_one₀ zero_le hx hn).ne
  · exact hx
  · exact absurd h (one_lt_pow₀ hx hn).ne'

open Classical in
private theorem valuation_derivative_eq_one (hB : GeometricTorsionProductIdentity) (hS : SpecialFiberTorsionSeparation)
    {K : Type} [Field K] [NumberField K] {j₀ : ℤ} {p : ℕ}
    {P : (specialJFamily j₀ (0 : K)).toAffine.Point} (hj : j₀ = 0 ∨ j₀ = 1728) (hp : p.Prime)
    (h5 : 5 ≤ p) (hP : addOrderOf P = p) (w : HeightOneSpectrum (𝓞 K))
    (hw : w.valuation K (6 * p : K) = 1) :
    w.valuation K (((specialJFamily j₀ (0 : K)).preΨ p).derivative.eval (P.xRep 0)) = 1 := by
  have hNonzero : P ≠ 0 := by
    rintro rfl
    exact hp.one_lt.ne (addOrderOf_zero (G := (specialJFamily j₀ (0 : K)).toAffine.Point) ▸ hP)
  have hVanish2 : p • P = 0 := by
    rw [← hP]
    exact addOrderOf_nsmul_eq_zero P
  have := Fact.mk hp
  obtain ⟨e, ⟨hinj, -⟩, -⟩ :=
    hB K (specialJFamily j₀ (0 : K)) p (specialCurve_disc_ne_zero hj) (by omega)
  set PrimeFieldClosure := AlgebraicClosure K
  set S : Finset PrimeFieldClosure := Finset.univ.biUnion fun v => coordSet2 (e v)
  set M := IntermediateField.adjoin K (S : Set PrimeFieldClosure)
  have : FiniteDimensional K M :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : NumberField M := NumberField.of_module_finite K M
  have hlift : ∀ v, ∃ Q : ((specialJFamily j₀ (0 : K)).baseChange M).toAffine.Point,
      Affine.Point.map (W' := specialJFamily j₀ (0 : K)) M.val Q = e v := fun v =>
    exists_point_of_coords_mem _ M (e v) fun z hz =>
      IntermediateField.subset_adjoin K _ (Finset.mem_biUnion.2 ⟨v, Finset.mem_univ _, hz⟩)
  choose lift hlift using hlift
  have hMapInjective5 := Affine.Point.map_injective (W' := specialJFamily j₀ (0 : K)) M.val
  have hLiftInjective2 : Function.Injective lift := fun a b h => hinj (by rw [← hlift a, ← hlift b, h])
  set s := (Finset.univ : Finset (Fin 2 → ZMod p)).image lift
  have hs : s.card = p ^ 2 := by
    rw [Finset.card_image_of_injective _ hLiftInjective2, Finset.card_univ]
    simp
  have hTorsionSet : ∀ Q ∈ s, p • Q = 0 := by
    intro Q hQ
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hQ
    apply hMapInjective5
    rw [map_nsmul, hlift, ← map_nsmul, card_smul_vec_eq_zero, map_zero, map_zero]
  obtain ⟨Q, hQMaximal, hQ⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) w.asIdeal
  let w' : HeightOneSpectrum (𝓞 M) :=
    ⟨Q, hQMaximal.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩
  have : w'.asIdeal.LiesOver w.asIdeal := hQ
  have hVal2 : ∀ x : K, w.valuation K x ^ w.asIdeal.ramificationIdx' w'.asIdeal =
      w'.valuation M (algebraMap K M x) := HeightOneSpectrum.valuation_liesOver M w w'
  have he : w.asIdeal.ramificationIdx' w'.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot
  have hw' : w'.valuation M (6 * p : M) = 1 := by
    have h6 := hVal2 (6 * p)
    rw [hw, one_pow] at h6
    simpa [map_ofNat] using h6.symm
  set P' := Affine.Point.map (W' := specialJFamily j₀ (0 : K)) (Algebra.ofId K M)
    (show ((specialJFamily j₀ (0 : K)).baseChange K).toAffine.Point from P)
  have hPointMapInjective :=
    Affine.Point.map_injective (W' := specialJFamily j₀ (0 : K)) (F := K) (Algebra.ofId K M)
  have hPolyNeZero : P' ≠ 0 := fun h => hNonzero (hPointMapInjective (h.trans (map_zero _).symm))
  have hpPPrimeZero : p • P' = 0 := by
    rw [← map_nsmul]
    exact (congrArg _ hVanish2).trans (map_zero _)
  have hψ : ((specialJFamily j₀ (0 : K)).baseChange M).preΨ p =
      ((specialJFamily j₀ (0 : K)).preΨ p).map (algebraMap K M) := map_preΨ _ _ _
  have hsep := hS M w' j₀ p
  rw [← familyCurve_zero_baseChange (R := K)] at hsep
  obtain ⟨-, h2, -⟩ := hsep (s := s) hj hp h5 hw' hs (by convert hTorsionSet) P' P'
    (by convert hpPPrimeZero) (by convert hpPPrimeZero) hPolyNeZero
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd rfl hNonzero
  have hx : P'.xRep 0 = algebraMap K M x := rfl
  rw [hx, hψ, derivative_map, eval_map, eval₂_at_apply, ← hVal2] at h2
  exact eq_one_of_pow_eq_one he h2

open Classical in
private theorem specialCurve_torsion_unramified (hB : GeometricTorsionProductIdentity) (hR : OddDivisionPolynomialCriterion)
    (hS : SpecialFiberTorsionSeparation) : SpecialFiberDerivativeUnit := by
  intro K _ _ j₀ p P hj hp h5 hP
  exact ⟨eval_derivative_ne_zero hB hR hj hp h5 hP,
    fun _ w hw _ => valuation_derivative_eq_one hB hS hj hp h5 hP w hw⟩

open Classical in
theorem specialCurve_torsion_unramified_of_inputs : DerivativeUnitReduction :=
  fun hB hR hS => specialCurve_torsion_unramified hB hR hS

end ArithmeticResults
