/- Reading edition
Builds retractions onto saturated integer lattices, clears denominators of rational
polynomials, and combines field syzygies with torsion clearing to obtain syzygies valid
over every ring where a factorial is invertible.
-/

module
public import P.Arithmetic.Q.QuantitativeSyzygyAndIdealMembershipStatements
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12
open MvPolynomial ArithmeticCore.V.Vojta Fintype Matrix
open scoped Nat

theorem exists_retraction_of_saturated {E : Type} [Fintype E] (S : Submodule ℤ (E → ℤ))
    (hS : ∀ (n : ℕ) (c : E → ℤ), n ≠ 0 → (n : ℤ) • c ∈ S → c ∈ S) :
    ∃ ρ : (E → ℤ) →ₗ[ℤ] (E → ℤ), (∀ c, ρ c ∈ S) ∧ ∀ c ∈ S, ρ c = c := by
  have : Module.IsTorsionFree ℤ ((E → ℤ) ⧸ S) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro r q hq
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective S q
    by_cases hr : r = 0
    · exact Or.inl hr
    right
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
    rw [Submodule.Quotient.mk_eq_zero]
    refine hS r.natAbs c (Int.natAbs_ne_zero.mpr hr) ?_
    rcases Int.natAbs_eq r with h | h
    · rwa [← h]
    · rw [h, neg_smul] at hq
      simpa using S.neg_mem hq
  obtain ⟨h, hh⟩ := Module.projective_lifting_property S.mkQ LinearMap.id S.mkQ_surjective
  refine ⟨LinearMap.id - h ∘ₗ S.mkQ, fun c => ?_, fun c hc => ?_⟩
  · have e := LinearMap.congr_fun hh (S.mkQ c)
    rw [← Submodule.Quotient.mk_eq_zero]
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq] at e
    simp only [LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.coe_comp, Function.comp_apply,
      Submodule.Quotient.mk_sub]
    rw [← Submodule.mkQ_apply S (h _), e, Submodule.mkQ_apply, sub_self]
  · have : S.mkQ c = 0 := (Submodule.Quotient.mk_eq_zero S).2 hc
    simp [this]

def saturatedImage (D : ℕ) {σ μ ι : Type} [Fintype ι] (A : Matrix μ ι (MvPolynomial σ ℤ)) :
    Submodule ℤ (μ → MvPolynomial σ ℤ) where
  carrier := {w | ∃ (a : ℕ) (x : ι → MvPolynomial σ ℤ), A *ᵥ x = D ^ a • w}
  add_mem' := by
    rintro w₁ w₂ ⟨a₁, x₁, h₁⟩ ⟨a₂, x₂, h₂⟩
    refine ⟨a₁ + a₂, D ^ a₂ • x₁ + D ^ a₁ • x₂, ?_⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h₁, h₂, smul_add, smul_smul, smul_smul,
      ← pow_add, ← pow_add, add_comm a₂ a₁]
  zero_mem' := ⟨0, 0, by simp⟩
  smul_mem' := by
    rintro c w ⟨a, x, h⟩
    exact ⟨a, c • x, by rw [Matrix.mulVec_smul, h, smul_comm]⟩

private def ofSupportCoeffs {σ μ : Type} (U : Finset (σ →₀ ℕ)) : (μ × U → ℤ) →ₗ[ℤ] (μ → MvPolynomial σ ℤ) where
  toFun c m := ∑ β : U, monomial (β : σ →₀ ℕ) (c (m, β))
  map_add' c d := by
    funext m
    simp [Finset.sum_add_distrib]
  map_smul' n c := by
    funext m
    simp [Finset.smul_sum, smul_monomial]

private theorem of_support_coeffs_eq_self {σ μ : Type} (U : Finset (σ →₀ ℕ)) (y : μ → MvPolynomial σ ℤ)
    (hy : ∀ m, (y m).support ⊆ U) : ofSupportCoeffs U (fun e => (y e.1).coeff e.2) = y := by
  funext m
  change ∑ β : U, monomial (β : σ →₀ ℕ) ((y m).coeff β) = y m
  rw [Finset.sum_coe_sort U (fun β => monomial β ((y m).coeff β))]
  conv_rhs => rw [(y m).as_sum]
  symm
  refine Finset.sum_subset (hy m) fun β _ hβ => ?_
  rw [notMem_support_iff.mp hβ, map_zero]

theorem map_mulVec_cast {Λ : Type} [CommRing Λ] {σ μ ι : Type} [Fintype ι] (A : Matrix μ ι (MvPolynomial σ ℤ))
    (v : ι → MvPolynomial σ ℤ) : A.map (castPoly2 Λ) *ᵥ (castPoly2 Λ ∘ v) = castPoly2 Λ ∘ (A *ᵥ v) := by
  funext m
  exact (RingHom.map_mulVec _ _ _ _).symm

theorem cast_sub_sum {Λ : Type} [CommRing Λ] {σ ι E : Type} [Fintype E] (d : ℕ)
    (p : ι → MvPolynomial σ ℤ) (c : E → ℤ) (V : E → ι → MvPolynomial σ ℤ) :
    castPoly2 Λ ∘ (d • p - ∑ e, c e • V e) = (d : Λ) • (castPoly2 Λ ∘ p) - ∑ e, (c e : Λ) • (castPoly2 Λ ∘ V e) := by
  funext i
  simp [Finset.sum_apply, map_sum, Nat.cast_smul_eq_nsmul, Int.cast_smul_eq_zsmul]

theorem exists_mul_vec_eq_of_base_change_kernel {Λ : Type} [CommRing Λ] {σ μ ι κ : Type} [Fintype μ] [Fintype ι] [Fintype κ]
    (D : ℕ) (hD0 : D ≠ 0) (hD : IsUnit (D : Λ))
    (A : Matrix μ ι (MvPolynomial σ ℤ)) (B : Matrix ι κ (MvPolynomial σ ℤ))
    (hKerLift2 : ∀ v, A *ᵥ v = 0 → ∃ (a : ℕ) (z : κ → MvPolynomial σ ℤ), B *ᵥ z = D ^ a • v)
    (hScaledSolvable : ∀ (n : ℕ) (w : μ → MvPolynomial σ ℤ), n ≠ 0 → (∃ x, A *ᵥ x = n • w) →
      ∃ (a : ℕ) (x : ι → MvPolynomial σ ℤ), A *ᵥ x = D ^ a • w)
    (x : ι → MvPolynomial σ Λ) (hx : A.map (castPoly2 Λ) *ᵥ x = 0) :
    ∃ z, B.map (castPoly2 Λ) *ᵥ z = x := by
  classical
  have hK : ∀ v, A *ᵥ v = 0 → ∃ z, B.map (castPoly2 Λ) *ᵥ z = castPoly2 Λ ∘ v := by
    intro v hWitness
    obtain ⟨a, z, hz⟩ := hKerLift2 v hWitness
    obtain ⟨u, hu⟩ := hD.pow a
    refine ⟨(↑u⁻¹ : Λ) • (castPoly2 Λ ∘ z), ?_⟩
    rw [Matrix.mulVec_smul, map_mulVec_cast, hz]
    funext i
    simp only [Pi.smul_apply, Function.comp_apply, map_nsmul, ← Nat.cast_smul_eq_nsmul Λ, Nat.cast_pow, ← hu,
      smul_smul, Units.inv_mul, one_smul]
  set T : Finset (σ →₀ ℕ) := Finset.univ.biUnion fun i => (x i).support with hT
  let lam : ι × T → Λ := fun k => (x k.1).coeff k.2
  let monoBasis : ι × T → ι → MvPolynomial σ ℤ := fun k => Pi.single k.1 (monomial (k.2 : σ →₀ ℕ) 1)
  have hxSum : x = ∑ k, lam k • (castPoly2 Λ ∘ monoBasis k) := by
    funext i
    have hsub : (x i).support ⊆ T := Finset.subset_biUnion_of_mem (fun i => (x i).support) (Finset.mem_univ i)
    rw [Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Pi.smul_apply, Function.comp_apply, monoBasis, lam, Pi.single_apply, apply_ite (castPoly2 Λ), map_zero,
      smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, castPoly2, map_monomial, map_one,
      smul_monomial, smul_eq_mul, mul_one]
    rw [Finset.sum_coe_sort T (fun β => monomial β ((x i).coeff β))]
    conv_lhs => rw [(x i).as_sum]
    exact Finset.sum_subset hsub fun β _ hβ => by rw [notMem_support_iff.mp hβ, map_zero]
  let y : ι × T → μ → MvPolynomial σ ℤ := fun k => A *ᵥ monoBasis k
  set U : Finset (σ →₀ ℕ) := Finset.univ.biUnion fun p : (ι × T) × μ => (y p.1 p.2).support with hU
  let coeffArray : ι × T → μ × U → ℤ := fun k e => (y k e.1).coeff e.2
  have hPoly : ∀ k, ofSupportCoeffs U (coeffArray k) = y k := fun k =>
    of_support_coeffs_eq_self U (y k) fun m => Finset.subset_biUnion_of_mem (fun p : (ι × T) × μ => (y p.1 p.2).support)
      (Finset.mem_univ (k, m))
  have hAx : ∑ k, lam k • (castPoly2 Λ ∘ y k) = 0 := by
    rw [← hx, hxSum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, map_mulVec_cast]
  have hrel : ∀ e : μ × U, ∑ k, lam k * ((coeffArray k e : ℤ) : Λ) = 0 := by
    intro e
    have := congrArg (fun w => (w e.1).coeff e.2) hAx
    simpa [Finset.sum_apply, coeff_sum, coeffArray, castPoly2, coeff_map] using this
  let S := (saturatedImage D A).comap (ofSupportCoeffs U)
  have hSat : ∀ (n : ℕ) (c : μ × U → ℤ), n ≠ 0 → (n : ℤ) • c ∈ S → c ∈ S := by
    intro n c hn hc
    obtain ⟨a, v, hWitness⟩ := hc
    rw [map_smul, natCast_zsmul, smul_smul] at hWitness
    exact hScaledSolvable _ _ (mul_ne_zero (pow_ne_zero _ hD0) hn) ⟨v, hWitness⟩
  obtain ⟨ρ, hRhoInj, hRhoSpec⟩ := exists_retraction_of_saturated S hSat
  let u : μ × U → μ → MvPolynomial σ ℤ := fun e => ofSupportCoeffs U (ρ fun j => if e = j then 1 else 0)
  have hAMul : ∀ k, A *ᵥ monoBasis k = ∑ e, coeffArray k e • u e := by
    intro k
    have hmem : coeffArray k ∈ S := ⟨0, monoBasis k, by rw [pow_zero, one_smul]; exact (hPoly k).symm⟩
    have hsum : ofSupportCoeffs U (ρ (coeffArray k)) = ∑ e, coeffArray k e • u e := by
      conv_lhs => rw [pi_eq_sum_univ (coeffArray k)]
      rw [map_sum, map_sum]
      simp only [map_smul, u]
    change y k = _
    rw [← hsum, hRhoSpec _ hmem, hPoly k]
  choose a v hWitness using fun e => hRhoInj fun j => if e = j then (1 : ℤ) else 0
  set totalDeg := ∑ e, a e
  have hV : ∀ e, A *ᵥ (D ^ (totalDeg - a e) • v e) = D ^ totalDeg • u e := by
    intro e
    rw [Matrix.mulVec_smul, hWitness e, smul_smul, ← pow_add,
      Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e))]
  have hw : ∀ k, A *ᵥ (D ^ totalDeg • monoBasis k - ∑ e, coeffArray k e • (D ^ (totalDeg - a e) • v e)) = 0 := by
    intro k
    have he : ∀ e, A *ᵥ (coeffArray k e • (D ^ (totalDeg - a e) • v e)) = coeffArray k e • (D ^ totalDeg • u e) := fun e => by
      rw [Matrix.mulVec_smul, hV]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sum]
    simp_rw [he, hAMul k, Finset.smul_sum]
    simp_rw [smul_comm (D ^ totalDeg) (coeffArray k _)]
    exact sub_self _
  choose z hz using fun k => hK _ (hw k)
  have key : ∑ k, lam k • (castPoly2 Λ ∘ (D ^ totalDeg • monoBasis k - ∑ e, coeffArray k e • (D ^ (totalDeg - a e) • v e))) =
      ((D : Λ) ^ totalDeg) • x := by
    simp_rw [cast_sub_sum, smul_sub, Finset.smul_sum, smul_smul]
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    simp_rw [← Finset.sum_smul, hrel, zero_smul, Finset.sum_const_zero, sub_zero]
    conv_rhs => rw [hxSum, Finset.smul_sum]
    simp_rw [smul_smul, Nat.cast_pow, mul_comm]
  obtain ⟨w, hw'⟩ := hD.pow totalDeg
  refine ⟨(↑w⁻¹ : Λ) • ∑ k, lam k • z k, ?_⟩
  rw [Matrix.mulVec_smul, Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul, hz]
  rw [key, ← hw', smul_smul, Units.inv_mul, one_smul]

theorem Small2.mono {g g' : ℕ} {σ μ ι : Type} [Fintype σ] [Fintype μ] [Fintype ι]
    {B : Matrix μ ι (MvPolynomial σ ℤ)} (h : Small2 g B) (hg : g ≤ g') : Small2 g' B :=
  ⟨h.1.trans hg, fun m i => ⟨(h.2 m i).1.trans hg, (h.2 m i).2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩⟩

theorem exists_clear_denominator2 {σ : Type} (p : MvPolynomial σ ℚ) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ q : MvPolynomial σ ℤ, castPoly2 ℚ q = n • p := by
  induction p using MvPolynomial.induction_on' with
  | monomial s r =>
    refine ⟨r.den, r.den_ne_zero, monomial s r.num, ?_⟩
    rw [castPoly2, map_monomial, smul_monomial, nsmul_eq_mul, eq_intCast, mul_comm, Rat.mul_den_eq_num]
  | add p q hp hq =>
    obtain ⟨n, hn, p', hp'⟩ := hp
    obtain ⟨m, hm, q', hq'⟩ := hq
    refine ⟨n * m, mul_ne_zero hn hm, m • p' + n • q', ?_⟩
    rw [map_add, map_nsmul, map_nsmul, hp', hq', smul_add, smul_smul, smul_smul, mul_comm m n]

theorem exists_clear_denominators_vec {σ κ : Type} [Fintype κ] (p : κ → MvPolynomial σ ℚ) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ q : κ → MvPolynomial σ ℤ, castPoly2 ℚ ∘ q = n • p := by
  classical
  choose n hn q hq using fun j => exists_clear_denominator2 (p j)
  refine ⟨∏ j, n j, Finset.prod_ne_zero_iff.mpr fun j _ => hn j,
    fun j => (∏ j' ∈ Finset.univ.erase j, n j') • q j, ?_⟩
  funext j
  simp only [Function.comp_apply, Pi.smul_apply, map_nsmul, hq, smul_smul]
  rw [Finset.prod_erase_mul _ _ (Finset.mem_univ j)]

theorem universal_of_field_and_torsion : UniversalFromFieldAndTorsion := by
  intro G G' hL hF hT g σ μ ι _ _ _ A hA
  obtain ⟨m, B, hB, hAB, hBf⟩ := hF g σ μ ι A hA
  have h1 : G g ≤ G' g := hL.le (i := 1) (by simp) (by norm_num)
  have h2 : G (G g) ≤ G' g := hL.le (i := 2) le_rfl (by norm_num)
  refine ⟨m, B, hB.mono h1, hAB, fun Λ _ _ hU x hx => ?_⟩
  refine exists_mul_vec_eq_of_base_change_kernel (G' g)! (Nat.factorial_ne_zero _) hU A B ?_ ?_ x hx
  · intro v hWitness
    have hq : A.map (castPoly2 ℚ) *ᵥ (castPoly2 ℚ ∘ v) = 0 := by
      rw [map_mulVec_cast, hWitness]
      funext i
      simp
    obtain ⟨hBfBasis, hBfSpec⟩ := hBf ℚ (Field.toIsField ℚ)
      (Ne.isUnit (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) _ hq
    obtain ⟨n, hn, z', hz'⟩ := exists_clear_denominators_vec hBfBasis
    have hinj : Function.Injective (castPoly2 ℚ : MvPolynomial σ ℤ → MvPolynomial σ ℚ) :=
      MvPolynomial.map_injective _ Int.cast_injective
    have hBz : B *ᵥ z' = n • v := by
      have h := map_mulVec_cast (Λ := ℚ) B z'
      rw [hz', Matrix.mulVec_smul, hBfSpec] at h
      funext i
      apply hinj
      have := congrFun h i
      simp only [Pi.smul_apply, Function.comp_apply] at this
      rw [← this, Pi.smul_apply, map_nsmul]
    obtain ⟨a, z, hz⟩ := hT (G g) σ ι (Fin m) B hB n v hn ⟨z', hBz⟩
    obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h2
    exact ⟨a, c ^ a • z, by rw [Matrix.mulVec_smul, hz, smul_smul, hc, mul_pow, mul_comm]⟩
  · intro n w hn hex
    obtain ⟨a, y, hy⟩ := hT g σ μ ι A hA n w hn hex
    obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h1
    exact ⟨a, c ^ a • y, by rw [Matrix.mulVec_smul, hy, smul_smul, hc, mul_pow, mul_comm]⟩

end ArithmeticCore.Specialization12
