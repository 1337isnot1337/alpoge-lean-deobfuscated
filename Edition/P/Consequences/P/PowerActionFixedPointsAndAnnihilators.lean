/- Reading edition
Proves finiteness of fixed points of positive iterates of a coordinate power action and
uses divisibility and denominator clearing in an annihilator reduction.
-/

module
public import P.Consequences.L.LogCotangentIntermediateStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.coprimeAnnihilatorUpgrade
open Polynomial

variable {κ : Type} [Field κ] {r n : ℕ} {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ}
  {V : Type} [AddCommGroup V] (c : ProjectiveGroupCoords law V) {q : ℕ} {π : Module.End ℤ V}

theorem has_pow_iterate (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) (i : ℕ) {v : V}
    {x : Fin (r + 1) → κ} (h : c.Has v x) : c.Has ((π ^ i) v) fun l => x l ^ q ^ i := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply]
    convert hπ _ _ ih using 1
    funext l
    rw [← pow_mul, pow_succ]

theorem finite_fixed_points_of_pow (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) (hq : 2 ≤ q) {j : ℕ} (hj : j ≠ 0) :
    {v : V | (π ^ j) v = v}.Finite := by
  classical
  have hQ : 1 < q ^ j := Nat.one_lt_pow hj (by omega)
  have hPolyNe : (X ^ (q ^ j) - X : κ[X]) ≠ 0 := by
    intro h
    have := congrArg (fun P => coeff P (q ^ j)) h
    simp only [coeff_sub, coeff_X_pow, if_pos rfl, coeff_X, coeff_zero] at this
    rw [if_neg (ne_of_lt hQ)] at this
    norm_num at this
  let T := (X ^ (q ^ j) - X : κ[X]).roots.toFinset
  refine (Set.finite_iUnion (fun y : Fin (r + 1) → T =>
    Set.Subsingleton.finite (s := {v : V | c.Has v fun l => (y l : κ)}) fun v hWitness w hw => c.ext hWitness hw)).subset ?_
  intro v hWitness
  obtain ⟨x, hx⟩ := c.exists_point_of_equations v
  obtain ⟨o, ho⟩ := Function.ne_iff.1 (c.ne_zero hx)
  have ho' : x o ≠ 0 := by simpa using ho
  have hx' : c.Has v ((x o)⁻¹ • x) := (c.unique10 hx).2 ⟨(x o)⁻¹, inv_ne_zero ho', rfl⟩
  have hxo : ((x o)⁻¹ • x) o = 1 := by simp [ho']
  have h2 := has_pow_iterate c hπ j hx'
  rw [show (π ^ j) v = v from hWitness] at h2
  obtain ⟨c₀, -, hc₀⟩ := (c.unique10 hx').1 h2
  have h1 : c₀ = 1 := by simpa [hxo] using (congrFun hc₀ o).symm
  have hmem : ∀ l, ((x o)⁻¹ • x) l ∈ T := by
    intro l
    rw [Multiset.mem_toFinset, mem_roots hPolyNe]
    have := congrFun hc₀ l
    simp only [h1, one_smul] at this
    simp only [IsRoot.def, eval_sub, eval_pow, eval_X, this, sub_self]
  exact Set.mem_iUnion.2 ⟨fun l => ⟨_, hmem l⟩, hx'⟩

theorem eq_zero_of_divisible_finite_range {W : Type} [AddCommGroup W] (φ : W →+ V) (hDivisible8 : isDivisibleSubgroup (⊤ : AddSubgroup W))
    (hfin : (Set.range φ).Finite) (w : W) : φ w = 0 := by
  haveI : Finite φ.range := Set.Finite.to_subtype (by rw [AddMonoidHom.coe_range]; exact hfin)
  obtain ⟨w', -, hw'⟩ := hDivisible8 (Nat.card φ.range) Nat.card_pos.ne' w (AddSubgroup.mem_top w)
  have := card_nsmul_eq_zero' (G := φ.range) (x := ⟨φ w', w', rfl⟩)
  rw [← hw', map_nsmul]
  simpa using congrArg Subtype.val this

theorem exists_int_polynomial_clear_denoms (p : ℚ[X]) :
    ∃ (P : ℤ[X]) (k : ℤ), k ≠ 0 ∧ P.map (algebraMap ℤ ℚ) = C (algebraMap ℤ ℚ k) * p := by
  obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ) p, b, nonZeroDivisors.ne_zero hb, ?_⟩
  rw [h, ← smul_eq_C_mul, algebraMap_smul]

end ArithmeticResults.LogCotangent2.coprimeAnnihilatorUpgrade

namespace ArithmeticResults.LogCotangent2
open Polynomial coprimeAnnihilatorUpgrade

theorem annihilator_reduction : coprimeAnnihilatorUpgrade := by
  intro hAssump κ _ _ r n law V _ c q π hq hπ W _ s f hf hDivisible8 hHeightBound hfin
  classical
  have hex : ∃ k, ∃ F : ℤ[X], F ≠ 0 ∧ F.natDegree = k ∧ ∀ w, aeval π F (f w) = 0 := by
    obtain ⟨F, hF, hFVanish⟩ := hAssump κ r n law V c q π hq hπ W s f hf hDivisible8 hHeightBound hfin
    exact ⟨_, F, hF, rfl, hFVanish⟩
  obtain ⟨F, hF0, hFVanish2, hFVanish⟩ := Nat.find_spec hex
  have hFMinDeg : ∀ G : ℤ[X], G ≠ 0 → (∀ w, aeval π G (f w) = 0) → F.natDegree ≤ G.natDegree := by
    intro G hG hVanish67
    rw [hFVanish2]
    exact Nat.find_min' hex ⟨G, hG, rfl, hVanish67⟩
  refine ⟨F, fun j hj => ?_, hFVanish⟩
  have hInj : Function.Injective (algebraMap ℤ ℚ) := (algebraMap ℤ ℚ).injective_int
  have hinj : Function.Injective (Polynomial.map (algebraMap ℤ ℚ)) := map_injective _ hInj
  by_cases hcop : IsCoprime (F.map (algebraMap ℤ ℚ)) ((X ^ j - 1 : ℤ[X]).map (algebraMap ℤ ℚ))
  · obtain ⟨a', b', hab⟩ := hcop
    obtain ⟨a, scaleA, hka, ha⟩ := exists_int_polynomial_clear_denoms a'
    obtain ⟨b, scaleB, hScaleBNe, hb⟩ := exists_int_polynomial_clear_denoms b'
    refine ⟨C scaleB * a, C scaleA * b, scaleA * scaleB, mul_ne_zero hka hScaleBNe, hinj ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha, hb, map_mul, C_mul]
    linear_combination (C (algebraMap ℤ ℚ scaleA) * C (algebraMap ℤ ℚ scaleB)) * hab
  · exfalso
    have hF' : F.map (algebraMap ℤ ℚ) ≠ 0 := fun h => hF0 (hinj (by rw [h, Polynomial.map_zero]))
    obtain ⟨z, hzu, hZNonneg3, ⟨F₁', hFactorization4⟩, ⟨h', hh'⟩⟩ : ∃ z : ℚ[X], z ∈ nonunits ℚ[X] ∧ z ≠ 0 ∧
        z ∣ F.map (algebraMap ℤ ℚ) ∧ z ∣ (X ^ j - 1 : ℤ[X]).map (algebraMap ℤ ℚ) := by
      by_contra! H
      exact hcop (EuclideanDomain.isCoprime_of_dvd (fun h => hF' h.1) fun z hz hZNonneg3 hzRight => H z hz hZNonneg3 hzRight)
    have hFactorNeZero7 : F₁' ≠ 0 := by rintro rfl; exact hF' (by rw [hFactorization4, mul_zero])
    have hzDegPos : 0 < z.natDegree := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      obtain ⟨x, rfl⟩ := natDegree_eq_zero.1 h0
      exact hzu (isUnit_C.2 (isUnit_iff_ne_zero.2 fun hx => hZNonneg3 (by rw [hx, C_0])))
    obtain ⟨F₁, k₁, hk₁, hF₁⟩ := exists_int_polynomial_clear_denoms F₁'
    obtain ⟨H, scaleH, hScaleHNe, hH⟩ := exists_int_polynomial_clear_denoms h'
    have hrel : C scaleH * ((X ^ j - 1) * F₁) = C k₁ * (H * F) := by
      apply hinj
      simp only [Polynomial.map_mul, Polynomial.map_C, hF₁, hH]
      rw [hFactorization4, hh']
      ring
    have hk1MapNe : algebraMap ℤ ℚ k₁ ≠ 0 := fun h => hk₁ (hInj (by rw [h, map_zero]))
    have hF1Ne : F₁ ≠ 0 := by
      rintro rfl
      rw [Polynomial.map_zero] at hF₁
      exact mul_ne_zero (C_ne_zero.2 hk1MapNe) hFactorNeZero7 hF₁.symm
    set G := C scaleH * F₁
    have hGNe : G ≠ 0 := mul_ne_zero (C_ne_zero.2 hScaleHNe) hF1Ne
    have hGDegLt : G.natDegree < F.natDegree := by
      have e1 : F₁.natDegree = F₁'.natDegree := by
        rw [← natDegree_map_eq_of_injective hInj F₁, hF₁, natDegree_C_mul hk1MapNe]
      have e2 : F.natDegree = z.natDegree + F₁'.natDegree := by
        rw [← natDegree_map_eq_of_injective hInj F, hFactorization4, natDegree_mul hZNonneg3 hFactorNeZero7]
      have hGDegLe : G.natDegree ≤ F₁.natDegree := natDegree_C_mul_le _ _
      omega
    have hfix : ∀ w, (π ^ j) (aeval π G (f w)) = aeval π G (f w) := by
      intro w
      have h1 : aeval π ((X ^ j - 1) * G) (f w) = 0 := by
        have e : (X ^ j - 1) * G = C k₁ * H * F := by
          simp only [G]
          linear_combination hrel
        rw [e, map_mul, Module.End.mul_apply, hFVanish, map_zero]
      rw [map_mul, Module.End.mul_apply] at h1
      simpa [sub_eq_zero] using h1
    have hRangeFinite : (Set.range ((aeval π G).toAddMonoidHom.comp f)).Finite := by
      refine (finite_fixed_points_of_pow c hπ hq hj).subset ?_
      rintro _ ⟨w, rfl⟩
      exact hfix w
    have hVanish67 : ∀ w, aeval π G (f w) = 0 := fun w =>
      eq_zero_of_divisible_finite_range _ hDivisible8 hRangeFinite w
    exact absurd (hFMinDeg G hGNe hVanish67) (not_le.2 hGDegLt)

end ArithmeticResults.LogCotangent2
