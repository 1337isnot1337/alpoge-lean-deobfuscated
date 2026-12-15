/- Reading edition
Collects degree bounds for multivariate polynomials under coefficient maps, powers and
variable elimination, plus an arithmetic inequality, then combines these inputs to prove
the main elimination statement.
-/

module
public import P.AbelianHeights.P.PolynomialEliminationInputs

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

private theorem total_degree_map_le2 {σ R S : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial σ R) : (map φ p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset φ p)

private theorem degreeOf_map_lt {σ R S : Type} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    {p : MvPolynomial σ R} {y : σ} {d : ℕ} (hd : 0 < d) (hp : p.degreeOf y < d) :
    (map φ p).degreeOf y < d := by
  rw [degreeOf_lt_iff hd] at hp ⊢
  exact fun m hm => hp m (support_map_subset φ p hm)

private theorem totalDegree_le_mul_X_sub {σ R : Type} [CommRing R] (x : σ)
    (p h : MvPolynomial σ R) (hx : x ∉ h.vars) : h.totalDegree ≤ (p * X x - h).totalDegree := by
  classical
  refine Finset.sup_le fun m hm => le_totalDegree ?_
  have hm0 : m x = 0 := mem_support_notMem_vars_zero hm hx
  rw [mem_support_iff, coeff_sub, coeff_mul_X']
  simpa [hm0] using mem_support_iff.mp hm

private theorem aeval_map_int_cast3 {σ K S : Type} [Field K] [Field S] [Algebra K S] (x : σ → S)
    (p : MvPolynomial σ ℤ) : aeval x (map (Int.castRingHom K) p) = aeval x p := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]

private theorem totalDegree_pow_le {σ R : Type} [CommSemiring R] {p : MvPolynomial σ R}
    {b : ℕ} (k : ℕ) (hp : p.totalDegree ≤ b) : (p ^ k).totalDegree ≤ k * b :=
  (totalDegree_pow p k).trans (Nat.mul_le_mul_left k hp)

private theorem elimination_degree_arith_bounds (k e m s N : ℕ) (hSumEq45 : k + (e + m + 1) = N) :
    k * s + e * s + m * s + e * (s + 1) ≤ 8 * (s + 2) * N ∧
      k * s + e * s + m * s + e * s + (m + 1) * (s + 1) ≤ 8 * (s + 2) * N := by
  subst hSumEq45
  constructor <;> nlinarith [Nat.zero_le (s * k), Nat.zero_le (s * e), Nat.zero_le (s * m)]

theorem elimination_inputs_imply_main : eliminationInputsImplyMain := by
  intro hHoms hPrimitive2 hAux ι _ _ V s hprim hsize K _ f hf
  obtain ⟨P⟩ := hprim
  obtain ⟨-, hDeltaDeg, hTotalDeg, -⟩ := hsize
  obtain ⟨D, hD⟩ : ∃ D, map (Int.castRingHom K) V.Δ = D := ⟨_, rfl⟩
  simp only [hD, ordinaryDeltaExponentBound, ordinaryMultiplierDegreeBound]
  set n := f.totalDegree with hn
  set N := (s + 2) ^ 2 * (n + 1) with hN
  by_cases hD0 : D = 0
  · refine ⟨0, fun i => by simp, ?_⟩
    rw [hD0, zero_pow (by positivity), zero_mul]
    simp
  have hDTotalDeg : D.totalDegree ≤ s := hD ▸ (total_degree_map_le2 _ _).trans hTotalDeg
  obtain ⟨α, hα⟩ := P.hLeadingDvdDelta
  obtain ⟨β, hβ⟩ := P.hDenominatorDvdDelta
  set a := map (Int.castRingHom K) P.leading with ha
  set δ := map (Int.castRingHom K) P.denominator with hδ
  set α' := map (Int.castRingHom K) α with hα'
  set β' := map (Int.castRingHom K) β with hβ'
  have hDEqAlpha : D = a * α' := by rw [← hD, hα, map_mul]
  have hDEqDelta : D = δ * β' := by rw [← hD, hβ, map_mul]
  have haDegreeBound : a.totalDegree ≤ s :=
    (totalDegree_le_of_dvd_of_isDomain ⟨α', hDEqAlpha⟩ hD0).trans hDTotalDeg
  have hDeltaDegree : δ.totalDegree ≤ s :=
    (totalDegree_le_of_dvd_of_isDomain ⟨β', hDEqDelta⟩ hD0).trans hDTotalDeg
  have hAlphaPrimeDegree : α'.totalDegree ≤ s :=
    (totalDegree_le_of_dvd_of_isDomain ⟨a, by rw [hDEqAlpha, mul_comm]⟩ hD0).trans hDTotalDeg
  have hBetaPrimeDegree : β'.totalDegree ≤ s :=
    (totalDegree_le_of_dvd_of_isDomain ⟨δ, by rw [hDEqDelta, mul_comm]⟩ hD0).trans hDTotalDeg
  set X' := V.dependent.erase P.expTower with hX'
  set num : ι → MvPolynomial ι K := fun x => map (Int.castRingHom K) (P.numerator8 x) with hnum
  have hNumVars : ∀ x ∈ X', ∀ v ∈ (num x).vars, v ∉ V.dependent ∨ v = P.expTower := fun x hx v hWitness =>
    P.numeratorVars x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx) v (vars_map _ _ hWitness)
  have hEqnMap : ∀ x (hx : x ∈ X'),
      map (Int.castRingHom K) (V.eqn ⟨x, Finset.mem_of_mem_erase hx⟩) = δ * X x - num x := by
    intro x hx
    rw [P.dependentEqn ⟨x, Finset.mem_of_mem_erase hx⟩ (Finset.ne_of_mem_erase hx)]
    simp [hδ, hnum]
  have hDeltaVarsNotMem : ∀ v ∈ δ.vars, v ∉ X' := fun v hWitness hvMem15 =>
    P.hDenominatorVars v (vars_map _ _ hWitness) (Finset.mem_of_mem_erase hvMem15)
  have hNumVarsNotMem : ∀ x ∈ X', ∀ v ∈ (num x).vars, v ∉ X' := by
    intro x hx v hWitness hvMem15
    rcases hNumVars x hx v hWitness with h | h
    · exact h (Finset.mem_of_mem_erase hvMem15)
    · exact Finset.ne_of_mem_erase hvMem15 h
  have hNumDegree : ∀ x ∈ X', (num x).totalDegree ≤ s := by
    intro x hx
    have hxv : x ∉ (num x).vars := fun hWitness => by
      rcases hNumVars x hx x hWitness with h | h
      · exact h (Finset.mem_of_mem_erase hx)
      · exact Finset.ne_of_mem_erase hx h
    calc (num x).totalDegree ≤ (δ * X x - num x).totalDegree :=
          totalDegree_le_mul_X_sub x δ (num x) hxv
      _ = (map (Int.castRingHom K) (V.eqn ⟨x, Finset.mem_of_mem_erase hx⟩)).totalDegree := by
          rw [hEqnMap x hx]
      _ ≤ s := (total_degree_map_le2 _ _).trans (hDeltaDeg _).1
  obtain ⟨q₁, e, hQOneSpec3, hTotalDegEq, heDegree, hQOneEq⟩ :=
    hHoms ι K X' δ num s hDeltaVarsNotMem hNumVarsNotMem hDeltaDegree hNumDegree (D * f)
  set R₀ := map (Int.castRingHom K) P.remainder with hR₀
  have hEqnMap2 : map (Int.castRingHom K) (V.eqn ⟨P.expTower, P.memSupport⟩) =
      a * X P.expTower ^ P.degree + R₀ := by
    rw [P.hEquationEq]
    simp [ha, hR₀]
  have hTotalDegLe : (a * X P.expTower ^ P.degree + R₀).totalDegree ≤ s :=
    hEqnMap2 ▸ (total_degree_map_le2 _ _).trans (hDeltaDeg _).1
  have hav : ∀ v ∈ a.vars, v ≠ P.expTower := fun v hWitness hvt =>
    P.hLeadingVars v (vars_map _ _ hWitness) (hvt ▸ P.memSupport)
  obtain ⟨Q, r, hQProp, hNatDegLe, hDegBound, -, -, hQSpec18⟩ :=
    hPrimitive2 ι K P.expTower a R₀ P.degree s (degreeOf_map_lt _ P.degree_pos P.hRemainderDegree)
      hav haDegreeBound hTotalDegLe q₁
  have hr0 : r = 0 := by
    refine hAux ι V P K r ?_ hNatDegLe (by rw [hD]; exact hD0) ?_
    · intro v hWitness
      rcases hQSpec18 v hWitness with hWitness | hWitness
      · by_cases hDependent4 : v ∈ V.dependent
        · by_cases hvt : v = P.expTower
          · exact Or.inr hvt
          · exact absurd (Finset.mem_erase.mpr ⟨hvt, hDependent4⟩) (hQOneSpec3 v hWitness)
        · exact Or.inl hDependent4
      · rw [← hEqnMap2] at hWitness
        exact P.hEquationVars v (vars_map _ _ hWitness)
    · intro S _ _ x hx
      have hAevalZero : aeval x (a * X P.expTower ^ P.degree + R₀) = 0 := by
        rw [← hEqnMap2, aeval_map_int_cast3]
        exact hx _
      have hsum : aeval x (∑ z ∈ X', e z * (δ * X z - num z)) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun z hz => ?_
        rw [map_mul, ← hEqnMap z hz, aeval_map_int_cast3, hx, mul_zero]
      have hq : aeval x (D * f) = 0 := by
        by_cases hDeltaZero3 : aeval x V.Δ = 0
        · rw [map_mul, ← hD, aeval_map_int_cast3, hDeltaZero3, zero_mul]
        · rw [map_mul, hf S x hx hDeltaZero3, mul_zero]
      have hq₁ : q₁ = δ ^ (D * f).totalDegree * (D * f) - ∑ z ∈ X', e z * (δ * X z - num z) := by
        rw [← hQOneEq]
        ring
      have hAevalQ1Zero : aeval x q₁ = 0 := by
        rw [hq₁, map_sub, map_mul, hq, hsum, mul_zero, sub_zero]
      have hr : r = a ^ (q₁.totalDegree + 1) * q₁ - Q * (a * X P.expTower ^ P.degree + R₀) := by
        rw [hQProp]
        ring
      rw [hr, map_sub, map_mul, map_mul, hAevalQ1Zero, hAevalZero, mul_zero, mul_zero, sub_zero]
  set m := (D * f).totalDegree with hm
  set degBound := q₁.totalDegree + 1 with hee
  have hmLe : m ≤ s + n := (totalDegree_mul D f).trans (Nat.add_le_add_right hDTotalDeg _)
  have hExponentLe4 : degBound ≤ m * (s + 1) + 1 := Nat.add_le_add_right hTotalDegEq 1
  have hbound : degBound + m + 1 ≤ N := by
    have h1 := Nat.mul_le_mul_right (s + 2) hmLe
    rw [hN]
    nlinarith [Nat.zero_le (s * n)]
  set k := N - (degBound + m + 1) with hk
  have hSumEq45 : k + (degBound + m + 1) = N := Nat.sub_add_cancel hbound
  let c : V.dependent → MvPolynomial ι K := fun i =>
    if (i : ι) = P.expTower then D ^ k * α' ^ degBound * β' ^ m * Q
    else D ^ k * α' ^ degBound * β' ^ m * a ^ degBound * e i
  refine ⟨c, ?_, ?_⟩
  · intro i
    have hAuxK := totalDegree_pow_le k hDTotalDeg
    have hAuxExp := totalDegree_pow_le degBound hAlphaPrimeDegree
    have hAuxM := totalDegree_pow_le m hBetaPrimeDegree
    have hae := totalDegree_pow_le degBound haDegreeBound
    have h3 : (D ^ k * α' ^ degBound * β' ^ m).totalDegree ≤ k * s + degBound * s + m * s :=
      (totalDegree_mul _ _).trans (Nat.add_le_add
        ((totalDegree_mul _ _).trans (Nat.add_le_add hAuxK hAuxExp)) hAuxM)
    have hA := elimination_degree_arith_bounds k degBound m s N hSumEq45
    have hRingIdent : 8 * (s + 2) ^ 3 * (n + 1) = 8 * (s + 2) * N := by rw [hN]; ring
    rw [hRingIdent]
    simp only [c]
    split_ifs
    · have hQ : Q.totalDegree ≤ degBound * (s + 1) := hDegBound
      calc (D ^ k * α' ^ degBound * β' ^ m * Q).totalDegree ≤ k * s + degBound * s + m * s + degBound * (s + 1) :=
            (totalDegree_mul _ _).trans (Nat.add_le_add h3 hQ)
        _ ≤ 8 * (s + 2) * N := hA.1
    · calc (D ^ k * α' ^ degBound * β' ^ m * a ^ degBound * e i).totalDegree
            ≤ k * s + degBound * s + m * s + degBound * s + (m + 1) * (s + 1) :=
            (totalDegree_mul _ _).trans (Nat.add_le_add
              ((totalDegree_mul _ _).trans (Nat.add_le_add h3 hae)) (heDegree _))
        _ ≤ 8 * (s + 2) * N := hA.2
  · let F : ι → MvPolynomial ι K := fun z =>
      if hz : z ∈ V.dependent then c ⟨z, hz⟩ * map (Int.castRingHom K) (V.eqn ⟨z, hz⟩) else 0
    have hF : ∑ i, c i * map (Int.castRingHom K) (V.eqn i) = ∑ z ∈ V.dependent, F z := by
      rw [← Finset.sum_coe_sort V.dependent F]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [F, i.2, ↓reduceDIte]
    have hFTower : F P.expTower = D ^ k * α' ^ degBound * β' ^ m * Q * (a * X P.expTower ^ P.degree + R₀) := by
      simp only [F, P.memSupport, ↓reduceDIte, c, ↓reduceIte, hEqnMap2]
    have hFOther : ∀ z ∈ X', F z = D ^ k * α' ^ degBound * β' ^ m * a ^ degBound * (e z * (δ * X z - num z)) := by
      intro z hz
      simp only [F, Finset.mem_of_mem_erase hz, ↓reduceDIte, c, Finset.ne_of_mem_erase hz,
        ↓reduceIte, hEqnMap z hz]
      ring
    rw [hF, ← Finset.add_sum_erase _ _ P.memSupport, hFTower, Finset.sum_congr rfl hFOther,
      ← Finset.mul_sum, ← hQOneEq]
    have hDPowExp : D ^ degBound = a ^ degBound * α' ^ degBound := by rw [hDEqAlpha, mul_pow]
    have hDPowM : D ^ m = δ ^ m * β' ^ m := by rw [hDEqDelta, mul_pow]
    have hQOneMul : a ^ degBound * q₁ = Q * (a * X P.expTower ^ P.degree + R₀) := by
      rw [hee, hQProp, hr0, add_zero]
    rw [← hSumEq45, pow_add, pow_add, pow_add, pow_one, hDPowExp, hDPowM]
    linear_combination (D ^ k * α' ^ degBound * β' ^ m) * hQOneMul

end ArithmeticCore.AbelianHeights2
