/- Reading edition
Uses orbit and stabilizer counts to show that prime-to-p subgroups of GL2 over 𝔽ₚ for p ≥
5 preserve an invertible traceless matrix up to sign or have projective order 12, 24 or
60.
-/

module
public import P.Consequences.C.CommutingInvolutionsForCoprimeSubgroups

@[expose] public section

namespace ArithmeticResults

open Matrix MulAction ArithmeticResults.CommutingInvolutionAction

open scoped MatrixGroups Classical

section Count

private lemma orbit_arithmetic_two_three {a b c g n : ℕ} (hs : a + b + c = n + 2) (ha : 2 * a = n)
    (hb : 3 * b = n) (hc : g * c = n) (hg : 2 ≤ g) (hbGe : 3 ≤ b) :
    (n = 12 ∨ n = 24 ∨ n = 60) ∧ g ≤ 5 := by
  have hSixC : 6 * c = n + 12 := by omega
  have hgLtSix : g < 6 := by
    by_contra h
    push Not at h
    nlinarith [mul_le_mul_of_nonneg_right h (Nat.zero_le c)]
  interval_cases g <;> omega

private lemma orbit_arithmetic_two {a b c f g n : ℕ} (hs : a + b + c = n + 2) (ha : 2 * a = n)
    (hb : f * b = n) (hc : g * c = n) (hf : 2 ≤ f) (hg : 2 ≤ g) (hbGe : 3 ≤ b) (hc3 : 3 ≤ c) :
    (n = 12 ∨ n = 24 ∨ n = 60) ∧ f ≤ 5 ∧ g ≤ 5 := by
  have hfGe : 3 ≤ f := by
    by_contra h
    have h' : f = 2 := by omega
    subst h'
    omega
  have hg3 : 3 ≤ g := by
    by_contra h
    have h' : g = 2 := by omega
    subst h'
    omega
  rcases (show f = 3 ∨ g = 3 ∨ (4 ≤ f ∧ 4 ≤ g) by omega) with h | h | ⟨hfGeFour, hgGeFour⟩
  · subst h
    obtain ⟨h1, h2⟩ := orbit_arithmetic_two_three hs ha hb hc hg hbGe
    exact ⟨h1, by norm_num, h2⟩
  · subst h
    obtain ⟨h1, h2⟩ := orbit_arithmetic_two_three (by omega : a + c + b = n + 2) ha hc hb hf hc3
    exact ⟨h1, h2, by norm_num⟩
  · exfalso
    nlinarith [mul_le_mul_of_nonneg_right hfGeFour (Nat.zero_le b),
      mul_le_mul_of_nonneg_right hgGeFour (Nat.zero_le c)]

private lemma three_orbit_arithmetic {a b c e f g n : ℕ} (hs : a + b + c = n + 2) (ha : e * a = n)
    (hb : f * b = n) (hc : g * c = n) (he : 2 ≤ e) (hf : 2 ≤ f) (hg : 2 ≤ g) (haGe : 3 ≤ a)
    (hbGe : 3 ≤ b) (hc3 : 3 ≤ c) : (n = 12 ∨ n = 24 ∨ n = 60) ∧ e ≤ 5 ∧ f ≤ 5 ∧ g ≤ 5 := by
  rcases (show e = 2 ∨ f = 2 ∨ g = 2 ∨ (3 ≤ e ∧ 3 ≤ f ∧ 3 ≤ g) by omega) with
    h | h | h | ⟨haLe9, hfGe, hg3⟩
  · subst h
    obtain ⟨h1, h2, h3⟩ := orbit_arithmetic_two hs ha hb hc hf hg hbGe hc3
    exact ⟨h1, by norm_num, h2, h3⟩
  · subst h
    obtain ⟨h1, h2, h3⟩ := orbit_arithmetic_two (by omega : b + a + c = n + 2) hb ha hc he hg haGe hc3
    exact ⟨h1, h2, by norm_num, h3⟩
  · subst h
    obtain ⟨h1, h2, h3⟩ := orbit_arithmetic_two (by omega : c + a + b = n + 2) hc ha hb he hf haGe hbGe
    exact ⟨h1, h2, h3, by norm_num⟩
  · exfalso
    nlinarith [mul_le_mul_of_nonneg_right haLe9 (Nat.zero_le a),
      mul_le_mul_of_nonneg_right hfGe (Nat.zero_le b),
      mul_le_mul_of_nonneg_right hg3 (Nat.zero_le c)]

variable {p : ℕ} [Fact p.Prime] {G : Subgroup (GL (Fin 2) (ZMod p))}

private abbrev scalarSubgroup (G : Subgroup (GL (Fin 2) (ZMod p))) : Subgroup G :=
  (Subgroup.center (GL (Fin 2) (ZMod p))).subgroupOf G

private lemma scalar_subgroup_le_stabilizer (J : CommutingInvolution G) : scalarSubgroup G ≤ stabilizer G J :=
  fun g hg =>
    mem_stabilizer_iff.mpr (central_smul_eq_self g (Subgroup.mem_subgroupOf.mp hg) J)

private lemma two_le_scalar_relIndex_stabilizer (J : CommutingInvolution G) :
    2 ≤ (scalarSubgroup G).relIndex (stabilizer G J) := by
  obtain ⟨_, _, h, hMemG2, hDataZ, hc⟩ := J.2
  have hmem : (⟨h, hMemG2⟩ : G) ∈ stabilizer G J :=
    mem_stabilizer_iff.mpr ((smul_eq_self_iff_commute _ _).mpr hc)
  have h1 : (scalarSubgroup G).relIndex (stabilizer G J) ≠ 1 := by
    rw [Ne, Subgroup.relIndex_eq_one]
    intro hle
    exact hDataZ (Subgroup.mem_subgroupOf.mp (hle hmem))
  have h0 : (scalarSubgroup G).relIndex (stabilizer G J) ≠ 0 := by
    have := Subgroup.relIndex_mul_index (scalar_subgroup_le_stabilizer J)
    intro h0
    rw [h0, zero_mul] at this
    exact Subgroup.index_ne_zero_of_finite this.symm
  omega

private lemma chart_orbit_count_identity (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) :
    Fintype.card (CommutingInvolution G) + 2 * (scalarSubgroup G).index =
      Fintype.card (orbitRel.Quotient G (CommutingInvolution G)) * (scalarSubgroup G).index + 2 := by
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (CommutingInvolution G)
  have hfix : ∀ g : G, Fintype.card (fixedBy (CommutingInvolution G) g) =
      if g ∈ scalarSubgroup G then Fintype.card (CommutingInvolution G) else 2 := by
    intro g
    split_ifs with hg
    · have : fixedBy (CommutingInvolution G) g = Set.univ := by
        ext J
        simp [mem_fixedBy, central_smul_eq_self g (Subgroup.mem_subgroupOf.mp hg) J]
      rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, this, Set.ncard_univ,
        Nat.card_eq_fintype_card]
    · exact card_fixedBy_eq_two hp hG g fun h => hg (Subgroup.mem_subgroupOf.mpr h)
  rw [Finset.sum_congr rfl fun g _ => hfix g, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul] at hB
  set a := (Finset.univ.filter (· ∈ scalarSubgroup G)).card with ha
  set b := (Finset.univ.filter (· ∉ scalarSubgroup G)).card with hb
  have hab : a + b = Fintype.card G := Finset.card_filter_add_card_filter_not _
  have hca : Nat.card (scalarSubgroup G) = a := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hidx := Subgroup.card_mul_index (scalarSubgroup G)
  rw [hca, Nat.card_eq_fintype_card, ← hab] at hidx
  rw [← hab] at hB
  have haPos : 0 < a := by
    rw [← hca]
    exact Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_left haPos
  zify at hB hidx ⊢
  linear_combination hB + (2 - (Fintype.card (orbitRel.Quotient G (CommutingInvolution G)) : ℤ)) * hidx

private lemma card_charts_eq_sum_stabilizer_index : Fintype.card (CommutingInvolution G) =
    ∑ ω : orbitRel.Quotient G (CommutingInvolution G), (stabilizer G ω.out).index := by
  rw [Fintype.card_congr (MulAction.selfEquivSigmaOrbits G (CommutingInvolution G)), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [index_stabilizer, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

private lemma stabilizer_index_orbit_out_eq (J : CommutingInvolution G) :
    (stabilizer G (Quotient.mk (orbitRel G (CommutingInvolution G)) J).out).index = (stabilizer G J).index := by
  rw [index_stabilizer, index_stabilizer, orbit_eq_iff.mpr]
  exact orbitRel_apply.mp (Quotient.exact (Quotient.out_eq _))

private lemma pow_stabilizer_relIndex_mem_center (J : CommutingInvolution G) {g : GL (Fin 2) (ZMod p)} (hg : g ∈ G)
    (hIndexJ : (⟨g, hg⟩ : G) ∈ stabilizer G J) :
    g ^ (scalarSubgroup G).relIndex (stabilizer G J) ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
  set H := stabilizer G J
  set Z' := (scalarSubgroup G).subgroupOf H
  have hnorm : Z'.Normal := ⟨fun x hx y => by
    have hx' : ((x : G) : GL (Fin 2) (ZMod p)) ∈ Subgroup.center (GL (Fin 2) (ZMod p)) :=
      Subgroup.mem_subgroupOf.mp (Subgroup.mem_subgroupOf.mp hx)
    have hc : y * x = x * y := by
      apply Subtype.ext
      apply Subtype.ext
      exact Subgroup.mem_center_iff.mp hx' _
    rw [hc, mul_inv_cancel_right]
    exact hx⟩
  have := Subgroup.pow_index_mem Z' ⟨⟨g, hg⟩, hIndexJ⟩
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf] at this
  exact (by simpa using this : g ^ Z'.index ∈ Subgroup.center (GL (Fin 2) (ZMod p)))

private lemma exists_traceless_matrix_of_scalar
    (hCentral6 : ∀ g ∈ G, g ∈ Subgroup.center (GL (Fin 2) (ZMod p))) :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod p), M.trace = 0 ∧ M.det ≠ 0 ∧
      ∀ g ∈ G, g.1 * M = M * g.1 ∨ g.1 * M = -(M * g.1) := by
  refine ⟨!![1, 0; 0, -1], by simp [trace_fin_two], by simp [det_fin_two], fun g hg => Or.inl ?_⟩
  obtain ⟨a, ha⟩ := exists_scalar_of_mem_center (hCentral6 g hg)
  rw [ha, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

private lemma exists_traceless_matrix_of_small_orbit (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) (J : CommutingInvolution G)
    (hIndexJ : (stabilizer G J).index ≤ 2) :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod p), M.trace = 0 ∧ M.det ≠ 0 ∧
      ∀ g ∈ G, g.1 * M = M * g.1 ∨ g.1 * M = -(M * g.1) := by
  obtain ⟨_, _, h, hMemG2, hDataZ, hc⟩ := J.2
  set h' : G := ⟨h, hMemG2⟩
  obtain ⟨c, hc0, hChart25, hfix⟩ := fixed_points_eq_plus_minus hp hG h' hDataZ
  refine ⟨tracelessPart h.1, trace_traceless_part (two_ne_zero_of_ne_two2 hp) _,
    det_traceless_ne_zero hp hG hMemG2 hDataZ, fun g hg => ?_⟩
  have hnormal : (stabilizer G J).Normal := by
    have h0 : (stabilizer G J).index ≠ 0 := Subgroup.index_ne_zero_of_finite
    rcases (show (stabilizer G J).index = 1 ∨ (stabilizer G J).index = 2 by omega) with hi | hi
    · rw [Subgroup.index_eq_one] at hi
      rw [hi]
      infer_instance
    · exact Subgroup.normal_of_index_eq_two hi
  set g' : G := ⟨g, hg⟩
  have hmem : h' ∈ stabilizer G J := mem_stabilizer_iff.mpr ((smul_eq_self_iff_commute h' J).mpr hc)
  have hconj : g'⁻¹ * h' * g'⁻¹⁻¹ ∈ stabilizer G J := hnormal.conj_mem h' hmem g'⁻¹
  have hStabFixed : h' • (g' • J) = g' • J := by
    have := mem_stabilizer_iff.mp hconj
    rw [inv_inv, mul_smul, mul_smul] at this
    calc h' • g' • J = g' • (g'⁻¹ • h' • g' • J) := by rw [smul_inv_smul]
      _ = g' • J := by rw [this]
  have hJ1 := (hfix J).mp ((smul_eq_self_iff_commute h' J).mpr hc)
  have hJ2 := (hfix (g' • J)).mp hStabFixed
  have key : (g' • J).1 = J.1 ∨ (g' • J).1 = -J.1 := by
    rcases hJ1 with e1 | e1 <;> rcases hJ2 with e2 | e2 <;> simp [e1, e2]
  set A := (glMapQuadratic p g).1 with hA
  have hAB : A * (glMapQuadratic p g)⁻¹.1 = 1 := (glMapQuadratic p g).mul_inv
  have hBA : (glMapQuadratic p g)⁻¹.1 * A = 1 := (glMapQuadratic p g).inv_mul
  have hCommOrAnti : A * J.1 = J.1 * A ∨ A * J.1 = -(J.1 * A) := by
    rcases key with e | e
    · exact Or.inl ((smul_eq_self_iff_commute g' J).mp (Subtype.ext e))
    · right
      rw [smul_val_eq_conj] at e
      calc A * J.1 = A * J.1 * (glMapQuadratic p g)⁻¹.1 * A := by rw [mul_assoc _ _ A, hBA, mul_one]
        _ = -(J.1 * A) := by rw [e, Matrix.neg_mul]
  set T := tracelessPart (glMapQuadratic p h).1 with hT
  obtain ⟨d, hdNeZero, hJEqSmul⟩ : ∃ d : GaloisField p 2, d ≠ 0 ∧ J.1 = d • T := by
    rcases hJ1 with e | e
    · exact ⟨c, hc0, e⟩
    · exact ⟨-c, neg_ne_zero.mpr hc0, by rw [e, neg_smul]⟩
  have hinj : Function.Injective
      (fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X.map (algebraMap (ZMod p) (GaloisField p 2))) :=
    Matrix.map_injective (algebraMap (ZMod p) (GaloisField p 2)).injective
  have hScalar := map_traceless_part hp h
  rw [hJEqSmul, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg] at hCommOrAnti
  rcases hCommOrAnti with e | e
  · left
    apply hinj
    dsimp only
    rw [Matrix.map_mul, Matrix.map_mul, hScalar, ← gl_map_quadratic_val]
    exact smul_right_injective _ hdNeZero e
  · right
    apply hinj
    dsimp only
    rw [Matrix.map_neg _ fun a => map_neg _ a, Matrix.map_mul, Matrix.map_mul, hScalar, ← gl_map_quadratic_val]
    exact smul_right_injective _ hdNeZero e

private lemma exceptional_orders_of_large_orbits (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) (h0 : G)
    (hZeroMem4 : (h0 : GL (Fin 2) (ZMod p)) ∉ Subgroup.center (GL (Fin 2) (ZMod p)))
    (hIndexGt : ∀ J : CommutingInvolution G, 2 < (stabilizer G J).index) :
    (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ∈ ({12, 24, 60} : Finset ℕ) ∧
      ∀ g ∈ G, ∃ e ∈ Finset.Icc 1 5, g ^ e ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
  have hrel : (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G = (scalarSubgroup G).index := rfl
  have hCardBound := chart_orbit_count_identity hp hG
  have hsum := card_charts_eq_sum_stabilizer_index (G := G)
  have hIndexMul : ∀ J : CommutingInvolution G, (scalarSubgroup G).relIndex (stabilizer G J) * (stabilizer G J).index =
      (scalarSubgroup G).index := fun J => Subgroup.relIndex_mul_index (scalar_subgroup_le_stabilizer J)
  obtain ⟨c, _, hChart25, _⟩ := fixed_points_eq_plus_minus hp hG h0 hZeroMem4
  set chartJ : CommutingInvolution G := ⟨_, hChart25⟩
  have hOneLeOrbits : 1 ≤ Fintype.card (orbitRel.Quotient G (CommutingInvolution G)) :=
    Fintype.card_pos_iff.mpr ⟨Quotient.mk _ chartJ⟩
  have hThreeOrbits : 3 * Fintype.card (orbitRel.Quotient G (CommutingInvolution G)) ≤ Fintype.card (CommutingInvolution G) := by
    rw [hsum, mul_comm, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun ω _ => hIndexGt ω.out
  have hP2 : 2 * Fintype.card (CommutingInvolution G) ≤
      Fintype.card (orbitRel.Quotient G (CommutingInvolution G)) * (scalarSubgroup G).index := by
    rw [hsum, Finset.mul_sum, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun ω _ => ?_
    have h1 := hIndexMul ω.out
    have h2 := two_le_scalar_relIndex_stabilizer ω.out
    nlinarith
  set k := Fintype.card (orbitRel.Quotient G (CommutingInvolution G)) with hk
  set n := (scalarSubgroup G).index with hn
  have hkEqThree : k = 3 := by
    have : k ≤ 3 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_le_mul_of_nonneg_right hc (Nat.zero_le n)]
    interval_cases k <;> omega
  obtain ⟨x, y, z, hxy, hxz, hyz, huniv⟩ := Finset.card_eq_three.mp
    (by rw [Finset.card_univ]; exact hkEqThree :
      (Finset.univ : Finset (orbitRel.Quotient G (CommutingInvolution G))).card = 3)
  have hCardSum : Fintype.card (CommutingInvolution G) = (stabilizer G x.out).index + (stabilizer G y.out).index +
      (stabilizer G z.out).index := by
    rw [hsum, huniv, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
      Finset.sum_singleton, add_assoc]
  rw [hkEqThree] at hCardBound
  have hnum := three_orbit_arithmetic (by omega) (hIndexMul x.out) (hIndexMul y.out) (hIndexMul z.out)
    (two_le_scalar_relIndex_stabilizer x.out) (two_le_scalar_relIndex_stabilizer y.out) (two_le_scalar_relIndex_stabilizer z.out)
    (hIndexGt x.out) (hIndexGt y.out) (hIndexGt z.out)
  have hRelIndexLe : ∀ J : CommutingInvolution G, (scalarSubgroup G).relIndex (stabilizer G J) ≤ 5 := by
    intro J
    have hmem : Quotient.mk _ J ∈ (Finset.univ : Finset (orbitRel.Quotient G (CommutingInvolution G))) :=
      Finset.mem_univ _
    rw [huniv] at hmem
    have hIndexJ := hIndexMul J
    have hEstimate := hIndexGt J
    rw [← stabilizer_index_orbit_out_eq J] at hIndexJ hEstimate
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with e | e | e <;> rw [e] at hIndexJ hEstimate
    · have := Nat.eq_of_mul_eq_mul_right (by omega) (hIndexJ.trans (hIndexMul x.out).symm)
      omega
    · have := Nat.eq_of_mul_eq_mul_right (by omega) (hIndexJ.trans (hIndexMul y.out).symm)
      omega
    · have := Nat.eq_of_mul_eq_mul_right (by omega) (hIndexJ.trans (hIndexMul z.out).symm)
      omega
  refine ⟨?_, fun g hg => ?_⟩
  · rw [hrel]
    rcases hnum.1 with h | h | h <;> simp [h]
  · by_cases hgCenter : g ∈ Subgroup.center (GL (Fin 2) (ZMod p))
    · exact ⟨1, by simp, by simpa using hgCenter⟩
    · obtain ⟨c, _, hChart25, hfix⟩ := fixed_points_eq_plus_minus hp hG ⟨g, hg⟩ hgCenter
      set J : CommutingInvolution G := ⟨_, hChart25⟩
      have hIndexJ : (⟨g, hg⟩ : G) ∈ stabilizer G J := mem_stabilizer_iff.mpr ((hfix J).mpr (Or.inl rfl))
      refine ⟨(scalarSubgroup G).relIndex (stabilizer G J),
        Finset.mem_Icc.mpr ⟨by have := two_le_scalar_relIndex_stabilizer J; omega, hRelIndexLe J⟩, ?_⟩
      exact pow_stabilizer_relIndex_mem_center J hg hIndexJ

end Count

theorem prime_to_p_gl_two_subgroup_cases : PrimeToPSubgroupClassification := by
  intro p _ G hpGe hGroupHyp
  have hp2 : p ≠ 2 := by omega
  by_cases hCentral6 : ∀ g ∈ G, g ∈ Subgroup.center (GL (Fin 2) (ZMod p))
  · exact Or.inl (exists_traceless_matrix_of_scalar hCentral6)
  push Not at hCentral6
  obtain ⟨h0, hBound, hZeroMem4⟩ := hCentral6
  by_cases hSmallIndex : ∃ J : CommutingInvolution G, (stabilizer G J).index ≤ 2
  · obtain ⟨J, hIndexJ⟩ := hSmallIndex
    exact Or.inl (exists_traceless_matrix_of_small_orbit hp2 hGroupHyp J hIndexJ)
  · push Not at hSmallIndex
    exact Or.inr (exceptional_orders_of_large_orbits hp2 hGroupHyp ⟨h0, hBound⟩ hZeroMem4 hSmallIndex)

end ArithmeticResults
