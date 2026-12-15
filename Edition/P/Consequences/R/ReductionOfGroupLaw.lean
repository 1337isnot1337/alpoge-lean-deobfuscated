/- Reading edition
Reduces the group law polynomials modulo a valuation ideal with good reduction,
controlling degrees and primitive coordinates, and obtains a coordinate structure on the
quotient of integral points by the reduction kernel.
-/

module
public import P.Consequences.L.LogCotangentIntermediateStatements
public import P.Consequences.V.ValuationSubringReductionArithmetic

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
namespace TorsionReductionAnnihilatorStatement
open MvPolynomial ReductionPolynomialActionStatement

variable {S : ProductCompatibility} {O : ValuationSubring S.E}

private def integralLaw (hO : S.IntegralGroupLaw O) (j : Fin S.G.n) (l : Fin (S.r + 1)) :
    MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) O :=
  ∑ α ∈ (S.G.law j l).support, monomial α ⟨algebraMap S.k S.E ((S.G.law j l).coeff α), hO.1 j l α⟩

private theorem map_integralLaw (hO : S.IntegralGroupLaw O) (j : Fin S.G.n) (l : Fin (S.r + 1)) :
    map O.subtype (integralLaw hO j l) = map (algebraMap S.k S.E) (S.G.law j l) := by
  rw [integralLaw, map_sum]
  conv_rhs => rw [(S.G.law j l).as_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_monomial, map_monomial]
  rfl

private theorem totalDegree_reduced_law_le (hO : S.IntegralGroupLaw O) (j : Fin S.G.n) (l : Fin (S.r + 1)) :
    (map (IsLocalRing.residue O) (integralLaw hO j l)).totalDegree ≤ (S.G.law j l).totalDegree := by
  refine (Finset.sup_mono (support_map_subset _ _)).trans ?_
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
  exact (totalDegree_monomial_le _ _).trans (le_totalDegree hα)

private theorem aeval_law_mem_and_reduce (hO : S.IntegralGroupLaw O) (j : Fin S.G.n) (l : Fin (S.r + 1))
    (x : Fin (S.r + 1) ⊕ Fin (S.r + 1) → S.E) (hx : ∀ i, x i ∈ O) :
    aeval x (S.G.law j l) ∈ O ∧
      eval (fun i => reduce O (x i)) (map (IsLocalRing.residue O) (integralLaw hO j l)) =
        reduce O (aeval x (S.G.law j l)) := by
  set x' : Fin (S.r + 1) ⊕ Fin (S.r + 1) → O := fun i => ⟨x i, hx i⟩
  have hVal2 : aeval x (S.G.law j l) = (eval x' (integralLaw hO j l) : S.E) := by
    have h := eval₂_comp_left O.subtype (RingHom.id O) x' (integralLaw hO j l)
    rw [RingHom.comp_id] at h
    rw [aeval_def, eval₂_eq_eval_map, ← map_integralLaw hO, eval_map]
    exact h.symm
  have hReductionBound : (fun i => reduce O (x i)) = IsLocalRing.residue O ∘ x' := funext fun i => reduce_of_mem O (hx i)
  refine ⟨hVal2 ▸ (eval x' (integralLaw hO j l)).2, ?_⟩
  rw [hVal2, reduce_coe3, hReductionBound, eval_map]
  have h := eval₂_comp_left (IsLocalRing.residue O) (RingHom.id O) x' (integralLaw hO j l)
  rw [RingHom.comp_id] at h
  exact h.symm

private theorem valuation_eq_one_iff_reduce_ne_zero {a : S.E} (ha : a ∈ O) :
    O.valuation a = 1 ↔ reduce O a ≠ 0 := by
  rw [Ne, reduce_eq_zero_iff3 O ha, not_lt]
  exact ⟨fun h => h.ge, fun h => le_antisymm ((O.valuation_le_one_iff a).2 ha) h⟩

private theorem valuation_eq_one_of_scaled_primitive {e : Fin (S.r + 1) → S.E} (he : S.isNormalizedIntegral O e) (t : S.E)
    (ht : ∀ l, t * e l ∈ O) (l : Fin (S.r + 1)) (hl : O.valuation (t * e l) = 1) : O.valuation t = 1 := by
  obtain ⟨he, o, -, ho⟩ := he
  have h1 : O.valuation t ≤ 1 := by
    have h := (O.valuation_le_one_iff _).2 (ht o)
    rwa [map_mul, ho, mul_one] at h
  refine le_antisymm h1 (not_lt.1 fun h => ?_)
  have h2 : O.valuation (t * e l) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (he l))) h
  exact h2.ne hl

private theorem primitive_smul_unit {e : Fin (S.r + 1) → S.E} (he : S.isNormalizedIntegral O e) {t : S.E}
    (ht : O.valuation t = 1) : S.isNormalizedIntegral O (t • e) := by
  obtain ⟨he, o, ho, heO⟩ := he
  have htMemO : t ∈ O := (O.valuation_le_one_iff t).1 ht.le
  refine ⟨fun l => mul_mem htMemO (he l), o, ho, ?_⟩
  change O.valuation (t * e o) = 1
  rw [map_mul, ht, heO, one_mul]

private theorem has_smul_of_ne_zero {p : S.G.RationalPoint2 S.E} {x : Fin (S.r + 1) → S.E} (hx : p.Has2 x) {t : S.E} (ht : t ≠ 0) :
    p.Has2 (t • x) := by
  obtain ⟨h0, hp⟩ := hx
  refine ⟨smul_ne_zero ht h0, ?_⟩
  rw [← hp, Projectivization.mk_eq_mk_iff']
  exact ⟨t, rfl⟩

private theorem exists_ne_zero_smul_eq_of_has {p : S.G.RationalPoint2 S.E} {x y : Fin (S.r + 1) → S.E} (hx : p.Has2 x) (hy : p.Has2 y) :
    ∃ t : S.E, t ≠ 0 ∧ t • x = y := by
  obtain ⟨hx0, hx⟩ := hx
  obtain ⟨hy0, hy⟩ := hy
  obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' S.E y x hy0 hx0).1 (hy.trans hx.symm)
  refine ⟨t, fun h => hy0 ?_, ht⟩
  rw [← ht, h, zero_smul]

private theorem reduce_smul2 {t : S.E} (ht : t ∈ O) {x : Fin (S.r + 1) → S.E} (hx : ∀ l, x l ∈ O) :
    (fun l => reduce O ((t • x) l)) = reduce O t • fun l => reduce O (x l) :=
  funext fun l => reduce_mul2 O ht (hx l)

private theorem sumElim_reduce (x y : Fin (S.r + 1) → S.E) :
    Sum.elim (fun l => reduce O (x l)) (fun l => reduce O (y l)) = fun i => reduce O (Sum.elim x y i) := by
  funext i
  cases i <;> rfl

theorem exists_reduced_group_coords (S : ProductCompatibility) (O : ValuationSubring S.E) (hO : S.IntegralGroupLaw O)
    (H H₁ : AddSubgroup (S.G.RationalPoint2 S.E)) (hH : ∀ p, p ∈ H ↔ S.Integral O p)
    (hIterAux3 : ∀ p ∈ H, ∀ q ∈ H, p - q ∈ H₁ ↔ S.reducesTo2 O p q) :
    ∃ (law : Fin S.G.n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) (IsLocalRing.ResidueField O))
      (c : ProjectiveGroupCoords law (H ⧸ H₁.addSubgroupOf H)), (∀ j l, (law j l).totalDegree ≤ (S.G.law j l).totalDegree) ∧
        ∀ v x, c.Has v x ↔
        ∃ p : H, (p : H ⧸ H₁.addSubgroupOf H) = v ∧ ∃ y, (p : S.G.RationalPoint2 S.E).Has2 y ∧ S.isNormalizedIntegral O y ∧
          x = fun l => reduce O (y l) := by
  have hSumElimMem : ∀ {a b : Fin (S.r + 1) → S.E}, (∀ l, a l ∈ O) → (∀ l, b l ∈ O) → ∀ i, Sum.elim a b i ∈ O := by
    rintro a b ha hb (i | i)
    exacts [ha i, hb i]
  refine ⟨fun j l => map (IsLocalRing.residue O) (integralLaw hO j l),
    { Has := fun v x => ∃ p : H, (p : H ⧸ H₁.addSubgroupOf H) = v ∧ ∃ y, (p : S.G.RationalPoint2 S.E).Has2 y ∧
        S.isNormalizedIntegral O y ∧ x = fun l => reduce O (y l)
      exists_point_of_equations := ?_, ne_zero := ?_, hasCoords_iff_importedCoordinates := ?_, ext := ?_, complete := ?_, sound := ?_ },
    fun j l => totalDegree_reduced_law_le hO j l, fun v x => Iff.rfl⟩
  · intro v
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective v
    obtain ⟨y, hy, hyp⟩ := (hH p).1 p.2
    exact ⟨_, p, rfl, y, hy, hyp, rfl⟩
  · rintro v x ⟨p, -, y, -, ⟨hY5, o, -, ho⟩, rfl⟩ h
    exact (valuation_eq_one_iff_reduce_ne_zero (hY5 o)).1 ho (congrFun h o)
  · rintro v x y ⟨p, rfl, a, hpa, ha, rfl⟩
    constructor
    · rintro ⟨q, hq, b, hqb, hb, rfl⟩
      have hpq : S.reducesTo2 O p q := by
        rw [← hIterAux3 p p.2 q q.2]
        have h := QuotientAddGroup.eq_iff_sub_mem.1 hq.symm
        simpa [AddSubgroup.mem_addSubgroupOf] using h
      obtain ⟨x', y', hpEq2, hYMem6, hx', hxy'⟩ := hpq
      have hMemO12 : ∀ l, y' l ∈ O := fun l => by
        have h1 : x' l - y' l ∈ O := (O.valuation_le_one_iff _).1 (hxy' l).le
        simpa using O.sub_mem (hx'.1 l) h1
      have hReductionBound : ∀ l, reduce O (x' l) = reduce O (y' l) := fun l =>
        (reduce_eq_iff_sub_valuation_lt_one O (hx'.1 l) (hMemO12 l)).2 (hxy' l)
      obtain ⟨t, -, rfl⟩ := exists_ne_zero_smul_eq_of_has hpa hpEq2
      obtain ⟨s, -, rfl⟩ := exists_ne_zero_smul_eq_of_has hqb hYMem6
      obtain ⟨o, -, ho⟩ := hx'.2
      have ht : O.valuation t = 1 := valuation_eq_one_of_scaled_primitive ha t hx'.1 o ho
      have hs : O.valuation s = 1 := valuation_eq_one_of_scaled_primitive hb s hMemO12 o
        ((valuation_eq_one_iff_reduce_ne_zero (hMemO12 o)).2
          (hReductionBound o ▸ (valuation_eq_one_iff_reduce_ne_zero (hx'.1 o)).1 ho))
      have htMemO : t ∈ O := (O.valuation_le_one_iff t).1 ht.le
      have hsMem : s ∈ O := (O.valuation_le_one_iff s).1 hs.le
      have ht' := (valuation_eq_one_iff_reduce_ne_zero htMemO).1 ht
      have hs' := (valuation_eq_one_iff_reduce_ne_zero hsMem).1 hs
      refine ⟨(reduce O s)⁻¹ * reduce O t, mul_ne_zero (inv_ne_zero hs') ht', funext fun l => ?_⟩
      have h := hReductionBound l
      change reduce O (t * a l) = reduce O (s * b l) at h
      rw [reduce_mul2 O htMemO (ha.1 l), reduce_mul2 O hsMem (hb.1 l)] at h
      change reduce O (b l) = (reduce O s)⁻¹ * reduce O t * reduce O (a l)
      rw [mul_assoc, h, ← mul_assoc, inv_mul_cancel₀ hs', one_mul]
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨u, hu, rfl⟩ := exists_unit_reduce_eq O hc
      have huMem2 : u ∈ O := (O.valuation_le_one_iff u).1 hu.le
      have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hu; exact zero_ne_one hu
      exact ⟨p, rfl, u • a, has_smul_of_ne_zero hpa hu0, primitive_smul_unit ha hu, (reduce_smul2 huMem2 ha.1).symm⟩
  · rintro v w x ⟨p, rfl, a, hpa, ha, rfl⟩ ⟨q, rfl, b, hqb, hb, hab⟩
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_sub,
      hIterAux3 p p.2 q q.2]
    exact ⟨a, b, hpa, hqb, ha, fun l => (reduce_eq_iff_sub_valuation_lt_one O (ha.1 l) (hb.1 l)).1 (congrFun hab l)⟩
  · rintro v w x y ⟨p, rfl, a, hpa, ha, rfl⟩ ⟨q, rfl, b, hqb, hb, rfl⟩
    obtain ⟨j, hj, o, -, ho⟩ := hO.2.2 p q a b hpa hqb ha hb
    refine ⟨j, o, ?_⟩
    rw [sumElim_reduce, (aeval_law_mem_and_reduce hO j o _ (hSumElimMem ha.1 hb.1)).2]
    exact (valuation_eq_one_iff_reduce_ne_zero (hj o)).1 ho
  · rintro v w x y ⟨p, rfl, a, hpa, ha, rfl⟩ ⟨q, rfl, b, hqb, hb, rfl⟩ j l hjl
    have hmem : ∀ l, aeval (Sum.elim a b) (S.G.law j l) ∈ O := fun l =>
      (aeval_law_mem_and_reduce hO j l _ (hSumElimMem ha.1 hb.1)).1
    have hReductionBound : ∀ l, eval (Sum.elim (fun l => reduce O (a l)) fun l => reduce O (b l))
        (map (IsLocalRing.residue O) (integralLaw hO j l)) = reduce O (aeval (Sum.elim a b) (S.G.law j l)) :=
      fun l => by rw [sumElim_reduce, (aeval_law_mem_and_reduce hO j l _ (hSumElimMem ha.1 hb.1)).2]
    change eval _ (map (IsLocalRing.residue O) (integralLaw hO j l)) ≠ 0 at hjl
    rw [hReductionBound l] at hjl
    have hWitness := (valuation_eq_one_iff_reduce_ne_zero (hmem l)).2 hjl
    have hZero : aeval (Sum.elim a b) (S.G.law j l) ≠ 0 := fun h => by
      rw [h, map_zero] at hWitness
      exact zero_ne_one hWitness
    have hpq : ((p : S.G.RationalPoint2 S.E) - q).Has2 fun l => aeval (Sum.elim a b) (S.G.law j l) :=
      S.G.sound S.E p.1 q.1 a b hpa hqb j l hZero
    obtain ⟨e, hpe, he⟩ := (hH _).1 (sub_mem p.2 q.2)
    obtain ⟨t, -, hStable⟩ := exists_ne_zero_smul_eq_of_has hpe hpq
    have hz : ∀ l, t * e l = aeval (Sum.elim a b) (S.G.law j l) := fun l => congrFun hStable l
    have ht : O.valuation t = 1 := valuation_eq_one_of_scaled_primitive he t (fun l => (hz l) ▸ hmem l) l ((hz l) ▸ hWitness)
    refine ⟨p - q, QuotientAddGroup.mk_sub _ _ _, _, by rw [AddSubgroup.coe_sub]; exact hpq,
      hStable ▸ primitive_smul_unit he ht, funext fun l => hReductionBound l⟩

end TorsionReductionAnnihilatorStatement
end ArithmeticResults.LogCotangent2
