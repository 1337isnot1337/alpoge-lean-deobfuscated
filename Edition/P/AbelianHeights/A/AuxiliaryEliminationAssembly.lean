/- Reading edition
Combines the elimination polynomial existence and effective Nullstellensatz statements to
build a certificate, controlling relation ideals, index cardinalities and coefficient
bounds through iterated growth estimates.
-/

module
public import P.AbelianHeights.C.ConesModelsAndCertificates
public import P.AbelianHeights.E.EliminationCertificateStatements
public import P.AbelianHeights.E.EliminationPolynomialConstruction
public import P.AbelianHeights.E.EffectiveIntegerNullstellensatz
public import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.SmoothResultantExists

open MvPolynomial ArithmeticCore.V.Vojta Fintype primalityImpliesLift

section
variable {ι α β γ K L : Type} [Fintype α] [Fintype β] [Field K] [Field L] [CharZero L] [Algebra K L]
  {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} {X : L}

theorem discriminant_eval_ne_zero (M : ImportedModel s ρ w θ u v X n) :
    aeval (forms2 M.ℓ ρ θ u (transcendentalExtension X w)) M.Δ ≠ 0 := by
  intro h
  apply M.ne_zero.2.2.1
  have h' : aeval (forms2 M.ℓ ρ θ u (transcendentalExtension X w)) (map (Int.castRingHom ℚ) M.Δ) = 0 := by
    rw [← algebraMap_int_eq, aeval_map_algebraMap]; exact h
  have h0 := M.indep.eq_zero_of_aeval_eq_zero _ h'
  exact map_injective _ Int.cast_injective (by rw [h0, map_zero])

theorem value_comp_base_eq_forms (M : ImportedModel s ρ w θ u v X n) : M.value2 ∘ M.base = forms2 M.ℓ ρ θ u (transcendentalExtension X w) := by
  funext j
  simp only [Function.comp_apply, ImportedModel.value2, M.baseEval.1 j]
  exact mul_div_cancel_left₀ _ (discriminant_eval_ne_zero M)

theorem aeval_rel_eq_zero (M : ImportedModel s ρ w θ u v X n) (i : ℕ) : aeval M.value2 (M.rel i) = 0 := by
  have hmem : map (Int.castRingHom ℚ) (M.rel i) ∈ RingHom.ker (aeval (R := ℚ) M.value2) := by
    rw [show RingHom.ker (aeval (R := ℚ) M.value2) = _ from M.relations]
    exact Ideal.subset_span ⟨i, rfl⟩
  rw [RingHom.mem_ker, ← algebraMap_int_eq, aeval_map_algebraMap] at hmem
  exact hmem

theorem value_isIntegral_over_base (M : ImportedModel s ρ w θ u v X n) (k : Fin M.N) :
    IsIntegral (Specialization12.rationalAdjoin (M.value2 ∘ M.base)) (M.value2 k) := by
  rw [value_comp_base_eq_forms]
  set t := forms2 M.ℓ ρ θ u (transcendentalExtension X w)
  let φ : MvPolynomial (Fin (n + 2)) ℤ →+* Specialization12.rationalAdjoin t :=
    (aeval fun j => (⟨t j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : Specialization12.rationalAdjoin t)).toRingHom
  refine ⟨(M.eqn k).map φ, (M.monic.2 k).map φ, ?_⟩
  have hφ : (algebraMap (Specialization12.rationalAdjoin t) L).comp φ = (aeval t).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp
    · simp [φ]
  rw [Polynomial.eval₂_map, hφ]
  exact M.eqnEval k

end

theorem bounded_mono235 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (polynomial_bound_properties2 σ σ g g' P P).1 h hP

abbrev Index2 (N s n : ℕ) : Type :=
  Fin s ⊕ (Unit ⊕ {p : (B : Finset (Fin N)) × (B → Fin s) // p.1.card + (n + 2) = N})

def certificatePolynomial {N s n : ℕ} (rel : ℕ → MvPolynomial (Fin N) ℤ) (b : Fin (n + 2) → Fin N)
    (Δ : MvPolynomial (Fin (n + 2)) ℤ) : Index2 N s n → MvPolynomial (Fin N) ℤ
  | .inl i => rel i
  | .inr (.inl _) => rename b Δ
  | .inr (.inr p) => jacobianMinor3 rel p.1.1 fun i => (p.1.2 i : ℕ)

def prependRelation {σ : Type} (r : MvPolynomial σ ℤ) (rel : ℕ → MvPolynomial σ ℤ) : ℕ → MvPolynomial σ ℤ
  | 0 => r
  | i + 1 => rel i

theorem relation_ideal_le_stage_ideal {N s n : ℕ} (rel : ℕ → MvPolynomial (Fin N) ℤ) (b : Fin (n + 2) → Fin N)
    (Δ : MvPolynomial (Fin (n + 2)) ℤ) (hrel : ∀ i, s ≤ i → rel i = 0) :
    Ideal.span ((Set.range fun i => map (Int.castRingHom ℚ) (rel i)) ∪ {map (Int.castRingHom ℚ) (rename b Δ)} ∪
      {p | ∃ (B : Finset (Fin N)) (e : B → ℕ), B.card + (n + 2) = N ∧ p = map (Int.castRingHom ℚ) (jacobianMinor3 rel B e)}) ≤
    Specialization12.castIdeal ℚ (certificatePolynomial (s := s) rel b Δ) := by
  rw [Ideal.span_le]
  rintro p ((⟨i, rfl⟩ | rfl) | ⟨B, e, hB, rfl⟩)
  · by_cases hi : i < s
    · exact Ideal.subset_span ⟨.inl ⟨i, hi⟩, rfl⟩
    · show map _ (rel i) ∈ _
      rw [hrel i (not_lt.mp hi), map_zero]; exact zero_mem _
  · exact Ideal.subset_span ⟨.inr (.inl ()), rfl⟩
  · by_cases he : ∀ i, e i < s
    · exact Ideal.subset_span ⟨.inr (.inr ⟨⟨B, fun i => ⟨e i, he i⟩⟩, hB⟩), rfl⟩
    · push_neg at he
      obtain ⟨i, hi⟩ := he
      have h0 : jacobianMinor3 rel B e = 0 := Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [hrel _ hi]
      rw [h0, map_zero]; exact zero_mem _

theorem card_index_le (N s n : ℕ) : card (Index2 N s n) ≤ s + 1 + 2 ^ N * (s + 1) ^ N := by
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  have h1 := Fintype.card_subtype_le (fun p : (B : Finset (Fin N)) × (B → Fin s) => p.1.card + (n + 2) = N)
  have h2 : card ((B : Finset (Fin N)) × (B → Fin s)) ≤ 2 ^ N * (s + 1) ^ N := by
    rw [Fintype.card_sigma]
    calc ∑ B : Finset (Fin N), card (B → Fin s) ≤ ∑ _B : Finset (Fin N), (s + 1) ^ N := by
          refine Finset.sum_le_sum fun B _ => ?_
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
          calc s ^ B.card ≤ (s + 1) ^ B.card := Nat.pow_le_pow_left (Nat.le_succ s) _
            _ ≤ (s + 1) ^ N := Nat.pow_le_pow_right (Nat.succ_pos s) (by simpa using B.card_le_univ)
      _ = 2 ^ N * (s + 1) ^ N := by simp [Finset.card_univ, Fintype.card_finset]
  omega

theorem stage_slot_bounded {N s n : ℕ} (rel : ℕ → MvPolynomial (Fin N) ℤ) (b : Fin (n + 2) → Fin N)
    (Δ : MvPolynomial (Fin (n + 2)) ℤ) (hN : N ≤ s) (hrel : ∀ i, Bounded2 s (rel i)) (hΔ : Bounded2 s Δ)
    (j : Index2 N s n) : Bounded2 (s * (3 * s)) (certificatePolynomial rel b Δ j) := by
  have hs : s ≤ s * (3 * s) := by rcases Nat.eq_zero_or_pos s with h | h <;> [simp [h]; nlinarith]
  rcases j with i | _ | ⟨⟨B, e⟩, hB⟩
  · exact bounded_mono235 hs (hrel i)
  · exact bounded_mono235 hs ((polynomial_bound_properties2 (Fin (n + 2)) (Fin N) s s Δ 0).2.2.2.2.2.2.2.2.2.1 hΔ b)
  · have hPderivBounded : ∀ i j : B, Bounded2 (2 * s) (pderiv (j : Fin N) (rel (e i : ℕ))) := fun i j =>
      (polynomial_bound_properties2 (Fin N) (Fin N) s s (rel (e i : ℕ)) 0).2.2.2.2.2.2.2.2.1 (hrel _) j
    have hDetEq14 := (polynomial_bound_properties2 (Fin N) B (2 * s) (2 * s) 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (Matrix.of fun i j : B => pderiv (j : Fin N) (rel (e i : ℕ))) fun i j => hPderivBounded i j
    have hB' : card B ≤ s := (Fintype.card_coe B ▸ B.card_le_univ.trans (by simpa using hN))
    refine bounded_mono235 ?_ hDetEq14
    calc card B * (2 * s + card B) ≤ s * (2 * s + s) := Nat.mul_le_mul hB' (by omega)
      _ = s * (3 * s) := by ring

theorem auxiliary_size_bounds_le_growth_iterate {G : ℕ → ℕ} (hG : Good G) (s : ℕ) :
    s + s + 1 + (s + 1 + 2 ^ s * (s + 1) ^ s) ≤ G^[6] s ∧ s * (3 * s) ≤ G^[6] s := by
  have h0 : s ≤ G^[0] s := le_rfl
  have hs1 : s + 1 ≤ G^[1] s := hG.add_le_iterate 1 s
  have hs : s ≤ G^[1] s := hG.le_growth_iterate 1 s
  have hp : (s + 1) ^ s ≤ G^[2] s := hG.twice_pow_le hs1 hs
  have h2 : 2 ^ s ≤ G^[2] s := hG.up (hG.two_pow_le_growth h0) (by norm_num)
  have hm : 2 ^ s * (s + 1) ^ s ≤ G^[3] s := hG.val_prod_le_add h2 hp
  have hSuccLe : s + 1 ≤ G^[3] s := hG.up hs1 (by norm_num)
  have ha : s + 1 + 2 ^ s * (s + 1) ^ s ≤ G^[4] s := hG.val_add_le hSuccLe hm
  have hss : s + s + 1 ≤ s + 1 + 2 ^ s * (s + 1) ^ s := by
    have h3 := Nat.lt_two_pow_self (n := s)
    have h4 : 1 ≤ (s + 1) ^ s := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hss' : s + s ≤ G^[1] s := hG.val_add_le h0 h0
  have h3s : s + s + s ≤ G^[2] s := hG.val_add_le hss' hs
  refine ⟨hG.up (hG.val_add_le (hss.trans ha) ha) (by norm_num), hG.up ?_ (by norm_num : 3 ≤ 6)⟩
  calc s * (3 * s) = s * (s + s + s) := by ring
    _ ≤ G^[3] s := hG.val_prod_le_add (hG.up hs (by norm_num)) h3s

theorem certificate_of_elim_and_effective (hE : JacobianEliminationCriterion) (hS : EffectiveNullstellensatzBound) : SmoothResultantExists := by
  intro hStep G hG hGProp s ρ n ι α β γ K L _ _ _ _ _ _ w θ u v X M hΔ
  obtain ⟨hn, -, hSizeAux, -, -, -, hNBound, -, hSizeBound, hPolyRel⟩ := M.size
  obtain ⟨r₀, hr₀, hResRel⟩ := hE hStep L M.N n M.value2 M.base M.rel M.Δ
    (by rw [value_comp_base_eq_forms]; exact M.indep) (value_isIntegral_over_base M) M.closed M.relations hΔ
  have hGIter := auxiliary_size_bounds_le_growth_iterate hG s
  have hcard : M.N + (n + 1) + card (Index2 M.N s n) ≤ G^[6] s := by
    have hc := card_index_le M.N s n
    have hPowLe : 2 ^ M.N * (s + 1) ^ M.N ≤ 2 ^ s * (s + 1) ^ s :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hNBound) (Nat.pow_le_pow_right (by omega) hNBound)
    have := hGIter.1
    omega
  have hbdd : ∀ j, Bounded2 (G^[6] s) (certificatePolynomial (s := s) M.rel M.base M.Δ j) :=
    fun j => bounded_mono235 hGIter.2 (stage_slot_bounded _ _ _ hNBound hSizeBound hSizeAux j)
  obtain ⟨res, hResDeg, hBetaResidue, hResSpec⟩ := hS G hG hGProp.2.1 (G^[6] s) M.N (n + 1) (Index2 M.N s n)
    (certificatePolynomial (s := s) M.rel M.base M.Δ) (M.base ∘ Fin.succ) hcard hbdd
    ⟨r₀, hr₀, relation_ideal_le_stage_ideal M.rel M.base M.Δ hPolyRel hResRel⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hResSpec
  set residual := rename (M.base ∘ Fin.succ) res -
    ∑ j : Unit ⊕ {p : (B : Finset (Fin M.N)) × (B → Fin s) // p.1.card + (n + 2) = M.N},
      c (.inr j) * certificatePolynomial (s := s) M.rel M.base M.Δ (.inr j) with hEq13
  have h0 : residual = ∑ i : Fin s, c (.inl i) * M.rel i := by
    rw [hEq13, ← hc, Fintype.sum_sum_type, add_sub_cancel_right]
    rfl
  refine ⟨{ res := res, rel := prependRelation residual M.rel, size := ?_, ne_zero := hResDeg, hRelEvalZero := ?_, smooth := ?_ }⟩
  · refine bounded_mono235 ?_ hBetaResidue
    rw [← Function.iterate_add_apply]
    exact hG.iterate_growth_le_tower (by norm_num) le_rfl
  · rintro (_ | i)
    · simp [prependRelation, h0, aeval_rel_eq_zero]
    · exact aeval_rel_eq_zero M i
  · intro k _ z hz hzVal hSumNeZero
    have hEvalZero : aeval z residual = 0 := hz 0
    rw [hEq13, map_sub, Fintype.sum_sum_type, Fintype.sum_unique, map_add, sub_add_eq_sub_sub] at hEvalZero
    have hTermZero : aeval z (c (.inr (.inl default)) * certificatePolynomial (s := s) M.rel M.base M.Δ (.inr (.inl default))) = 0 := by
      rw [map_mul]
      simp only [certificatePolynomial, aeval_rename]
      rw [hzVal, mul_zero]
    rw [hTermZero, sub_zero, sub_eq_zero, aeval_rename] at hEvalZero
    rw [hEvalZero] at hSumNeZero
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa using hSumNeZero)
    have hm := right_ne_zero_of_mul hp
    refine ⟨p.1.1, fun i => (p.1.2 i : ℕ) + 1, by rw [Fintype.card_fin]; exact p.2, ?_⟩
    have hDetEq14 : (Matrix.of fun i j : p.1.1 => aeval z (pderiv (j : Fin M.N)
        (prependRelation residual M.rel ((p.1.2 i : ℕ) + 1)))).det = aeval z (jacobianMinor3 M.rel p.1.1 fun i => (p.1.2 i : ℕ)) := by
      rw [jacobianMinor3, AlgHom.map_det]; rfl
    rw [hDetEq14]; exact hm

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.SmoothResultantExists

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem

public theorem certificate_of_auxiliary_and_elimination2 : primalityImpliesLift.SmoothResultantExists :=
  SmoothResultantExists.certificate_of_elim_and_effective SmoothResultantExists.EliminationPolynomialProof.elimination_polynomial_exists
    SmoothResultantExists.EffectiveNullstellensatzProof.effective_nullstellensatz_holds

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
