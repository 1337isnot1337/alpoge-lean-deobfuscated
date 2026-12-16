/- Reading edition
Studies Riemann–Roch spaces of divisors under removing a point, base point freeness,
dimension monotonicity, canonical dimension equal to genus, a Clifford bound, and base
point freeness of Wronskian-type spans.
-/

import P.SurfaceInequalities.W.WronskianHeightEstimateInterfaces
import P.Arithmetic.F.FrameDerivationAtUniformizer
import P.Arithmetic.B.BasicLocalFactsForPlaces
import P.Arithmetic.C.CoverConstructionOverInfiniteField
import P.Arithmetic.L.LocalDerivationRulesAtPlaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded

open Module ValuedFunctionFields

namespace DivisorSlopeBounds

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def BasePointFree (V : Submodule k F) (D : Divisor2 k F) : Prop :=
  V ≤ riemannRochSpace2 k D ∧ ∀ P : Place5 k F, ∃ s ∈ V, s ≠ 0 ∧ P.order3 s + D P = 0

theorem sub_single_le_self (A : Divisor2 k F) (P : Place5 k F) : A - Finsupp.single P 1 ≤ A :=
  sub_le_self _ (Finsupp.single_nonneg.mpr zero_le_one)

variable [IsCurveFunctionField k F]

theorem degree_sub_single (A : Divisor2 k F) (P : Place5 k F) : Divisor2.indexWeight (A - Finsupp.single P 1) = A.indexWeight - 1 := by
  rw [Divisor2.degree_sub]
  congr 1
  exact Finsupp.sum_single_index rfl

theorem divisor_degree_mono {A B : Divisor2 k F} (h : A ≤ B) : A.indexWeight ≤ B.indexWeight := by
  have : 0 ≤ Divisor2.indexWeight (B - A) := Finset.sum_nonneg fun P _ => Finsupp.le_def.mp (sub_nonneg.mpr h) P
  rw [Divisor2.degree_sub] at this
  omega

variable (cl : FunctionFieldInputs)
include cl

theorem degree_nonneg_of_divisor_space_ne_bot {A : Divisor2 k F} (h : riemannRochSpace2 k A ≠ ⊥) : 0 ≤ A.indexWeight :=
  not_lt.mp fun h' => h (cl.weightGluing k F A h')

theorem not_mem_sub_single_iff {A : Divisor2 k F} {P : Place5 k F} {s : F} (h : s ∈ riemannRochSpace2 k A) :
    s ∉ riemannRochSpace2 k (A - Finsupp.single P 1) ↔ s ≠ 0 ∧ P.order3 s + A P = 0 := by
  classical
  rw [cl.spaceMono] at h ⊢
  constructor
  · intro hn
    obtain ⟨Q, hQ⟩ := not_forall.mp hn
    have s0 : s ≠ 0 := fun e => hQ (.inl e)
    have h1 := (Q.upperTail_iff_of_ne_zero s0).mp (h Q)
    rw [Q.upperTail_iff_of_ne_zero s0, Finsupp.sub_apply, Finsupp.single_apply] at hQ
    split_ifs at hQ with e
    · subst e
      exact ⟨s0, by omega⟩
    · omega
  · rintro ⟨s0, e⟩ hn
    have := (P.upperTail_iff_of_ne_zero s0).mp (hn P)
    rw [Finsupp.sub_apply, Finsupp.single_eq_same] at this
    omega

theorem exists_base_point_free_subdivisor {V : Submodule k F} (hV : V ≠ ⊥) {A : Divisor2 k F} (h : V ≤ riemannRochSpace2 k A) : ∃ D ≤ A, BasePointFree V D := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, A.indexWeight < n := ⟨A.indexWeight.toNat + 1, by omega⟩
  induction n generalizing A with
  | zero => exact absurd (degree_nonneg_of_divisor_space_ne_bot cl (ne_bot_of_le_ne_bot hV h)) (by omega)
  | succ n ih =>
    by_cases hP : ∃ P, V ≤ riemannRochSpace2 k (A - Finsupp.single P 1)
    · obtain ⟨P, hP⟩ := hP
      obtain ⟨D, h1, h2⟩ := ih hP (by rw [degree_sub_single]; omega)
      exact ⟨D, h1.trans (sub_single_le_self A P), h2⟩
    · refine ⟨A, le_rfl, h, fun P => ?_⟩
      obtain ⟨s, s1, s2⟩ := SetLike.not_le_iff_exists.mp (not_exists.mp hP P)
      exact ⟨s, s1, (not_mem_sub_single_iff cl (h s1)).mp s2⟩

theorem finrank_space_mono {A B : Divisor2 k F} (h : A ≤ B) : finrank k (riemannRochSpace2 k A) ≤ finrank k (riemannRochSpace2 k B) :=
  have := cl.finiteDim k F B
  Submodule.finrank_mono (riemann_roch_space_mono cl.spaceMono h)

theorem space_ne_bot_iff_finrank_pos {A : Divisor2 k F} : riemannRochSpace2 k A ≠ ⊥ ↔ 0 < finrank k (riemannRochSpace2 k A) := by
  have := cl.finiteDim k F A
  rw [Nat.pos_iff_ne_zero, Ne, Ne, Submodule.finrank_eq_zero]

theorem finrank_drop_iff_exists_extremal {A : Divisor2 k F} {P : Place5 k F} : finrank k (riemannRochSpace2 k (A - Finsupp.single P 1)) < finrank k (riemannRochSpace2 k A) ↔
    ∃ s ∈ riemannRochSpace2 k A, s ≠ 0 ∧ P.order3 s + A P = 0 := by
  have := cl.finiteDim k F A
  have := cl.finiteDim k F (A - Finsupp.single P 1)
  constructor
  · intro h
    obtain ⟨s, s1, s2⟩ := SetLike.not_le_iff_exists.mp fun h' => h.not_ge (Submodule.finrank_mono h')
    exact ⟨s, s1, (not_mem_sub_single_iff cl s1).mp s2⟩
  · rintro ⟨s, s1, s2⟩
    exact Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne (riemann_roch_space_mono cl.spaceMono (sub_single_le_self A P)) fun e => (not_mem_sub_single_iff cl s1).mpr s2 (e ▸ s1))

variable (X : Frame k F)
include X

theorem mul_mem_divisor_space_add {A B : Divisor2 k F} {s t : F} (hs : s ∈ riemannRochSpace2 k A) (ht : t ∈ riemannRochSpace2 k B) : s * t ∈ riemannRochSpace2 k (A + B) :=
  ((riemannRoch.basic_facts_hold cl k F X).2 A).2.1 B s hs t ht

theorem finrank_le_sub_single_add_one (A : Divisor2 k F) (P : Place5 k F) :
    finrank k (riemannRochSpace2 k A) ≤ finrank k (riemannRochSpace2 k (A - Finsupp.single P 1)) + 1 := by
  have h1 := cl.degreeMul k F X A
  have h2 := cl.degreeMul k F X (A - Finsupp.single P 1)
  have h3 := finrank_space_mono cl (sub_le_sub_left (sub_single_le_self A P) X.K)
  rw [degree_sub_single] at h2
  omega

theorem finrank_add_le_finrank_sum_add_one {A B : Divisor2 k F} (hA : 0 < finrank k (riemannRochSpace2 k A)) (hB : 0 < finrank k (riemannRochSpace2 k B)) :
    finrank k (riemannRochSpace2 k A) + finrank k (riemannRochSpace2 k B) ≤ finrank k (riemannRochSpace2 k (A + B)) + 1 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, A.indexWeight + B.indexWeight < n := ⟨(A.indexWeight + B.indexWeight).toNat + 1, by omega⟩
  have := cl.liftExt k F
  obtain ⟨P⟩ : Nonempty (Place5 k F) := inferInstance
  induction n generalizing A B with
  | zero =>
    have := degree_nonneg_of_divisor_space_ne_bot cl ((space_ne_bot_iff_finrank_pos cl).mpr hA)
    have := degree_nonneg_of_divisor_space_ne_bot cl ((space_ne_bot_iff_finrank_pos cl).mpr hB)
    omega
  | succ n ih =>
    have a1 := fun h => ih (A := A - Finsupp.single P 1) h hB (by rw [degree_sub_single]; omega)
    have hReduce23 := fun h => ih (B := B - Finsupp.single P 1) hA h (by rw [degree_sub_single]; omega)
    rw [sub_add_eq_add_sub] at a1
    rw [← add_sub_assoc] at hReduce23
    have a2 := finrank_le_sub_single_add_one cl X A P
    have hBSpec := finrank_le_sub_single_add_one cl X B P
    have c1 := finrank_space_mono cl (sub_single_le_self (A + B) P)
    by_cases a3 : finrank k (riemannRochSpace2 k (A - Finsupp.single P 1)) < finrank k (riemannRochSpace2 k A)
    · by_cases hRankLt4 : finrank k (riemannRochSpace2 k (B - Finsupp.single P 1)) < finrank k (riemannRochSpace2 k B)
      · obtain ⟨s, s1, s2, hsSpec⟩ := (finrank_drop_iff_exists_extremal cl).mp a3
        obtain ⟨t, t1, t2, htSpec⟩ := (finrank_drop_iff_exists_extremal cl).mp hRankLt4
        have c2 := (finrank_drop_iff_exists_extremal cl (A := A + B) (P := P)).mpr ⟨s * t, mul_mem_divisor_space_add cl X s1 t1, mul_ne_zero s2 t2, by
          rw [cl.existence3 k F P s t s2 t2, Finsupp.add_apply]; omega⟩
        omega
      · omega
    · omega

omit X in
theorem finrank_pos_of_divisor_nonneg {A : Divisor2 k F} (h : 0 ≤ A) : 0 < finrank k (riemannRochSpace2 k A) :=
  (space_ne_bot_iff_finrank_pos cl).mp ((Submodule.ne_bot_iff _).mpr
    ⟨_, riemann_roch_space_mono cl.spaceMono h (const_mem_rrSpace_zero cl.spaceMono cl.valZero 1), by simp⟩)

theorem finrank_canonical_eq_genus : finrank k (riemannRochSpace2 k X.K) = genus2 k F := by
  have h1 := cl.degreeMul k F X X.K
  have h2 := cl.weightPos k F 0 le_rfl
  have h3 := finrank_pos_of_divisor_nonneg cl (A := (0 : Divisor2 k F)) le_rfl
  have h4 := cl.degreeAdd k F X
  rw [sub_self] at h1
  change _ ≤ (0 : ℤ) + 1 at h2
  omega

theorem clifford_bound {V : Submodule k F} (hV : V ≠ ⊥) {D : Divisor2 k F} (h : V ≤ riemannRochSpace2 k D) (hD : D ≤ X.K) :
    2 * (finrank k V : ℤ) - 2 ≤ D.indexWeight := by
  have := cl.finiteDim k F D
  have h0 := Submodule.finrank_mono h
  have h1 := finrank_add_le_finrank_sum_add_one cl X ((space_ne_bot_iff_finrank_pos cl).mp (ne_bot_of_le_ne_bot hV h)) (finrank_pos_of_divisor_nonneg cl (sub_nonneg.mpr hD))
  have h2 := cl.degreeMul k F X D
  rw [add_sub_cancel, finrank_canonical_eq_genus cl X] at h1
  omega

theorem BasePointFree.mul {V : Submodule k F} {D B : Divisor2 k F} (h : BasePointFree V D)
    (hB : 2 * (genus2 k F : ℤ) - 2 < B.indexWeight - D.indexWeight) : V * riemannRochSpace2 k B = riemannRochSpace2 k (D + B) :=
  le_antisymm (Submodule.mul_le.mpr fun _ hs _ ht => mul_mem_divisor_space_add cl X (h.1 hs) ht)
    (riemannRoch.cover_construction_holds cl (riemannRoch.basic_facts_hold cl) k F X D B V h.1 h.2 (by rwa [Divisor2.degree_sub]))

theorem wronskian_mem_frame_space {a a' : F} (h : a ∈ X.R 7 0) (h' : a' ∈ X.R 7 0) : a * X.D a' - a' * X.D a ∈ X.R 15 0 := by
  unfold Frame.R at *
  rw [cl.spaceMono] at h h' ⊢
  intro P
  obtain ⟨z, hz⟩ := cl.valNeZero k F P
  obtain ⟨z0, hzZero6⟩ := X.canonical_order_eq_neg_order_deriv cl.valZero cl.valMul2 cl.valInv cl.valSub2 P hz
  have e : ∀ g : F, (a * X.D a' - a' * X.D a) * g ^ 15 =
      a * g ^ 7 * (g * X.D (a' * g ^ 7)) - a' * g ^ 7 * (g * X.D (a * g ^ 7)) := fun g => by
    simp only [X.D.leibniz, smul_eq_mul]
    ring
  have r : ∀ c : F, P.OrderAtLeast3 (-((7 : ℤ) • X.K + 0) P) c → P.OrderAtLeast3 0 (c * (X.D z)⁻¹ ^ 7) := fun c hc => by
    refine P.bounded_mono232 ?_ (P.bounded_mul67 cl.existence3 hc (.inr le_rfl))
    rw [P.order_pow18 cl.existence3 (inv_ne_zero z0), P.valuation_order_inv cl.existence3 z0]
    simp [hzZero6]
  have d : ∀ c : F, P.OrderAtLeast3 0 c → P.OrderAtLeast3 0 ((X.D z)⁻¹ * X.D c) := fun c hc => by
    simpa using ((riemannRoch.local_derivation_rules_of_closure cl k F X P z hz).2 c hc).1 1
  have w := P.bounded_sub8 cl.existence3 cl.dualSpan (P.bounded_mul67 cl.existence3 (r a (h P)) (d _ (r a' (h' P))))
    (P.bounded_mul67 cl.existence3 (r a' (h' P)) (d _ (r a (h P))))
  rw [← e] at w
  have w' := P.bounded_mul67 cl.existence3 w (b := X.D z ^ 15) (.inr le_rfl)
  rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ z0, one_pow, mul_one, P.order_pow18 cl.existence3 z0] at w'
  refine P.bounded_mono232 ?_ w'
  simp [hzZero6]

theorem wronskian_span_base_point_free (hg : 2 ≤ genus2 k F) :
    BasePointFree (.span k {φ | ∃ a ∈ X.R 7 0, ∃ a' ∈ X.R 7 0, φ = a * X.D a' - a' * X.D a}) ((15 : ℤ) • X.K + 0) := by
  refine ⟨Submodule.span_le.mpr ?_, fun P => ?_⟩
  · rintro _ ⟨a, h, a', h', rfl⟩
    exact wronskian_mem_frame_space cl X h h'
  have hDegSevenK : Divisor2.indexWeight ((7 : ℤ) • X.K + 0) = 7 * (2 * genus2 k F - 2) := by
    rw [add_zero, Divisor2.degree_zsmul, cl.degreeAdd]
  obtain ⟨a, h, a0, a1⟩ := ((riemannRoch.basic_facts_hold cl k F X).2 ((7 : ℤ) • X.K + 0)).2.2.2.2.1 (by omega) P
  obtain ⟨a', h', haSpec, hReduce23⟩ := ((riemannRoch.basic_facts_hold cl k F X).2 ((7 : ℤ) • X.K + 0 - Finsupp.single P 1)).2.2.2.2.1
    (by rw [degree_sub_single]; omega) P
  rw [Finsupp.sub_apply, Finsupp.single_eq_same] at hReduce23
  obtain ⟨z0, hzZero6⟩ := X.canonical_order_eq_neg_order_deriv cl.valZero cl.valMul2 cl.valInv cl.valSub2 P (z := a' / a)
    (by rw [P.order_div9 cl.existence3 haSpec a0]; omega)
  have e : a * X.D a' - a' * X.D a = a ^ 2 * X.D (a' / a) := by
    rw [X.D.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  refine ⟨_, Submodule.subset_span ⟨a, h, a', riemann_roch_space_mono cl.spaceMono (sub_single_le_self _ P) h', rfl⟩, ?_⟩
  rw [e, cl.existence3 k F P _ _ (pow_ne_zero 2 a0) z0, P.order_pow18 cl.existence3 a0]
  refine ⟨mul_ne_zero (pow_ne_zero 2 a0) z0, ?_⟩
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul] at a1 ⊢
  omega

end DivisorSlopeBounds

theorem wronskian_criterion_of_curve_laws (cl : FunctionFieldInputs) : WronskianCondition := by
  intro k K _ _ _ _ X hg
  have h := (DivisorSlopeBounds.wronskian_span_base_point_free cl X hg).mul cl X (B := (17 : ℤ) • X.K + 0) (by
    simp only [add_zero, Divisor2.degree_zsmul, cl.degreeAdd k K X]
    omega)
  have e : (32 : ℤ) • X.K + 0 = (15 : ℤ) • X.K + 0 + ((17 : ℤ) • X.K + 0) := by module
  unfold Frame.R at *
  rw [e, ← h, ← Submodule.span_eq (riemannRochSpace2 k ((17 : ℤ) • X.K + 0)), Submodule.span_mul_span, Submodule.span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨a, h1, a', h2, rfl⟩, c, h3, rfl⟩
  exact ⟨a, h1, a', h2, c, h3, rfl⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded
