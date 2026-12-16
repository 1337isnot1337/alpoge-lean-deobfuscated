/- Reading edition
Realizes the center of a finite-dimensional real star algebra through an injective
commutative star ring embedding into ℂ, and states the abstract unitary correction lemma
over such algebras.
-/

import P.PureShimura.P.PolynomialMatrixMapsAndTraceRigidity

set_option autoImplicit false
noncomputable section
namespace PureShimura2.CommutantLifting
open Matrix Finset
variable {n : ℕ} {ψ a e : M n ℚ} {A C : Subalgebra ℚ (M n ℚ)} {U : Fin 2 → Submodule ℚ (M n ℚ)} {Ψ : M n (MvPolynomial (Fin n × Fin n) ℚ)}
theorem exists_center_star_subring (R : Type) [Ring R] [Algebra ℚ R] [StarRing R] [Algebra ℝ R] [Module.Finite ℝ R] [Nontrivial R] :
    ∃ (Z : Type) (_ : CommRing Z) (_ : Algebra ℚ Z) (_ : StarRing Z) (_ : Algebra Z R) (_ : IsScalarTower ℚ Z R) (_ : StarModule Z R)
      (_ : Z →+* ℂ), Function.Injective (algebraMap Z R) ∧ ∀ x, (∀ y, Commute y x) → ∃ z, algebraMap Z R z = x := by
  let Z := Subalgebra.center ℝ R
  obtain ⟨𝔪, _⟩ := Ideal.exists_maximal Z
  letI : Algebra Z R := ⟨Z.val.toRingHom, fun z x => (Subalgebra.mem_center_iff.1 z.2 x).symm, fun _ _ => rfl⟩
  letI : StarRing Z := {
    star z := ⟨star z.1, Subalgebra.mem_center_iff.2 fun x => by simpa using congrArg star (Subalgebra.mem_center_iff.1 z.2 (star x)).symm⟩
    star_involutive z := Subtype.ext (star_star _)
    star_mul x y := Subtype.ext (star_mul _ _)
    star_add x y := Subtype.ext (star_add _ _) }
  exact ⟨Z, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ⟨fun z x => (star_mul _ _).trans
    (Subalgebra.mem_center_iff.1 (star z).2 _)⟩, (IsAlgClosed.lift (R := ℝ) (S := Z ⧸ 𝔪) (M := ℂ)).toRingHom.comp (Ideal.Quotient.mk 𝔪),
    Subtype.val_injective, fun x h => ⟨⟨x, Subalgebra.mem_center_iff.2 h⟩, rfl⟩⟩
theorem exists_commuting_unitary_lift (f : IsAdmissibleData2 ψ a e A C U Ψ) : ∃ (S S' : Set (M n ℚ)) (c₀ : ℕ), S.Finite ∧ S'.Finite ∧ S ⊆ B a ∧ S' ⊆ A ∧ 0 < c₀ ∧
    ∀ (R : Type) [Ring R] [Algebra ℚ R] [StarRing R] [Algebra ℝ R] [Module.Finite ℝ R] [Nontrivial R] (κ : M n ℚ →ₗ[ℚ] R) q Λ₀ Λ E tr,
    StarEmbedding ψ a κ → OrderData q Λ₀ Λ E tr → 0 < q → c₀ ∣ q → (∀ x ∈ S, q • κ x ∈ Λ₀ ∧ tr (κ x) ≤ q) → (∀ x ∈ S', q • κ x ∈ Λ) →
    ∀ (N : ℕ) (g u : R), 0 < N → g = 1 + (q ^ 8 * N) • u → u ∈ Λ → star g * g = 1 → g * star g = 1 → g * (1 - κ e) = 1 - κ e →
    (∀ c ∈ C, e * c * e = c → κ c ∈ E ∧ star g * κ c * g ∈ E) → ∃ G, ∃ v ∈ Λ, G = 1 + N • v ∧ star G * G = 1 ∧ G * κ e = g * κ e ∧
      (∀ c ∈ C, Commute (κ c) G) ∧ ∀ j (W : Submodule ℚ R), (∀ z, (∀ y, Commute y z) → ∀ y ∈ U j, (z + star z) * κ y ∈ W) →
        ∀ x ∈ U j, G * κ x * star G ∈ W := by
  have sk := f.fx.sk
  obtain ⟨AB, hBoxBound, hABProp, hABExtra⟩ := f.le
  obtain ⟨e1, e2, hFSpec⟩ := f.hIdem4
  obtain ⟨_, b, b', ν, hb, n1, hNuSpec⟩ := f.fx.nu2
  obtain ⟨ndWitness, c, c', hc, -⟩ := exists_dual_basis f.nd
  let C₀ := C.toSubmodule ⊓ LinearMap.eqLocus (LinearMap.mulLeftRight ℚ (e, e)) .id
  have hMapMem13 : ∀ x ∈ C₀, degree4 ψ x ∈ C₀ := fun x p => ⟨f.hMapMem13 x p.1, by
    simpa only [sk.mul, e2, ← mul_assoc] using! congrArg (degree4 ψ) (show e * x * e = x from p.2)⟩
  obtain ⟨_, d, hd, d0⟩ := exists_dual_basis_of_involution (U := C₀) (degree4 ψ) hMapMem13 sk.hInvol (fun x y => by rw [← sk.translateWitt, sk.mul, sk.hInvol]) fun x p h => by_contra fun z =>
    (f.pos x p.1 p.2 z).ne' ((trace_mul_comm _ _).trans (h _ (hMapMem13 x p)))
  have hTraceInvPos : ∀ i, 0 < (degree4 ψ (d i) * d i).trace⁻¹ := fun i => inv_pos.2 (f.pos _ (hd.m i).1 (hd.m i).2 fun z => d0 i (by simp [z]))
  generalize hw : (fun i => (degree4 ψ (d i) * d i).trace⁻¹) = w
  simp only [congrFun hw] at hd hTraceInvPos
  have hCommMem : ∀ y, (∀ x ∈ A, Commute x y) → ∀ x ∈ C₀, y * x ∈ C₀ ∧ x * y ∈ C₀ := fun y p x r => by
    have : e * x * e = x := r.2
    exact ⟨⟨C.mul_mem (f.stabilizer_proj_eq_of_cond_indep y p).1 r.1, show e * (y * x) * e = y * x by
      rw [← mul_assoc, (f.stabilizer_proj_eq_of_cond_indep y p).2, mul_assoc y, mul_assoc y, this]⟩, C.mul_mem r.1 (f.stabilizer_proj_eq_of_cond_indep y p).1, show e * (x * y) * e = x * y by
      rw [← mul_assoc, mul_assoc _ y, ← (f.stabilizer_proj_eq_of_cond_indep y p).2, ← mul_assoc, this]⟩
  have hSumMem : ∀ x, ∑ i, d i * x * w i • degree4 ψ (d i) ∈ A := fun x => mem_of_commute_double_centralizer f.nd fun y p => (hd.stabilizer_proj_eq_of_cond_indep (hCommMem y p) x).symm
  have hMemB : ∀ i, d i ∈ B a ∧ w i • degree4 ψ (d i) ∈ B a := fun i => ⟨hBoxBound (hd.m i).1, hBoxBound (hd.m' i).1⟩
  obtain ⟨c₁, c1, hc1⟩ := exists_common_denom fun i : (Fin ndWitness ⊕ Fin ndWitness) × Fin n × Fin n => i.1.elim c c' i.2.1 i.2.2
  choose c₂ c2 hcSpec6 using fun i : Fin n × Fin n => exists_denominator_shift (Ψ i.1 i.2)
  refine ⟨{1, ∑ i, w i • degree4 ψ (d i) * d i} ∪ (Set.range b ∪ Set.range fun i => b' i * ν), Set.range c ∪ (Set.range c' ∪ Set.range
    fun j => ∑ i, d i * c' j * w i • degree4 ψ (d i)), 3 * (c₁ * ∏ i, c₂ i), Set.toFinite _, Set.toFinite _, ?_, ?_,
    mul_pos three_pos (mul_pos c1 (prod_pos fun i _ => c2 i)), ?_⟩
  · rintro _ ((rfl | rfl) | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [one_mem _, sum_mem fun i _ => mul_mem (hMemB i).2 (hMemB i).1, hb.m i, (B a).mul_mem (hb.m' i) (hNuSpec a (Commute.refl a))]
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [hc.m i, hc.m' i, hSumMem _]
  intro R _ _ _ _ _ _ κ q Λ₀ Λ E tr k r q0 coordWeight hS hS' N g u hUSpec eg hEgAux g1 g2 hComp hCommAux
  obtain ⟨Z, _, _, _, _, _, _, τ, inj, exists_preimage_of_fixed⟩ := exists_center_star_subring R
  obtain ⟨s, π, t, hT⟩ := exceptionRateNNReal f.fx hb n1 hNuSpec k inj exists_preimage_of_fixed
  obtain ⟨q', hq⟩ := (dvd_mul_right _ _).trans coordWeight
  have hTraceLt : ∀ x ∈ _, ∀ j, 2 * tr (κ x) < (q ^ (j + 2) * N : ℕ) := fun x p j => (mul_le_mul_of_nonneg_left (hS x p).2 two_pos.le).trans_lt (by
    have := mul_pos (pow_pos q0 j) hUSpec
    have : 3 ≤ q := by omega
    exact_mod_cast (by rw [pow_add, mul_right_comm, sq]; nlinarith : 2 * q < q ^ (j + 2) * N))
  let O := Λ.comap (algebraMap Z R)
  have cm : ∀ {j}, c j ∈ B a ∧ c' j ∈ B a := ⟨AB (hc.m _), AB (hc.m' _)⟩
  have T1 : ∀ x y, (s (x * y)).trace = (s (y * x)).trace := fun x y => by rw [t.scaleChain, t.scaleChain, trace_mul_comm]
  have hTraceMem : ∀ x ∈ Λ, q ^ 2 • (s x).trace ∈ O := fun x p => by
    obtain ⟨A, A', i, i', h⟩ := r.powAct
    refine (h _).2 ?_
    rw [← Algebra.commutes, mul_assoc, i', mul_one, ← one_mul x, ← i, mul_assoc, T1, map_nsmul, hT, smul_sum]
    refine sum_mem fun i _ => ?_
    simpa only [smul_mul_assoc, mul_smul_comm, smul_smul, sq] using
      mul_mem (mul_mem (hS _ (.inr (.inl ⟨i, rfl⟩))).1 ((h x).1 p)) (hS _ (.inr (.inr ⟨i, rfl⟩))).1
  have hTraceMulMem : ∀ y ∈ _, ∀ x ∈ Λ, q ^ 3 • (s (κ y * x)).trace ∈ O := fun y p x m => by
    simpa only [smul_mul_assoc, map_nsmul, trace_smul, smul_smul, ← pow_succ] using hTraceMem _ (mul_mem (hS' y p) m)
  have hSumMemLambda : ∀ (z : Fin ndWitness → Z) j, (∀ i, q ^ j • z i ∈ O) → q ^ (j + 1) • π (∑ i, z i • up Z (c i)) ∈ Λ := fun z j h => by
    simpa only [map_sum, map_smul, t.pu cm.1, smul_sum, map_nsmul, smul_mul_smul_comm, ← pow_succ, ← Algebra.smul_def] using
      Λ.sum_mem (t := univ) fun i _ => mul_mem (show algebraMap Z R _ ∈ Λ from h i) (hS' _ (.inl ⟨i, rfl⟩))
  have hUpMem : ∀ (i : Fin ndWitness ⊕ Fin ndWitness) j l, q • up Z (i.elim c c') j l ∈ O := fun i j l => by
    obtain ⟨_, rfl⟩ := ((dvd_mul_right _ _).mul_left 3).trans coordWeight
    obtain ⟨z, h⟩ := hc1 (i, j, l)
    rw [mul_comm, mul_smul, up_apply3, ← map_nsmul, h, map_intCast]
    exact nsmul_mem (intCast_mem O z) _
  have sc : ∀ {y x}, y ∈ B a → Commute (κ y) x → Commute (up Z y) (s x) := fun p h =>
    (t.sl p _).1.symm.trans ((congrArg s h).trans (t.sl p _).2)
  have ex : ∀ x, (∀ y, (∀ x ∈ A, Commute x y) → Commute (κ y) x) → ∑ j, (s (κ (c' j) * x)).trace • up Z (c j) = s x := fun x h => by
    simpa only [t.sl cm.2] using hc.expand_of_commute_centralizer fun y p => (sc (hBoxBound (f.stabilizer_proj_eq_of_cond_indep y p).1) (h y p)).symm
  obtain ⟨P, hP⟩ : ∃ P : R →+ R, ∀ x, ∑ i, κ (w i • degree4 ψ (d i)) * (x * κ (d i)) = P x := ⟨AddMonoidHom.mk'
    (fun x => ∑ i, κ (w i • degree4 ψ (d i)) * (x * κ (d i))) fun x y => by
    simp only [mul_add, add_mul, sum_add_distrib], fun _ => rfl⟩
  have hPMem : ∀ x ∈ Λ, q ^ 4 • P x ∈ Λ := fun x m => by
    rw [← t.hOrderAux (P x), ← ex _ fun y p => ?_]
    · refine hSumMemLambda _ 3 fun j => ?_
      convert hTraceMulMem _ (.inr (.inr ⟨j, rfl⟩)) x m using 2
      simp only [← hP, mul_sum, sum_mul, map_sum, trace_sum, k.mul (hMemB _).1 (mul_mem cm.2 (hMemB _).2), k.mul cm.2 (hMemB _).2, mul_assoc,
        T1 (κ (d _))]
    have : ∑ i, κ (y * w i • degree4 ψ (d i)) * (x * κ (d i)) = ∑ i, κ (w i • degree4 ψ (d i)) * (x * κ (d i * y)) :=
      hd.symm.sum_mul_comm (((LinearMap.mul ℚ R).compl₂ (LinearMap.mulLeft ℚ x)).compl₁₂ κ κ) (hCommMem y p)
    simpa only [Commute, SemiconjBy, ← hP, mul_sum, sum_mul, mul_assoc, k.mul (hBoxBound (f.stabilizer_proj_eq_of_cond_indep y p).1) (hMemB _).2,
      k.mul (hMemB _).1 (hBoxBound (f.stabilizer_proj_eq_of_cond_indep y p).1)] using this
  have hGMem : g ∈ Λ := eg ▸ add_mem (one_mem _) (nsmul_mem hEgAux _)
  have sg : star g = 1 + (q ^ 8 * N) • star u := by rw [eg, star_add, star_one, star_nsmul]
  have hCommG : ∀ x ∈ C₀, Commute (κ x) g := fun x p => by
    obtain ⟨-, -, j, hj⟩ := r.st _ (add_mem (mul_mem (hPMem _ (r.st u hEgAux).1) hGMem) (nsmul_mem (mul_mem (hPMem 1 (one_mem _)) hEgAux) q))
    have := eq_of_trace_congruence r.exists_theta_specialSet r.pos (w := w) (k := fun i => κ (d i)) (k' := fun i => star g * κ (d i) * g) (N := q ^ 3 * N) (t := -j)
      (fun i => ⟨hTraceInvPos i, (hCommAux _ (hd.m i).1 (hd.m i).2).1, (hCommAux _ (hd.m i).1 (hd.m i).2).2, by
        simp only [star_mul, star_star, mul_assoc, r.hScaledBound (star g), g2, mul_one, ← mul_assoc g, one_mul]⟩) (by
        have p1 := hP 1
        have p2 := congrArg (· * g) (hP (star g))
        simp only [map_smul, k.st (hMemB _).1, one_mul, sum_mul, mul_assoc _ _ g] at p1 p2
        simp only [mul_assoc _ _ g, p1, p2, Int.cast_neg, ← hj, mul_neg, ← nsmul_eq_mul, ← map_nsmul tr, ← map_sub, ← map_neg]
        rw [sg, map_add, add_mul, show P 1 * g = P 1 + (q ^ 8 * N) • (P 1 * u) by
          rw [eg, mul_add, mul_one, mul_smul_comm]]
        simp only [smul_mul_assoc, map_nsmul P]
        congr 1
        module) (by simpa only [map_sum, k.mul (hMemB _).2 (hMemB _).1, map_smul, k.st (hMemB _).1] using hTraceLt _ (.inl (.inr rfl)) 1)
    rw [← hd.e x p, map_sum]
    refine Commute.sum_left _ _ _ fun i _ => map_smul κ _ _ ▸ Commute.smul_left ?_ _
    simpa only [← mul_assoc, g2, one_mul] using! (congrArg (g * ·) (this i)).symm
  have hPosScale := mul_pos (pow_pos q0 8) hUSpec
  have hCommU : ∀ {x}, Commute x g → Commute x u := fun h => nsmul_injective hPosScale (by
    simpa only [eg, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, add_right_inj] using h.eq)
  have hUKappaE : u * κ e = u := (sub_eq_zero.1 (nsmul_injective hPosScale (by
    rwa [eg, add_mul, one_mul, smul_mul_assoc, add_eq_left, mul_one_sub, ← smul_zero (q ^ 8 * N)] at hComp))).symm
  have hEx := ex u fun y p => by
    have h1 := hCommU (hCommG e ⟨hFSpec, show e * e * e = e by rw [e1, e1]⟩)
    have h2 := (hCommU (hCommG _ (hCommMem y p e ⟨hFSpec, show e * e * e = e by rw [e1, e1]⟩).1)).eq
    rwa [k.mul (hBoxBound (f.stabilizer_proj_eq_of_cond_indep y p).1) (hBoxBound hFSpec), mul_assoc, h1.eq, hUKappaE, ← k.mul (hBoxBound (f.stabilizer_proj_eq_of_cond_indep y p).1) (hBoxBound hFSpec), ← (f.stabilizer_proj_eq_of_cond_indep y p).2,
      k.mul (hBoxBound hFSpec) (hBoxBound (f.stabilizer_proj_eq_of_cond_indep y p).1), ← mul_assoc, hUKappaE] at h2
  have hEntryMem : ∀ i j, (q ^ 4 • s u) i j ∈ O := fun i j => by
    simpa only [← hEx, Matrix.smul_apply, Matrix.sum_apply, smul_sum, smul_mul_smul_comm, ← pow_succ, smul_eq_mul] using!
      O.sum_mem (t := univ) fun l _ => mul_mem (hTraceMulMem _ (.inr (.inl ⟨l, rfl⟩)) u hEgAux) (hUpMem (.inl l) i j)
  have y2 : ∀ i j, (q ^ 5 • (s u + entrywiseStarEnd (s u))) i j ∈ O := fun i j => by
    have : q • star ((q ^ 4 • s u) i j) ∈ O := by
      simpa only [← algebraMap_star_comm, ← map_nsmul] using! (r.st _ (hEntryMem i j)).1
    simpa only [Matrix.smul_apply, Matrix.add_apply, smul_add, star_nsmul, smul_smul, ← pow_succ'] using!
      add_mem (nsmul_mem (hEntryMem i j) q) this
  have hSelfMem : a ∈ B a := Commute.refl a
  obtain ⟨l, hl⟩ := exists_preimage_of_fixed (κ a) (k.exists_preimage_of_fixed _ fun y p => (k.mul p hSelfMem).symm.trans ((congrArg κ (Commute.symm p)).trans (k.mul hSelfMem p)))
  have a1 : ∀ x, up Z a * s x = l • s x ∧ s x * up Z a = l • s x := fun x => by
    simp only [← (t.sl hSelfMem x).1, ← (t.sl hSelfMem x).2, ← hl, ← Algebra.commutes, ← Algebra.smul_def, map_smul, and_self]
  have a2 : ∀ x, up Z a * entrywiseStarEnd (s x) = -l • entrywiseStarEnd (s x) := fun x => by
    simpa only [map_mul, mapMatrix_up, smul6, show star l = -l from inj (by
      rw [algebraMap_star_comm, map_neg, hl, ← k.st hSelfMem, f.fx.as, map_neg])] using congrArg entrywiseStarEnd (a1 x).1
  have hSFrobZero : ∀ x y, s x * entrywiseStarEnd (s y) = 0 := fun x y => by
    refine (((f.fx.kerFixedField a fun _ p => Commute.symm p).2 f.fx.a0).map (up Z)).mul_right_eq_zero.1 (nsmul_injective two_pos ?_)
    have := mul_assoc (s x) (up Z a) (entrywiseStarEnd (s y))
    rw [(a1 x).2, a2, smul_mul_assoc, mul_smul_comm, neg_smul] at this
    rw [← mul_assoc, (a1 x).1, smul_mul_assoc, two_smul, smul_zero, add_eq_zero_iff_eq_neg, ← this]
  have hFrobSZero : ∀ x y, entrywiseStarEnd (s x) * s y = 0 := fun x y => by simpa only [map_mul, involutive, map_zero] using congrArg entrywiseStarEnd (hSFrobZero x y)
  have hCommUp : ∀ x, Commute (up Z a) (s x) := fun x => (a1 x).1.trans (a1 x).2.symm
  obtain ⟨x, hx⟩ : ∃ x, (q ^ 8 * N) • u = x := ⟨_, rfl⟩
  have m1 : (1 + s (star x)) * (1 + s x) = 1 := by
    have : star x + x + star x * x = 0 := by
      rw [eg, hx, star_add, star_one] at g1
      linear_combination (norm := noncomm_ring) g1
    have := congrArg s this
    rw [map_add, map_add, t.scaleChain, map_zero] at this
    linear_combination (norm := noncomm_ring) this
  have d2 : (1 + entrywiseStarEnd (s x)).det = star (1 + s x).det := by
    rw [show 1 + entrywiseStarEnd (s x) = entrywiseStarEnd (1 + s x) by rw [map_add, map_one]]; exact ((starRingEnd Z).map_det _).symm
  have d1 : (1 + s x).det = 1 := by
    obtain ⟨z, m, h⟩ := det_one_add_smul2 hEntryMem (q ^ 4 * N)
    rw [smul_smul, mul_right_comm, ← pow_add, ← map_nsmul, hx] at h
    obtain ⟨-, -, j, hj⟩ := r.st _ m
    refine inj ((eq_of_trace_congruence r.exists_theta_specialSet r.pos (w := fun _ : Unit => 1) (k := fun _ => algebraMap Z R 1) (N := q ^ 4 * N) (t := -j) (fun _ =>
      ⟨one_pos, (r.lieCenter _ fun _ => (Algebra.commutes _ _).symm).1, (r.lieCenter _ fun _ => (Algebra.commutes _ _).symm).1, by
        simp only [← algebraMap_star_comm, ← map_mul, ← d2]
        rw [← sk.det, map_add, sk.one2, ← t.map_star2, ← det_mul, m1, det_one, star_one, one_mul]⟩) ?_ ?_ ()).symm)
    · simp only [h, univ_unique, sum_singleton, map_one, star_one, one_smul, one_mul, map_add, map_nsmul, hj, Int.cast_neg]
      push_cast; ring
    simpa only [univ_unique, sum_singleton, map_one, star_one, one_smul, one_mul, k.one] using hTraceLt _ (.inl (.inl rfl)) 2
  have hOneAddEq : 1 + s x + entrywiseStarEnd (s x) = 1 + (q ^ 3 * N) • q ^ 5 • (s u + entrywiseStarEnd (s u)) := by
    simp only [← hx, map_nsmul]; module
  have hSUpE : s x * up Z e = s x := by rw [← (t.sl (hBoxBound hFSpec) x).2, ← hx, smul_mul_assoc, hUKappaE]
  obtain ⟨h1, h2, h3, h4⟩ := f.pull (O := O) τ (fun z m => ⟨(isIntegral_algHom_iff (algebraMap Z R).toIntAlgHom inj).1 (r.st _ m).2.1,
    fun h => by_contra fun z0 => by
      obtain ⟨v, hWitness⟩ := (r.lieCenter _ fun _ => (Algebra.commutes z _).symm).2 m ((map_ne_zero_iff _ inj).2 z0)
      obtain ⟨z', hz⟩ := exists_preimage_of_fixed ↑v⁻¹ fun y => Commute.units_inv_right (hWitness ▸ (Algebra.commutes z y).symm)
      simpa [h] using congrArg τ (inj (by rw [map_mul, hz, ← hWitness, v.mul_inv, map_one]) : z * z' = 1)⟩)
    (y := (q ^ 2 * q' * N) • q ^ 5 • (s u + entrywiseStarEnd (s u))) rfl (by rw [hOneAddEq, smul_smul 3, pow_succ q 2]; congr 2; rw [hq]; ring)
    (fun i j => nsmul_mem (y2 i j) _) (hSFrobZero x x) (a1 x).1 (a2 x) d1 (by rw [d2, d1, star_one]) (by
      have hFrobM1 := congrArg entrywiseStarEnd m1
      simp only [map_mul, map_add, map_one] at hFrobM1
      rw [map_add, map_add, sk.one2, ← t.map_star2, show degree4 ψ (s x) = entrywiseStarEnd (s (star x)) by rw [t.map_star2, mapMatrix_adjoint, involutive]]
      linear_combination (norm := noncomm_ring) m1 + hFrobM1 + hSFrobZero (star x) x + hFrobSZero (star x) x) (by
      have := congrArg entrywiseStarEnd hSUpE
      rw [map_mul, mapMatrix_up] at this
      linear_combination (norm := noncomm_ring) -hSUpE - this) fun y p h => by
      have := sc (hBoxBound p) (hx ▸ (hCommU (hCommG y ⟨p, h⟩)).smul_right _ : Commute (κ y) x)
      exact ((Commute.one_right _).add_right this).add_right (by simpa only [mapMatrix_up] using this.map entrywiseStarEnd)
  have bG : entrywiseStarEnd (evalMatrix4 Ψ (1 + s x + entrywiseStarEnd (s x))) = evalMatrix4 Ψ (1 + s x + entrywiseStarEnd (s x)) := by
    rw [mapMatrix_eval, map_add, map_add, map_one, involutive, add_right_comm]
  obtain ⟨y, hEntriesMem, hPsiEq⟩ : ∃ y : M n Z, (∀ i j, y i j ∈ O) ∧ evalMatrix4 Ψ (1 + s x + entrywiseStarEnd (s x)) = 1 + (q ^ 2 * N) • y := by
    choose y hEntriesMem hPsiEq using fun i => (hcSpec6 i Z O (q ^ 3 * N) (fun j => (1 : M n Z) j.1 j.2) (fun j => (q ^ 5 • (s u + entrywiseStarEnd (s u))) j.1 j.2)
      fun j => ⟨O.matrix.one_mem j.1 j.2, y2 _ _⟩).2
    choose v hWitness using fun i => (((dvd_prod_of_mem c₂ (mem_univ i)).mul_left c₁).mul_left 3).trans coordWeight
    refine ⟨of fun i j => v (i, j) • y (i, j), fun i j => nsmul_mem (hEntriesMem _) _, ?_⟩
    rw [hOneAddEq]
    nth_rw 2 [← f.one2]
    ext i j
    refine nsmul_injective (c2 (i, j)) ((hPsiEq (i, j)).trans ?_)
    rw [Matrix.add_apply, smul_add, Matrix.smul_apply, of_apply, smul_smul, smul_smul, mul_right_comm (c₂ _), ← hWitness, ← mul_assoc, ← pow_succ']
    rfl
  generalize evalMatrix4 Ψ (1 + s x + entrywiseStarEnd (s x)) = G at h1 h2 h3 h4 bG hPsiEq
  have aG := h3 a hABProp
  have p1 : π 1 = 1 := by rw [← map_one (up Z), t.pu (one_mem _), k.one]
  have hStarEq : star (π G) = π (degree4 ψ G) := by rw [← t.hStarProjection aG, bG]
  refine ⟨π G, q ^ 2 • π y, ?_, by rw [hPsiEq, map_add, p1, map_nsmul, smul_smul, mul_comm], by
    rw [hStarEq, ← t.pm (sk.stabilizer_proj_eq_of_cond_indep (by rw [adjoint_up_comm, f.fx.as, map_neg]) aG), h2, p1], ?_, fun y p => ?_, fun j W h y p => ?_⟩
  · rw [← hc.expand_of_commute_centralizer (X := y) fun z p => nsmul_injective (mul_pos (pow_pos q0 2) hUSpec) (by
      simpa only [hPsiEq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, add_right_inj] using (h3 z (f.stabilizer_proj_eq_of_cond_indep z p).1).symm.eq)]
    refine hSumMemLambda _ 1 fun i => ?_
    simpa only [pow_one, trace, diag_apply, mul_apply, smul_sum, smul_mul_assoc] using!
      O.sum_mem (t := univ) fun j _ => O.sum_mem (t := univ) fun l _ => mul_mem (hUpMem (.inr i) j l) (hEntriesMem l j)
  · have : π (entrywiseStarEnd (s x) * up Z e) = 0 := by rw [← one_mul (π _), ← t.hOrderAux 1, ← t.pm (hCommUp 1), ← mul_assoc, hSFrobZero, zero_mul, map_zero]
    rw [← t.pu (hBoxBound hFSpec), ← t.pm aG, h1, add_mul, map_add, this, add_zero, t.pm ((Commute.one_right _).add_right (hCommUp x)), map_add, p1,
      t.hOrderAux, eg, hx]
  · rw [← t.pu (hBoxBound p), Commute, SemiconjBy, ← t.pm aG, ← t.pm (Commute.map (hBoxBound p) (up Z)), (h3 y p).eq]
  obtain ⟨z, v, hWitness, hZEq⟩ := h4 j y p
  have hFrobEq := congrArg entrywiseStarEnd hZEq
  simp only [map_mul, mapMatrix_adjoint, bG, mapMatrix_up, map_sum, smul6] at hFrobEq
  refine (W.smul_mem_iff (two_ne_zero (α := ℚ))).1 ?_
  rw [hStarEq, ← t.pu (hABExtra j y p), ← t.pm aG, ← t.pm (aG.mul_right (Commute.map (hABExtra j y p) (up Z))), two_smul, ← map_add,
    congrArg₂ (· + ·) hZEq hFrobEq, ← sum_add_distrib, map_sum]
  exact sum_mem fun i _ => by simpa only [← add_smul, map_smul, t.pu (hABExtra j _ (hWitness i)), ← algebraMap_star_comm, ← map_add,
    ← Algebra.smul_def] using h _ (fun _ => (Algebra.commutes (z i) _).symm) _ (hWitness i)

end PureShimura2.CommutantLifting
