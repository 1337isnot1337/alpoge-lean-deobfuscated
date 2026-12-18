/- Reading edition
Combines curve factorization, vanishing bounds, and finite forward orbit closure to
construct curve families carrying many invariant places associated with preperiodic
points.
-/

import P.AdditionalResults.P.PlaceReductionForCurveCovers
import P.AdditionalResults.P.PreperiodicCurveChainReductions
set_option autoImplicit false

namespace SupplementaryConditions.C
open ArithmeticBackground MvPolynomial TwoEmbeddingInterpolation
noncomputable section

theorem iterate_smul_of_homogeneous {R V : Type} [Field R] [MulAction R V] {F : V → V} {d : ℕ} (h : ∀ (c : R) x, F (c • x) = c ^ d • F x)
    (n : ℕ) (c : R) (x : V) : F^[n] (c • x) = c ^ d ^ n • F^[n] x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h, pow_succ, pow_mul]

section
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {P P' : CoordinateFamily k 2}
theorem exists_distinct_prime_curve_cover (G : ArithmeticCompatibleForms k 2) : CoordDual G → ∃ (r : ℕ) (C : Fin r → CoordinateFamily k 2), ∑ i, (C i).e ≤ G.totalDegree ∧
    (∀ i, (C i).H ∣ G) ∧ (∀ Q, Prime Q → Q ∣ G → ∃ i, Q ∣ (C i).H) ∧ ∀ i j, (C i).H ∣ (C j).H → i = j := by
  induction G using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h => absurd rfl h.1
  | h₂ x hx => exact fun _ => ⟨0, Fin.elim0, Nat.zero_le _, (·.elim0),
      fun Q a b => absurd (isUnit_of_dvd_unit b hx) a.not_isUnit, (·.elim0)⟩
  | h₃ a p ha hp ih =>
    intro h
    obtain ⟨r, C, h1, h2, h3, h4⟩ := ih (h.of_dvd3 (dvd_mul_left _ _))
    rw [totalDegree_mul_of_isDomain hp.ne_zero ha]
    by_cases e : p ∣ a
    · exact ⟨r, C, by omega, fun i => (h2 i).mul_left p,
        fun Q s t => h3 Q s ((s.dvd_or_dvd t).elim (·.trans e) id), h4⟩
    obtain ⟨P, h5⟩ := exists_associated_of_prime (h.of_dvd3 (dvd_mul_right _ _)) hp
    have n : ∀ i, ¬ P.H ∣ (C i).H := fun i s => e ((h5.symm.dvd.trans s).trans (h2 i))
    refine ⟨r + 1, Fin.cons P C, ?_, Fin.cases (h5.dvd.mul_right a) fun i => (h2 i).mul_left p, fun Q s t =>
      (s.dvd_or_dvd t).elim (fun u => ⟨0, u.trans h5.symm.dvd⟩) fun u => (h3 Q s u).elim fun i v => ⟨i.succ, v⟩,
      Fin.cases (Fin.cases (fun _ => rfl) fun j s => absurd s (n j)) fun i => Fin.cases
        (fun s => absurd (((C i).curveEq_prime.associated_of_dvd P.curveEq_prime s).symm.dvd) (n i))
        fun j s => congrArg _ (h4 i j s)⟩
    rw [Fin.sum_univ_succ]
    exact add_le_add (totalDegree_le_of_dvd_of_isDomain h5.dvd hp.ne_zero) h1
theorem aeval_eq_zero_of_many_places {A : ArithmeticCompatibleForms k 2} {r : ℕ} (hA : A.IsHomogeneous r) (S : Finset (IndexSet k P.Φ)) (h : r * P.e < S.card)
    (hS : ∀ v ∈ S, ∃ x, v.orthogonalCore P.y x ∧ eval x A = 0) : aeval P.y A = 0 := by_contra fun n => h.not_ge (by
  have := card_vanishing_places_le hA n S fun v hWitness => (hS v hWitness).elim fun x s => (s.1.vanishes_iff_zero_or_le_order hA).2 s.2
  rw [← P.evalExpand] at this
  exact_mod_cast this)
theorem exists_curve_aeval_ne_zero {ι : Type} (t : Finset ι) (C : ι → CoordinateFamily k 2) (h : ∀ i ∈ t, ∀ j ∈ t, (C i).H ∣ (C j).H → i = j)
    {G : ArithmeticCompatibleForms k 2} (hG : CoordDual G) (lt : G.totalDegree < t.card) : ∃ i ∈ t, aeval (C i).y G ≠ 0 := by
  by_contra n
  have h1 := totalDegree_le_of_dvd_of_isDomain (Finset.prod_dvd_of_isRelPrime (t := t) (s := fun i => (C i).H)
    (fun i a j b e => (C i).curveEq_prime.irreducible.isRelPrime_iff_not_dvd.2 fun s => e (h i a j b s))
    fun i a => ((C i).homogeneous_aeval_eq_zero_iff hG.2).1 (by_contra fun s => n ⟨i, a, s⟩)) hG.1
  rw [(IsHomogeneous.prod t _ (fun i => (C i).e) fun i _ => (C i).curveEq_isForm.2).totalDegree
    (Finset.prod_ne_zero_iff.2 fun i _ => (C i).curveEq_isForm.1)] at h1
  have h2 := Finset.card_nsmul_le_sum t (fun i => (C i).e) 1 fun i _ => (C i).degree_pos4
  rw [smul_eq_mul] at h2
  omega
theorem residue_zero_iff_exists_nsmul {g : ArithmeticBackground.HomogeneousSelfMap k 2} (o : Over g P' P) (n' : ¬ NoSimplePole P') (n : ¬ NoSimplePole P) {U : Finset (IndexSet k P.Φ)} (hU : U.card = 3)
    {G : ArithmeticCompatibleForms k 2} {r : ℕ} (hG : G.IsHomogeneous r) (h0 : aeval P'.y G ≠ 0)
    (h : ∀ v, upper_companion o.φ v ∈ U → v.VanishesToOrder P'.y G 1) : growthRate o.φ ≤ r * P'.e := by
  classical
  have h1 := sum_ramification_le_canonical o.φ (U.biUnion (stableLead o.φ))
  have h2 := card_vanishing_places_le hG h0 (U.biUnion (stableLead o.φ)) fun v hWitness => h v (by simpa using hWitness)
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, Finset.sum_biUnion fun a _ b _ e => Finset.disjoint_left.2 fun v s t =>
    e ((mem_jetLead.1 s).symm.trans (mem_jetLead.1 t)), ratIndicator_eq_two_of_not n, ratIndicator_eq_two_of_not n'] at h1
  simp only [sum_step_index_eq_sum_range, Finset.sum_const, hU, smul_eq_mul, nsmul_one] at h1
  rw [← P'.evalExpand, ← Nat.cast_mul] at h2
  omega
theorem no_simple_pole_of_over {g : ArithmeticBackground.HomogeneousSelfMap k 2} (o : Over g P' P) (n : NoSimplePole P) : NoSimplePole P' := fun O a r e => by
  obtain ⟨z, hz⟩ := exists_minimal_pole_element P (upper_companion o.φ O)
  have := (minimalPoleFunction_ord_le_and_relation o.φ ⟨r, by omega, fun _ _ _ => by omega⟩ hz).1
  have := hz.neg
  exact n _ z hz.reg (by omega)
variable (g : ArithmeticBackground.HomogeneousSelfMap k 2) (b : ℕ)
def ExponentVector (x : Fin 3 → k) : Prop := ∃ G : ArithmeticCompatibleForms k 2, CoordDual G ∧ G.totalDegree ≤ b ∧
  ∀ y, y ≠ 0 → (∃ (m n : ℕ) (c : k), g.map_mem2^[m] y = c • g.map_mem2^[n] x) → eval y G = 0
def ratioSet (P : CoordinateFamily k 2) : Set (IndexSet k P.Φ) := {v | ∃ x, v.orthogonalCore P.y x ∧ ExponentVector g b x}
variable {g b}
omit [IsAlgClosed k] [CharZero k] in
theorem exceptional_orbit_smul_iterate_iff {a : k} (a0 : a ≠ 0) (r : ℕ) (x : Fin 3 → k) : ExponentVector g b (a • g.map_mem2^[r] x) ↔ ExponentVector g b x := by
  refine exists_congr fun G => and_congr_right' (and_congr_right' (forall₂_congr fun y _ => imp_congr_left
    ⟨fun ⟨m, n, c, e⟩ => ⟨m, n + r, _, by rw [e, iterate_smul_of_homogeneous g.eval_smul2, smul_smul, Function.iterate_add_apply]⟩,
      fun ⟨m, n, c, e⟩ => ⟨r + m, n, c ^ g.d ^ r * (a ^ g.d ^ n)⁻¹, ?_⟩⟩))
  rw [Function.iterate_add_apply, e, iterate_smul_of_homogeneous g.eval_smul2, iterate_smul_of_homogeneous g.eval_smul2, mul_smul,
    inv_smul_smul₀ (pow_ne_zero _ a0), ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm r]
theorem mem_exceptional_places_iff_below {g' : ArithmeticBackground.HomogeneousSelfMap k 2} {r : ℕ} (h : ∀ x : Fin 3 → k, g'.map_mem2 x = g.map_mem2^[r] x) (o : Over g' P' P)
    (v : IndexSet k P'.Φ) : v ∈ ratioSet g b P' ↔ upper_companion o.φ v ∈ ratioSet g b P := by
  refine ⟨fun ⟨x, s, t⟩ => ⟨_, o.orthogonal_core_map s, by rw [h, ← one_smul k (_^[r] x)]; exact (exceptional_orbit_smul_iterate_iff one_ne_zero r x).2 t⟩,
    fun ⟨x', s, t⟩ => ?_⟩
  obtain ⟨x, hx⟩ := v.exists_lift_of_ne_zero P'.coords_ne_zero2
  obtain ⟨c, rfl⟩ := (o.orthogonal_core_map hx).unique2 s
  exact ⟨x, hx, (exceptional_orbit_smul_iterate_iff (left_ne_zero_of_smul s.1) r x).1 (h x ▸ t)⟩
end

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} (f : ProjectiveEndomorphism K δ) (δ0 : 0 < δ)
omit [NumberField K] in
theorem frameReduction_smul {a : K} (a0 : a ≠ 0) {p : Fin 3 → K} (h : f.FrameReduction p) : f.FrameReduction (a • p) := by
  obtain ⟨m, n, c, lt, e⟩ := h
  have s := iterate_smul_of_homogeneous (F := f.act2) fun (c : K) x => _root_.funext fun i => aeval_smul_of_is_homogeneous (f.hom i) c x
  exact ⟨m, n, c * a ^ δ ^ n * (a ^ δ ^ m)⁻¹, lt, by
    rw [s, s, e, mul_smul, inv_smul_smul₀ (pow_ne_zero _ a0), smul_smul, mul_comm]⟩
omit [NumberField K] in
theorem exists_finite_preperiodic_closure (S : Finset (Place2 K)) (h : ∀ p ∈ S, f.FrameReduction p.rep) : ∃ Z : Set (Place2 K), Z.Finite ∧ (∀ p ∈ S, p ∈ Z) ∧
    Set.MapsTo (orbitPoint f) Z Z ∧ ∀ p ∈ Z, f.FrameReduction p.rep := by
  have h1 : (⋃ p ∈ S, Set.range fun n => (orbitPoint f)^[n] p).Finite := S.finite_toSet.biUnion fun p hp => by
    obtain ⟨m, n, c, lt, e⟩ := h p hp
    obtain ⟨a, a0, e1⟩ := ultrafilterProd f p m
    obtain ⟨a', -, e2⟩ := ultrafilterProd f p n
    have hIterEq : (orbitPoint f)^[n] p = (orbitPoint f)^[m] p := by
      rw [← ((orbitPoint f)^[n] p).mk_rep, ← ((orbitPoint f)^[m] p).mk_rep, Projectivization.mk_eq_mk_iff']
      exact ⟨a' * c * a⁻¹, by rw [e1, e2, e, mul_smul, inv_smul_smul₀ a0, mul_smul]⟩
    refine ((Set.finite_lt_nat n).image fun j => (orbitPoint f)^[j] p).subset (Set.range_subset_iff.2 fun j => ?_)
    induction j using Nat.strong_induction_on with
    | h j ih =>
      rcases lt_or_ge j n with s | s
      · exact ⟨j, s, rfl⟩
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' s
        rw [Function.iterate_add_apply, hIterEq, ← Function.iterate_add_apply]
        exact ih _ (by omega)
  have h2 : Set.MapsTo (orbitPoint f) (⋃ p ∈ S, Set.range fun n => (orbitPoint f)^[n] p) (⋃ p ∈ S, Set.range fun n => (orbitPoint f)^[n] p) := by
    intro q hq
    obtain ⟨p, hp, m, rfl⟩ := Set.mem_iUnion₂.1 hq
    exact Set.mem_biUnion hp ⟨m + 1, Function.iterate_succ_apply' _ _ _⟩
  refine ⟨_, h1, fun p hp => Set.mem_biUnion hp ⟨0, rfl⟩, h2, fun p hp => ?_⟩
  obtain ⟨m, n, lt, e⟩ := h1.exists_lt_map_eq_of_forall_mem fun n => h2.iterate n hp
  obtain ⟨a, -, e1⟩ := ultrafilterProd f p m
  obtain ⟨a', a0, e2⟩ := ultrafilterProd f p n
  exact ⟨m, n, a'⁻¹ * a, lt, by rw [mul_smul, ← e1, e, e2, inv_smul_smul₀ a0]⟩

structure StructuralData (D : ℕ) where
  r : ℕ
  C : Fin r → CoordinateFamily (PrimeFieldClosure K) 2
  X : ∀ i, Finset (IndexSet (PrimeFieldClosure K) (C i).Φ)
  le : ∀ i, (C i).e ≤ D
  ne : ∀ i j, (C i).H ∣ (C j).H → i = j
  pre : ∀ i, ∀ v ∈ X i, Invariant2 (C i) v ∧ ∃ p, f.FrameReduction p ∧ v.orthogonalCore (C i).y (up p)
  coefficientDescent_holds : ∀ i, δ * D * D < (X i).card → sectionDefect (C i)
  hxPolar : Fin r → Fin r
  largeOver : ∀ i, δ * D * D < (X i).card → ∃ o : Over (planeMapOverAlgebraicClosure f δ0) (C i) (C (hxPolar i)), ∀ v ∈ X i, upper_companion o.φ v ∈ X (hxPolar i)

theorem exists_graded_family_large {D M : ℕ} (S : Finset (Place2 K)) (hG : ¬ GeneralPosition2 D {x : CoordSpace K 2 | x ≠ 0 ∧ f.FrameReduction x})
    (hS : ∀ p ∈ S, f.FrameReduction p.rep) (hc : D * (M + (D ^ 2 + 1)) < S.card) : ∃ F : StructuralData f δ0 D, ∃ i, M < (F.X i).card := by
  classical
  obtain ⟨Z, hZFin, hZPreper, hZClosed, hZAux⟩ := exists_finite_preperiodic_closure f S hS
  obtain ⟨G, m, hGNe, g1, g2, hGRel⟩ := not_not.1 hG
  obtain ⟨rootPoint, hPointSpec⟩ := CoordDual.of_homogeneous_ne_zero (g1.map (algebraMap K (PrimeFieldClosure K)))
    ((map_ne_zero_iff _ (map_injective _ (algebraMap K (PrimeFieldClosure K)).injective)).2 hGNe)
  have hAevalZero : ∀ p ∈ Z, aeval (up p.rep) (map (algebraMap K (PrimeFieldClosure K)) G) = 0 := fun p hp => (eval_up_map_algebraMap _ _).trans (by
    rw [show eval p.rep G = 0 from by_contra (hGRel _ ⟨p.rep_nonzero, hZAux p hp⟩), map_zero])
  obtain ⟨r, C, c1, -, c2, hC2⟩ := exists_distinct_prime_curve_cover _ rootPoint
  generalize map (algebraMap K (PrimeFieldClosure K)) G = G at rootPoint hPointSpec hAevalZero c1 c2
  have hFactor : ∀ {L : Type} [Field L] [Algebra (PrimeFieldClosure K) L] (y : Fin 3 → L), aeval y G = 0 → ∃ i, aeval y (C i).H = 0 :=
    fun y e => by
      obtain ⟨Q, a, b, c⟩ := exists_prime_factor_vanishing y G rootPoint.1 e
      exact (c2 Q a b).imp fun i ⟨R, s⟩ => by rw [s, map_mul, c, zero_mul]
  have hELeD : ∀ i, (C i).e ≤ D := fun i =>
    (Finset.single_le_sum (f := fun i => (C i).e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (by omega)
  have hRLeD : r ≤ D := by
    have := Finset.card_nsmul_le_sum Finset.univ (fun i => (C i).e) 1 fun i _ => (C i).degree_pos4
    rw [Finset.card_fin, smul_eq_mul, mul_one] at this
    omega
  obtain ⟨X, hX⟩ : ∃ X : ∀ i, Finset (IndexSet (PrimeFieldClosure K) (C i).Φ), ∀ i v, v ∈ X i ↔ ∃ p ∈ Z, FieldInequalityAt (C i) v p :=
    ⟨fun i => ((hZFin.biUnion fun p _ => finite_places_over_point (C i) (up p.rep)).subset (t := {v | ∃ p ∈ Z, FieldInequalityAt (C i) v p})
      fun v ⟨p, a, b⟩ => Set.mem_biUnion a b.2).toFinset, fun i v => Set.Finite.mem_toFinset _⟩
  have coefficientDescent_holds : ∀ i, δ * D * D < (X i).card → sectionDefect (C i) := fun i h σ => by
    obtain ⟨τ, a, b⟩ := hom (C i) ((algebraMap _ (C i).Φ).comp (σ : PrimeFieldClosure K →+* PrimeFieldClosure K)) (C i).y (by
      rw [← eval₂_map]
      refine aeval_eq_zero_of_many_places ((C i).curveEq_isForm.2.map _) (X i) (lt_of_le_of_lt (Nat.mul_le_mul
        ((hELeD i).trans (Nat.le_mul_of_pos_left D δ0)) (hELeD i)) h) fun v hWitness => ?_
      obtain ⟨p, -, -, hWitness⟩ := (hX i v).1 hWitness
      have h1 := (hWitness.vanishes_iff_zero_or_le_order (C i).curveEq_isForm.2).1 ((IndexSet.vanishes_iff_zero_or_le_order (C i).curveEq_isForm.2).2 (by
        rw [((C i).homogeneous_aeval_eq_zero_iff (C i).curveEq_isForm.2).2 dvd_rfl]; exact v.order_ge_zero_left _))
      have h2 := MvPolynomial.map_eval (σ : PrimeFieldClosure K →+* PrimeFieldClosure K) (up p.rep) (C i).H
      rw [h1, map_zero, show (σ : PrimeFieldClosure K →+* PrimeFieldClosure K) ∘ up p.rep = up p.rep from _root_.funext fun i => σ.commutes _] at h2
      exact ⟨_, hWitness, h2.symm⟩) fun c x => not_defined_over_base (C i) c fun j => σ (x j)
    exact ⟨τ, a, fun j => by rw [b, (C i).one, inv_one, one_mul]⟩
  have hxPolar : ∀ i, ∃ j, δ * D * D < (X i).card → ∃ o : Over (planeMapOverAlgebraicClosure f δ0) (C i) (C j), ∀ v ∈ X i, upper_companion o.φ v ∈ X j := by
    intro i
    by_cases h : δ * D * D < (X i).card
    swap
    · exact ⟨i, fun a => absurd a h⟩
    obtain ⟨j, hCardLt3⟩ := hFactor _ (((planeMapOverAlgebraicClosure f δ0).aeval_pull _ G).symm.trans (aeval_eq_zero_of_many_places ((planeMapOverAlgebraicClosure f δ0).pull_is_homogeneous rootPoint.2) (X i)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left δ (hPointSpec.le.trans g2)) (hELeD i)) h) fun v hWitness => by
        obtain ⟨p, a, -, hWitness⟩ := (hX i v).1 hWitness
        obtain ⟨c, c0, e⟩ := up_orbit_rep_eq_smul_base_change f δ0 p
        have hCardLt3 := hAevalZero _ (hZClosed a)
        rw [e, aeval_smul_of_is_homogeneous rootPoint.2, mul_eq_zero_iff_left (pow_ne_zero _ c0)] at hCardLt3
        exact ⟨_, hWitness, ((planeMapOverAlgebraicClosure f δ0).aeval_pull _ G).trans hCardLt3⟩))
    obtain ⟨o⟩ := nonempty_over_of_dvd_pull _ (((C i).homogeneous_aeval_eq_zero_iff ((planeMapOverAlgebraicClosure f δ0).pull_is_homogeneous (C j).curveEq_isForm.2)).1
      (((planeMapOverAlgebraicClosure f δ0).aeval_pull _ _).trans hCardLt3))
    refine ⟨j, fun _ => ⟨o, fun v hWitness => ?_⟩⟩
    obtain ⟨p, a, b, s⟩ := (hX i v).1 hWitness
    obtain ⟨c, c0, e⟩ := up_orbit_rep_eq_smul_base_change f δ0 p
    exact (hX j _).2 ⟨_, hZClosed a, b.upper_companion (fun _ => ⟨_, rfl⟩) o (coefficientDescent_holds i h), e ▸ reducesTo_smul (o.orthogonal_core_map s) c0⟩
  choose hxPolar largeOver using hxPolar
  refine ⟨⟨r, C, X, hELeD, hC2, fun i v hWitness => let ⟨p, a, b⟩ := (hX i v).1 hWitness; ⟨b.1, _, hZAux p a, b.2⟩, coefficientDescent_holds, hxPolar, largeOver⟩, ?_⟩
  choose c v hWitness using fun p : S => (hFactor _ (hAevalZero _ (hZPreper _ p.2))).imp fun i e => (C i).exists_place
    (fun e => p.1.rep_nonzero (_root_.funext fun j => (map_eq_zero _).1 (congrFun e j))) e
  obtain ⟨i, hCardLt3⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card c (n := M + (D ^ 2 + 1)) (by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hRLeD) hc)
  have hCardSplit := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (c · = i)) fun p => ∃ w, FieldInequalityAt (C i) w p.1
  have hCardBound := card_multi_place_points_le (C i) ((Finset.univ.filter (c · = i)).filter fun p => ¬ ∃ w, FieldInequalityAt (C i) w p.1)
    (fun p => up p.1.rep) (fun p q a e => Subtype.ext (eq_of_up_rep_proportional _ _ a e)) fun p hp => by
      obtain ⟨a, b⟩ := Finset.mem_filter.1 hp
      obtain rfl := (Finset.mem_filter.1 a).2
      by_contra e
      exact b ⟨v p, fixedByStabilizer_of_unique (hWitness p) fun w hw => by_contra fun n => e ⟨w, v p, n, hw, hWitness p⟩, hWitness p⟩
  have hPowLe := Nat.pow_le_pow_left (hELeD i) 2
  have hCardLe := Finset.card_le_card_of_forall_subsingleton (fun (p : S) w => FieldInequalityAt (C i) w p.1)
    (s := (Finset.univ.filter (c · = i)).filter fun p => ∃ w, FieldInequalityAt (C i) w p.1) (t := X i)
    (fun p hp => (Finset.mem_filter.1 hp).2.imp fun w s => ⟨(hX i w).2 ⟨_, hZPreper _ p.2, s⟩, s⟩)
    fun w _ p a q b => Subtype.ext (a.2.eq b.2)
  exact ⟨i, show M < (X i).card by omega⟩

theorem exists_fixed_param_general_position {P : CoordinateFamily (PrimeFieldClosure K) 2} (d : sectionDefect P) {S : Finset (IndexSet (PrimeFieldClosure K) P.Φ)} (hS : ∀ v ∈ S, Invariant2 P v) {O} (hO : O ∈ S)
    {D n : ℕ} (le : P.e ≤ D) (h : (2 * D + 3) * D * (n + 1) + 1 < S.card) :
    ∃ x, FiniteCoords P O x ∧ GeneralPosition2 n (paired_common_condition_proof x (S : Set (IndexSet (PrimeFieldClosure K) P.Φ))) := by
  classical
  have hCardLt3 : (2 * P.e + 3) * P.e * (n + 1) < (S.erase O).card := by
    have := Finset.pred_card_le_card_erase (s := S) (a := O)
    have := Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 le) 3) le)
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hCardLt3)
  obtain ⟨x₀, l1, hX0⟩ := exists_prime_valuation_of_not_integral P (Finset.ne_of_mem_erase hw)
  obtain ⟨x, hIndexCount, hRoutingCost⟩ := exists_regular_of_order_bound (hS O hO) l1 hX0 _ (Finset.notMem_erase _ _)
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hCardLt3) fun w hw => hS w (Finset.mem_of_mem_erase hw)
  obtain ⟨V, hVCard, hVProp⟩ := hIndexCount.1.alg_closed_points_very_dense hRoutingCost _ (Finset.notMem_erase _ _) hCardLt3
  have hLift : ∀ c ∈ V, ∃ a, algebraMap K _ a = c ∧ ![a, 1] ∈ paired_common_condition_proof x (S : Set (IndexSet (PrimeFieldClosure K) P.Φ)) := fun c hc => by
    obtain ⟨w, hw, e⟩ := hVProp c hc
    obtain ⟨a, rfl⟩ := hIndexCount.val d (hS w (Finset.mem_of_mem_erase hw)) e
    refine ⟨a, rfl, some a, ⟨w, Finset.mem_of_mem_erase hw, ?_⟩, rfl⟩
    convert reducesTo_of_consistent e
    exact _root_.funext (Fin.forall_fin_two.2 ⟨rfl, map_one _⟩)
  choose! a a1 a2 using hLift
  refine ⟨x, hIndexCount, generalPosition_of_card_lt (V.image a) ?_ fun c hc => ?_⟩
  · rw [Finset.card_image_of_injOn (f := a) (s := V) fun c hc c' hc' e => by rw [← a1 c hc, e, a1 c' hc']]
    omega
  · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hc
    exact a2 c' hc'

end
end SupplementaryConditions.C
