/- Reading edition
Combines projective orbit closure, curve covers, and finite transition systems to derive
arbitrarily long bounded-height chains from sufficiently many periodic points failing
general position.
-/

import P.AdditionalResults.G.GaloisDescentForCurveParameters
set_option autoImplicit false

namespace SupplementaryConditions.C
open ArithmeticBackground MvPolynomial
noncomputable section
variable {K : Type} [Field K]

def comp {N e e' : ℕ} (f : HomogeneousSelfMap K N e) (g : HomogeneousSelfMap K N e') : HomogeneousSelfMap K N (e * e') :=
  ⟨fun i => aeval f.F (g.F i), fun i => (g.hom i).aeval _ f.hom, fun x h => f.hTrivialZero x (congrFun
    (g.hTrivialZero (fun i => aeval x (f.F i)) fun i => (comp_aeval_apply f.F (aeval x) _).symm.trans (h i)))⟩
theorem maps_to_proj_comp {N e e' : ℕ} {f : HomogeneousSelfMap K N e} {g : HomogeneousSelfMap K N e'} {X Y Z : Set (CoordSpace K N)} (h : f.MapsToProj X Y)
    (h' : g.MapsToProj Y Z) : (comp f g).MapsToProj X Z := fun x hx => by
  obtain ⟨a, a0, a1⟩ := h x hx
  obtain ⟨b, hBNeZero, hBSpec⟩ := h' _ a1
  refine ⟨b * a ^ e', mul_ne_zero hBNeZero (pow_ne_zero _ a0), ?_⟩
  convert hBSpec using 1
  exact _root_.funext fun i => (mul_assoc _ _ _).trans (congrArg (b * ·) ((congrArg (a ^ e' * ·)
    (comp_aeval_apply f.F (aeval x) (g.F i))).trans (aeval_smul_of_is_homogeneous (g.hom i) a (f.act2 x)).symm))

theorem exists_chains_of_finite_transitions [NumberField K] {σ : Type} [Finite σ] (s₀ : σ) {q n : ℕ} (Y : σ → Set (CoordSpace K 1)) (d : σ → ℕ)
    (hY : ∀ s, (Y s).Finite ∧ 0 ∉ Y s ∧ GeneralPosition2 n (Y s))
    (h : ∀ s, ∃ (s' : σ) (m : ℕ) (ψ : HomogeneousSelfMap K 1 m), 0 < m ∧ m ≤ q ∧ (m = 1 → d s < d s') ∧ ψ.MapsToProj (Y s) (Y s')) :
    ∃ H₀ : ℝ, ∀ T, ∃ C : ImportedChain K q n T, ∀ ν ≤ T, ActiveKeysBounded H₀ (C.Y ν) := by
  obtain ⟨B, hB⟩ := (Set.finite_range d).bddAbove
  have hStepExists : ∀ (r : ℕ) s, B < d s + r → ∃ (s' : σ) (m : ℕ) (ψ : HomogeneousSelfMap K 1 m), (2 ≤ m ∧ m ≤ q) ∧ ψ.MapsToProj (Y s) (Y s') := by
    intro r
    induction r with
    | zero => exact fun s e => absurd (hB ⟨s, rfl⟩) e.not_ge
    | succ r ih =>
      intro s e
      obtain ⟨s', m, ψ, a, b, c, p⟩ := h s
      rcases eq_or_ne m 1 with rfl | m1
      · obtain ⟨s'', m', ψ', a', p'⟩ := ih s' (by have := c rfl; omega)
        exact ⟨s'', _, comp ψ ψ', by omega, maps_to_proj_comp p p'⟩
      · exact ⟨s', m, ψ, by omega, p⟩
  choose hxPolar m ψ a p using fun s => hStepExists (B + 1) s (by omega)
  obtain ⟨H, hH⟩ := ((Set.finite_iUnion fun s => (hY s).1).image ht).bddAbove
  let s : ℕ → σ := fun ν => ν.rec s₀ fun _ => hxPolar
  exact ⟨H, fun T => ⟨⟨fun ν => m (s ν), fun ν => ψ (s ν), fun ν => Y (s ν), fun ν _ => a _, fun ν _ => p _,
    fun ν _ => (hY _).2.2⟩, fun ν _ x hx => ⟨fun e => (hY _).2.1 (e ▸ hx), hH ⟨x, Set.mem_iUnion.2 ⟨_, hx⟩, rfl⟩⟩⟩⟩

theorem generalPosition_of_card_lt [Infinite K] {n : ℕ} {Y : Set (CoordSpace K 1)} (V : Finset K) (hn : n < V.card) (h : ∀ c ∈ V, ![c, 1] ∈ Y) :
    GeneralPosition2 n Y := by
  rintro ⟨G, m, hStepAux5, g1, g2, hComp10⟩
  have ev : ∀ c : K, (aeval ![Polynomial.X, 1] G : Polynomial K).eval c = aeval ![c, 1] G := fun c => by
    rw [← Polynomial.coe_aeval_eq_eval, comp_aeval_apply]
    exact congrArg (aeval · G) (_root_.funext (Fin.forall_fin_two.2 (by simp)))
  have h1 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ V
    (fun c hc => (ev c).trans (by_contra (hComp10 _ (h c hc))))
    ((aeval_natDegree_le (n := 1) G (g1.totalDegree_le.trans g2) _ (Fin.forall_fin_two.2 (by simp))).trans_lt (by omega))
  refine mul_ne_zero hStepAux5 (X_ne_zero 1) (MvPolynomial.funext fun y => ?_)
  rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_right]
  intro n
  have h2 := ev ((y 1)⁻¹ * y 0)
  rw [h1, Polynomial.eval_zero, ← show (y 1)⁻¹ • y = ![(y 1)⁻¹ * y 0, 1] from
    _root_.funext (Fin.forall_fin_two.2 ⟨rfl, inv_mul_cancel₀ n⟩), aeval_smul_of_is_homogeneous g1] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ (inv_ne_zero n))

theorem irreducible_cover_of_extension {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (G : ArithmeticCompatibleForms k 2) : CoordDual G →
    ∃ (r : ℕ) (C : Fin r → CoordinateFamily k 2), ∑ i, (C i).e ≤ G.totalDegree ∧ G ∣ ∏ i, (C i).H := by
  induction G using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h => absurd rfl h.1
  | h₂ x hx => exact fun _ => ⟨0, Fin.elim0, Nat.zero_le _, hx.dvd⟩
  | h₃ a p ha hp ih =>
    intro h
    obtain ⟨r, C, h1, h2⟩ := ih (h.of_dvd3 (dvd_mul_left _ _))
    obtain ⟨P, h3⟩ := exists_associated_of_prime (h.of_dvd3 (dvd_mul_right _ _)) hp
    refine ⟨r + 1, Fin.cons P C, ?_, ?_⟩
    · rw [Fin.sum_univ_succ, totalDegree_mul_of_isDomain hp.ne_zero ha]
      exact add_le_add (totalDegree_le_of_dvd_of_isDomain h3.dvd hp.ne_zero) h1
    · rw [Fin.prod_univ_succ]
      exact mul_dvd_mul h3.symm.dvd h2

abbrev Place2 (K : Type) [Field K] : Type := Projectivization K (Fin 3 → K)
theorem eq_of_up_rep_proportional (p q : Place2 K) (c : PrimeFieldClosure K) (h : up p.rep = c • up q.rep) : p = q := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 q.rep_nonzero
  rw [← p.mk_rep, ← q.mk_rep, Projectivization.mk_eq_mk_iff']
  refine ⟨p.rep i / q.rep i, _root_.funext fun j => (algebraMap K (PrimeFieldClosure K)).injective ?_⟩
  have a : algebraMap K (PrimeFieldClosure K) (p.rep i) = c * algebraMap K _ (q.rep i) := congrFun h i
  rw [Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, a, mul_div_cancel_right₀ _ ((map_ne_zero _).2 hi)]
  exact (congrFun h j).symm
theorem eval_up_map_algebraMap (x : Fin 3 → K) (A : MvPolynomial (Fin 3) K) :
    eval (up x) (map (algebraMap K (PrimeFieldClosure K)) A) = algebraMap K _ (eval x A) := (MvPolynomial.map_eval _ x A).symm

section
variable {δ : ℕ} (f : ProjectiveEndomorphism K δ)
theorem arithmeticAction_ne_zero {x : Fin 3 → K} (h : x ≠ 0) : f.act2 x ≠ 0 := fun e => h (_root_.funext fun i => (map_eq_zero _).1 (congrFun
  (f.hTrivialZero (up x) fun j => by rw [aeval_def, ← eval_map, eval_up_map_algebraMap, show eval x (f.F j) = 0 from congrFun e j, map_zero]) i))
def orbitPoint (p : Place2 K) : Place2 K := .mk K _ (arithmeticAction_ne_zero f p.rep_nonzero)
theorem ultrafilterProd (p : Place2 K) (n : ℕ) : ∃ c : K, c ≠ 0 ∧ ((orbitPoint f)^[n] p).rep = c • f.act2^[n] p.rep := by
  induction n with
  | zero => exact ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  | succ n ih =>
    obtain ⟨c, c0, e⟩ := ih
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K _ (arithmeticAction_ne_zero f ((orbitPoint f)^[n] p).rep_nonzero)
    refine ⟨a * c ^ δ, mul_ne_zero a.ne_zero (pow_ne_zero _ c0), ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mul_smul]
    refine ha.symm.trans (congrArg (fun u : Fin 3 → K => (a : K) • u) ?_)
    rw [e]
    exact _root_.funext fun i => aeval_smul_of_is_homogeneous (f.hom i) c _
theorem exists_finite_invariant_superset (S : Finset (Place2 K)) (h : ∀ p ∈ S, f.IsPeriodic3 p.rep) : ∃ Z : Set (Place2 K), Z.Finite ∧ (∀ p ∈ S, p ∈ Z) ∧
    Set.MapsTo (orbitPoint f) Z Z ∧ Set.InjOn (orbitPoint f) Z ∧ ∀ p ∈ Z, f.FrameReduction p.rep := by
  have h1 : ∀ p ∈ S, ∃ n > 0, Function.IsPeriodicPt (orbitPoint f) n p := fun p hp => by
    obtain ⟨n, c, n0, e⟩ := h p hp
    obtain ⟨a, -, e'⟩ := ultrafilterProd f p n
    refine ⟨n, n0, ?_⟩
    change (orbitPoint f)^[n] p = p
    rw [← ((orbitPoint f)^[n] p).mk_rep]
    exact ((Projectivization.mk_eq_mk_iff' K _ _ _ p.rep_nonzero).2 ⟨a * c, by rw [e', e, mul_smul]⟩).trans p.mk_rep
  have h2 : (⋃ p ∈ S, Set.range fun n => (orbitPoint f)^[n] p) ⊆ Function.periodicPts (orbitPoint f) := by
    simp only [Set.iUnion_subset_iff, Set.range_subset_iff]
    exact fun p hp m => (h1 p hp).imp fun n e => ⟨e.1, e.2.apply_iterate m⟩
  refine ⟨⋃ p ∈ S, Set.range fun n => (orbitPoint f)^[n] p, S.finite_toSet.biUnion fun p hp => ?_,
    fun p hp => Set.mem_biUnion hp ⟨0, rfl⟩, fun q hq => ?_,
    (Function.bijOn_periodicPts (orbitPoint f)).injOn.mono h2, fun p hp => ?_⟩
  · obtain ⟨n, n0, e⟩ := h1 p hp
    exact ((Set.finite_lt_nat n).image fun m => (orbitPoint f)^[m] p).subset
      (Set.range_subset_iff.2 fun m => ⟨_, Nat.mod_lt m n0, e.iterate_mod_apply m⟩)
  · obtain ⟨p, hp, m, rfl⟩ := Set.mem_iUnion₂.1 hq
    exact Set.mem_biUnion hp ⟨m + 1, Function.iterate_succ_apply' _ _ _⟩
  · obtain ⟨n, n0, e⟩ := h2 hp
    obtain ⟨a, a0, e'⟩ := ultrafilterProd f p n
    rw [e.eq] at e'
    exact ⟨0, n, a⁻¹, n0, (eq_inv_smul_iff₀ a0).2 e'.symm⟩
def planeMapOverAlgebraicClosure (h : 0 < δ) : ArithmeticBackground.HomogeneousSelfMap (PrimeFieldClosure K) 2 :=
  ⟨fun i => map (algebraMap K _) (f.F i), δ, h, fun i => (f.hom i).map _, fun y e => f.hTrivialZero y fun i => by
    rw [aeval_def, ← eval_map]; exact e i⟩
theorem up_orbit_rep_eq_smul_base_change (h : 0 < δ) (p : Place2 K) : ∃ a : PrimeFieldClosure K, a ≠ 0 ∧ up (orbitPoint f p).rep = a • (planeMapOverAlgebraicClosure f h).map_mem2 (up p.rep) := by
  obtain ⟨a, a0, e⟩ := ultrafilterProd f p 1
  refine ⟨algebraMap K _ a, (map_ne_zero _).2 a0, _root_.funext fun i => ?_⟩
  exact (congrArg (algebraMap K (PrimeFieldClosure K)) (congrFun e i)).trans ((map_mul _ _ _).trans
    (congrArg (_ * ·) (eval_up_map_algebraMap p.rep (f.F i)).symm))
end

def FieldInequalityAt (P : CoordinateFamily (PrimeFieldClosure K) 2) (v : IndexSet (PrimeFieldClosure K) P.Φ) (p : Place2 K) : Prop := Invariant2 P v ∧ v.orthogonalCore P.y (up p.rep)
theorem FieldInequalityAt.eq {P : CoordinateFamily (PrimeFieldClosure K) 2} {v : IndexSet (PrimeFieldClosure K) P.Φ} {p q : Place2 K} (h : FieldInequalityAt P v p) (h' : FieldInequalityAt P v q) : p = q :=
  (h'.2.unique2 h.2).elim (eq_of_up_rep_proportional p q)

theorem chains_of_many_periodic_points : chainFromManyPoints := by
  intro δ hδ
  refine ⟨δ ^ 2, δ + 7, fun K _ _ f D n S hG hS hc => ?_⟩
  classical
  have δ0 : 0 < δ := by omega
  obtain ⟨Z, hTraceBounds, hTopGram, hRatioBound, hDerivFourth, hZAux⟩ := exists_finite_invariant_superset f S hS
  obtain ⟨G, m, hStepAux5, g1, g2, hComp10⟩ := not_not.1 hG
  obtain ⟨rootPoint, hPointSpec⟩ := CoordDual.of_homogeneous_ne_zero (g1.map (algebraMap K (PrimeFieldClosure K)))
    ((map_ne_zero_iff _ (map_injective _ (algebraMap K (PrimeFieldClosure K)).injective)).2 hStepAux5)
  have hGVanishZ : ∀ p ∈ Z, eval (up p.rep) (map (algebraMap K (PrimeFieldClosure K)) G) = 0 := fun p hp => by
    rw [eval_up_map_algebraMap, show eval p.rep G = 0 from by_contra (hComp10 _ ⟨p.rep_nonzero, hZAux p hp⟩), map_zero]
  obtain ⟨r, C, c1, c2⟩ := irreducible_cover_of_extension _ rootPoint
  generalize map (algebraMap K (PrimeFieldClosure K)) G = G at rootPoint hPointSpec hGVanishZ c1 c2
  have hELeD : ∀ i, (C i).e ≤ D := fun i =>
    (Finset.single_le_sum (f := fun i => (C i).e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (by omega)
  have hRLeD : r ≤ D := by
    have := Finset.card_nsmul_le_sum Finset.univ (fun i => (C i).e) 1 fun i _ => (C i).degree_pos4
    rw [Finset.card_fin, smul_eq_mul, mul_one] at this
    omega
  obtain ⟨N, n1, hNLarge, hCardLarge⟩ : ∃ N, δ * D * D ≤ N ∧ (2 * D + 3) * D * (n + 1) < N ∧ D * (N + (D ^ 2 + 1)) < S.card := by
    obtain ⟨w, hw⟩ : ∃ w, w = D + n + 1 := ⟨_, rfl⟩
    rw [← hw] at hc
    have a1 : D ≤ w := by omega
    have a2 : 0 < w ^ 3 := pow_pos (by omega) 3
    have a3 : D * D ≤ w ^ 3 := (Nat.mul_le_mul a1 a1).trans (sq w ▸ Nat.pow_le_pow_right (by omega) (by omega))
    have hLeCubeW : (2 * D + 3) * D * (n + 1) ≤ 3 * w * w * w :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) a1) (by omega)
    refine ⟨(δ + 4) * w ^ 3, by nlinarith, by nlinarith, lt_of_le_of_lt ?_ hc⟩
    calc _ ≤ w * ((δ + 7) * w ^ 3) := Nat.mul_le_mul a1 (by nlinarith)
      _ = (δ + 7) * w ^ 4 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨goodTag, hGoodIff⟩ : ∃ goodTag : (Σ i, IndexSet (PrimeFieldClosure K) (C i).Φ × Place2 K) → Prop, ∀ s, goodTag s ↔ s.2.2 ∈ Z ∧ FieldInequalityAt (C s.1) s.2.1 s.2.2 ∧
    ∃ t : Finset (Place2 K), N < t.card ∧ ∀ p ∈ t, p ∈ Z ∧ ∃ v, FieldInequalityAt (C s.1) v p := ⟨_, fun _ => Iff.rfl⟩
  have hGoodProp : ∀ s, goodTag s → sectionDefect (C s.1) := fun s h => by
    obtain ⟨-, -, t, a, b⟩ := (hGoodIff s).1 h
    exact exists_lifts_of_many_rational_points t (fun p => p.rep) (lt_of_le_of_lt ((Nat.mul_le_mul ((hELeD _).trans (Nat.le_mul_of_pos_left D δ0))
      (hELeD _)).trans n1) a) eq_of_up_rep_proportional fun p hp => (b p hp).2.imp fun _ e => e.2
  have co : ∀ s, ∃ x, goodTag s → FiniteCoords (C s.1) s.2.1 x ∧
      GeneralPosition2 n {y | ∃ c, y = ![c, 1] ∧ ∃ p ∈ Z, p ≠ s.2.2 ∧ ∃ v, FieldInequalityAt (C s.1) v p ∧ Val (C s.1) x v c} := fun s => by
    by_cases h : goodTag s
    swap
    · exact ⟨0, fun a => absurd a h⟩
    refine Exists.imp (fun _ a _ => a) ?_
    obtain ⟨-, h1, t, a, b⟩ := (hGoodIff s).1 h
    choose v hWitness using fun p : t.erase s.2.2 => (b p (Finset.mem_of_mem_erase p.2)).2
    have k1_2 : ∀ w ∈ Finset.univ.image v, ∃ p ∈ Z, p ≠ s.2.2 ∧ FieldInequalityAt (C s.1) w p := fun w hw => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hw
      exact ⟨p, (b p (Finset.mem_of_mem_erase p.2)).1, Finset.ne_of_mem_erase p.2, hWitness p⟩
    have hCardLt3 : (2 * (C s.1).e + 3) * (C s.1).e * (n + 1) < (Finset.univ.image v).card := by
      rw [Finset.card_image_of_injective (f := v) _ fun p q e => Subtype.ext ((hWitness p).eq (e ▸ hWitness q)), Finset.card_univ,
        Fintype.card_coe]
      have := Finset.pred_card_le_card_erase (s := t) (a := s.2.2)
      have := Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hELeD s.1)) 3) (hELeD s.1))
      omega
    generalize Finset.univ.image v = T at k1_2 hCardLt3
    have hNotMem52 : s.2.1 ∉ T := fun e => let ⟨_, _, a, b⟩ := k1_2 _ e; a (b.eq h1)
    obtain ⟨w, hw⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hCardLt3)
    obtain ⟨x₀, l1, routing_lower_bound⟩ := exists_prime_valuation_of_not_integral (C s.1) (ne_of_mem_of_not_mem hw hNotMem52)
    obtain ⟨x, hSpec68, hxSpec⟩ := exists_regular_of_order_bound h1.1 l1 routing_lower_bound T hNotMem52 (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hCardLt3)
      fun w hw => let ⟨_, _, _, b⟩ := k1_2 w hw; b.1
    obtain ⟨V, hVLarge, hVPoints⟩ := hSpec68.1.alg_closed_points_very_dense hxSpec T hNotMem52 hCardLt3
    have hVLift : ∀ c ∈ V, ∃ a, algebraMap K _ a = c ∧ ∃ p ∈ Z, p ≠ s.2.2 ∧ ∃ v, FieldInequalityAt (C s.1) v p ∧ Val (C s.1) x v a :=
      fun c hc => by
        obtain ⟨w, hw, e⟩ := hVPoints c hc
        obtain ⟨p, p1, p2, hPSpec⟩ := k1_2 w hw
        obtain ⟨a, rfl⟩ := hSpec68.val (hGoodProp s h) hPSpec.1 e
        exact ⟨a, rfl, p, p1, p2, w, hPSpec, e⟩
    choose! a a1 a2 using hVLift
    refine ⟨x, hSpec68, generalPosition_of_card_lt (V.image a) ?_ fun c hc => ?_⟩
    · rw [Finset.card_image_of_injOn (f := a) (s := V) fun c hc c' hc' e => by rw [← a1 c hc, e, a1 c' hc']]
      omega
    · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hc
      exact ⟨_, rfl, a2 c' hc'⟩
  choose x hx using co
  have hxPolar : ∀ s, goodTag s → ∃ (i : Fin r) (o : Over (planeMapOverAlgebraicClosure f δ0) (C s.1) (C i)),
      (∀ v p, FieldInequalityAt (C s.1) v p → FieldInequalityAt (C i) (upper_companion o.φ v) (orbitPoint f p)) ∧ goodTag ⟨i, upper_companion o.φ s.2.1, orbitPoint f s.2.2⟩ := fun s h => by
    obtain ⟨h0, h1, t, a, b⟩ := (hGoodIff s).1 h
    have hDescend := (planeMapOverAlgebraicClosure f δ0).pull_is_homogeneous rootPoint.2
    have k1_2 := (((C s.1).homogeneous_aeval_eq_zero_iff hDescend).1 (aeval_eq_zero_of_many_zeros (C s.1) hDescend t (fun p => up p.rep) (lt_of_le_of_lt
      ((Nat.mul_le_mul (Nat.mul_le_mul_left δ (hPointSpec.le.trans g2)) (hELeD _)).trans n1) a) eq_of_up_rep_proportional fun p hp => ⟨by
        obtain ⟨c, c0, e⟩ := up_orbit_rep_eq_smul_base_change f δ0 p
        have hCardLt3 : aeval (up (orbitPoint f p).rep) G = 0 := hGVanishZ _ (hRatioBound (b p hp).1)
        rw [e, aeval_smul_of_is_homogeneous rootPoint.2, mul_eq_zero_iff_left (pow_ne_zero _ c0)] at hCardLt3
        exact ((planeMapOverAlgebraicClosure f δ0).aeval_pull _ G).trans hCardLt3,
      (b p hp).2.imp fun _ e => e.2⟩)).trans (map_dvd (planeMapOverAlgebraicClosure f δ0).pull c2)
    rw [map_prod] at k1_2
    obtain ⟨i, -, hCardLt3⟩ := (C s.1).curveEq_prime.exists_mem_finset_dvd k1_2
    obtain ⟨o⟩ := nonempty_over_of_dvd_pull _ hCardLt3
    have hNotMem52 : ∀ v p, FieldInequalityAt (C s.1) v p → FieldInequalityAt (C i) (upper_companion o.φ v) (orbitPoint f p) := fun v p e => by
      obtain ⟨c, c0, e'⟩ := up_orbit_rep_eq_smul_base_change f δ0 p
      obtain ⟨hDegEq18, u, hDisc6⟩ := o.orthogonal_core_map e.2
      refine ⟨e.1.upper_companion (fun _ => ⟨_, rfl⟩) o (hGoodProp s h), ?_⟩
      rw [e']
      refine ⟨smul_ne_zero c0 hDegEq18, c • u, fun j => ?_⟩
      convert (hDisc6 j).smul c using 1
      rw [smul_sub, smul_mul_assoc, Pi.smul_apply, smul_eq_mul, map_mul, ← Algebra.smul_def]
    refine ⟨i, o, hNotMem52, (hGoodIff _).2 ⟨hRatioBound h0, hNotMem52 _ _ h1, t.image (orbitPoint f), ?_, fun q hq => ?_⟩⟩
    · rwa [Finset.card_image_of_injOn (hDerivFourth.mono fun p hp => (b p hp).1)]
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      exact ⟨hRatioBound (b p hp).1, (b p hp).2.elim fun v e => ⟨_, hNotMem52 v p e⟩⟩
  have ne : ∃ s, goodTag s := by
    have k1_2 : ∀ p : S, ∃ i, ∃ v : IndexSet (PrimeFieldClosure K) (C i).Φ, v.orthogonalCore (C i).y (up p.1.rep) := fun p => by
      have hCardLt3 := map_dvd (eval (up p.1.rep)) c2
      rw [hGVanishZ _ (hTopGram _ p.2), zero_dvd_iff, map_prod, Finset.prod_eq_zero_iff] at hCardLt3
      exact hCardLt3.imp fun i e => (C i).exists_place
        (fun e => p.1.rep_nonzero (_root_.funext fun j => (map_eq_zero _).1 (congrFun e j))) e.2
    choose c v hWitness using k1_2
    obtain ⟨i, hCardLt3⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card c (n := N + (D ^ 2 + 1)) (by
      rw [Fintype.card_fin, Fintype.card_coe]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hRLeD) hCardLarge)
    have hNotMem52 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (c · = i)) fun p => ∃ w, FieldInequalityAt (C i) w p.1
    have hDegEq18 := card_multi_place_points_le (C i) ((Finset.univ.filter (c · = i)).filter fun p => ¬ ∃ w, FieldInequalityAt (C i) w p.1)
      (fun p => up p.1.rep) (fun p q a e => Subtype.ext (eq_of_up_rep_proportional _ _ a e)) fun p hp => by
        obtain ⟨a, b⟩ := Finset.mem_filter.1 hp
        obtain rfl := (Finset.mem_filter.1 a).2
        by_contra e
        exact b ⟨v p, fixedByStabilizer_of_unique (hWitness p) fun w hw => by_contra fun n => e ⟨w, v p, n, hw, hWitness p⟩, hWitness p⟩
    have hDisc6 := Nat.pow_le_pow_left (hELeD i) 2
    obtain ⟨p, hp⟩ := Finset.card_pos.1
      (show 0 < ((Finset.univ.filter (c · = i)).filter fun p => ∃ w, FieldInequalityAt (C i) w p.1).card by omega)
    obtain ⟨w, hw⟩ := (Finset.mem_filter.1 hp).2
    refine ⟨⟨i, w, p⟩, (hGoodIff _).2 ⟨hTopGram _ p.2, hw, ((Finset.univ.filter (c · = i)).filter
      fun p => ∃ w, FieldInequalityAt (C i) w p.1).image Subtype.val, ?_, fun q hq => ?_⟩⟩
    · rw [Finset.card_image_of_injective _ Subtype.val_injective]
      omega
    · obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
      exact ⟨hTopGram _ q'.2, (Finset.mem_filter.1 hq').2⟩
  obtain ⟨μ, ⟨s₀, hs₀⟩, hμ⟩ := Int.exists_greatest_of_bdd (P := fun μ => ∃ s, goodTag s ∧ s.2.1.ord2 (x s) = μ)
    ⟨0, fun _ ⟨s, a, b⟩ => b ▸ (hx s a).1.1.neg.le⟩ (ne.elim fun s a => ⟨_, s, a, rfl⟩)
  have fin : ∀ i, (⋃ p ∈ Z, {v : IndexSet (PrimeFieldClosure K) (C i).Φ | v.orthogonalCore (C i).y (up p.rep)}).Finite :=
    fun i => hTraceBounds.biUnion fun p _ => finite_places_over_point _ _
  have : Finite {s // goodTag s ∧ s.2.1.ord2 (x s) = μ} := (Set.finite_iUnion fun i => ((fin i).prod hTraceBounds).image
    (Sigma.mk (β := fun i => IndexSet (PrimeFieldClosure K) (C i).Φ × Place2 K) i)).subset fun s h =>
      let ⟨a, b, _⟩ := (hGoodIff s).1 h.1
      Set.mem_iUnion.2 ⟨s.1, s.2, ⟨Set.mem_biUnion a b.2, a⟩, rfl⟩
  refine exists_chains_of_finite_transitions (σ := {s // goodTag s ∧ s.2.1.ord2 (x s) = μ}) ⟨s₀, hs₀⟩ _ (fun s => (C s.1.1).e)
    (fun s => ⟨?_, ?_, (hx s.1 s.2.1).2⟩) fun s => ?_
  · refine (((fin s.1.1).biUnion fun v _ => Set.Subsingleton.finite (s := {c | Val (C s.1.1) (x s.1) v c})
      fun c a c' b => (algebraMap K (PrimeFieldClosure K)).injective (residue_unique4 a b)).image fun c => ![c, 1]).subset ?_
    rintro _ ⟨c, rfl, p, a, -, v, b, e⟩
    exact ⟨c, Set.mem_biUnion (Set.mem_biUnion a b.2) e, rfl⟩
  · rintro ⟨c, e, -⟩
    exact zero_ne_one (congrFun e 1)
  obtain ⟨s, h, e⟩ := s
  obtain ⟨i, o, k1_2, hCardLt3⟩ := hxPolar s h
  have hNotMem52 := (hμ _ ⟨_, hCardLt3, rfl⟩).trans e.ge
  obtain ⟨l, ψ, hPsi, l1, routing_lower_bound, -, hSpec68⟩ := exists_local_lift_map (fun _ => ⟨_, rfl⟩) o (hGoodProp s h) (hGoodProp _ hCardLt3) (hx s h).1 (hx _ hCardLt3).1 hNotMem52
  refine ⟨⟨_, hCardLt3, (hNotMem52.antisymm (minimalPoleFunction_ord_le_and_relation o.φ (hx s h).1.1 (hx _ hCardLt3).1.1).1).trans e⟩, l, ψ, hPsi, l1.trans o.growthRate_le,
    fun a => ?_, ?_⟩
  · have hDegEq18 : growthRate o.φ * (C i).e = δ * (C s.1).e := o.growth_rate_mul_degree_eq_degree_mul_degree
    have hDisc6 := (C s.1).degree_pos4
    rw [routing_lower_bound a, one_mul] at hDegEq18
    change (C s.1).e < (C i).e
    nlinarith
  · rintro _ ⟨c, rfl, p, a, b, v, u, w⟩
    have hDegEq18 : orbitPoint f p ≠ orbitPoint f s.2.2 := fun e => b (hDerivFourth a ((hGoodIff s).1 h).1 e)
    obtain ⟨c', hDisc6⟩ := (upper_companion o.φ v).exists_const_order_sub_ge_one ((hx _ hCardLt3).1.1.reg _ fun e =>
      hDegEq18 ((k1_2 v p u).eq (e ▸ ((hGoodIff _).1 hCardLt3).2.1)))
    obtain ⟨c', rfl⟩ := (hx _ hCardLt3).1.val (hGoodProp _ hCardLt3) (k1_2 v p u).1 hDisc6
    obtain ⟨t, t0, t1⟩ := hSpec68 v c c' w hDisc6
    exact ⟨t, t0, c', t1, _, hRatioBound a, hDegEq18, _, k1_2 v p u, hDisc6⟩

end
end SupplementaryConditions.C
