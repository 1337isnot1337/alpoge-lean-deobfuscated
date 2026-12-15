/- Reading edition
Constructs invariant rational point configurations from sufficiently many projective
points with controlled orbit growth and passes to a homogeneous prime ideal through an
ultralimit.
-/

import P.AdditionalResults.P.PreperiodicOrbitsAndUltraproducts
import P.AdditionalResults.O.OrbitGrowthAndWeightedValuations
set_option autoImplicit false

namespace IntegralBasis.IntegralChangeOfBasis
open DerivationHeights.IntegralChangeOfBasis MvPolynomial
structure RationalOrbitConfiguration {k : Type} [Field k] {M : ℕ} (H : (Fin (M + 1) → k) → ℝ) (δ e n : ℕ) where
  g : Fin (M + 1) → MvPolynomial (Fin (M + 1)) k
  hom : ∀ j, (g j).IsHomogeneous δ
  S : Set (Fin (M + 1) → k)
  mem : ∀ x ∈ S, x ≠ 0 ∧ (∀ j, ∃ q : ℚ, x j = q) ∧ weightedCopies g x ∈ S
  nd : ∀ y, y ≠ 0 → weightedCopies g y = 0 → ∃ P : MvPolynomial (Fin (M + 1)) k, P.IsHomogeneous e ∧ (∀ x ∈ S, eval x P = 0) ∧ eval y P ≠ 0
  u : Fin (n + 1) → S
  scaleChain : ∀ a, Condition H (weightedCopies g) δ n (u a).1
  inj : ∀ a b (c : k), (u a).1 = c • (u b).1 → a = b
theorem exists_degree_bound3 {k : Type} [Field k] [Algebra ℚ k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] (N d : ℕ) : ∃ M, ∀ (δ n : ℕ) (K : Type) [Field K] [NumberField K] (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K),
    (∀ j, (F j).IsHomogeneous δ) → (∀ x : Fin (N + 1) → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0) → Module.finrank ℚ K = d →
    ∀ (H : (Fin (M + 1) → k) → ℝ) (H' : (Fin (N + 1) → K) → ℝ), (∀ x, 0 ≤ H' x) → (∀ (e : Fin d → K →ₐ[ℚ] k)
      (L : ((Fin d → Fin (N + 1)) → k) → Fin (M + 1) → k), (∀ t, ProjPolynomial 1 (L · t)) → ∃ C, ∀ x, H (L (toTensor2 fun s j => e s (x j))) ≤ (1 : ℕ) * H' x + C) →
    (n : ℕ∞) < {x : Projectivization K (Fin (N + 1) → K) | Condition H' (weightedCopies F) δ (1 * (n + 1)) x.rep}.encard → Nonempty (RationalOrbitConfiguration H δ (d + 1) n) := by
  obtain ⟨M, hM⟩ : ∃ M, Fintype.card (Fin d → Fin (N + 1) × Fin d) = M + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.2 ⟨fun s => (0, s)⟩).ne'
  refine ⟨M, fun δ n K _ _ F hF nd hd H H' H0 hH hn => ?_⟩
  obtain ⟨e, L, R, hL, hR, hSpec, hRightInv3⟩ := exists_tensor_rational_coords (k := k) K hd (Fintype.equivFinOfCardEq hM)
  have s₀ : Fin d := ⟨0, hd ▸ Module.finrank_pos⟩
  let p : Fin d → Fin (N + 1) → MvPolynomial (Fin (N + 1)) k := fun s j => map (e s : K →+* k) (F j)
  have hCopiesInj : ∀ s v, weightedCopies (p s) v = 0 → v = 0 := fun s v h => by
    let := (e s : K →+* k).toAlgebra
    have : IsScalarTower ℚ K k := .of_algebraMap_eq fun a => ((e s).commutes a).symm
    have := Algebra.IsAlgebraic.tower_top (K := ℚ) (A := k) K
    let j : k →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
    refine funext fun i => (map_eq_zero j).1 (congrFun (nd (fun i => j (v i)) fun i => ?_) i)
    rw [← comp_aeval_apply, map_eq_zero, aeval_def, ← eval_map]
    exact congrFun h i
  have hEvalCommute : ∀ s x j, eval (fun j => e s (x j)) (p s j) = e s (weightedCopies F x j) := fun s x j =>
    (map_eval (e s : K →+* k) x (F j)).symm
  have e0 : ∀ s (x : Fin (N + 1) → K), x ≠ 0 → (fun j => e s (x j)) ≠ 0 := fun s x h a => h (funext fun j => (map_eq_zero (e s)).1 (congrFun a j))
  choose G hG hG' using fun J : Fin d → Fin (N + 1) => exists_tensor_prod_eval (fun s => p s (J s)) fun s => (hF _).map _
  choose g hg hg' using fun t => ((hL t).comp (Φ := fun z J => G J z) hG).comp hR
  let T : (Fin (N + 1) → K) → (Fin d → Fin (N + 1)) → k := fun x => toTensor2 fun s j => e s (x j)
  have act : ∀ x, weightedCopies g (L (T x)) = L (T (weightedCopies F x)) := fun x => funext fun t => (hg' t _).trans (by
    simp only [hSpec, T, hG', hEvalCommute]; rfl)
  have hLSmul : ∀ (c : k) z, L (c • z) = c • L z := fun c z => funext fun t => ((hL t).smul c z).trans (by rw [pow_one]; rfl)
  have hLInj : Function.Injective L := Function.LeftInverse.injective hSpec
  have hLZero : L 0 = 0 := by simpa using hLSmul 0 0
  have sc : Function.Semiconj (fun x => L (T x)) (weightedCopies F) (weightedCopies g) := fun x => (act x).symm
  obtain ⟨t, ht, htCard⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hn)
  have htFinite : t.Finite := Set.finite_of_encard_eq_coe (k := n + 1) htCard
  have := htFinite.to_subtype
  have u : t ≃ Fin (n + 1) := Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, Set.ncard_def, htCard]; rfl)
  refine ⟨⟨g, fun j => by simpa using hg j, (fun x => L (T x)) '' {x | x ≠ 0}, ?_, fun y hYMem h => ?_,
    fun a => ⟨_, _, (u.symm a).1.rep_nonzero, rfl⟩, fun a => ?_, fun a b c h => ?_⟩⟩
  · rintro _ ⟨x, x0, rfl⟩
    refine ⟨fun a => toTensor_ne_zero (e0 · x x0) (hLInj (a.trans hLZero.symm)), hRightInv3 x, _, fun a => e0 s₀ x x0 (hCopiesInj s₀ _ (funext fun j => ?_)), sc x⟩
    exact (hEvalCommute _ _ _).trans (by rw [a]; exact map_zero _)
  · by_cases c : y = L (R y)
    · rcases pure_tensor_or_homogeneous_separator (z := R y) fun a => hYMem (by rw [c, a, hLZero]) with ⟨c, v, c0, v0, a⟩ | ⟨φ, a, b, c⟩
      · refine absurd (funext fun J => ?_) (toTensor_ne_zero (v := fun s => weightedCopies (p s) (v s)) fun s a => v0 s (hCopiesInj _ _ a))
        have : G J (R y) = 0 := congrFun (hLInj (((funext fun t => (hg' t y).symm).trans h).trans hLZero.symm)) J
        rw [a, (hG J).smul, hG'] at this
        exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ c0)
      · obtain ⟨P, a, a'⟩ := a.comp hR
        refine ⟨P, by simpa using a, ?_, by rwa [a']⟩
        rintro _ ⟨x, -, rfl⟩
        simp only [a', hSpec, T, b]
    · obtain ⟨t, c⟩ := Function.ne_iff.1 c
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hYMem
      obtain ⟨P, a, a'⟩ := (ProjPolynomial.prod_coords fun _ : Fin d => j).mul ((ProjPolynomial.co t).sub2 ((hL t).comp hR))
      refine ⟨P, a, ?_, by rw [a']; exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => hj) (sub_ne_zero.2 c)⟩
      rintro _ ⟨x, -, rfl⟩
      simp only [a', hSpec, sub_self, mul_zero]
  · obtain ⟨C, hC⟩ := hH e L hL
    exact Condition.map H0 (Z := fun x y => y = L (T x)) (C := C) (by rintro x _ rfl; exact act x) (by rintro x _ rfl; exact hC x) rfl
      (ht (u.symm a).2)
  · refine u.symm.injective (Subtype.ext ?_)
    replace h : T (u.symm a).1.rep = c • T (u.symm b).1.rep := hLInj (h.trans (hLSmul _ _).symm)
    generalize (u.symm a).1 = x, (u.symm b).1 = y at h
    have c0 : c ≠ 0 := by
      rintro rfl
      exact toTensor_ne_zero (e0 · _ x.rep_nonzero) (h.trans (zero_smul _ _))
    obtain ⟨i, hi⟩ := Function.ne_iff.1 y.rep_nonzero
    replace hi : y.rep i ≠ 0 := hi
    rw [← x.mk_rep, ← y.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨x.rep i / y.rep i, funext fun j => ?_⟩
    have a1 : T x.rep _ * _ = T x.rep _ * _ := tensor_update_mul_coord (fun s j => e s (x.rep j)) (fun _ => i) s₀ j
    have a2 : T y.rep _ * _ = T y.rep _ * _ := tensor_update_mul_coord (fun s j => e s (y.rep j)) (fun _ => i) s₀ j
    have a3 : T y.rep (fun _ => i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => (map_ne_zero (e s)).2 hi
    rw [h, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at a1
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hi]
    refine (e s₀).injective (mul_left_cancel₀ (mul_ne_zero c0 a3) ?_)
    simp only [map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    linear_combination e s₀ (y.rep i) * a1 - c * e s₀ (x.rep i) * a2

open Filter
variable {k Q I ι : Type} [Field k] [Field Q] (σ : FieldUltrapower k Q I)
def CoordinateFamily (H : (ι → k) → ℝ) (δ : ℕ) (f : I → ι → MvPolynomial ι k) (J : Ideal (MvPolynomial ι Q)) (x : ι → Q) : Prop := x ≠ 0 ∧ (∀ P ∈ J, eval x P = 0) ∧
  (∀ j, ∀ᶠ i in σ.U, ∃ q : ℚ, σ.rep (x j) i = q) ∧ ∀ l, ∀ᶠ i in σ.U, Condition H (weightedCopies (f i)) δ l fun j => σ.rep (x j) i
theorem exists_dynamical_model [IsAlgClosed Q] [Algebra ℚ k] {M δ e : ℕ} (two : 2 ≤ δ) (n : I → ℕ) (hn : Tendsto n σ.U atTop)
    {H : (Fin (M + 1) → k) → ℝ} (H0 : ∀ x, 0 ≤ H x) (A : ∀ i, RationalOrbitConfiguration H δ e (n i)) :
    ∃ (δ κ : ℕ) (f : I → Fin (M + 1) → MvPolynomial (Fin (M + 1)) k) (F : Fin (M + 1) → MvPolynomial (Fin (M + 1)) Q)
      (J : Ideal (MvPolynomial (Fin (M + 1)) Q)), 2 ≤ δ ∧ (∀ i j, (f i j).IsHomogeneous δ) ∧
      (∀ j α, ∀ᶠ i in σ.U, σ.rep ((F j).coeff α) i = (f i j).coeff α) ∧ J.IsPrime ∧ (∀ P ∈ J, ∀ m, homogeneousComponent m P ∈ J) ∧
      (∀ P ∈ J, bind₁ F P ∈ J) ∧ (∀ x, (∀ P ∈ J, eval x P = 0) → weightedCopies F x = 0 → x = 0) ∧ 0 < κ ∧
      Algebra.trdeg Q (MvPolynomial (Fin (M + 1)) Q ⧸ J) = (κ + 1 : ℕ) ∧ (∀ x, CoordinateFamily σ H δ f J x → CoordinateFamily σ H δ f J (weightedCopies F x)) ∧
      ∀ (G : MvPolynomial (Fin (M + 1)) Q) e, G.IsHomogeneous e → G ∉ J → ∃ x, CoordinateFamily σ H δ f J x ∧ eval x G ≠ 0 := by
  let r : (Fin (M + 1) → Q) → I → Fin (M + 1) → k := fun x i j => σ.rep (x j) i
  have lm : ∀ {e : ℕ} (f : I → Fin (M + 1) → MvPolynomial (Fin (M + 1)) k), (∀ i j, (f i j).IsHomogeneous e) → ∃ F : Fin (M + 1) → MvPolynomial (Fin (M + 1)) Q,
      (∀ j, (F j).IsHomogeneous e) ∧ (∀ j α, ∀ᶠ i in σ.U, σ.rep ((F j).coeff α) i = (f i j).coeff α) ∧
      ∀ x, ∀ᶠ i in σ.U, r (weightedCopies F x) i = weightedCopies (f i) (r x i) := fun f hf => by
    choose F a b c using fun j => σ.exists_homogeneous_ultralimit (fun i => f i j) fun i => hf i j
    exact ⟨F, a, b, fun x => (eventually_all.2 fun j => c j x).mono fun i h => funext h⟩
  obtain ⟨F, hF, -, ev⟩ := lm (fun i => (A i).g) fun i => (A i).hom
  let S : Set (Fin (M + 1) → Q) := {x | ∀ l, ∀ᶠ i in σ.U, r x i ∈ (A i).S ∧ Condition H (weightedCopies (A i).g) δ l (r x i)}
  have S1 : ∀ {x}, x ∈ S → ∀ᶠ i in σ.U, r x i ∈ (A i).S := fun h => (h 0).mono fun _ a => a.1
  have st : ∀ x ∈ S, weightedCopies F x ∈ S := fun x hx l => ((hx (δ * (l + 1))).and (ev x)).mono fun i a => by
    rw [a.2]
    exact ⟨((A i).mem _ a.1.1).2.2, a.1.2.next H0 two⟩
  have s0 : ∀ x ∈ S, x ≠ 0 := by
    rintro x hx rfl
    obtain ⟨i, a, b⟩ := ((S1 hx).and σ.rep_zero_eventually).exists
    exact ((A i).mem _ a).1 (funext fun _ => b)
  have nd : ∀ x, (∀ P ∈ transfer_coefficient_sum_vanishing S, eval x P = 0) → weightedCopies F x = 0 → x = 0 := fun x hx h => by_contra fun x0 => by
    have : ∀ i, ∃ P : MvPolynomial (Fin (M + 1)) k, P.IsHomogeneous e ∧ (∀ y ∈ (A i).S, eval y P = 0) ∧
        (r x i ≠ 0 ∧ weightedCopies (A i).g (r x i) = 0 → eval (r x i) P ≠ 0) := fun i => by
      by_cases c : r x i ≠ 0 ∧ weightedCopies (A i).g (r x i) = 0
      · exact ((A i).nd _ c.1 c.2).imp fun P h => ⟨h.1, h.2.1, fun _ => h.2.2⟩
      · exact ⟨0, isHomogeneous_zero _ _ _, fun _ _ => map_zero _, fun a => absurd a c⟩
    choose p p1 p2 dyadic_theta_dependence_of_components using this
    obtain ⟨P, hP, -, hDegEq17⟩ := σ.exists_homogeneous_ultralimit p p1
    have z := hx P (mem_cone_ideal_of_homogeneous hP fun y hy => by
      obtain ⟨i, a, b, c⟩ := (Eventually.and (S1 hy) ((hDegEq17 y).and (σ.eventually_rep_eq_zero_iff (eval y P)))).exists
      exact c.1 (b.trans (p2 i _ a)))
    obtain ⟨i, a, b, c, d⟩ := ((σ.rep_ne_zero_eventually x0).and ((ev x).and ((hDegEq17 x).and σ.rep_zero_eventually))).exists
    rw [h] at b
    rw [z] at c
    exact dyadic_theta_dependence_of_components i ⟨a, b.symm.trans (funext fun _ => d)⟩ (c.symm.trans d)
  have inf : ¬ ProjectivelyFinite S := by
    rintro ⟨T, t, hT⟩
    let v : ℕ → ∀ i, Fin (n i + 1) := fun a i => ⟨min a (n i), by omega⟩
    obtain ⟨ξ, hξ⟩ : ∃ ξ : ℕ → Fin (M + 1) → Q, ∀ a, ∀ᶠ i in σ.U, r (ξ a) i = ((A i).u (v a i)).1 :=
      ⟨fun a j => σ.π fun i => ((A i).u (v a i)).1 j, fun a =>
        (eventually_all.2 fun j => σ.eventually_rep_eq_of_eq_proj (f := fun i => ((A i).u (v a i)).1 j) rfl).mono fun i h => funext h⟩
    have mem : ∀ a, ξ a ∈ S := fun a l => ((hξ a).and (hn.eventually_ge_atTop l)).mono fun i h => by
      rw [h.1]
      exact ⟨((A i).u (v a i)).2, ((A i).scaleChain _).mono H0 h.2⟩
    choose y hy c hc using fun a => hT _ (mem a)
    obtain ⟨a, b, l, q⟩ := t.exists_lt_map_eq_of_forall_mem hy
    have c0 : c b ≠ 0 := fun z => s0 _ (mem b) (by rw [hc b, z, zero_smul])
    have w : ∀ j, ξ a j = c a / c b * ξ b j := fun j => by
      rw [hc a, hc b, q, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ c0]
    obtain ⟨i, h1, h2, h3, h4⟩ := ((hξ a).and ((hξ b).and ((eventually_all.2 fun j => σ.rep_mul_eventually (c a / c b) (ξ b j)).and
      (hn.eventually_ge_atTop b)))).exists
    have : min a (n i) = min b (n i) := congrArg Fin.val ((A i).inj (v a i) (v b i) (σ.rep (c a / c b) i) (by
      rw [← h1, ← h2]
      exact funext fun j => (congrArg (σ.rep · i) (w j)).trans (h3 j)))
    omega
  obtain ⟨m, m0, S', sub, pr, st', inf'⟩ := interp hF (by omega) st s0 nd inf
  obtain ⟨κ, hKappaLe, hKappaSpec⟩ := dim (fun x h => s0 x (sub h)) inf'
  choose f hf hEq6 using fun i => exists_homogeneous_iterate (A i).hom m
  obtain ⟨F', hF', co, hFIterate⟩ := lm f hf
  have it : ∀ m x, ∀ᶠ i in σ.U, r ((weightedCopies F)^[m] x) i = (weightedCopies (A i).g)^[m] (r x i) := fun m => by
    induction m with
    | zero => exact fun x => .of_forall fun _ => rfl
    | succ m ih => exact fun x => ((ih (weightedCopies F x)).and (ev x)).mono fun i a => by rw [Function.iterate_succ_apply, Function.iterate_succ_apply, a.1, a.2]
  have hEventEq : ∀ x y, (∀ᶠ i in σ.U, r x i = r y i) → x = y := fun x y h => funext fun j => σ.eq_iff_eventually_rep_eq.2 (h.mono fun i a => congrFun a j)
  have hFIterEq : weightedCopies F' = (weightedCopies F)^[m] := by
    refine funext fun x => hEventEq _ _ ?_
    filter_upwards [hFIterate x, it m x] with i a b
    rw [hEq6 i] at a
    exact a.trans b.symm
  have hNilIter : ∀ m x, (∀ P ∈ transfer_coefficient_sum_vanishing S, eval x P = 0) → (weightedCopies F)^[m] x = 0 → x = 0 := fun m => by
    induction m with
    | zero => exact fun _ _ h => h
    | succ m ih => exact fun x a h => nd x a (ih _ (fun P b => (eval_bind4 F x P).symm.trans (a _ (bind_mem_cone_ideal_of_mapsTo hF st P b))) h)
  rw [← hFIterEq] at st'
  have mp := bind_mem_cone_ideal_of_mapsTo hF' st'
  have hNilF : ∀ x, (∀ P ∈ transfer_coefficient_sum_vanishing S', eval x P = 0) → weightedCopies F' x = 0 → x = 0 := fun x a h =>
    hNilIter m x (fun P b => a P (vanishing_antitone sub b)) (hFIterEq ▸ h)
  refine ⟨δ ^ m, κ, f, F', transfer_coefficient_sum_vanishing S', two.trans (Nat.le_self_pow m0.ne' δ), hf, co, pr, homogeneous_component_mem_cone_ideal3 S', mp, hNilF, hKappaLe, hKappaSpec, ?_, ?_⟩
  · rintro x ⟨x0, on, hRightInv3, pre⟩
    refine ⟨fun a => x0 (hNilF x on a), fun P b => (eval_bind4 F' x P).symm.trans (on _ (mp P b)), fun j => ?_,
      fun l => ((pre (δ ^ m * (l + 1))).and (hFIterate x)).mono fun i a => ?_⟩
    · choose p p1 p2 using fun i => exists_rational_homogeneous_approx (hf i j)
      obtain ⟨P, hP, -, hDegEq17⟩ := σ.exists_homogeneous_ultralimit p p1
      have z := on _ (mem_cone_ideal_of_homogeneous ((hF' j).sub hP) fun y hy => by
        rw [map_sub, sub_eq_zero]
        refine σ.eq_iff_eventually_rep_eq.2 ((Eventually.and (S1 (sub hy)) (Eventually.and (S1 (sub (st' y hy))) ((hFIterate y).and (hDegEq17 y)))).mono fun i ⟨a, b, c, d⟩ => ?_)
        rw [c] at b
        exact (congrFun c j).trans (((p2 i _ ((A i).mem _ a).2.1).2 (((A i).mem _ b).2.1 j)).trans d.symm))
      rw [map_sub, sub_eq_zero] at z
      show ∀ᶠ i in σ.U, ∃ q : ℚ, σ.rep (eval x (F' j)) i = q
      rw [z]
      exact ((eventually_all.2 hRightInv3).and (hDegEq17 x)).mono fun i a => a.2 ▸ (p2 i _ a.1).1
    · show Condition H (weightedCopies (f i)) (δ ^ m) l (r (weightedCopies F' x) i)
      rw [a.2]
      exact a.1.next H0 (two.trans (Nat.le_self_pow m0.ne' δ))
  · refine fun G e h g => by_contra fun c => g (mem_cone_ideal_of_homogeneous h fun x hx => by_contra fun a => c ⟨x, ⟨s0 x (sub hx), fun P b => eval_eq_zero_of_mem_cone_ideal b hx,
      fun j => (S1 (sub hx)).mono fun i a => ((A i).mem _ a).2.1 j, fun l => (sub hx l).mono fun i a => ?_⟩, a⟩)
    show Condition H (weightedCopies (f i)) (δ ^ m) l (r x i)
    rw [hEq6 i]
    exact a.2.ultrafilterProd m

end IntegralBasis.IntegralChangeOfBasis
