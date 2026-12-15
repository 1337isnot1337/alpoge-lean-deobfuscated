/- Reading edition
Studies elements homogeneous of degree j under scaling by nonzero complex numbers, builds
graded decompositions and homogeneous quotient subrings, and uses them to establish the
form characterization of chart and integral subrings.
-/

import Mathlib
import P.PureShimura.M.ModelCompatibilityAndReductionHypotheses
import P.PureShimura.S.SubringChartsAndValueCompatibility

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie
open PureShimura2.normProduct CompatibleTransport

section PolynomialRelations5
variable {R X : Type} [CommRing R] [MulAction ℂˣ X] (ev : X → R →+* ℂ)

def isHomogeneousOfDegree (j : ℕ) (f : R) : Prop := ∀ (s : ℂˣ) (x : X), ev (s • x) f = s.1 ^ j * ev x f

variable {ev}
theorem isHomogeneous_zero4 (j : ℕ) : isHomogeneousOfDegree ev j (0 : R) := fun s x => by simp
theorem isHomogeneous_add3 {j : ℕ} {f g : R} (hf : isHomogeneousOfDegree ev j f) (hg : isHomogeneousOfDegree ev j g) : isHomogeneousOfDegree ev j (f + g) :=
  fun s x => by rw [map_add, map_add, hf, hg]; ring
theorem isHomogeneous_neg {j : ℕ} {f : R} (hf : isHomogeneousOfDegree ev j f) : isHomogeneousOfDegree ev j (-f) :=
  fun s x => by rw [map_neg, map_neg, hf]; ring
theorem isHomogeneous_mul3 {j k : ℕ} {f g : R} (hf : isHomogeneousOfDegree ev j f) (hg : isHomogeneousOfDegree ev k g) : isHomogeneousOfDegree ev (j + k) (f * g) :=
  fun s x => by rw [map_mul, map_mul, hf, hg]; ring
theorem isHomogeneous_one4 : isHomogeneousOfDegree ev 0 (1 : R) := fun s x => by simp
theorem isHomogeneous_pow2 {j : ℕ} {f : R} (hf : isHomogeneousOfDegree ev j f) (n : ℕ) : isHomogeneousOfDegree ev (j * n) (f ^ n) :=
  fun s x => by rw [map_pow, map_pow, hf, mul_pow, ← pow_mul]

theorem polynomial_eq_zero_of_eval_ne_zero (P : Polynomial ℂ) (h : ∀ s : ℂ, s ≠ 0 → P.eval s = 0) : P = 0 :=
  P.eq_zero_of_infinite_isRoot ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun s hs => h s hs)

variable (hind : ∀ g : R, (∀ x, ev x g = 0) → g = 0)
include hind

theorem sum_degree_part_eq_zero {α : Type} (S : Finset α) (deg : α → ℕ) (u : α → R) (hu : ∀ t ∈ S, isHomogeneousOfDegree ev (deg t) (u t))
    (h0 : ∑ t ∈ S, u t = 0) (e : ℕ) : ∑ t ∈ S, (if deg t = e then u t else 0) = 0 := by
  classical
  apply hind; intro x
  have hP := polynomial_eq_zero_of_eval_ne_zero (∑ t ∈ S, Polynomial.C (ev x (u t)) * Polynomial.X ^ deg t) (fun s hs => by
    have h1 := congrArg (ev (Units.mk0 s hs • x)) h0
    rw [map_sum, map_zero] at h1
    rw [← h1, Polynomial.eval_finset_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hu t ht, Units.val_mk0]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring)
  have h2 := congrArg (fun P => Polynomial.coeff P e) hP
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h2
  rw [map_sum, ← h2]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : deg t = e
  · simp [h]
  · rw [if_neg h, if_neg (fun h' : e = deg t => h h'.symm), map_zero]

theorem homogeneous_components_vanish2 (a : ℕ →₀ R) (ha : ∀ d, isHomogeneousOfDegree ev d (a d)) {j : ℕ} (hf : isHomogeneousOfDegree ev j (a.sum fun _ v => v)) :
    ∀ e, e ≠ j → a e = 0 := by
  classical
  intro e he
  have h := sum_degree_part_eq_zero hind (Finset.insertNone a.support) (fun o => o.elim j id)
    (fun o => o.elim (-(a.sum fun _ v => v)) (fun d => a d)) ?_ ?_ e
  · rw [Finset.sum_insertNone] at h
    change (if j = e then -(a.sum fun _ v => v) else 0) + ∑ d ∈ a.support, (if d = e then a d else 0) = 0 at h
    rw [if_neg (Ne.symm he), zero_add, Finset.sum_ite_eq'] at h
    split_ifs at h with h'
    · exact h
    · exact Finsupp.notMem_support_iff.1 h'
  · intro t _
    cases t with
    | none => exact isHomogeneous_neg hf
    | some d => exact ha d
  · rw [Finset.sum_insertNone]; simp only [Option.elim_none, Option.elim_some, Finsupp.sum]; ring

theorem sum_eq_homogeneous_component (a : ℕ →₀ R) (ha : ∀ d, isHomogeneousOfDegree ev d (a d)) {j : ℕ} (hf : isHomogeneousOfDegree ev j (a.sum fun _ v => v)) :
    (a.sum fun _ v => v) = a j :=
  Finsupp.sum_eq_single j (fun d _ hd => homogeneous_components_vanish2 hind a ha hf d hd) (fun _ => rfl)

theorem homogeneous_of_mul_homogeneous2 [IsDomain R] (hgr : ∀ f : R, ∃ (N : ℕ) (g : ℕ → R), (∀ j, isHomogeneousOfDegree ev j (g j)) ∧ f = ∑ j ∈ Finset.range N, g j)
    {r g' : R} {j' E : ℕ} (hg : isHomogeneousOfDegree ev j' g') (hNonzero : g' ≠ 0) (hProd12 : isHomogeneousOfDegree ev (E + j') (r * g')) : isHomogeneousOfDegree ev E r := by
  classical
  obtain ⟨N, h, hh, rfl⟩ := hgr r
  have hk : ∀ k ∈ Finset.range N, k ≠ E → h k = 0 := by
    intro k hk hkBound
    have hs := sum_degree_part_eq_zero hind (Finset.insertNone (Finset.range N)) (fun o => o.elim (E + j') (fun k => k + j'))
      (fun o => o.elim (-((∑ k ∈ Finset.range N, h k) * g')) (fun k => h k * g')) ?_ ?_ (k + j')
    · rw [Finset.sum_insertNone] at hs
      simp only [Option.elim_none, Option.elim_some, add_left_inj] at hs
      simp only [Ne.symm hkBound, if_false, zero_add, Finset.sum_ite_eq', hk, if_true] at hs
      exact (mul_eq_zero.1 hs).resolve_right hNonzero
    · intro t _
      cases t with
      | none => exact isHomogeneous_neg hProd12
      | some k' => exact isHomogeneous_mul3 (hh k') hg
    · rw [Finset.sum_insertNone]; simp only [Option.elim_none, Option.elim_some]; rw [Finset.sum_mul]; ring
  have : ∑ k ∈ Finset.range N, h k = ∑ k ∈ Finset.range N, (if k = E then h k else 0) :=
    Finset.sum_congr rfl fun k hk' => by
      split_ifs with h1
      · rfl
      · exact hk k hk' h1
  rw [this, Finset.sum_ite_eq']
  split_ifs
  · exact hh E
  · exact isHomogeneous_zero4 E

end PolynomialRelations5

theorem exists_graded_decomposition {R : Type} [CommRing R] (G : ℕ → AddSubgroup R)
    (hmul : ∀ d e x y, x ∈ G d → y ∈ G e → x * y ∈ G (d + e)) (h1 : (1 : R) ∈ G 0) {s : Set R}
    (hs : ∀ x ∈ s, ∃ d, x ∈ G d) {x : R} (hx : x ∈ Subring.closure s) :
    ∃ a : ℕ →₀ R, (∀ d, a d ∈ G d) ∧ (a.sum fun _ v => v) = x := by
  classical
  induction hx using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨d, hd⟩ := hs x hx
    refine ⟨Finsupp.single d x, fun e => ?_, Finsupp.sum_single_index rfl⟩
    rw [Finsupp.single_apply]; split_ifs with h
    · exact h ▸ hd
    · exact zero_mem _
  | zero => exact ⟨0, fun _ => zero_mem _, Finsupp.sum_zero_index⟩
  | one =>
    refine ⟨Finsupp.single 0 1, fun e => ?_, Finsupp.sum_single_index rfl⟩
    rw [Finsupp.single_apply]; split_ifs with h
    · exact h ▸ h1
    · exact zero_mem _
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, fun d => add_mem (ha d) (hb d), Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)⟩
  | neg x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    refine ⟨-a, fun d => neg_mem (ha d), ?_⟩
    rw [Finsupp.sum_neg_index (fun _ => rfl)]; simp [Finsupp.sum]
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
    refine ⟨∑ d ∈ a.support, ∑ e ∈ b.support, Finsupp.single (d + e) (a d * b e), fun n => ?_, ?_⟩
    · rw [Finsupp.finsetSum_apply]; refine sum_mem fun d _ => ?_
      rw [Finsupp.finsetSum_apply]; refine sum_mem fun e _ => ?_
      rw [Finsupp.single_apply]; split_ifs with h
      · exact h ▸ hmul d e _ _ (ha d) (hb e)
      · exact zero_mem _
    · have key : ∀ (s : Finset ℕ) (g : ℕ → ℕ →₀ R), (∑ i ∈ s, g i).sum (fun _ v => v) = ∑ i ∈ s, (g i).sum (fun _ v => v) :=
        fun s g => (Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)).symm
      rw [key]
      refine (Finset.sum_congr rfl fun d _ => ?_).trans (Finset.sum_mul_sum _ _ _ _).symm
      rw [key]
      exact Finset.sum_congr rfl fun e _ => Finsupp.sum_single_index rfl

section AlgebraicDependence2
variable {R X Ω F : Type} [CommRing R] [IsDomain R] [MulAction ℂˣ X] {ev : X → R →+* ℂ} [Field Ω] [Algebra R Ω]
  [IsFractionRing R Ω] [Field F] {Φ : F →+* Ω} {A : Subring R} {scaledOrbitSet : Subring F} {z : R}

theorem monicPoly_eval2 {S B : Type} [CommRing S] [CommRing B] (φ : S →+* B) (n : ℕ) (c : ℕ → S) (x : B) :
    (Polynomial.X ^ n + ∑ k : Fin n, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)).eval₂ φ x =
      x ^ n + ∑ k ∈ Finset.range n, φ (c k) * x ^ k := by
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul,
    Polynomial.eval₂_C]
  rw [Fin.sum_univ_eq_sum_range (fun k => φ (c k) * x ^ k) n]

theorem monicPoly_monic {S : Type} [CommRing S] (n : ℕ) (c : ℕ → S) :
    (Polynomial.X ^ n + ∑ k : Fin n, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

theorem mem_iff_homogeneous_quotient (hind : ∀ g : R, (∀ x, ev x g = 0) → g = 0) (hΦ : Function.Injective Φ)
    (hz : algebraMap R Ω z ≠ 0)
    (h1f : ∀ a ∈ scaledOrbitSet, ∃ j, ∃ f ∈ A, isHomogeneousOfDegree ev j f ∧ Φ a * algebraMap R Ω z ^ j = algebraMap R Ω f)
    (hDecomp : ∀ f ∈ A, ∃ b : ℕ →₀ R, (∀ d, isHomogeneousOfDegree ev d (b d) ∧ ∃ w ∈ scaledOrbitSet, Φ w * algebraMap R Ω z ^ d = algebraMap R Ω (b d)) ∧
      (b.sum fun _ v => v) = f) (a : F) :
    a ∈ scaledOrbitSet ↔ ∃ j, ∃ f ∈ A, isHomogeneousOfDegree ev j f ∧ Φ a * algebraMap R Ω z ^ j = algebraMap R Ω f := by
  refine ⟨h1f a, fun ⟨j, f, hfA, hfd, hfe⟩ => ?_⟩
  obtain ⟨b, hb, rfl⟩ := hDecomp f hfA
  rw [sum_eq_homogeneous_component hind b (fun d => (hb d).1) hfd] at hfe
  obtain ⟨w, hw, hwe⟩ := (hb j).2
  have : Φ w = Φ a := mul_right_cancel₀ (pow_ne_zero j hz) (hwe.trans hfe.symm)
  exact hΦ this ▸ hw

theorem integral_homogeneous_representation [IsIntegrallyClosed R] (hind : ∀ g : R, (∀ x, ev x g = 0) → g = 0)
    (hgr : ∀ f : R, ∃ (N : ℕ) (g : ℕ → R), (∀ j, isHomogeneousOfDegree ev j (g j)) ∧ f = ∑ j ∈ Finset.range N, g j)
    (hz : algebraMap R Ω z ≠ 0) (hzMem13 : z ∈ A) (hWeight21 : isHomogeneousOfDegree ev 1 z)
    (hr : ∀ a, ∃ j f g, isHomogeneousOfDegree ev j f ∧ isHomogeneousOfDegree ev j g ∧ Φ a = algebraMap R Ω f / algebraMap R Ω g)
    (h1f : ∀ a ∈ scaledOrbitSet, ∃ j, ∃ f ∈ A, isHomogeneousOfDegree ev j f ∧ Φ a * algebraMap R Ω z ^ j = algebraMap R Ω f)
    {a : F} (ha : IsIntegral scaledOrbitSet a) :
    ∃ j f, IsIntegral A f ∧ isHomogeneousOfDegree ev j f ∧ Φ a * algebraMap R Ω z ^ j = algebraMap R Ω f := by
  classical
  obtain ⟨p, hp, hpa⟩ := ha
  set n := p.natDegree with hn
  choose e g hgA hgd hControl4 using fun k => h1f (p.coeff k).1 (p.coeff k).2
  set E := ∑ k ∈ Finset.range (n + 1), e k with hEEq
  have hE : ∀ k, k < n + 1 → e k ≤ E := fun k hk =>
    Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hk)
  set g' : ℕ → R := fun k => g k * z ^ (E * (n - k) - e k) with hg'
  have hgMemA : ∀ k, g' k ∈ A := fun k => mul_mem (hgA k) (pow_mem hzMem13 _)
  have hCoeffScaled : ∀ k, k < n → Φ (p.coeff k).1 * algebraMap R Ω z ^ (E * (n - k)) = algebraMap R Ω (g' k) := by
    intro k hk
    have h1 : e k ≤ E * (n - k) := (hE k (by omega)).trans (Nat.le_mul_of_pos_right E (by omega))
    rw [hg', map_mul, map_pow, ← hControl4 k, mul_assoc, ← pow_add, Nat.add_sub_cancel' h1]
  have hEvalZero55 : Φ (Polynomial.eval₂ (algebraMap scaledOrbitSet F) a p) = 0 := by rw [hpa, map_zero]
  rw [Polynomial.eval₂_eq_sum_range, map_sum, Finset.sum_range_succ, ← hn] at hEvalZero55
  have hCoe5 : ∀ x : scaledOrbitSet, algebraMap scaledOrbitSet F x = x.1 := fun _ => rfl
  simp only [hCoe5, map_mul, map_pow] at hEvalZero55
  set c := Φ a * algebraMap R Ω z ^ E with hc
  have hce : c ^ n + ∑ k ∈ Finset.range n, algebraMap R Ω (g' k) * c ^ k = 0 := by
    have h2 := congrArg (· * algebraMap R Ω z ^ (E * n)) hEvalZero55
    simp only [zero_mul, add_mul, Finset.sum_mul] at h2
    rw [← h2, add_comm (c ^ n)]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      rw [← hCoeffScaled k hk']
      have h3 : E * n = E * (n - k) + E * k := by rw [← mul_add, Nat.sub_add_cancel hk'.le]
      rw [h3, pow_add, hc, mul_pow, ← pow_mul]; ring
    · rw [hp.coeff_natDegree, hc, mul_pow, ← pow_mul, mul_comm E n]; simp
  set coeffInA : ℕ → A := fun k => ⟨g' k, hgMemA k⟩ with hAlgMem5
  have hqc : (Polynomial.X ^ n + ∑ k : Fin n, Polynomial.C (coeffInA k) * Polynomial.X ^ (k : ℕ)).eval₂
      ((algebraMap R Ω).comp (algebraMap A R)) c = 0 := by
    rw [monicPoly_eval2]; exact hce
  have hcR : IsIntegral R c := ⟨_, (monicPoly_monic n coeffInA).map (algebraMap A R), by rw [Polynomial.eval₂_map]; exact hqc⟩
  obtain ⟨r, hr'⟩ := (IsIntegrallyClosed.isIntegral_iff (R := R) (K := Ω)).1 hcR
  have hIntegral : IsIntegral A r := ⟨_, monicPoly_monic n coeffInA, by
    apply IsFractionRing.injective R Ω
    rw [map_zero, Polynomial.hom_eval₂, hr']; exact hqc⟩
  refine ⟨E, r, hIntegral, ?_, hr'.symm⟩
  obtain ⟨j', f', g'', hf', hgMem, hfg⟩ := hr a
  by_cases h0 : g'' = 0
  · have : r = 0 := by
      apply IsFractionRing.injective R Ω; rw [hr', map_zero, hc, hfg, h0]; simp
    rw [this]; exact isHomogeneous_zero4 E
  · apply homogeneous_of_mul_homogeneous2 hind hgr hgMem h0
    have hNonzero : algebraMap R Ω g'' ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R Ω)).2 h0
    have : r * g'' = f' * z ^ E := IsFractionRing.injective R Ω (by
      rw [map_mul, map_mul, hr', map_pow, hc, hfg]; field_simp)
    have hPowE : isHomogeneousOfDegree ev E (z ^ E) := by have := isHomogeneous_pow2 hWeight21 E; rwa [one_mul] at this
    rw [this, add_comm]; exact isHomogeneous_mul3 hf' hPowE

theorem isIntegral_of_homogeneous_representation (hind : ∀ g : R, (∀ x, ev x g = 0) → g = 0) (hΦ : Function.Injective Φ)
    (hz : algebraMap R Ω z ≠ 0)
    (hDecomp : ∀ f ∈ A, ∃ b : ℕ →₀ R, (∀ d, isHomogeneousOfDegree ev d (b d) ∧ ∃ w ∈ scaledOrbitSet, Φ w * algebraMap R Ω z ^ d = algebraMap R Ω (b d)) ∧
      (b.sum fun _ v => v) = f)
    {a : F} {j : ℕ} {f : R} (hfA : IsIntegral A f) (hfd : isHomogeneousOfDegree ev j f) (hfe : Φ a * algebraMap R Ω z ^ j = algebraMap R Ω f) :
    IsIntegral scaledOrbitSet a := by
  classical
  obtain ⟨p, hp, hpf⟩ := hfA
  set n := p.natDegree with hn
  choose b hb hbs using fun k => hDecomp (p.coeff k).1 (p.coeff k).2
  have hsplit := sum_degree_part_eq_zero hind ((Finset.range (n + 1)).sigma fun k => (b k).support) (fun t => t.2 + j * t.1)
    (fun t => b t.1 t.2 * f ^ t.1) (fun t _ => isHomogeneous_mul3 (hb t.1 t.2).1 (isHomogeneous_pow2 hfd t.1)) ?_ (j * n)
  · rw [Finset.sum_sigma] at hsplit
    have hH : ∑ k ∈ Finset.range (n + 1), b k (j * (n - k)) * f ^ k = 0 := by
      rw [← hsplit]; refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hjn : j * n = j * (n - k) + j * k := by rw [← mul_add, Nat.sub_add_cancel hk']
      rw [Finset.sum_eq_single (j * (n - k))]
      · rw [if_pos hjn.symm]
      · intro d _ hd; rw [if_neg]; intro h; exact hd (Nat.add_right_cancel (h.trans hjn))
      · intro hnot; rw [Finsupp.notMem_support_iff.1 hnot]; simp
    have h1 : ((b n).sum fun _ v => v) = 1 := by rw [hbs n, hn, hp.coeff_natDegree]; rfl
    have hn1 : b n 0 = 1 := (sum_eq_homogeneous_component hind (b n) (fun d => (hb n d).1) (h1 ▸ isHomogeneous_one4)).symm.trans h1
    choose w hw hwe using fun k => (hb k (j * (n - k))).2
    set wSub : ℕ → scaledOrbitSet := fun k => ⟨w k, hw k⟩ with hCardAux8
    refine ⟨_, monicPoly_monic n wSub, ?_⟩
    apply hΦ
    rw [map_zero, monicPoly_eval2]
    have hPowNeZero : algebraMap R Ω z ^ (j * n) ≠ 0 := pow_ne_zero _ hz
    apply mul_right_cancel₀ hPowNeZero
    have hCoe5 : ∀ x : scaledOrbitSet, algebraMap scaledOrbitSet F x = x.1 := fun _ => rfl
    simp only [zero_mul, hCoe5, hCardAux8, map_add, map_sum, map_mul, map_pow]
    rw [← map_zero (algebraMap R Ω), ← hH, Finset.sum_range_succ, map_add, map_sum, Nat.sub_self, mul_zero, hn1,
      one_mul, add_mul, Finset.sum_mul, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      rw [map_mul, map_pow, ← hwe k, ← hfe]
      have hjn : j * n = j * (n - k) + j * k := by rw [← mul_add, Nat.sub_add_cancel hk'.le]
      rw [hjn, pow_add, mul_pow, ← pow_mul]; ring
    · rw [map_pow, ← hfe, mul_pow, ← pow_mul]
  · rw [Finset.sum_sigma, Polynomial.eval₂_eq_sum_range] at *
    rw [← hpf]; refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only
    rw [← Finset.sum_mul]; congr 1; exact hbs k


def homogeneousQuotientSubring (ev : X → R →+* ℂ) (Φ : F →+* Ω) (A : Subring R) (z : R) (hzMem13 : z ∈ A) (hWeight21 : isHomogeneousOfDegree ev 1 z) : Subring F where
  carrier := {a | ∃ j, ∃ f ∈ A, isHomogeneousOfDegree ev j f ∧ Φ a * algebraMap R Ω z ^ j = algebraMap R Ω f}
  mul_mem' := by
    rintro a b ⟨j, f, hf, hd, he⟩ ⟨k, g, hg, hd', heq4⟩
    exact ⟨j + k, f * g, mul_mem hf hg, isHomogeneous_mul3 hd hd', by rw [map_mul, map_mul, pow_add, ← he, ← heq4]; ring⟩
  one_mem' := ⟨0, 1, one_mem _, isHomogeneous_one4, by simp⟩
  add_mem' := by
    rintro a b ⟨j, f, hf, hd, he⟩ ⟨k, g, hg, hd', heq4⟩
    have hPowK : isHomogeneousOfDegree ev k (z ^ k) := by have := isHomogeneous_pow2 hWeight21 k; rwa [one_mul] at this
    have hPowJ : isHomogeneousOfDegree ev j (z ^ j) := by have := isHomogeneous_pow2 hWeight21 j; rwa [one_mul] at this
    refine ⟨j + k, f * z ^ k + g * z ^ j, add_mem (mul_mem hf (pow_mem hzMem13 k)) (mul_mem hg (pow_mem hzMem13 j)),
      isHomogeneous_add3 (isHomogeneous_mul3 hd hPowK) ?_, ?_⟩
    · rw [add_comm j k]; exact isHomogeneous_mul3 hd' hPowJ
    · rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, ← he, ← heq4, pow_add]; ring
  zero_mem' := ⟨0, 0, zero_mem _, isHomogeneous_zero4 0, by simp⟩
  neg_mem' := by
    rintro a ⟨j, f, hf, hd, he⟩
    exact ⟨j, -f, neg_mem hf, isHomogeneous_neg hd, by rw [map_neg, map_neg, ← he]; ring⟩

def gradedPiece3 (ev : X → R →+* ℂ) (Φ : F →+* Ω) (scaledOrbitSet : Subring F) (z : R) (d : ℕ) : AddSubgroup R where
  carrier := {r | isHomogeneousOfDegree ev d r ∧ ∃ w ∈ scaledOrbitSet, Φ w * algebraMap R Ω z ^ d = algebraMap R Ω r}
  zero_mem' := ⟨isHomogeneous_zero4 d, 0, zero_mem _, by simp⟩
  add_mem' := by
    rintro r r' ⟨hd, w, hw, he⟩ ⟨hd', w', hw', heq4⟩
    exact ⟨isHomogeneous_add3 hd hd', w + w', add_mem hw hw', by rw [map_add, map_add, ← he, ← heq4]; ring⟩
  neg_mem' := by
    rintro r ⟨hd, w, hw, he⟩
    exact ⟨isHomogeneous_neg hd, -w, neg_mem hw, by rw [map_neg, map_neg, ← he]; ring⟩

theorem gradedPiece_mul_mem (d e : ℕ) (x y : R) (hx : x ∈ gradedPiece3 ev Φ scaledOrbitSet z d) (hy : y ∈ gradedPiece3 ev Φ scaledOrbitSet z e) :
    x * y ∈ gradedPiece3 ev Φ scaledOrbitSet z (d + e) := by
  obtain ⟨hd, w, hw, he⟩ := hx; obtain ⟨hd', w', hw', heq4⟩ := hy
  exact ⟨isHomogeneous_mul3 hd hd', w * w', mul_mem hw hw', by rw [map_mul, map_mul, pow_add, ← he, ← heq4]; ring⟩

theorem one_mem_gradedPiece : (1 : R) ∈ gradedPiece3 ev Φ scaledOrbitSet z 0 := ⟨isHomogeneous_one4, 1, one_mem _, by simp⟩

end AlgebraicDependence2

section ExistsJointDomainModels
variable {T : MatrixGroup.AuxiliaryBounds}

theorem isHomogeneous_iff_degree {j : ℕ} {f : T.R} : isHomogeneousOfDegree (fun x => (T.ev x).toRingHom) j f ↔ T.extendedDegree j f := Iff.rfl

theorem eq_zero_of_eval_zero (g : T.R) (hg : ∀ x, (T.ev x).toRingHom g = 0) : g = 0 := by
  by_contra hNonzero
  have h1 : LinearIndepOn MatrixGroup.AlgNumbers id ({g} : Set T.R) := (linearIndepOn_singleton_iff MatrixGroup.AlgNumbers).2 hNonzero
  exact (linearIndepOn_singleton_iff ℂ).1 (T.ind _ h1) (funext fun x => hg x)

theorem exists_homogeneous_decomposition2 (f : T.R) : ∃ (N : ℕ) (g : ℕ → T.R), (∀ j, isHomogeneousOfDegree (fun x => (T.ev x).toRingHom) j (g j)) ∧
    f = ∑ j ∈ Finset.range N, g j := T.inducedMap f

theorem algebraic_isHomogeneous_zero (c : MatrixGroup.AlgNumbers) : isHomogeneousOfDegree (fun x => (T.ev x).toRingHom) 0 (algebraMap MatrixGroup.AlgNumbers T.R c) := fun s x => by
  show T.ev (s • x) (algebraMap _ _ c) = s.1 ^ 0 * T.ev x (algebraMap _ _ c)
  rw [AlgHom.commutes, AlgHom.commutes, pow_zero, one_mul]

theorem mem_invariantIntegral_iff2 (m : T.termModel) (V : ValuationSubring ℂ) (A : Subgroup T.G) (f : T.R) :
    f ∈ m.B V A ↔ (∀ g ∈ A, T.ρ g f = f) ∧ IsIntegral (m.A V ⊤) f := by
  constructor
  · intro hf
    let S : Subring T.R :=
      { carrier := {f | (∀ g ∈ A, T.ρ g f = f) ∧ IsIntegral (m.A V ⊤) f}
        mul_mem' := fun ha hb => ⟨fun g hg => by rw [map_mul, ha.1 g hg, hb.1 g hg], ha.2.mul hb.2⟩
        one_mem' := ⟨fun g _ => map_one _, isIntegral_one⟩
        add_mem' := fun ha hb => ⟨fun g hg => by rw [map_add, ha.1 g hg, hb.1 g hg], ha.2.add hb.2⟩
        zero_mem' := ⟨fun g _ => map_zero _, isIntegral_zero⟩
        neg_mem' := fun ha => ⟨fun g hg => by rw [map_neg, ha.1 g hg], ha.2.neg⟩ }
    exact (Subring.closure_le (t := S)).2 (fun f hf => hf) hf
  · intro hf; exact Subring.subset_closure hf

theorem ext_algebraMap_action (g : T.G) (f : T.R) : T.ext (T.ρ g).toRingEquiv (T.ι f) = T.ι (T.ρ g f) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _

end ExistsJointDomainModels

theorem formCharacterization_holds : FormCharacterization := by
  intro D C s K T o m ε W ψ l H N hNParam V i hζ a
  classical
  set ev : T.X → T.R →+* ℂ := fun x => (T.ev x).toRingHom with hEvalZero55
  set Φ : W.F →+* T.Ω := T.φ.comp ψ.toRingHom with hPhiDef
  have hΦ : Function.Injective Φ := Φ.injective
  have hPhiEq : ∀ b, Φ b = T.φ (ψ b) := fun _ => rfl
  set z := m.z (ε.symm i) with hzDef
  have zeta_one_maps_to_coord : ∀ l', T.φ (ψ (W.ζ 1 l')) * T.ι T.ν = T.ι (m.z (ε.symm l')) := fun l' => by
    simpa using hNParam.algRoot 1 l'
  have hν : T.ι T.ν ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 T.hNeZeroUnit.1
  have hPhiZetaNeZero : T.φ (ψ (W.ζ 1 i)) ≠ 0 := (map_ne_zero_iff _ hΦ).2 hζ
  have hz : T.ι z ≠ 0 := by rw [hzDef, ← zeta_one_maps_to_coord i]; exact mul_ne_zero hPhiZetaNeZero hν
  have hfi : ∀ l', T.φ (ψ (W.f i l')) * T.ι z = T.ι (m.z (ε.symm l')) := fun l' => by
    rw [hzDef, ← zeta_one_maps_to_coord i, ← zeta_one_maps_to_coord l', CompatibleTransport.f, map_div₀, map_div₀]; field_simp
  have hc : ∀ c : MatrixGroup.AlgNumbers, T.φ (ψ (algebraMap MatrixGroup.AlgNumbers W.F c)) = T.ι (algebraMap MatrixGroup.AlgNumbers T.R c) := hNParam.cs
  have hzMem13 : z ∈ m.A V ⊤ := Subring.subset_closure (Or.inr ⟨_, rfl⟩)
  have hWeight21 : isHomogeneousOfDegree ev 1 z := m.hOneLeZ2 _
  have hAlgMem5 : ∀ c : MatrixGroup.AlgNumbers, (c : ℂ) ∈ V.toSubring → algebraMap MatrixGroup.AlgNumbers T.R c ∈ m.A V ⊤ := fun c hMem111 =>
    Subring.subset_closure (Or.inl ⟨c, ⟨hMem111, by simp⟩, rfl⟩)
  have h1f : ∀ b ∈ W.Z V.toSubring i, ∃ j, ∃ f ∈ m.A V ⊤, isHomogeneousOfDegree ev j f ∧ Φ b * algebraMap T.R T.Ω z ^ j =
      algebraMap T.R T.Ω f := fun b hb =>
    (chartSubring_le (S := homogeneousQuotientSubring ev Φ (m.A V ⊤) z hzMem13 hWeight21)
      (lift_le2 fun c hMem111 => ⟨0, algebraMap MatrixGroup.AlgNumbers T.R c, hAlgMem5 c hMem111, algebraic_isHomogeneous_zero c, by rw [pow_zero, mul_one]; exact hc c⟩)
      (fun l' => ⟨1, m.z (ε.symm l'), Subring.subset_closure (Or.inr ⟨_, rfl⟩), m.hOneLeZ2 _, by rw [pow_one]; exact hfi l'⟩)) hb
  have hgen : ∀ x ∈ (T.constantLift V ⊤ : Set T.R) ∪ Set.range m.z, ∃ d, x ∈ gradedPiece3 ev Φ (W.Z V.toSubring i) z d := by
    rintro x (⟨c, hMem111, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨0, algebraic_isHomogeneous_zero c, algebraMap MatrixGroup.AlgNumbers W.F c, le_sup_left (a := constantLift W.F V.toSubring) (algebraMap_mem5 hMem111.1),
        by rw [pow_zero, mul_one]; exact hc c⟩
    · refine ⟨1, m.hOneLeZ2 k, W.f i (ε k), ratio_mem_chartSubring _, ?_⟩
      rw [pow_one]; have := hfi (ε k); rwa [Equiv.symm_apply_apply] at this
  have hDecomp : ∀ f ∈ m.A V ⊤, ∃ b : ℕ →₀ T.R, (∀ d, isHomogeneousOfDegree ev d (b d) ∧ ∃ w ∈ W.Z V.toSubring i,
      Φ w * algebraMap T.R T.Ω z ^ d = algebraMap T.R T.Ω (b d)) ∧ (b.sum fun _ v => v) = f := fun f hf => by
    obtain ⟨b, hb, hbs⟩ := exists_graded_decomposition (gradedPiece3 ev Φ (W.Z V.toSubring i) z) gradedPiece_mul_mem one_mem_gradedPiece hgen hf
    exact ⟨b, hb, hbs⟩
  have c1 := mem_iff_homogeneous_quotient (A := m.A V ⊤) eq_zero_of_eval_zero hΦ hz h1f hDecomp
  have hr : ∀ b, ∃ j f g, isHomogeneousOfDegree ev j f ∧ isHomogeneousOfDegree ev j g ∧ Φ b = algebraMap T.R T.Ω f / algebraMap T.R T.Ω g := fun b =>
    (T.mem_const_range_iff (T.φ (ψ b))).1 (RingHom.mem_range.2 ⟨ψ b, rfl⟩)
  have c2 : ∀ b, b ∈ W.normalization4 (W.Z V.toSubring i) ↔ ∃ j, ∃ f ∈ m.B V ⊥, T.extendedDegree j f ∧ T.φ (ψ b) * T.ι z ^ j = T.ι f := by
    intro b
    constructor
    · intro hb
      obtain ⟨j, f, hfi', hfd, hfe⟩ := integral_homogeneous_representation eq_zero_of_eval_zero exists_homogeneous_decomposition2 hz hzMem13 hWeight21 hr h1f hb
      exact ⟨j, f, (mem_invariantIntegral_iff2 m V ⊥ f).2 ⟨fun g hg => by rw [Subgroup.mem_bot.1 hg, map_one]; rfl, hfi'⟩, hfd, hfe⟩
    · rintro ⟨j, f, hfB, hfd, hfe⟩
      exact isIntegral_of_homogeneous_representation eq_zero_of_eval_zero hΦ hz hDecomp ((mem_invariantIntegral_iff2 m V ⊥ f).1 hfB).2 hfd hfe
  refine ⟨c1 a, c2 a, fun M A hM hA => ?_⟩
  have hFixedZ : ∀ g ∈ A, T.ρ g z = z := fun g hg => by
    obtain ⟨γ, hγ, hEq61⟩ := hA g |>.1 hg
    have hgMemGamma : g ∈ m.Γ := (hNParam.is.1.level2 g).2 ⟨γ, roundedWeight_le_scaled hM.2 hγ, hEq61⟩
    exact (m.full z).2 (Algebra.subset_adjoin ⟨_, rfl⟩) g hgMemGamma
  rw [CompatibleTransport.B, Subring.mem_inf, mem_invariantSubring_iff, mem_intClosure_iff]
  constructor
  · rintro ⟨hMemLeft, hIc⟩
    obtain ⟨j, f, hfB, hfd, hfe⟩ := (c2 a).1 hIc
    refine ⟨j, f, (mem_invariantIntegral_iff2 m V A f).2 ⟨fun g hg => ?_, ((mem_invariantIntegral_iff2 m V ⊥ f).1 hfB).2⟩, hfd, hfe⟩
    obtain ⟨γ, hγ, hEq61⟩ := (hA g⁻¹).1 (inv_mem hg)
    rw [one_mul, mul_one] at hEq61
    have h1 : W.π (o.mat g⁻¹) a = a := by rw [hEq61]; exact hMemLeft γ hγ
    have h2 := hNParam.pi g⁻¹ a
    rw [h1, inv_inv] at h2
    apply IsFractionRing.injective T.R T.Ω
    calc T.ι (T.ρ g f) = T.ext (T.ρ g).toRingEquiv (T.ι f) := (ext_algebraMap_action g f).symm
      _ = T.ext (T.ρ g).toRingEquiv (T.φ (ψ a) * T.ι z ^ j) := by rw [hfe]
      _ = T.ext (T.ρ g).toRingEquiv (T.φ (ψ a)) * T.ι (T.ρ g z) ^ j := by rw [map_mul, map_pow, ext_algebraMap_action]
      _ = T.φ (ψ a) * T.ι z ^ j := by rw [← h2, hFixedZ g hg]
      _ = T.ι f := hfe
  · rintro ⟨j, f, hfB, hfd, hfe⟩
    obtain ⟨hfix, hfi'⟩ := (mem_invariantIntegral_iff2 m V A f).1 hfB
    refine ⟨fun γ hγ => ?_, isIntegral_of_homogeneous_representation eq_zero_of_eval_zero hΦ hz hDecomp hfi' hfd hfe⟩
    obtain ⟨g, hg⟩ := (o.inj.2 (queryKey γ.1)).2 ⟨1, rationalAut_of_mem_congruenceSubgroup hγ⟩
    have hgA : g ∈ A := (hA g).2 ⟨γ, hγ, by rw [one_mul, mul_one, hg]⟩
    have h2 := hNParam.pi g a
    rw [← hg]
    apply hΦ
    rw [hPhiEq, hPhiEq, h2]
    apply mul_right_cancel₀ (pow_ne_zero j hz)
    calc T.ext (T.ρ g⁻¹).toRingEquiv (T.φ (ψ a)) * T.ι z ^ j
        = T.ext (T.ρ g⁻¹).toRingEquiv (T.φ (ψ a)) * T.ι (T.ρ g⁻¹ z) ^ j := by rw [hFixedZ g⁻¹ (inv_mem hgA)]
      _ = T.ext (T.ρ g⁻¹).toRingEquiv (T.φ (ψ a) * T.ι z ^ j) := by rw [map_mul, map_pow, ext_algebraMap_action]
      _ = T.ext (T.ρ g⁻¹).toRingEquiv (T.ι f) := by rw [hfe]
      _ = T.ι (T.ρ g⁻¹ f) := ext_algebraMap_action _ _
      _ = T.ι f := by rw [hfix g⁻¹ (inv_mem hgA)]
      _ = T.φ (ψ a) * T.ι z ^ j := hfe.symm


end PureShimura2.extendLie
