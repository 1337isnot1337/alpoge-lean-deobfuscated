/- Reading edition
Defines a derivation-like operator from a translated valuation divided by a unit, proves
additivity and Leibniz-type rules, closure under generated subrings, and builds finite
invariant homogeneous systems from stable integral subrings.
-/

import P.Arithmetic.C.CurveHeightHypothesisChain
import P.Arithmetic.G.GeneratedSubringsAndResidueReduction

noncomputable section
namespace ArithmeticCore.Pipeline.CurveHeightHypotheses.ResidueDerivation
open coordinateData.V
open scoped Classical Pointwise

variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [hasGraphSizeBound K L] {x : Place2 K L} {u : L}
  {R : Subring K} {O : Subring L}

variable (x u) in
def D (z : L) : L := centerAt x z / u

omit [IsAlgClosed K] [hasGraphSizeBound K L] in
theorem ev_algebraMap3 (a : K) : x.ev (algebraMap K L a) = a := x.ev_eq_of_residue (by simp)

omit [IsAlgClosed K] [hasGraphSizeBound K L] in
theorem D_algebraMap_eq_zero (a : K) : D x u (algebraMap K L a) = 0 := by simp [D, centerAt, ev_algebraMap3]

omit [IsAlgClosed K] [hasGraphSizeBound K L] in
theorem D_one_eq_zero : D x u 1 = 0 := by simpa using D_algebraMap_eq_zero (x := x) (u := u) (1 : K)

theorem D_add_of_integral {y z : L} (hy : x.1 y ≤ 1) (hz : x.1 z ≤ 1) : D x u (y + z) = D x u y + D x u z := by
  simp only [D, centerAt, x.ev_add hy hz, map_add]; ring

theorem derivative_mul5 {y z : L} (hy : x.1 y ≤ 1) (hz : x.1 z ≤ 1) :
    D x u (y * z) = y * D x u z + algebraMap K L (x.ev z) * D x u y := by
  simp only [D, centerAt, x.ev_mul hy hz, map_mul]; ring

theorem D_neg_of_integral {y : L} (hy : x.1 y ≤ 1) : D x u (-y) = -D x u y := by
  have := D_add_of_integral (u := u) hy ((x.1.map_neg y).trans_le hy)
  have z := D_algebraMap_eq_zero (x := x) (u := u) (0 : K)
  rw [map_zero] at z
  rw [add_neg_cancel, z] at this
  exact eq_neg_of_add_eq_zero_right this.symm

theorem D_mem_of_generators_mem (hO : ∀ z ∈ O, x.1 z ≤ 1 ∧ x.ev z ∈ R) {G : Set L} (hG : gen R G ≤ O) {C : Subring L}
    (hC : gen R G ≤ C) (h : ∀ z ∈ G, D x u z ∈ C) {z : L} (hz : z ∈ gen R G) : D x u z ∈ C := by
  induction hz using Subring.closure_induction with
  | mem y hy =>
    rcases hy with ⟨a, -, rfl⟩ | hy
    · rw [D_algebraMap_eq_zero]; exact C.zero_mem
    · exact h y hy
  | zero => have z := D_algebraMap_eq_zero (x := x) (u := u) (0 : K); rw [map_zero] at z; rw [z]; exact C.zero_mem
  | one => rw [D_one_eq_zero]; exact C.zero_mem
  | add y z hy hz a b => rw [D_add_of_integral (hO y (hG hy)).1 (hO z (hG hz)).1]; exact C.add_mem a b
  | neg y hy a => rw [D_neg_of_integral (hO y (hG hy)).1]; exact C.neg_mem a
  | mul y z hy hz a b =>
    rw [derivative_mul5 (hO y (hG hy)).1 (hO z (hG hz)).1]
    exact C.add_mem (C.mul_mem (hC hy) b) (C.mul_mem (hC (algebraMap_mem_gen (hO z (hG hz)).2)) a)

theorem exists_derivation_closed_finset (hO : ∀ z ∈ O, x.1 z ≤ 1 ∧ x.ev z ∈ R) (hD : ∀ z ∈ O, D x u z ∈ O) (G : Finset L)
    (hG : gen R (G : Set L) ≤ O)
    (h : ∀ z ∈ O, ∃ σ ∈ gen R (G : Set L), σ ≠ 0 ∧ σ⁻¹ ∈ O ∧ σ * z ∈ gen R (G : Set L)) (s : Finset L)
    (hs : ∀ z ∈ s, z ∈ O) : ∃ T : Finset L, 1 ∈ T ∧ s ⊆ T ∧ (∀ z ∈ T, z ∈ O) ∧
      ∀ z ∈ T, D x u z ∈ gen R (T : Set L) := by
  choose! σ h1 h2 h3 h4 using h
  obtain ⟨S, hS⟩ : ∃ S : Finset L, S = insert 1 (G ∪ s) := ⟨_, rfl⟩
  have hSubsetO : ∀ z ∈ S, z ∈ O := fun z hz => by
    rw [hS, Finset.mem_insert, Finset.mem_union] at hz
    rcases hz with rfl | hz | hz
    exacts [O.one_mem, hG (mem_gen_of_mem hz), hs z hz]
  obtain ⟨T, hT⟩ : ∃ T : Finset L, T = S ∪ S.image fun z => (σ (D x u z))⁻¹ := ⟨_, rfl⟩
  have ST : S ⊆ T := hT ▸ Finset.subset_union_left
  have hGSubS : G ⊆ S := fun z hz => by simp [hS, hz]
  have le : gen R (G : Set L) ≤ gen R (T : Set L) := gen_mono le_rfl fun z hz => ST (hGSubS hz)
  have inv : ∀ z ∈ S, (σ (D x u z))⁻¹ ∈ T := fun z hz =>
    hT ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)
  have a : ∀ z ∈ S, D x u z ∈ gen R (T : Set L) := fun z hz => by
    have m := hD z (hSubsetO z hz)
    have := Subring.mul_mem _ (mem_gen_of_mem (R := R) (inv z hz)) (le (h4 _ m))
    rwa [inv_mul_cancel_left₀ (h2 _ m)] at this
  refine ⟨T, ST (by simp [hS]), fun z hz => ST (by simp [hS, hz]), fun z hz => ?_, fun z hz => ?_⟩ <;>
    rcases Finset.mem_union.1 (hT ▸ hz) with hz' | hz'
  · exact hSubsetO z hz'
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz'
    exact h3 _ (hD y (hSubsetO y hy))
  · exact a z hz'
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz'
    have m := hD y (hSubsetO y hy)
    have e := derivative_mul5 (u := u) (hO _ (hG (h1 _ m))).1 (hO _ (h3 _ m)).1
    rw [mul_inv_cancel₀ (h2 _ m), D_one_eq_zero] at e
    have e' := eq_neg_of_add_eq_zero_left e.symm
    rw [← eq_inv_mul_iff_mul_eq₀ (h2 _ m)] at e'
    rw [e']
    exact Subring.mul_mem _ (mem_gen_of_mem hz) (Subring.neg_mem _ (Subring.mul_mem _ (algebraMap_mem_gen (hO _ (h3 _ m)).2)
      (D_mem_of_generators_mem hO hG le (fun z hz => a z (hGSubS hz)) (h1 _ m))))

omit [IsAlgClosed K] [hasGraphSizeBound K L] in
theorem pow_monotone_of_one_mem {M : Submodule R L} (h : 1 ∈ M) : Monotone fun n : ℕ => M ^ n :=
  monotone_nat_of_le_succ fun n z hz => by
    rw [pow_succ, ← mul_one z]; exact Submodule.mul_mem_mul hz h

omit [IsAlgClosed K] [hasGraphSizeBound K L] in
theorem algebraMap_mul_mem_submodule {M : Submodule R L} {a : K} (ha : a ∈ R) {z : L} (hz : z ∈ M) : algebraMap K L a * z ∈ M := by
  rw [← Algebra.smul_def]; exact M.smul_mem ⟨a, ha⟩ hz

omit [IsAlgClosed K] [hasGraphSizeBound K L] in
theorem exists_pow_mem {T : Set L} {M : Submodule R L} (h : 1 ∈ M) (hT : T ⊆ M) {z : L} (hz : z ∈ gen R T) :
    ∃ n : ℕ, z ∈ M ^ n := by
  induction hz using Subring.closure_induction with
  | mem y hy =>
    refine ⟨1, ?_⟩
    rw [pow_one]
    rcases hy with ⟨a, ha, rfl⟩ | hy
    · simpa using algebraMap_mul_mem_submodule ha h
    · exact hT hy
  | zero => exact ⟨0, Submodule.zero_mem _⟩
  | one => exact ⟨1, by rwa [pow_one]⟩
  | add y z _ _ a b =>
    obtain ⟨n, a⟩ := a
    obtain ⟨m, b⟩ := b
    exact ⟨n + m, Submodule.add_mem _ (pow_monotone_of_one_mem h (by omega) a) (pow_monotone_of_one_mem h (by omega) b)⟩
  | neg y _ a => exact a.imp fun _ a => Submodule.neg_mem _ a
  | mul y z _ _ a b =>
    obtain ⟨n, a⟩ := a
    obtain ⟨m, b⟩ := b
    exact ⟨n + m, pow_add M n m ▸ Submodule.mul_mem_mul a b⟩

theorem exists_quadratic_recursion (hu : u ≠ 0) (hO : ∀ z ∈ O, x.1 z ≤ 1 ∧ x.ev z ∈ R) (T : Finset L) (h1 : 1 ∈ T)
    (hT : ∀ z ∈ T, z ∈ O) (hD : ∀ z ∈ T, D x u z ∈ gen R (T : Set L)) :
    ∃ (n : ℕ) (w : Fin n → L) (q : Fin n → Fin n → Fin n → K), ↑T ⊆ Set.range w ∧ (∀ i, w i ∈ O) ∧
      (∀ i a a', q i a a' ∈ R) ∧ IsQuadraticRecursion u (fun i => x.ev (w i)) q w := by
  obtain ⟨M, hM⟩ : ∃ M : Submodule R L, M = Submodule.span R (T : Set L) := ⟨_, rfl⟩
  have TM : (T : Set L) ⊆ M := hM ▸ Submodule.subset_span
  have m1 : 1 ∈ M := TM h1
  choose! N hN using fun z hz => exists_pow_mem m1 TM (hD z hz)
  obtain ⟨e, he⟩ : ∃ e : ℕ, ∀ z ∈ T, D x u z ∈ M ^ (e + 1) :=
    ⟨T.sup N, fun z hz => pow_monotone_of_one_mem m1 ((Finset.le_sup hz).trans (Nat.le_succ _)) (hN z hz)⟩
  have key : ∀ n : ℕ, ∀ z ∈ (T : Set L) ^ n, z ∈ O ∧ D x u z ∈ M ^ (n + (e + 1)) := by
    intro n
    induction n with
    | zero =>
      intro z hz
      rw [pow_zero, Set.mem_one] at hz
      rw [hz, D_one_eq_zero]
      exact ⟨O.one_mem, Submodule.zero_mem _⟩
    | succ n ih =>
      intro z hz
      rw [pow_succ'] at hz
      obtain ⟨t, ht, y, hy, rfl⟩ := hz
      obtain ⟨a, b⟩ := ih y hy
      refine ⟨O.mul_mem (hT t ht) a, ?_⟩
      rw [derivative_mul5 (hO t (hT t ht)).1 (hO y a).1]
      refine Submodule.add_mem _ ?_ (algebraMap_mul_mem_submodule (hO y a).2 (pow_monotone_of_one_mem m1 (by omega) (he t ht)))
      rw [show n + 1 + (e + 1) = n + (e + 1) + 1 by omega, pow_succ']
      exact Submodule.mul_mem_mul (TM ht) b
  have fin : ((T : Set L) ^ (e + 1)).Finite := by rw [← Finset.coe_pow]; exact Finset.finite_toSet _
  obtain ⟨n, w, -, hw⟩ := fin.fin_param
  have sp : M ^ (e + 1 + (e + 1)) = Submodule.span R (Set.range fun p : Fin n × Fin n => w p.1 * w p.2) := by
    rw [pow_add, hM, Submodule.span_pow, Submodule.span_mul_span, ← hw]
    congr 1
    ext z
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      exact ⟨(a, b), rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨_, ⟨p.1, rfl⟩, _, ⟨p.2, rfl⟩, rfl⟩
  have k := fun i => key _ (w i) (hw ▸ Set.mem_range_self i)
  choose q hq using fun i => (Submodule.mem_span_range_iff_exists_fun R).1 (sp ▸ (k i).2)
  refine ⟨n, w, fun i a a' => q i (a, a'), fun z hz => ?_, fun i => (k i).1, fun i a a' => (q i (a, a')).2,
    fun i => ?_⟩
  · rw [hw, pow_succ, ← one_mul z]
    exact Set.mul_mem_mul (Set.one_mem_pow h1) hz
  · have := hq i
    rw [Fintype.sum_prod_type] at this
    have e : ∑ a, ∑ a', (q i (a, a') : K) • (w a * w a') = D x u (w i) := this
    rw [e, D, mul_div_cancel₀ _ hu, centerAt, add_sub_cancel]

theorem exists_quadratic_recursion_of_finset (hu : u ≠ 0) (hO : ∀ z ∈ O, x.1 z ≤ 1 ∧ x.ev z ∈ R) (hD : ∀ z ∈ O, D x u z ∈ O) (G : Finset L)
    (hG : gen R (G : Set L) ≤ O)
    (h : ∀ z ∈ O, ∃ σ ∈ gen R (G : Set L), σ ≠ 0 ∧ σ⁻¹ ∈ O ∧ σ * z ∈ gen R (G : Set L)) (s : Finset L)
    (hs : ∀ z ∈ s, z ∈ O) :
    ∃ (n : ℕ) (w : Fin n → L) (q : Fin n → Fin n → Fin n → K), ↑s ⊆ Set.range w ∧ (∀ i, w i ∈ O) ∧
      (∀ i a a', q i a a' ∈ R) ∧ IsQuadraticRecursion u (fun i => x.ev (w i)) q w := by
  obtain ⟨T, a, b, c, d⟩ := exists_derivation_closed_finset hO hD G hG h s hs
  obtain ⟨n, w, q, e, f⟩ := exists_quadratic_recursion hu hO T a c d
  exact ⟨n, w, q, fun z hz => e (b hz), f⟩

end ArithmeticCore.Pipeline.CurveHeightHypotheses.ResidueDerivation
