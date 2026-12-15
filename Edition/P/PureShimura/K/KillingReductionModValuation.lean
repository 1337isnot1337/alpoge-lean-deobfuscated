/- Reading edition
Characterizes nondegeneracy of Lie subspaces through Killing algebras, and studies
reduction of subspaces and Lie subalgebras modulo a valuation ideal, showing reductions
keep brackets and the Killing property.
-/

import P.PureShimura.K.KillingCriteriaViaTraceForms
import P.PureShimura.N.NilpotentIdealGradingElement
import P.PureShimura.S.SemisimpleChevalleyGenerators

set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryPolynomial2.W
open Matrix Module PureShimura2.L
open Lie (Sub)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n : ℕ} {L : LieLattice2 n} {K F ι : Type} [Field K] [Field F] [Fintype ι] {O : ValuationSubring K}

section
variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
theorem ad_map_ringHom (x : Vec2 n R) : (ad L R x).map f = ad L S (f ∘ x) := Matrix.ext fun i j => by
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, map_intCast,
    Function.comp_apply]
theorem comp_mulVec_map (A : Matrix ι ι R) (x : ι → R) : f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) := funext (f.map_mulVec A x)
theorem map_ad_mulVec (x y : Vec2 n R) : f ∘ (ad L R x *ᵥ y) = ad L S (f ∘ x) *ᵥ (f ∘ y) := by rw [comp_mulVec_map, ad_map_ringHom]
theorem map_trace_mul2 (A B : Matrix ι ι R) : f (A * B).trace = (A.map f * B.map f).trace := by
  rw [← Matrix.map_mul, AddMonoidHom.map_trace f]
theorem map_dotProduct_killingMatrix (x y : Vec2 n R) : f (x ⬝ᵥ killingMatrix2 L R *ᵥ y) = (f ∘ x) ⬝ᵥ killingMatrix2 L S *ᵥ (f ∘ y) := by
  rw [killing_eq_trace_ad_mul, killing_eq_trace_ad_mul, map_trace_mul2, ad_map_ringHom, ad_map_ringHom]
end

def G (_ : LieLattice2 n) (K : Type) := Vec2 n K
instance [CharZero K] : LieRing (G L K) := LT.hModLoc L K
instance [CharZero K] : LieAlgebra K (G L K) := LT.la L K
instance [CharZero K] : FiniteDimensional K (G L K) := inferInstanceAs (FiniteDimensional K (Vec2 n K))
def hbStep [CharZero K] {V : Condition n K} (h : Sub L V) : LieSubalgebra K (G L K) := ⟨V, fun a b => h _ a _ b⟩
variable (L) in
def IsNondegenerateSubalgebra (V : Condition n K) : Prop := Sub L V ∧ ∀ x ∈ V, (∀ y ∈ V, ad L K x *ᵥ ad L K x *ᵥ y = 0) → x = 0
section
variable [CharZero K] {V : Condition n K}
theorem IsNondegenerateSubalgebra.killingMatrix2 (h : IsNondegenerateSubalgebra L V) : LieAlgebra.IsKilling K (hbStep h.1) :=
  isKilling_iff_no_ad_square_zero.2 fun x a => Subtype.ext (h.2 _ x.2 fun y m => congrArg Subtype.val (a ⟨y, m⟩))
theorem nondegenerate_of_isKilling (s : Sub L V) (h : LieAlgebra.IsKilling K (hbStep s)) : IsNondegenerateSubalgebra L V :=
  ⟨s, fun x m a => congrArg Subtype.val (isKilling_iff_no_ad_square_zero.1 h ⟨x, m⟩ fun y => Subtype.ext (a _ y.2))⟩
theorem nondegenerate_of_semisimple (h : IsSemisimpleSubalgebra L V) : IsNondegenerateSubalgebra L V := nondegenerate_of_isKilling h.1 <|
  have := (LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals K (hbStep h.1)).2 fun I _ => eq_bot_iff.2 fun x k => Subtype.ext
    ((h.2 (I.toSubmodule.map V.subtype) (V.map_subtype_le _) (by
      rintro a m _ ⟨b, p, rfl⟩; exact ⟨_, I.lie_mem (x := ⟨a, m⟩) p, rfl⟩) (by
      rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
      exact congrArg (·.1.1) (trivial_lie_zero I I ⟨a, p⟩ ⟨b, q⟩))).le ⟨x, k, rfl⟩)
  inferInstance
theorem IsNondegenerateSubalgebra.exists_invariant_decomposition (h : IsNondegenerateSubalgebra L V) {M : Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M] (ρ : Vec2 n K →ₗ[K] End K M)
    (r : ∀ x ∈ V, ∀ y ∈ V, ρ (ad L K x *ᵥ y) = ρ x * ρ y - ρ y * ρ x) {P Q : Submodule K M} (l : Q ≤ P)
    (s : ∀ x ∈ V, ∀ w ∈ P, ρ x w ∈ Q) {m : M} (a : m ∈ P) : ∃ z, (∀ x ∈ V, ρ x z = 0) ∧ m - z ∈ Q :=
  have := h.killingMatrix2
  (hLiftApprox (L := hbStep h.1) ⟨ρ ∘ₗ V.subtype, fun {x y} => r _ x.2 _ y.2⟩ l (fun x => s _ x.2) a).imp fun _ b =>
    ⟨fun x m => b.1 ⟨x, m⟩, b.2⟩
theorem IsNondegenerateSubalgebra.exists_ad_invariant_lift (h : IsNondegenerateSubalgebra L V) {P Q : Condition n K} (l : Q ≤ P) (s : ∀ x ∈ V, ∀ w ∈ P, ad L K x *ᵥ w ∈ Q) {m} (a : m ∈ P) :
    ∃ z, (∀ x ∈ V, ad L K x *ᵥ z = 0) ∧ m - z ∈ Q :=
  h.exists_invariant_decomposition (toLinAlgEquiv'.toLinearMap ∘ₗ adLinear L K) (fun x _ y _ => (congrArg toLinAlgEquiv' (ad_bracket_eq_commutator x y)).trans (by
    rw [map_sub, map_mul, map_mul]; rfl)) l s a
theorem IsNondegenerateSubalgebra.bracket_span_eq_top (h : IsNondegenerateSubalgebra L V) {Q : Condition n K} (s : ∀ x ∈ V, ∀ w ∈ V, ad L K x *ᵥ w ∈ Q) : V ≤ Q := fun x m => by
  obtain ⟨z, a, b⟩ := h.exists_ad_invariant_lift (inf_le_left (b := Q)) (fun x p w q => ⟨h.1 x p w q, s x p w q⟩) m
  rw [h.2 z (by simpa using sub_mem m b.1) fun y p => by rw [ad_mul_vec_antisymm z y, a y p, neg_zero, mulVec_zero], sub_zero] at b
  exact b.2
end

theorem exists_scalar_mul_integral_poly {x : ι → K} (h : x ≠ 0) : ∃ i, x i ≠ 0 ∧ ∀ j, (x i)⁻¹ * x j ∈ O := by
  obtain ⟨k, a⟩ := Function.ne_iff.1 h
  obtain ⟨i, -, b⟩ := Finset.exists_max_image .univ (fun i => O.valuation (x i)) ⟨k, Finset.mem_univ k⟩
  have p := ((Valuation.pos_iff _).2 a).trans_le (b k (Finset.mem_univ k))
  exact ⟨i, (Valuation.pos_iff _).1 p, fun j => (O.valuation_le_one_iff _).1 (by
    rw [map_mul, map_inv₀, inv_mul_le_iff₀ p, mul_one]; exact b j (Finset.mem_univ j))⟩

variable (O) in
theorem hom_isSaturated {M : Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M] (c : M →ₗ[K] ι → K) (i : ∀ x, c x = 0 → x = 0)
    (V : Submodule K M) : ∃ e : ι → M, (∀ p, e p ∈ V ∧ ∀ j, c (e p) j ∈ O) ∧ ∀ w ∈ V, w = ∑ q, c w q • e q := by
  classical
  induction hd : finrank K V using Nat.strong_induction_on generalizing V with | _ d ih =>
  obtain rfl | ⟨y, m, hyPos⟩ := (eq_or_ne V ⊥).imp_right (Submodule.exists_mem_ne_zero_of_ne_bot ·)
  · exact ⟨0, by simp, by simp⟩
  obtain ⟨k, a, b⟩ := exists_scalar_mul_integral_poly (O := O) (mt (i y) hyPos)
  obtain ⟨x, m, a, b⟩ : ∃ x ∈ V, c x k = 1 ∧ ∀ j, c x j ∈ O :=
    ⟨(c y k)⁻¹ • y, V.smul_mem _ m, by simp [a], by simpa using b⟩
  obtain ⟨e, e1, e2⟩ := ih _ (hd ▸ Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 fun l => one_ne_zero
    (a.symm.trans (l m)))) (V ⊓ LinearMap.ker (.proj k ∘ₗ c)) rfl
  refine ⟨e + Pi.single k (x - ∑ q, c x q • e q), fun p => ?_, fun w v => ?_⟩
  · rw [Pi.add_apply, Pi.single_apply]
    split_ifs
    · refine ⟨add_mem (e1 p).1.1 (sub_mem m (sum_mem fun q _ => V.smul_mem _ (e1 q).1.1)), fun j => ?_⟩
      simp only [map_add, map_sub, map_sum, map_smul, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
      exact add_mem ((e1 p).2 j) (sub_mem (b j) (sum_mem fun q _ => mul_mem (b q) ((e1 q).2 j)))
    · exact (add_zero (e p)).symm ▸ ⟨(e1 p).1.1, (e1 p).2⟩
  · have := e2 (w - c w k • x) ⟨sub_mem v (V.smul_mem _ m), by simp [a]⟩
    simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, sub_smul, smul_assoc, Finset.sum_sub_distrib,
      ← Finset.smul_sum] at this
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, smul_sub]
    exact (sub_eq_iff_eq_add.1 this).trans (by abel)

variable (φ : O →+* F) (hs : Function.Surjective φ)
include hs
theorem residue_eq_zero_iff11 {a : O} : φ a = 0 ↔ O.valuation a < 1 :=
  (SetLike.ext_iff.1 (IsLocalRing.ker_eq_maximalIdeal φ hs) a).trans (O.valuation_lt_one_iff a)
theorem isAlgClosed_of_lifts [IsAlgClosed K] : IsAlgClosed F := IsAlgClosed.of_exists_root F fun p m i => by
  obtain ⟨q, rfl, d, m'⟩ := Polynomial.lifts_and_degree_eq_and_monic (Polynomial.map_surjective φ hs p) m
  obtain ⟨x, h⟩ := IsAlgClosed.exists_aeval_eq_zero K q (d ▸ (Polynomial.degree_pos_of_irreducible i).ne')
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 ⟨q, m', h⟩
  rw [Polynomial.aeval_algebraMap_apply, map_eq_zero_iff _ Subtype.val_injective] at h
  exact ⟨φ y, (Polynomial.eval_map_apply φ y).trans ((congrArg φ h).trans (map_zero φ))⟩
omit [Fintype ι] in
def reduce2 (V : Submodule K (ι → K)) : Submodule F (ι → F) where
  carrier := {x | ∃ b : ι → O, O.subtype ∘ b ∈ V ∧ φ ∘ b = x}
  add_mem' := fun ⟨a, p, q⟩ ⟨b, r, s⟩ => ⟨a + b, add_mem p r, q ▸ s ▸ funext fun _ => map_add φ _ _⟩
  zero_mem' := ⟨0, zero_mem V, funext fun _ => map_zero φ⟩
  smul_mem' := fun c _ ⟨a, p, q⟩ => (hs c).elim fun t e => ⟨t • a, V.smul_mem t.1 p, e ▸ q ▸ funext fun _ => map_mul φ _ _⟩
def reduceLieSubalgebra [DecidableEq ι] (B : LieSubalgebra K (Matrix ι ι K)) : LieSubalgebra F (Matrix ι ι F) where
  carrier := {x | ∃ b : Matrix ι ι O, O.subtype.mapMatrix b ∈ B ∧ φ.mapMatrix b = x}
  add_mem' := fun ⟨a, p, q⟩ ⟨b, r, s⟩ => ⟨a + b, add_mem p r, q ▸ s ▸ map_add _ _ _⟩
  zero_mem' := ⟨0, zero_mem B, map_zero _⟩
  smul_mem' := fun c _ ⟨a, p, q⟩ => (hs c).elim fun t e =>
    ⟨t • a, B.smul_mem t.1 p, e ▸ q ▸ Matrix.ext fun _ _ => map_mul φ _ _⟩
  lie_mem' := fun ⟨a, p, q⟩ ⟨b, r, s⟩ => ⟨a * b - b * a, by rw [map_sub, map_mul, map_mul]; exact B.lie_mem p r, by
    rw [map_sub, map_mul, map_mul, q, s]; rfl⟩
variable {φ hs}
theorem reduce_bracket_mem {A B C : Condition n K} (h : ∀ a ∈ A, ∀ b ∈ B, ad L K a *ᵥ b ∈ C) :
    ∀ a ∈ reduce2 φ hs A, ∀ b ∈ reduce2 φ hs B, ad L F a *ᵥ b ∈ reduce2 φ hs C := by
  rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
  exact ⟨_, map_ad_mulVec O.subtype a b ▸ h _ p _ q, map_ad_mulVec φ a b⟩
omit hs in
theorem ad_mulVec_eq_zero_map {a b : Vec2 n O} (h : ad L K (O.subtype ∘ a) *ᵥ (O.subtype ∘ b) = 0) : ad L F (φ ∘ a) *ᵥ (φ ∘ b) = 0 := by
  rw [← map_ad_mulVec] at h ⊢
  exact funext fun i => (congrArg φ (Subtype.ext (congrFun h i))).trans (map_zero φ)
theorem unimodular_of_reduced_nondegenerate {V : Condition n K} (h : ∀ x ∈ reduce2 φ hs V, (∀ a ∈ reduce2 φ hs V, x ⬝ᵥ killingMatrix2 L F *ᵥ a = 0) → x = 0) : DualityCondition L O 1 V :=
  fun x m a j => by_contra fun d => by
    rw [one_smul] at d
    obtain ⟨i, p, q⟩ := exists_scalar_mul_integral_poly (O := O) (x := x) fun z => d (z ▸ zero_mem O)
    have := h _ ⟨fun j => ⟨_, q j⟩, V.smul_mem _ m, rfl⟩ (by
      rintro _ ⟨b, r, rfl⟩
      rw [← map_dotProduct_killingMatrix, residue_eq_zero_iff11 φ hs, show ((_ : O) : K) = _ from (map_dotProduct_killingMatrix O.subtype (fun j => ⟨_, q j⟩) b).trans
        (smul_dotProduct (x i)⁻¹ x _), smul_eq_mul, map_mul, map_inv₀]
      exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (a _ r fun k => (b k).2))).trans_lt
        (inv_lt_one_of_one_lt₀ (not_le.1 fun l => d (mul_inv_cancel_left₀ p (x j) ▸
          mul_mem ((O.valuation_le_one_iff _).1 l) (q j)))))
    exact ((residue_eq_zero_iff11 φ hs).1 (congrFun this i)).ne (by simp [p])

variable [CharZero K] [CharZero F]
theorem isKilling_reduction [IsAlgClosed K] [DecidableEq ι] {t : K} (ht : t ∉ O) (B : LieSubalgebra K (Matrix ι ι K))
    (pf : ∀ Q : Submodule K (Matrix ι ι K), (∀ a ∈ B, ∀ b ∈ B, a * b - b * a ∈ Q) → ∀ a ∈ B, a ∈ Q)
    (u : ∀ x ∈ B, (∀ a ∈ B, IsIntegralMatrix2 O a → (x * a).trace ∈ O) → IsIntegralMatrix2 O x) : LieAlgebra.IsKilling F (reduceLieSubalgebra φ hs B) := by
  have := isAlgClosed_of_lifts φ hs
  obtain ⟨e, e1, e2⟩ := hom_isSaturated O (ι := ι × ι) (LinearMap.pi fun p => entryLinearMap K K p.1 p.2)
    (fun _ h => Matrix.ext fun i j => congrFun h (i, j)) B.toSubmodule
  obtain ⟨e, rfl⟩ : ∃ e' : ι × ι → Matrix ι ι O, e = fun p => O.subtype.mapMatrix (e' p) :=
    ⟨fun p => of fun i j => ⟨_, (e1 p).2 (i, j)⟩, rfl⟩
  have nd : ∀ x : reduceLieSubalgebra φ hs B, (∀ y : reduceLieSubalgebra φ hs B, (x.1 * y.1).trace = 0) → x = 0 := by
    rintro ⟨_, b, m, rfl⟩ a
    have t1 : O.valuation t⁻¹ < 1 := by
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (not_le.1 (mt (O.valuation_le_one_iff _).1 ht))
    obtain ⟨i, p, q⟩ := exists_scalar_mul_integral_poly (O := O) (x := fun o : Option (ι × ι) => o.elim t⁻¹ fun p => (b * e p).trace)
      fun z => ht (inv_eq_zero.1 (congrFun z none) ▸ zero_mem O)
    have := u _ (B.smul_mem _ m) fun c r s => by
      rw [e2 c r, Finset.mul_sum, trace_sum]
      refine sum_mem fun k _ => ?_
      rw [mul_smul_comm, trace_smul, smul_mul_assoc, trace_smul]
      exact mul_mem (s _ _) ((congrArg (_ * · ∈ O) (map_trace_mul2 O.subtype b (e k))).mp (q (some k)))
    refine Subtype.ext (Matrix.ext fun j k => (residue_eq_zero_iff11 φ hs).2 ?_)
    rw [← mul_inv_cancel_left₀ p (b j k : K), map_mul]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (this j k))).trans_lt (i.casesOn t1 fun p =>
      (residue_eq_zero_iff11 φ hs).1 ((map_trace_mul2 φ _ _).trans (a ⟨_, e p, (e1 p).1, rfl⟩)))
  refine isKilling_of_matrix_trace_nondegenerate (reduceLieSubalgebra φ hs B).incl nd fun x a => nd x fun y => (isNilpotent_trace_of_isNilpotent
    (Commute.isNilpotent_mul_right (sub_eq_zero.1 (congrArg Subtype.val (a y))).symm ?_)).eq_zero
  obtain ⟨_, b, m, rfl⟩ := x
  have sp : ∀ a ∈ B, a ∈ Submodule.span K (Set.range fun p => O.subtype.mapMatrix (e p)) := fun a m =>
    e2 a m ▸ sum_mem fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)
  refine ThetaMatrixArithmetic.N.isNilpotent_map_of_roots_in_kernel O.subtype Subtype.val_injective φ b fun μ h => ?_
  have := ThetaMatrixArithmetic.N.valuation_charpoly_root_lt_one O (fun k hKNeZero => (O.valuation_le_one (k : O)).eq_of_not_lt fun l => Nat.cast_ne_zero.2 hKNeZero
    ((map_natCast φ k).symm.trans ((residue_eq_zero_iff11 φ hs).2 l))) (fun p => e2 _ (e1 p).1) (fun p => sp _ (B.lie_mem (e1 p).1 m))
    (fun p i j => by
      rw [show _ - _ = O.subtype.mapMatrix (e p * b - b * e p) by rw [map_sub, map_mul, map_mul]]
      refine (residue_eq_zero_iff11 φ hs).1 (congrFun₂ (show φ.mapMatrix _ = 0 from ?_) i j)
      rw [map_sub, map_mul, map_mul]
      exact congrArg Subtype.val (a ⟨_, e p, (e1 p).1, rfl⟩))
    (pf _ (fun a p b q => ThetaMatrixArithmetic.N.commutator_mem_of_span (by
      rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩; exact Submodule.subset_span ⟨(p, q), rfl⟩) (sp a p) (sp b q)) _ m) h
  exact ⟨⟨μ, (O.valuation_le_one_iff _).1 this.le⟩, rfl, (residue_eq_zero_iff11 φ hs).2 this⟩

omit [CharZero K] in
theorem lift {V : Condition n K} (s : Sub L V) (h : IsNondegenerateSubalgebra L (reduce2 φ hs V)) {z : Vec2 n F} (a : ∀ x ∈ reduce2 φ hs V, ad L F x *ᵥ z = 0) :
    ∃ c : Vec2 n O, φ ∘ c = z ∧ ∀ x ∈ V, ad L K x *ᵥ (O.subtype ∘ c) = 0 := by
  obtain ⟨e, e1, e2⟩ := hom_isSaturated O LinearMap.id (fun _ h => h) V
  obtain ⟨e, rfl⟩ : ∃ e' : Fin n → Vec2 n O, e = fun p => O.subtype ∘ e' p := ⟨fun p i => ⟨_, (e1 p).2 i⟩, rfl⟩
  let d : Vec2 n K →ₗ[K] Fin n × Fin n → K := .pi fun p => .proj p.1 ∘ₗ (ad L K (O.subtype ∘ e p.2)).mulVecLin
  have d1 : ∀ x ∈ V, ∀ m, ad L K x *ᵥ m = of (d m).curry *ᵥ x := fun x p m => by
    conv_lhs => rw [e2 x p, ad_sum, sum_mulVec]
    exact funext fun i => (Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun q _ => by
      rw [ad_smul, smul_mulVec]; exact mul_comm _ _)
  obtain ⟨σ, s1, s2⟩ := hom_isSaturated O LinearMap.id (fun _ h => h) (LinearMap.range d)
  let D := d.restrictScalars O ∘ₗ (Algebra.linearMap O K).compLeft (Fin n)
  have D1 : ∀ m p, D m p = (ad L O (e p.2) *ᵥ m) p.1 := fun m p => (congrFun (map_ad_mulVec O.subtype _ m) p.1).symm
  choose m hm using fun q => Submodule.le_of_le_smul_of_le_jacobson_bot (N := LinearMap.range D)
    (Submodule.fg_span (Set.finite_range σ)) (IsLocalRing.maximalIdeal_le_jacobson ⊥)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun q => by
      obtain ⟨⟨m, r⟩, i⟩ := s1 q
      obtain ⟨C, hC⟩ : ∃ C : SquareMatrix n O, C.map O.subtype = of (d m).curry := ⟨of fun a b => ⟨_, (r ▸ i) (a, b)⟩, rfl⟩
      have c1 : ∀ a, O.subtype ∘ a ∈ V → O.subtype ∘ (C *ᵥ a) = ad L K (O.subtype ∘ a) *ᵥ m := fun a p => by
        rw [comp_mulVec_map, hC, d1 _ p]
      obtain ⟨⟨z, t⟩, hZTMem, hTopGram⟩ := h.exists_invariant_decomposition (M := Vec2 n F × F) (LinearMap.mk₂ F (fun x v => (ad L F x *ᵥ v.1 + v.2 • C.map φ *ᵥ x, 0))
        (fun _ _ _ => by simp [ad_add, add_mulVec, mulVec_add, add_add_add_comm])
        (fun c _ v => by simp [ad_smul, smul_mulVec, mulVec_smul, smul_comm c v.2])
        (fun _ _ _ => by simp [mulVec_add, add_smul, add_add_add_comm]) fun _ _ _ => by simp [mulVec_smul, mul_smul]) (by
          rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
          have : C *ᵥ ad L O a *ᵥ b + ad L O b *ᵥ C *ᵥ a = ad L O a *ᵥ C *ᵥ b := Subtype.val_injective.comp_left (show
              O.subtype ∘ _ + O.subtype ∘ _ = O.subtype ∘ _ by
            rw [c1 _ (map_ad_mulVec O.subtype a b ▸ s _ p _ q), map_ad_mulVec, map_ad_mulVec, map_ad_mulVec, c1 a p, c1 b q, ← base_scale_input])
          replace this : φ ∘ _ + φ ∘ _ = φ ∘ _ := funext fun i => (map_add φ _ _).symm.trans (congrArg φ (congrFun this i))
          simp only [comp_mulVec_map, ad_map_ringHom] at this
          refine LinearMap.ext fun v => Prod.ext ?_ (sub_self _).symm
          simp only [LinearMap.mk₂_apply, LinearMap.sub_apply, End.mul_apply, Prod.fst_sub, mulVec_add, mulVec_smul, ← this,
            base_scale_input (φ ∘ a) (φ ∘ b) v.1]
          module) (Q := LinearMap.ker (.snd F _ F)) le_top (fun _ _ _ _ => rfl) (m := (0, 1)) trivial
      obtain rfl : 1 = t := sub_eq_zero.1 hTopGram
      obtain ⟨z, rfl⟩ := hs.comp_left z
      rw [← neg_add_cancel_left (D z) (σ q), s2 (D z + σ q) (add_mem ⟨_, rfl⟩ (s1 q).1)]
      refine Submodule.add_mem_sup (neg_mem ⟨z, rfl⟩) (sum_mem fun p _ => ?_)
      rw [show LinearMap.id (D z + σ q) p = ((ad L O (e p.2) *ᵥ z + C *ᵥ e p.2) p.1 : O) from congrArg₂ _ (D1 z p)
        ((congrFun r p).symm.trans (congrFun (c1 _ (e1 p.2).1) p.1).symm)]
      refine Submodule.smul_mem_smul ((IsLocalRing.ker_eq_maximalIdeal φ hs).le ((map_add φ _ _).trans (.trans ?_
        (congrFun (congrArg Prod.fst (hZTMem _ ⟨_, (e1 p.2).1, rfl⟩)) p.1)))) (Submodule.subset_span ⟨p, rfl⟩)
      exact congrArg₂ _ (congrFun (map_ad_mulVec φ _ _) _) ((congrFun (comp_mulVec_map φ _ _) _).trans (one_mul _).symm)))
    (Submodule.subset_span ⟨q, rfl⟩)
  obtain ⟨z, rfl⟩ := hs.comp_left z
  refine ⟨z - ∑ p, (ad L O (e p.2) *ᵥ z) p.1 • m p, funext fun i => ?_, fun x p => ?_⟩
  · have : ∀ p : Fin n × Fin n, φ ((ad L O (e p.2) *ᵥ z) p.1) = 0 := fun p =>
      congrFun ((map_ad_mulVec φ _ _).trans (a _ ⟨_, (e1 p.2).1, rfl⟩)) p.1
    simp [this]
  · refine (d1 x p _).trans ((congrArg (fun v => of (Function.curry v) *ᵥ x) ((map_sub D z _).trans
      (sub_eq_zero.2 ((s2 (D z) ⟨_, rfl⟩).trans ?_)))).trans (zero_mulVec x))
    rw [map_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [map_smul, hm]; exact congrArg (· • σ p) (D1 z p)

end PureShimura2.BinaryPolynomial2.W
