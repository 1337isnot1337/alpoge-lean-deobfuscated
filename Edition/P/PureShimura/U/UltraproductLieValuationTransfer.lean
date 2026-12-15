/- Reading edition
Builds the ultraproduct of complex vectors and matrices over a field with a valuation
subring, and shows that brackets, Killing pairings, semisimplicity and integrality
transfer between almost all factors and the limit.
-/

import P.PureShimura.R.ResidueReductionOfKillingAlgebras

set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryPolynomial2.W
open Matrix Module PureShimura2.L Filter
open Lie (Sub)
variable {n c₀ : ℕ} {L : LieLattice2 n} {K ι κ : Type} [Field K] [Fintype ι] [Fintype κ] [DecidableEq ι]

section
variable {O : ValuationSubring K} {β c : K} {U : Condition n K}
theorem semisimple_of_no_ad_square_zero (h : IsNondegenerateSubalgebra L U) : IsSemisimpleSubalgebra L U := ⟨h.1, fun _ l a b => eq_bot_iff.2 fun x m => h.2 x (l m) fun y p =>
  b x m _ (ad_mul_vec_antisymm (L := L) x y ▸ neg_mem (a y p x m))⟩
theorem exists_maximal_valuation_element {M : Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M] (g : M →ₗ[K] κ → K) (i : ∀ x, g x = 0 → x = 0)
    (V : Submodule K M) (f : M →ₗ[K] K) : ∃ a ∈ V, (∀ j, g a j ∈ O) ∧ ∀ t, t * f a ∈ O → ∀ b ∈ V, (∀ j, g b j ∈ O) →
      t * f b ∈ O := by
  obtain ⟨e, e1, e2⟩ := hom_isSaturated O g i V
  have k : ∀ t, (∀ q, t * f (e q) ∈ O) → ∀ b ∈ V, (∀ j, g b j ∈ O) → t * f b ∈ O := fun t h b m p => by
    rw [e2 b m, map_sum, Finset.mul_sum]
    exact sum_mem fun q _ => by rw [map_smul, mul_smul_comm]; exact mul_mem (p q) (h q)
  obtain z | z := eq_or_ne (f ∘ e) 0
  · exact ⟨0, zero_mem V, by simp, fun t _ => k t fun q => by simp [show f (e q) = 0 from congrFun z q]⟩
  obtain ⟨j, p, q⟩ := exists_scalar_mul_integral_poly (O := O) z
  exact ⟨e j, (e1 j).1, (e1 j).2, fun t h => k t fun r => by
    simpa [mul_assoc, show f (e j) ≠ 0 from p] using mul_mem h (q r)⟩
theorem exists_fin_spanning_family2 {S : Set (Vec2 n K)} (z : 0 ∈ S) : ∃ f : Fin n → Vec2 n K, (∀ i, f i ∈ S) ∧
    ∀ x ∈ Submodule.span K S, ∃ a : Fin n → K, ∑ i, a i • f i = x := by
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq K S
  have l := (Submodule.span K S).finrank_le.trans_eq (finrank_fin_fun K)
  refine ⟨fun i => if h : _ then f ⟨i, h⟩ else 0, fun i => by dsimp only; split_ifs; exacts [f1 _, z], fun x m =>
    (Submodule.mem_span_range_iff_exists_fun K).1 (Submodule.span_mono ?_ (f2.ge m))⟩
  exact Set.range_subset_iff.2 fun i => ⟨i.castLE l, dif_pos i.2⟩
def up (d : Loc L ι c₀ O β U) (m : c ∈ O) : Loc L ι c₀ O (c * β) U :=
  { d with
    tor := ⟨d.tor.1, fun χ => mul_smul c β (d.e χ) ▸ fun i j => mul_mem m (d.tor.2.1 χ i j), d.tor.2.2⟩
    wittVariables := ⟨mul_mem m d.wittVariables.1, fun x p a => mul_smul c β x ▸ fun i => mul_mem m (d.wittVariables.2 x p a i)⟩
    rep := ⟨d.rep.1, fun x p => ⟨(d.rep.2 x p).1, fun a => mul_smul c β (d.ρ x) ▸ fun i j => mul_mem m ((d.rep.2 x p).2.1 a i j),
      fun a => mul_smul c β (d.ρ x) ▸ fun i j => mul_mem m ((d.rep.2 x p).2.2 a i j)⟩⟩ }
variable (O) in
def scaleChain (h : c ≠ 0) : Submodule O (Matrix ι ι K) where
  carrier := {A | ∀ i j, O.valuation (A i j) < O.valuation c}
  add_mem' a b i j := O.valuation.map_add_lt (a i j) (b i j)
  zero_mem' _ _ := (map_zero _).trans_lt ((Valuation.pos_iff _).2 h)
  smul_mem' t _ a i j := ((map_mul _ _ _).trans_le (mul_le_of_le_one_left' (O.valuation_le_one t))).trans_lt (a i j)
theorem mul_mem_scaleChain {h : c ≠ 0} {A B C : Matrix ι ι K} (a : IsIntegralMatrix2 O A) (b : B ∈ scaleChain O h) (d : IsIntegralMatrix2 O C) : A * B * C ∈ scaleChain O h :=
  have z := (O.valuation.ne_zero_iff).2 h
  fun i j => O.valuation.map_sum_lt z fun k _ => ((map_mul _ _ _).trans_le (mul_le_of_le_one_right'
    ((O.valuation_le_one_iff _).2 (d k j)))).trans_lt (O.valuation.map_sum_lt z fun l _ => Submodule.smul_mem _ ⟨_, a i l⟩ b l k)
theorem offDiagonal_mem_scaleChain (d : Loc L ι c₀ O β U) (s : d.SpannedByBounded) (h : c ≠ 0) {t : K} (ht : t ∉ O) {E : Matrix ι ι K} (i : IsIntegralMatrix2 O E) (e : E * E = E)
    (g : ι → d.Γ) (a : ∀ γ : d.Γ, ∃ j, (1 - E) * ((g j)⁻¹ * γ).1.2.1 * E ∈ scaleChain O h ∧ (1 - E) * (γ⁻¹ * g j).1.2.1 * E ∈ scaleChain O h) :
    ∀ x ∈ U, IsIntegralMatrix2 O (d.ρ x) → (1 - E) * β • d.ρ x * E ∈ scaleChain O h := by
  have hOneMem : IsIntegralMatrix2 O (1 : Matrix ι ι K) := one_mem O.toSubring.matrix
  have i' : IsIntegralMatrix2 O (1 - E) := O.toSubring.matrix.sub_mem hOneMem i
  have k : ∀ {γ δ}, γ ∈ d.Γ → δ ∈ d.Γ → (1 - E) * γ.2.1 * E ∈ scaleChain O h → (1 - E) * δ.2.1 * E ∈ scaleChain O h →
      (1 - E) * (γ * δ).2.1 * E ∈ scaleChain O h := fun {γ δ} p q u v => by
    convert add_mem (mul_mem_scaleChain hOneMem u (O.toSubring.matrix.mul_mem (d.grp δ q).2.1 i))
      (mul_mem_scaleChain (O.toSubring.matrix.mul_mem i' (d.grp γ p).2.1) v hOneMem) using 1
    rw [Prod.snd_mul, Units.val_mul]
    noncomm_ring
  have hConjMem : ∀ A, A - 1 ∈ scaleChain O h → (1 - E) * A * E ∈ scaleChain O h := fun A p => by
    simpa only [mul_sub, sub_mul, mul_one, one_mul, e, sub_self, sub_zero] using mul_mem_scaleChain i' p i
  let Γ : Subgroup (GL (Fin n) K × GL ι K) :=
    { carrier := {γ | γ ∈ d.Γ ∧ (1 - E) * γ.2.1 * E ∈ scaleChain O h ∧ (1 - E) * γ⁻¹.2.1 * E ∈ scaleChain O h}
      mul_mem' := fun {a b} p q => ⟨mul_mem p.1 q.1, k p.1 q.1 p.2.1 q.2.1, by
        rw [_root_.mul_inv_rev]; exact k (inv_mem q.1) (inv_mem p.1) q.2.2 p.2.2⟩
      one_mem' := ⟨one_mem _, hConjMem _ (by simp), hConjMem _ (by simp)⟩
      inv_mem' := fun p => ⟨inv_mem p.1, p.2.2, by rw [inv_inv]; exact p.2.1⟩ }
  have sj : Function.Surjective fun j => (g j : d.Γ ⧸ Γ.subgroupOf d.Γ) := QuotientGroup.mk_surjective.forall.2 fun γ =>
    (a γ).imp fun j p => QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ⟨Subtype.property _, p.1, by
      rw [← Subgroup.coe_inv, _root_.mul_inv_rev, inv_inv]; exact p.2⟩)
  have := Finite.of_surjective _ sj
  have t0 : t ≠ 0 := fun z => ht (z ▸ zero_mem O)
  refine fun x p q => (Submodule.span_le (p := (scaleChain O h).comap (LinearMap.mulLeftRight O (1 - E, E)))).2
    (Set.image_subset_iff.2 fun γ (r : γ ∈ Γ) => r.2.1) (s Γ (fun _ r => r.1) Subgroup.index_ne_zero_of_finite
      ((Nat.card_le_card_of_surjective _ sj).trans_eq Nat.card_eq_fintype_card) ⟨c / t, div_ne_zero h t0, fun γ r u => ?_⟩ x p q)
  have v : γ.2.1 - 1 ∈ scaleChain O h := fun j l => by
    rw [← mul_inv_cancel_left₀ (div_ne_zero h t0) ((γ.2.1 - 1) j l), map_mul, map_div₀]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (u j l))).trans_lt ((div_lt_iff₀
      ((Valuation.pos_iff _).2 t0)).2 (lt_mul_of_one_lt_right ((Valuation.pos_iff _).2 h)
        (not_le.1 (mt (O.valuation_le_one_iff _).1 ht))))
  exact ⟨r, hConjMem _ v, hConjMem _ (by simpa [sub_mul] using neg_mem (mul_mem_scaleChain hOneMem v (d.grp _ (inv_mem r)).2.1))⟩
end

local notation3 "∀* "(...)", "r:(scoped p => Filter.Eventually p (hyperfilter ℕ : Filter ℕ)) => r
theorem eventually_forall_of_choice {T : ℕ → Type} [∀ k, Nonempty (T k)] {P : ∀ k, T k → Prop} (h : ∀ x : ∀ k, T k, ∀* k, P k (x k)) :
    ∀* k, ∀ t, P k t :=
  (h fun k => Classical.epsilon (¬P k ·)).mono fun _ a t => by_contra fun b => Classical.epsilon_spec (p := (¬P _ ·)) ⟨t, b⟩ a

variable (q : (ℕ → ℂ) →+* K)
omit [Fintype κ] in
def u : (ℕ → κ → ℂ) →ₛₗ[q] κ → K := ⟨⟨fun x i => q (x · i), fun _ _ => funext fun _ => map_add q _ _⟩,
  fun _ _ => funext fun _ => map_mul q _ _⟩
def hProdNonneg3 : (ℕ → Matrix ι ι ℂ) →+* Matrix ι ι K := q.mapMatrix.comp piRingEquiv.symm.toRingHom
theorem ultraMatrix_mulVec (X : ℕ → Matrix ι ι ℂ) (x) : hProdNonneg3 q X *ᵥ u q x = u q fun k => X k *ᵥ x k := funext fun i =>
  (q.map_mulVec _ (Function.swap x) i).symm.trans (congrArg q (funext fun k => Finset.sum_apply k _ _))
theorem ultraMatrix_sum_smul (x : ℕ → κ → ℂ) (R : ℕ → κ → Matrix ι ι ℂ) : ∑ p, u q x p • hProdNonneg3 q (R · p) = hProdNonneg3 q fun k => ∑ p, x k p • R k p :=
  (Finset.sum_congr rfl fun p _ => Matrix.ext fun _ _ => (map_mul q _ _).symm).trans ((map_sum (hProdNonneg3 q) (fun p k => x k p • R k p)
    _).symm.trans (congrArg _ (funext fun k => Finset.sum_apply k _ _)))
theorem ad_ultraVector_eq (x) : ad L K (u q x) = hProdNonneg3 q fun k => ad L ℂ (x k) :=
  (Finset.sum_congr rfl fun _ _ => congrArg _ (Matrix.ext fun _ _ => (map_intCast q _).symm)).trans (ultraMatrix_sum_smul q x _)
theorem ad_mulVec_ultraVector (x y) : ad L K (u q x) *ᵥ u q y = u q fun k => ad L ℂ (x k) *ᵥ y k := by rw [ad_ultraVector_eq, ultraMatrix_mulVec]
theorem trace_ultraMatrix_mul (X Y : ℕ → Matrix ι ι ℂ) : (hProdNonneg3 q X * hProdNonneg3 q Y).trace = q fun k => (X k * Y k).trace := by
  rw [← map_mul]
  exact (map_sum q _ _).symm.trans (congrArg q (funext fun k => Finset.sum_apply k _ _))
theorem killing_pairing_ultra (x y) : u q x ⬝ᵥ killingMatrix2 L K *ᵥ u q y = q fun k => x k ⬝ᵥ killingMatrix2 L ℂ *ᵥ y k := by simp only [killing_eq_trace_ad_mul, ad_ultraVector_eq, trace_ultraMatrix_mul]
variable {q} (hs : Function.Surjective q) (hq : ∀ a b, q a = q b ↔ ∀* k, a k = b k)
section
include hs
omit [Fintype κ] in
theorem ultraVector_surjective : Function.Surjective (u q (κ := κ)) := fun y => (hs.comp_left y).elim fun x e => ⟨Function.swap x, e⟩
omit [Fintype κ] in
def intStep (V : ℕ → Submodule ℂ (κ → ℂ)) : Submodule K (κ → K) where
  carrier := u q '' {x | ∀* k, x k ∈ V k}
  add_mem' := fun ⟨a, p, e⟩ ⟨b, r, s⟩ => ⟨a + b, p.mp (r.mono fun _ v w => add_mem w v), e ▸ s ▸ map_add _ _ _⟩
  zero_mem' := ⟨0, .of_forall fun _ => zero_mem _, map_zero _⟩
  smul_mem' := fun c _ ⟨a, p, e⟩ => (hs c).elim fun t r =>
    ⟨t • a, p.mono fun _ v => Submodule.smul_mem _ _ v, e ▸ r ▸ map_smulₛₗ _ _ _⟩
theorem curve_valuation_ratio_cases : IsAlgClosed K := IsAlgClosed.of_exists_root K fun p m i => by
  obtain ⟨r, rfl, d, m'⟩ := Polynomial.lifts_and_degree_eq_and_monic (Polynomial.map_surjective q hs p) m
  choose x h using fun k => IsAlgClosed.exists_root (r.map (Pi.evalRingHom _ k))
    ((m'.degree_map _).trans_ne (d ▸ (Polynomial.degree_pos_of_irreducible i).ne'))
  exact ⟨q x, (Polynomial.eval_map_apply q x).trans ((congrArg q (funext fun k =>
    (Polynomial.eval_map_apply (Pi.evalRingHom (fun _ => ℂ) k) x).symm.trans (h k).eq_zero)).trans (map_zero q))⟩
variable {hs} {V W : ℕ → Condition n ℂ}
theorem intStep_mono (h : ∀ k, V k ≤ W k) : intStep hs V ≤ intStep hs W := Set.image_mono fun _ a => a.mono fun k b => h k b
theorem ultraSubspace_sup : intStep hs V ⊔ intStep hs W = intStep hs fun k => V k ⊔ W k := le_antisymm (sup_le (intStep_mono fun _ => le_sup_left)
  (intStep_mono fun _ => le_sup_right)) (by
    rintro _ ⟨x, p, rfl⟩
    obtain ⟨a, p⟩ := (p.mono fun k => Submodule.mem_sup.1).choice
    exact add_sub_cancel a x ▸ map_add (u q) _ _ ▸ Submodule.add_mem_sup ⟨_, p.mono fun _ v => v.1, rfl⟩
      ⟨_, p.mono fun k ⟨_, b, v, w⟩ => (congrArg (· ∈ W k) (sub_eq_of_eq_add' w.symm)).mpr v, rfl⟩)
end
include hq
theorem ultraproduct_eq_iff {x y : ℕ → κ → ℂ} : u q x = u q y ↔ ∀* k, x k = y k := by
  simp only [funext_iff, eventually_all]; exact forall_congr' fun _ => hq _ _
theorem ultraMatrix_eq_iff {X Y : ℕ → Matrix ι ι ℂ} : hProdNonneg3 q X = hProdNonneg3 q Y ↔ ∀* k, X k = Y k := by
  simp only [← Matrix.ext_iff, eventually_all]; exact forall₂_congr fun _ _ => hq _ _
theorem ultraVector_eq_zero_iff {x : ℕ → κ → ℂ} : u q x = 0 ↔ ∀* k, x k = 0 := by rw [← map_zero (u q), ultraproduct_eq_iff hq]; rfl
theorem ultraproduct_inv (a : ℕ → ℂ) : q a⁻¹ = (q a)⁻¹ := (Ultrafilter.em _ fun k => a k = 0).elim
  (fun z => by rw [(hq a 0).2 z, (hq a⁻¹ 0).2 (z.mono fun _ => inv_eq_zero.2), map_zero, _root_.inv_zero]) fun z =>
  eq_inv_of_mul_eq_one_left ((map_mul q _ _).symm.trans (((hq _ 1).2 (z.mono fun _ => inv_mul_cancel₀)).trans (map_one q)))
variable {hs} {V : ℕ → Condition n ℂ}
theorem mem_intStep_iff {x} : u q x ∈ intStep hs V ↔ ∀* k, x k ∈ V k :=
  ⟨fun ⟨_, p, e⟩ => p.mp (((ultraproduct_eq_iff hq).1 e).mono fun _ r s => r ▸ s), fun p => ⟨x, p, rfl⟩⟩
theorem commutesWith_ultraSubspace_iff {x} : Intertwining2 L (u q x) (intStep hs V) ↔ ∀* k, Intertwining2 L (x k) (V k) :=
  ⟨fun h => eventually_forall_of_choice fun y => Ultrafilter.eventually_imp.2 fun p => (ultraVector_eq_zero_iff hq).1 ((ad_mulVec_ultraVector q x y).symm.trans (h _ ⟨y, p, rfl⟩)),
    fun h _ ⟨y, p, e⟩ => e ▸ (ad_mulVec_ultraVector q x y).trans ((ultraVector_eq_zero_iff hq).2 (p.mp (h.mono fun _ a => a _)))⟩
theorem semisimple_ultraSubspace (h : ∀ k, IsSemisimpleSubalgebra L (V k)) : IsSemisimpleSubalgebra L (intStep hs V) := semisimple_of_no_ad_square_zero ⟨by
  rintro _ ⟨x, p, rfl⟩ _ ⟨y, r, rfl⟩
  exact ⟨_, p.mp (r.mono fun k a b => (h k).1 _ b _ a), (ad_mulVec_ultraVector q x y).symm⟩, by
  rintro _ ⟨x, p, rfl⟩ a
  exact (ultraVector_eq_zero_iff hq).2 (p.mp ((eventually_forall_of_choice fun y => Ultrafilter.eventually_imp.2 fun r => (ultraVector_eq_zero_iff hq).1 (by
    rw [← ad_mulVec_ultraVector, ← ad_mulVec_ultraVector]; exact a _ ⟨y, r, rfl⟩)).mono fun k a b => (nondegenerate_of_semisimple (h k)).2 _ b a))⟩

variable (hs) {O : ℕ → ValuationSubring ℂ} {β : ℕ → ℂ} (hβ : ∀ k, β k ∈ O k)
omit hq in
include hβ in
theorem pow_mul_mem_of_le3 {k j l : ℕ} {a} (h : j ≤ l) (m : β k ^ j * a ∈ O k) : β k ^ l * a ∈ O k := by
  rw [← Nat.sub_add_cancel h, pow_add, mul_assoc]; exact mul_mem (pow_mem (hβ k) _) m
def ring : ValuationSubring K where
  carrier := q '' {a | ∃ j, ∀* k, β k ^ j * a k ∈ O k}
  mul_mem' := fun ⟨a, ⟨i, p⟩, e⟩ ⟨b, ⟨j, r⟩, s⟩ => ⟨a * b, ⟨i + j, p.mp (r.mono fun k v w => by
    rw [pow_add, Pi.mul_apply, mul_mul_mul_comm]; exact mul_mem w v)⟩, e ▸ s ▸ map_mul q a b⟩
  add_mem' := fun ⟨a, ⟨i, p⟩, e⟩ ⟨b, ⟨j, r⟩, s⟩ => ⟨a + b, ⟨i + j, p.mp (r.mono fun k v w => by
    rw [Pi.add_apply, mul_add]; exact add_mem (pow_mul_mem_of_le3 hβ le_self_add w) (pow_mul_mem_of_le3 hβ le_add_self v))⟩, e ▸ s ▸ map_add q a b⟩
  neg_mem' := fun ⟨a, ⟨i, p⟩, e⟩ => ⟨-a, ⟨i, by simpa using p⟩, e ▸ map_neg q a⟩
  one_mem' := ⟨1, ⟨0, by simp⟩, map_one q⟩
  zero_mem' := ⟨0, ⟨0, by simp⟩, map_zero q⟩
  mem_or_inv_mem' := hs.forall.2 fun a => (Ultrafilter.eventually_or.1 (.of_forall fun k => (O k).mem_or_inv_mem (a k))).imp
    (fun p => ⟨a, ⟨0, by simpa using p⟩, rfl⟩) fun p => ⟨a⁻¹, ⟨0, by simpa using p⟩, ultraproduct_inv hq a⟩
variable {hs hq hβ}
theorem mem_ring_iff {a} : q a ∈ ring hs hq hβ ↔ ∃ j, ∀* k, β k ^ j * a k ∈ O k :=
  ⟨fun ⟨_, ⟨j, p⟩, e⟩ => ⟨j, p.mp (((hq _ _).1 e).mono fun _ r s => r ▸ s)⟩, fun p => ⟨a, p, rfl⟩⟩
theorem forall_mem_ring_iff {x : ℕ → κ → ℂ} : (∀ i, u q x i ∈ ring hs hq hβ) ↔ ∃ j, ∀* k, ∀ i, (β k ^ j • x k) i ∈ O k := by
  refine ⟨fun h => ?_, fun ⟨j, p⟩ i => mem_ring_iff.2 ⟨j, p.mono fun _ a => a i⟩⟩
  choose j p using fun i => mem_ring_iff.1 (h i)
  exact ⟨Finset.univ.sup j, (eventually_all.2 p).mono fun k a i => pow_mul_mem_of_le3 hβ (Finset.le_sup (Finset.mem_univ i)) (a i)⟩
theorem integral_ultraMatrix_iff {X : ℕ → Matrix ι ι ℂ} : IsIntegralMatrix2 (ring hs hq hβ) (hProdNonneg3 q X) ↔ ∃ j, ∀* k, IsIntegralMatrix2 (O k) (β k ^ j • X k) :=
  (Prod.forall.symm.trans (forall_mem_ring_iff (x := fun k (p : ι × ι) => X k p.1 p.2))).trans
    (exists_congr fun _ => eventually_congr (.of_forall fun _ => Prod.forall))
theorem strictIntegral_ultraMatrix_iff (z : ∀ k, β k ≠ 0) {X : ℕ → Matrix ι ι ℂ} : EntriesInMaxIdeal (ring hs hq hβ) (hProdNonneg3 q X) ↔
    ∀ j, ∀* k, X k ∈ scaleChain (O k) (pow_ne_zero j (z k)) := by
  have : ∀ a, (ring hs hq hβ).valuation (q a) < 1 ↔ ∀ j, ∀* k, (O k).valuation (a k) < (O k).valuation (β k ^ j) := fun a => by
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ← ultraproduct_inv hq, mem_ring_iff, ← map_zero q, hq,
      not_exists, ← forall_or_left]
    refine forall_congr' fun j => ?_
    rw [← Ultrafilter.eventually_not, ← Ultrafilter.eventually_or]
    refine eventually_congr (.of_forall fun k => ?_)
    rw [← div_lt_one₀ ((Valuation.pos_iff _).2 (pow_ne_zero j (z k))), ← map_div₀, ← ValuationSubring.mem_nonunits_iff,
      ValuationSubring.mem_nonunits_iff_or, div_eq_zero_iff, or_iff_left (pow_ne_zero j (z k)), inv_div]
    rfl
  exact ⟨fun h j => eventually_all.2 fun a => eventually_all.2 fun b => (this _).1 (h a b) j,
    fun h a b => (this _).2 fun j => (h j).mono fun _ p => p a b⟩

set_option maxHeartbeats 800000 in
include hs in
theorem exists_lower_unitriangular_index (hCore14 : ToralNormalizerStability) {J} (hIndexJ : J ∈ periodPoints2 L) {U : ℕ → Condition n ℂ} (d : ∀ k, Loc L ι c₀ (O k) (β k) (U k)) (s : ∀ k, (d k).SpannedByBounded)
    (hQ : ∀ r : ℚ, ∀* k, β k * r ∈ O k) : ∃ k, DualityCondition L (O k) (β k ^ (k + 1)) (U k) := by_contra fun h => by
  simp only [DualityCondition, not_exists, not_forall] at h
  choose x x1 scaled_C_zero_add_beta_le_C_zero_aux hNonzeroRow using h
  have hβ := fun k => (d k).wittVariables.1
  have z : ∀ k, β k ≠ 0 := fun k z => hNonzeroRow k fun i => by simp [z]
  have := charZero_of_injective_ringHom (q.comp (Pi.constRingHom ℕ ℂ)).injective
  have := curve_valuation_ratio_cases hs
  replace hQ : ∀ r : ℚ, (r : K) ∈ ring hs hq hβ := fun r =>
    ⟨_, ⟨1, by simpa using hQ r⟩, map_ratCast (q.comp (Pi.constRingHom ℕ ℂ)) r⟩
  have := charZero_of_injective_ringHom ((IsLocalRing.residue _).comp ((Rat.castHom K).codRestrict _ hQ)).injective
  have s1 : ∀ {M : Type} [MulAction ℂ M] k j (a : M), β k • β k ^ j • a = β k ^ (j + 1) • a := fun k j a => by
    rw [pow_succ', mul_smul]
  refine (forall_mem_ring_iff (hs := hs) (hq := hq) (hβ := hβ) (x := x)).not.2 (fun ⟨j, h⟩ => ?_) fun i => by_contra fun ht => ht ?_
  · obtain ⟨k, a, b⟩ := (h.and (Nat.hyperfilter_le_atTop (eventually_ge_atTop j))).exists
    exact hNonzeroRow k fun i => pow_mul_mem_of_le3 hβ (Nat.le_succ_of_le b) (a i)
  choose 𝔱 t1 t2 hEstimate13 using fun k => (d k).tor.2.2
  choose f f1 f2 using fun k => exists_fin_spanning_family2 (S := {z ∈ (d k).Z | residualTerm2 c₀ (ad L ℂ z)}) ⟨zero_mem _, by
    rw [residualTerm2, ← Finset.mul_prod_erase _ _ (a := 0) (by simp), map_mul]; simp [ad_zero]⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Vec2 n K →ₗ[K] Matrix ι ι K, ∀ y, ρ (u q y) = hProdNonneg3 q fun k => (d k).ρ (y k) :=
    ⟨Fintype.linearCombination K fun p => hProdNonneg3 q fun k => (d k).ρ (Pi.single p 1), fun y => (ultraMatrix_sum_smul q y _).trans
      (congrArg _ (funext fun k => by simp only [← map_smul, ← map_sum, ← pi_eq_sum_univ']))⟩
  let g : (∀ k, (d k).Γ) →* GL (Fin n) K × GL ι K := .prod
    (MonoidHom.toHomUnits ⟨⟨fun γ => hProdNonneg3 q fun k => (γ k).1.1, map_one (hProdNonneg3 q)⟩, fun _ _ => map_mul (hProdNonneg3 q) _ _⟩)
    (MonoidHom.toHomUnits ⟨⟨fun γ => hProdNonneg3 q fun k => (γ k).1.2, map_one (hProdNonneg3 q)⟩, fun _ _ => map_mul (hProdNonneg3 q) _ _⟩)
  refine one_mul (u q x i) ▸ ultralimitFiltration (hs := IsLocalRing.residue_surjective) hCore14 hIndexJ hQ ht (c₀ := c₀) ⟨intStep hs (d · |>.Z),
    intStep hs (d · |>.𝔢), intStep hs (d · |>.𝔰), fun χ => hProdNonneg3 q fun k => (d k).e χ, ρ, g.range, ⟨⟨semisimple_ultraSubspace hq (d · |>.hCompatible13.hSignSq.1),
      semisimple_ultraSubspace hq (d · |>.hCompatible13.hSignSq.2.1), semisimple_ultraSubspace hq (d · |>.hCompatible13.hSignSq.2.2.1), (intStep_mono (d · |>.hCompatible13.hSignSq.2.2.2)).trans ultraSubspace_sup.ge⟩,
      ?_, ?_, (ultraVector_surjective hs).forall.2 fun a => ?_⟩, ⟨.map _ ⟨⟨fun χ => funext fun k => (d k).tor.1.idem χ, fun χ ψ e =>
        funext fun k => (d k).tor.1.ortho e⟩, funext fun k => (Finset.sum_apply k _ _).trans (d k).tor.1.complete⟩,
      fun χ => (congrArg (IsIntegralMatrix2 _) (one_smul K _)).mpr <| integral_ultraMatrix_iff.2 ⟨1, .of_forall fun k => (pow_one (β k)).symm ▸ (d k).tor.2.1 χ⟩, intStep hs 𝔱,
      intStep_mono t1, ?_, ?_⟩, ⟨one_mem _, ?_⟩, ⟨?_, ?_⟩, ?_⟩ (show IsInvariantFamily _ (fun γ : g.range => γ.1.2.1) (ρ '' intStep hs U)
        from fun W => ?_) _ ⟨x, .of_forall x1, rfl⟩ ?_ i
  · rw [ultraSubspace_sup, ultraSubspace_sup]
    constructor <;> rintro _ ⟨a, p, rfl⟩
    exacts [(commutesWith_ultraSubspace_iff hq).2 (p.mono fun k => (d k).hCompatible13.stabilizer_proj_eq_of_cond_indep.1 _), (commutesWith_ultraSubspace_iff hq).2 (p.mono fun k => (d k).hCompatible13.stabilizer_proj_eq_of_cond_indep.2 _)]
  · rintro _ ⟨a, p, rfl⟩
    obtain ⟨c, e⟩ := (p.mono fun k m => f2 k _ ((d k).hCompatible13.int m)).choice
    rw [← (ultraproduct_eq_iff hq (x := ∑ i, (c · i) • (f · i))).2 (e.mono fun k a =>
      (Finset.sum_apply k _ fun i => (c · i) • (f · i)).trans a), map_sum]
    refine sum_mem fun i _ => map_smulₛₗ (u q) _ _ ▸ Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨_, .of_forall fun k => (f1 k i).1, rfl⟩, (congrArg (residualTerm2 c₀) (ad_ultraVector_eq q (f · i))).mpr ?_⟩)
    exact (aeval_ringHom_map (hProdNonneg3 q) (fun k => ad L ℂ (f k i)) (integerRangePoly c₀)).trans ((congrArg (hProdNonneg3 q) (funext fun k =>
      (aeval_ringHom_map (Pi.evalRingHom (fun _ => SquareMatrix n ℂ) k) (fun k => ad L ℂ (f k i)) _).symm.trans (f1 k i).2)).trans (map_zero _))
  · rw [ultraSubspace_sup, ultraSubspace_sup, commutesWith_ultraSubspace_iff hq, commutesWith_ultraSubspace_iff hq]
    exact fun p => p.mono fun k => (d k).hCompatible13.fx _
  · rintro _ ⟨a, p, rfl⟩ c
    exact ⟨a, ((commutesWith_ultraSubspace_iff hq).1 c).mp (p.mono fun k => t2 k _), rfl⟩
  · rw [ultraSubspace_sup]
    rintro _ ⟨a, p, rfl⟩
    obtain ⟨c, e⟩ := (p.mono fun k m => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hEstimate13 k _ m)).choice
    exact (Submodule.mem_span_range_iff_exists_fun K).2 ⟨u q c, (ultraMatrix_sum_smul q c _).trans (((ultraMatrix_eq_iff hq).2 e).trans (ad_ultraVector_eq q a).symm)⟩
  · rintro _ ⟨y, p, rfl⟩ h
    choose a a1 a2 a3 using fun k => exists_maximal_valuation_element (O := O k) LinearMap.id (fun _ h => h) (d k).𝔢
      (dotProductBilin ℂ ℂ (y k) ∘ₗ (killingMatrix2 L ℂ).mulVecLin)
    obtain ⟨j, r⟩ := mem_ring_iff.1 (killing_pairing_ultra q y a ▸ h _ ⟨a, .of_forall a1, rfl⟩ (forall_mem_ring_iff.2 ⟨0, .of_forall (by simpa using a2)⟩))
    exact (congrArg (Support2 _) (one_smul K _)).mpr <| forall_mem_ring_iff.2 ⟨j + 1, p.mp (r.mono fun k v w => s1 k j (y k) ▸ (d k).wittVariables.2 _
      (Submodule.smul_mem _ _ w) fun b m l => smul_dotProduct (β k ^ j) (y k) _ ▸ a3 k _ v b m l)⟩
  · rintro _ ⟨a, p, rfl⟩ _ ⟨b, r, rfl⟩ e
    rw [hρ, hρ, ultraMatrix_eq_iff hq] at e
    exact (ultraproduct_eq_iff hq).2 (e.mp (r.mp (p.mono fun k v w => (d k).rep.1 v w)))
  · rintro _ ⟨y, p, rfl⟩
    rw [one_smul, hρ]
    have v := fun j => p.mono fun k w => (d k).rep.2 _ (Submodule.smul_mem _ (β k ^ j) w)
    simp only [map_smul, s1] at v
    refine ⟨?_, fun h => (forall_mem_ring_iff.1 h).elim fun j r => integral_ultraMatrix_iff.2 ⟨j + 1, r.mp ((v j).mono fun k w => w.2.1)⟩, fun h => ?_⟩
    · rintro _ ⟨b, r, rfl⟩
      rw [Lie.monoElt, ad_mulVec_ultraVector, hρ, hρ, ← map_mul, ← map_mul, ← map_sub, ultraMatrix_eq_iff hq]
      exact r.mp (p.mono fun k w => ((d k).rep.2 _ w).1 _)
    choose A a1 a2 a3 using fun k => exists_maximal_valuation_element (O := O k) (κ := ι × ι) (LinearMap.pi fun p => entryLinearMap ℂ ℂ p.1 p.2)
      (fun _ h => Matrix.ext fun i j => congrFun h (i, j)) ((U k).map (d k).ρ)
      (traceLinearMap ι ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ ((d k).ρ (y k)))
    choose a a1 e using a1
    obtain rfl := funext e
    have := h _ ⟨a, .of_forall a1, rfl⟩
    rw [hρ, trace_ultraMatrix_mul] at this
    obtain ⟨j, r⟩ := mem_ring_iff.1 (this (integral_ultraMatrix_iff.2 ⟨0, .of_forall fun k i j => mul_mem (pow_mem (hβ k) 0) (a2 k (i, j))⟩))
    exact integral_ultraMatrix_iff.2 ⟨j + 1, r.mp ((v j).mono fun k w r => w.2.2 fun b m l => by
      rw [smul_mul_assoc, trace_smul]; exact a3 k _ r _ ⟨b, m, rfl⟩ fun p => l p.1 p.2)⟩
  · rintro _ ⟨γ, rfl⟩
    have v := fun k => (d k).grp _ (γ k).2
    refine ⟨integral_ultraMatrix_iff.2 ⟨0, .of_forall (by simpa using fun k => (v k).1)⟩,
      integral_ultraMatrix_iff.2 ⟨0, .of_forall (by simpa using fun k => (v k).2.1)⟩, ?_⟩
    rintro _ ⟨y, p, rfl⟩
    change hProdNonneg3 q _ *ᵥ _ ∈ _ ∧ (_ → hProdNonneg3 q _ *ᵥ _ ∈ _) ∧ hProdNonneg3 q _ * _ = ρ (hProdNonneg3 q _ *ᵥ _) * hProdNonneg3 q _
    rw [ultraMatrix_mulVec, hρ, hρ, ultraSubspace_sup, mem_intStep_iff hq, mem_intStep_iff hq, mem_intStep_iff hq, ← map_mul, ← map_mul, ultraMatrix_eq_iff hq, ← Ultrafilter.eventually_imp,
      ← eventually_and, ← eventually_and]
    exact p.mono fun k => (v k).2.2 _
  · obtain ⟨e, e1, e2⟩ := hom_isSaturated (ring hs hq (β := 1) fun k => one_mem (O k)) LinearMap.id (fun _ h => h) W
    obtain ⟨E, hE⟩ : ∃ E, hProdNonneg3 q E = (of e)ᵀ := (hs.comp_left.comp_left (of e)ᵀ).elim fun E r =>
      ⟨fun k => of fun i j => E i j k, Matrix.ext (congrFun₂ r)⟩
    have v : ∀ w, hProdNonneg3 q E *ᵥ w = ∑ p, w p • e p := fun w => hE ▸ (mulVec_transpose _ _).trans (vecMul_eq_sum _ _)
    have v1 := fun w => (v w).symm ▸ sum_mem fun p _ => W.smul_mem (w p) (e1 p).1
    have v2 := fun w m => (v w).trans (e2 w m).symm
    obtain ⟨_, hSpec⟩ := (integral_ultraMatrix_iff (hs := hs) (hq := hq) (β := 1) (hβ := fun k => one_mem (O k)) (X := E)).1
      (by rw [hE]; exact fun i j => (e1 j).2 i)
    simp only [Pi.one_apply, one_pow, one_smul] at hSpec
    have k : ∀ X, (1 - hProdNonneg3 q E) * hProdNonneg3 q X * hProdNonneg3 q E = hProdNonneg3 q ((1 - E) * X * E) := fun X => by
      rw [map_mul, map_mul, map_sub, map_one]
    refine ⟨_, integral_ultraMatrix_iff.2 ⟨0, by simpa using hSpec⟩, v1, v2, g.rangeRestrict_surjective.comp_left.forall.2 fun σ a => ?_⟩
    rintro _ ⟨_, ⟨y, p, rfl⟩, rfl⟩ l
    rw [hρ] at l ⊢
    obtain ⟨j, l⟩ := integral_ultraMatrix_iff.1 l
    rw [k]
    refine (strictIntegral_ultraMatrix_iff z).2 fun j' => ?_
    filter_upwards [p, l, hSpec, (ultraMatrix_eq_iff hq (X := E * E)).1 ((map_mul _ _ _).trans (ext_iff_mulVec.2 fun w =>
      (mulVec_mulVec _ _ _).symm.trans (v2 _ (v1 w)))), eventually_forall_of_choice (P := fun k (γ : (d k).Γ) => ∃ i,
        (1 - E k) * ((σ i k)⁻¹ * γ).1.2.1 * E k ∈ scaleChain (O k) (pow_ne_zero (j + 1 + j') (z k)) ∧
        (1 - E k) * (γ⁻¹ * σ i k).1.2.1 * E k ∈ scaleChain (O k) (pow_ne_zero (j + 1 + j') (z k))) fun γ => by
      obtain ⟨i, a⟩ := a (g.rangeRestrict γ)
      simp only [Function.comp, ← map_inv, ← map_mul] at a
      exact (((strictIntegral_ultraMatrix_iff z).1 ((congrArg (EntriesInMaxIdeal _) (k fun k => (((σ i)⁻¹ * γ) k).1.2)).mp a.1) _).and ((strictIntegral_ultraMatrix_iff z).1
        ((congrArg (EntriesInMaxIdeal _) (k fun k => ((γ⁻¹ * σ i) k).1.2)).mp a.2) _)).mono fun k a => ⟨i, a⟩] with k p l hSpec hRepCompat a i j₁
    obtain ⟨i₀, ht⟩ := not_forall.1 (hNonzeroRow k)
    have := offDiagonal_mem_scaleChain (d k) (s k) _ ht hSpec hRepCompat (σ · k) a _ (Submodule.smul_mem _ _ p) (map_smul (d k).ρ _ _ ▸ l) i j₁
    rw [map_smul, s1, mul_smul_comm, smul_mul_assoc, pow_add _ _ j', Matrix.smul_apply, smul_eq_mul, map_mul, map_mul] at this
    exact lt_of_mul_lt_mul_left' this
  rintro _ ⟨a, p, rfl⟩ h
  exact killing_pairing_ultra q x a ▸ mem_ring_iff.2 ((forall_mem_ring_iff.1 h).imp fun j r => r.mp (p.mono fun k v w => by
    simpa [mulVec_smul] using scaled_C_zero_add_beta_le_C_zero_aux k _ (Submodule.smul_mem _ (β k ^ j) v) w))

omit hq in
theorem jacobson_etale_lifts_localize (hCore14 : ToralNormalizerStability) : jacobsonEtaleLiftsUnderLocalization := fun n L ι _ _ c₀ ⟨_, hIndexJ⟩ => by_contra fun h => by
  simp only [not_exists, not_forall] at h
  choose O β U d s h using fun k => h (k + 1)
  refine (exists_lower_unitriangular_index (q := Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)) (hs := Quotient.mk_surjective) (hq := fun _ _ => Germ.coe_eq)
    hCore14 hIndexJ (fun k => up (d k) (natCast_mem _ (k + 1).factorial)) (fun k Γ a b c e x p q => mul_smul (_ : ℂ) (β k)
      ((d k).ρ x) ▸ Submodule.smul_mem _ (⟨_, natCast_mem _ _⟩ : O k) (s k Γ a b c e x p q)) fun r => Nat.hyperfilter_le_atTop
        ((eventually_ge_atTop r.den).mono fun k l => ?_)).elim h
  obtain ⟨m, e⟩ := Nat.dvd_factorial r.den_pos (Nat.le_succ_of_le l)
  rw [e, show ((r.den * m : ℕ) : ℂ) * β k * r = m * β k * r.num by
    rw [← Rat.cast_intCast r.num, ← Rat.mul_den_eq_num]; push_cast; ring]
  exact mul_mem (mul_mem (natCast_mem _ _) (d k).wittVariables.1) (intCast_mem _ _)

end PureShimura2.BinaryPolynomial2.W
