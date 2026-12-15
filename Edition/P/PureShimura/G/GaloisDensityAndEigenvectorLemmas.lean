/- Reading edition
Collects tools on fields fixed by all complex automorphisms, dense subrings and subgroups,
vectors with ε³ = −ε, integer relation matrices, and joint eigenvectors of commuting
matrices, including exponentials acting on eigenvectors.
-/

import P.PureShimura.M.MatrixExponentialProperties

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace PureShimura2.scaleFactor5.SpecialPointStructure
open Matrix Complex Filter Topology
variable {n : ℕ}

theorem rational_of_galois_fixed (a2 : Siegel2.F.GaloisTransitivity) {c : ℂ} (h : ∀ σ : ℂ ≃+* ℂ, σ c = c) : ∃ q : ℚ, (q : ℂ) = c := by
  obtain ⟨-, a, b⟩ := a2 (Rat.castHom ℂ).fieldRange (Set.countable_range (Rat.castHom ℂ)).to_subtype
  have al := a c ((Set.countable_singleton c).mono (by rintro _ ⟨σ, -, rfl⟩; exact h σ))
  have x : ∀ i, IsAlgebraic (Rat.castHom ℂ).fieldRange (![1, c] i) := Fin.forall_fin_two.2 ⟨isAlgebraic_one, al⟩
  obtain ⟨d, σ, -, -, ⟨L, _, l1, hL⟩, s2⟩ := b (Fin 2) ![1, c] (by simp) fun i j => (x j).mul (x i).inv
  have : d ≤ 1 := Fin.subsingleton_iff_le_one.1 ⟨fun i j => s2 i j ⟨1, one_ne_zero, funext
    (Fin.forall_fin_two.2 ⟨by simp, by simp [h]⟩)⟩⟩
  obtain rfl := IntermediateField.finrank_eq_one_iff.1 (le_antisymm (l1.trans this) Module.finrank_pos)
  obtain ⟨⟨_, q, rfl⟩, e⟩ := IntermediateField.mem_bot.1 (hL 0 1)
  exact ⟨q, e.trans (div_one c)⟩
theorem isAlgebraic_of_countable_orbit (a2 : Siegel2.F.GaloisTransitivity) {c : ℝ} {S : Set ℂ} (s : S.Countable) (h : ∀ σ : ℂ ≃+* ℂ, σ c ∈ S) : IsAlgebraic ℚ c := by
  refine IsAlgebraic.of_ringHom_of_comp_eq (Rat.castHom ℂ).rangeRestrictField ofRealHom ((a2 (Rat.castHom ℂ).fieldRange
    (Set.countable_range (Rat.castHom ℂ)).to_subtype).2.1 c (s.mono ?_)) ?_ ofReal_injective (RingHom.ext_rat _ _)
  · rintro _ ⟨σ, -, rfl⟩; exact h σ
  · rintro ⟨_, q, rfl⟩; exact ⟨q, rfl⟩

section
variable {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [PreconnectedSpace G]
theorem mem_of_open_subgroup_nhds (H : AddSubgroup G) {x : G} (h : (H : Set G) ∈ 𝓝 x) (g : G) : g ∈ H := by
  have o := H.isOpen_of_mem_nhds h
  exact Set.eq_univ_iff_forall.1 (IsClopen.eq_univ ⟨H.isClosed_of_isOpen o, o⟩ ⟨0, H.zero_mem⟩) g
end

section
variable {Y : Type} [Fintype Y]
theorem of_local_separation (K : Subring (Y → ℝ)) (q : ∀ r : ℚ, (fun _ => (r : ℝ)) ∈ K) (s : ∀ a b, a ≠ b → ∃ f ∈ K, f a ≠ f b) :
    Dense (K : Set (Y → ℝ)) := by
  have c : ∀ r : ℝ, (fun _ => r) ∈ K.topologicalClosure := fun r => map_mem_closure (f := fun (r : ℝ) (_ : Y) => r)
    (by fun_prop) (Rat.denseRange_cast r) (by rintro _ ⟨r, rfl⟩; exact q r)
  have s' : ∀ a b, ∃ f ∈ K.topologicalClosure, f a = 1 ∧ (a ≠ b → f b = 0) := fun a b => by
    by_cases e : a = b
    · exact ⟨1, one_mem _, rfl, fun n => (n e).elim⟩
    obtain ⟨f, m, n⟩ := s a b e
    exact ⟨(f - fun _ => f b) * fun _ => (f a - f b)⁻¹, mul_mem (sub_mem (K.le_topologicalClosure m) (c _)) (c _),
      mul_inv_cancel₀ (sub_ne_zero.2 n), fun _ => by simp⟩
  choose f m f1 hAtZero3 using s'
  intro g
  have : g = ∑ a, (fun _ => g a) * ∏ b, f a b := funext fun b => by
    refine Eq.symm ((Finset.sum_apply _ _ _).trans ((Fintype.sum_eq_single b fun a n => ?_).trans ?_))
    · exact mul_eq_zero_of_right _ ((Finset.prod_apply b _ _).trans (Finset.prod_eq_zero (f := fun c => f a c b)
        (Finset.mem_univ b) (hAtZero3 a b n)))
    · simp [f1]
  rw [this]
  exact (sum_mem fun a _ => mul_mem (c _) (prod_mem fun b _ => m a b) : _ ∈ K.topologicalClosure)
theorem lam (K : Subring (Y → ℝ)) (d : Dense (K : Set (Y → ℝ))) (i : ∀ f ∈ K, f⁻¹ ∈ K) : ∃ Λ : AddSubgroup (Y → ℝ),
    Dense (Λ : Set (Y → ℝ)) ∧ ∀ t, t ∈ Λ ↔ (fun a => Real.cos (t a)) ∈ K ∧ (fun a => Real.sin (t a)) ∈ K := by
  let Λ : AddSubgroup (Y → ℝ) :=
    { carrier := {t | (fun a => Real.cos (t a)) ∈ K ∧ (fun a => Real.sin (t a)) ∈ K}
      add_mem' := fun a b => by
        simp only [Set.mem_setOf_eq, Pi.add_apply, Real.cos_add, Real.sin_add]
        exact ⟨sub_mem (mul_mem a.1 b.1) (mul_mem a.2 b.2), add_mem (mul_mem a.2 b.1) (mul_mem a.1 b.2)⟩
      zero_mem' := by
        simp only [Set.mem_setOf_eq, Pi.zero_apply, Real.cos_zero, Real.sin_zero]
        exact ⟨one_mem K, zero_mem K⟩
      neg_mem' := fun a => by
        simp only [Set.mem_setOf_eq, Pi.neg_apply, Real.cos_neg, Real.sin_neg]
        exact ⟨a.1, neg_mem a.2⟩ }
  refine ⟨Λ, mem_of_open_subgroup_nhds Λ.topologicalClosure (mem_of_superset (Metric.ball_mem_nhds 0 Real.pi_pos) fun t ht => ?_),
    fun _ => Iff.rfl⟩
  have e : t = fun a => 2 * Real.arctan (Real.tan (t a / 2)) := funext fun a => by
    have := abs_lt.1 ((norm_le_pi_norm t a).trans_lt (mem_ball_zero_iff.1 ht))
    rw [Real.arctan_tan (by linarith [this.1]) (by linarith [this.2])]; ring
  rw [e]
  refine map_mem_closure (f := fun (b : Y → ℝ) a => 2 * Real.arctan (b a)) (continuous_pi fun a =>
    continuous_const.mul (Real.continuous_arctan.comp (continuous_apply a))) (d _) fun b hb => ?_
  have k := i _ (add_mem (one_mem K) (pow_mem hb 2))
  refine ⟨?_, ?_⟩
  · convert sub_mem (add_mem k k) (one_mem K) using 2 with a
    simp only [Real.cos_two_mul, Real.cos_sq_arctan, Pi.sub_apply, Pi.add_apply, Pi.inv_apply, Pi.pow_apply, Pi.one_apply]
    ring
  · convert mul_mem (add_mem hb hb) k using 2 with a
    rw [Real.sin_two_mul, ← Real.tan_mul_cos (Real.cos_arctan_pos _).ne', Real.tan_arctan, mul_assoc, mul_assoc, ← sq,
      Real.cos_sq_arctan]
    simp only [Pi.mul_apply, Pi.add_apply, Pi.inv_apply, Pi.pow_apply, Pi.one_apply]
    ring
end

theorem degree_blockSum_ge {e : ℂ} (h : e ^ 3 = -e) : e = 0 ∨ e = I ∨ e = -I := by
  have : e * ((e - I) * (e + I)) = 0 := by linear_combination h - e * I_sq
  simpa only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] using this
theorem exp_mul_of_cube_eq_neg {e : ℂ} (h : e ^ 3 = -e) (t : ℝ) : exp (t * e) = 1 + Real.sin t * e + (1 - Real.cos t) * e ^ 2 := by
  obtain rfl | rfl | rfl := degree_blockSum_ge h
  · simp
  · rw [exp_mul_I, I_sq, ofReal_sin, ofReal_cos]; ring
  · rw [mul_neg, ← neg_mul, exp_mul_I, neg_sq, I_sq, ofReal_sin, ofReal_cos, Complex.cos_neg, Complex.sin_neg]; ring
def LaurentPoly (Y : Type) : Type := {ε : Y → ℂ // ∀ a, ε a ^ 3 = -ε a}
theorem hwValid (Y : Type) [Finite Y] : Finite (LaurentPoly Y) := by
  exact (Set.Finite.pi' fun _ : Y => (Set.toFinite ({0, I, -I} : Set ℂ)).subset (t := {e | e ^ 3 = -e})
    fun _ => degree_blockSum_ge).to_subtype
theorem gen {Y P : Type} [Fintype Y] [Finite P] (δ : P → Y → ℂ) : ∃ U : Set (Y → ℝ), IsOpen U ∧ Dense U ∧ ∀ t ∈ U, ∀ p,
    exp (∑ a, t a * δ p a) = 1 → δ p = 0 := by
  have k : ∀ p : {p // δ p ≠ 0}, IsOpen {t : Y → ℝ | exp (∑ a, t a * δ p a) = 1}ᶜ ∧
      Dense {t : Y → ℝ | exp (∑ a, t a * δ p a) = 1}ᶜ := fun p => by
    classical
    obtain ⟨a, ha : _ ≠ (0 : ℂ)⟩ := Function.ne_iff.1 p.2
    generalize δ p = δ at ha
    let H : AddSubgroup (Y → ℝ) :=
      { carrier := {t | exp (∑ a, t a * δ a) = 1}
        add_mem' := fun a b => by
          simp only [Set.mem_setOf_eq, Pi.add_apply, ofReal_add, add_mul, Finset.sum_add_distrib, exp_add] at a b ⊢
          rw [a, b, one_mul]
        zero_mem' := by simp
        neg_mem' := fun a => by
          simp only [Set.mem_setOf_eq, Pi.neg_apply, ofReal_neg, neg_mul, Finset.sum_neg_distrib, exp_neg] at a ⊢
          rw [a, inv_one] }
    refine ⟨(isClosed_eq (by fun_prop) continuous_const).isOpen_compl, interior_eq_empty_iff_dense_compl.1
      (Set.eq_empty_of_forall_notMem fun x hx => ?_)⟩
    have s : ∀ s : ℝ, exp (s * δ a) = 1 := fun s => by
      have : exp _ = 1 := mem_of_open_subgroup_nhds H (mem_interior_iff_mem_nhds.1 hx) (Pi.single a s)
      rwa [Finset.sum_eq_single a (fun b _ n => by simp [n]) (by simp), Pi.single_eq_same] at this
    obtain ⟨j, hj⟩ := exp_eq_one_iff.1 (s 1)
    rw [ofReal_one, one_mul] at hj
    have hjNe : (j : ℂ) ≠ 0 := left_ne_zero_of_mul (hj ▸ ha)
    have := s (2 * j)⁻¹
    rw [hj, show (((2 * j : ℝ)⁻¹ : ℝ) : ℂ) * (j * (2 * Real.pi * I)) = Real.pi * I by push_cast; field_simp,
      exp_pi_mul_I] at this
    norm_num at this
  exact ⟨_, isOpen_iInter_of_finite fun p => (k p).1, dense_iInter_of_isOpen (fun p => (k p).1) fun p => (k p).2,
    fun t ht p e => by_contra fun z => Set.mem_iInter.1 ht ⟨p, z⟩ e⟩
theorem exists_integer_relation_matrix (a2 : Siegel2.F.GaloisTransitivity) {Y : Type} [Fintype Y] {π : ℂ ≃+* ℂ → Y ≃ Y} {b : Y → ℝ}
    (hb : ∀ (σ : ℂ ≃+* ℂ) a, σ (b a) = b (π σ a)) : ∃ N : Matrix Y Y ℤ, (∀ σ a a', N (π σ a) (π σ a') = N a a') ∧
    ∀ ε ε' : LaurentPoly Y, ∑ a, b a * ε.1 a = ∑ a, b a * ε'.1 a ↔ ∀ a', ∑ a, N a a' * (ε.1 a - ε'.1 a) = 0 := by
  classical
  let B := {β : Y → ℝ // ∃ σ : ℂ ≃+* ℂ, ∀ a, σ (b a) = β a}
  have : Finite B := ((Set.finite_range fun g : Y ≃ Y => b ∘ g).subset (t := {β | ∃ σ : ℂ ≃+* ℂ, ∀ a, σ (b a) = β a})
    fun β ⟨σ, h⟩ => ⟨π σ, funext fun a => ofReal_injective ((hb σ a).symm.trans (h a))⟩).to_subtype
  have := Fintype.ofFinite B
  choose q hq using fun p : Y × Y => rational_of_galois_fixed a2 (c := ∑ β : B, β.1 p.1 * β.1 p.2) fun τ => by
    choose v hWitness using fun β : B => show ∃ β' : B, ∀ a, τ (β.1 a) = β'.1 a from β.2.elim fun σ h =>
      ⟨⟨b ∘ π (σ.trans τ), _, hb _⟩, fun a => h a ▸ hb (σ.trans τ) a⟩
    simp only [map_sum, map_mul, hWitness]
    exact ((Finite.injective_iff_bijective (f := v)).1 fun β β' e => Subtype.ext (funext fun a => ofReal_injective (τ.injective
      ((hWitness β a).trans (e ▸ (hWitness β' a).symm))))).sum_comp fun β : B => (β.1 p.1 : ℂ) * β.1 p.2
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
  choose N hN using hd
  have e : ∀ a a', (N (a, a') : ℝ) = d.1 * ∑ β : B, β.1 a * β.1 a' := fun a a' => ofReal_injective (by
    have := congrArg (Rat.cast : ℚ → ℂ) (hN (a, a'))
    rw [zsmul_eq_mul, Rat.cast_mul, hq] at this
    simpa using this)
  refine ⟨of fun a a' => N (a, a'), fun τ a a' => Int.cast_injective (α := ℝ) ?_, fun ε ε' => ?_⟩
  · rw [of_apply, of_apply, e, e]
    exact congrArg _ ((Finite.injective_iff_bijective (f := fun β : B => (⟨β.1 ∘ π τ, β.2.elim fun σ h => ⟨τ.trans σ, fun a =>
      (congrArg σ (hb τ a)).trans (h _)⟩⟩ : B)).1 fun β β' e => Subtype.ext ((π τ).surjective.injective_comp_right
        (congrArg Subtype.val e))).sum_comp fun β : B => β.1 a * β.1 a')
  have z : ∀ e : ℂ, e ^ 3 = -e → ∃ m : ℤ, e = I * m := fun e h => by
    obtain rfl | rfl | rfl := degree_blockSum_ge h
    exacts [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨-1, by simp⟩]
  choose m hm using fun a => show ∃ m : ℤ, ε.1 a - ε'.1 a = I * m from (z _ (ε.2 a)).elim fun j x =>
    (z _ (ε'.2 a)).elim fun j' x' => ⟨j - j', by rw [x, x', Int.cast_sub, mul_sub]⟩
  have k : ∀ a', ∑ a, (N (a, a') : ℝ) * m a = d.1 * ∑ β : B, (∑ a, β.1 a * m a) * β.1 a' := fun a' => by
    simp only [e, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have r : ∀ f : Y → ℝ, ∑ a, (f a : ℂ) * (ε.1 a - ε'.1 a) = 0 ↔ ∑ a, f a * m a = 0 := fun f => by
    simp only [hm, mul_left_comm _ I, ← Finset.mul_sum, mul_eq_zero, I_ne_zero, false_or]
    norm_cast
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp only [← mul_sub, of_apply, ← ofReal_intCast, r, k]
  refine ⟨fun h a' => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun β _ => mul_eq_zero_of_left (β.2.elim fun σ x =>
    ofReal_injective ?_) _), fun h => ?_⟩
  · simpa [x] using congrArg (fun s : ℝ => σ s) h
  · have : ∀ S : B → ℝ, ∑ β, S β * ∑ a, β.1 a * m a = ∑ a', (∑ β, S β * β.1 a') * m a' := fun S => by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 ((this _).trans
      (Finset.sum_eq_zero fun a' _ => mul_eq_zero_of_left ((mul_eq_zero.1 (h a')).resolve_left
        (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero d.2))) _)) ⟨b, .refl ℂ, fun _ => rfl⟩ (Finset.mem_univ _))

section
variable {Y : Type} {h : Y → SquareMatrix n ℂ}
theorem span_eigenvectors_eq_top (c : ∀ a, h a ^ 3 = -h a ∧ ∀ b, h a * h b = h b * h a) :
    Submodule.span ℂ {v | ∃ ε : LaurentPoly Y, ∀ a, h a *ᵥ v = ε.1 a • v} = ⊤ := by
  classical
  obtain ⟨s, hs, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℂ) (Set.range h)).1 (IsNoetherian.noetherian _)
  have k : ∀ s : Finset (SquareMatrix n ℂ), ↑s ⊆ Set.range h → ⊤ ≤ Submodule.span ℂ {v | ∀ a ∈ s, ∃ e : ℂ, a *ᵥ v = e • v} := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ v _ => Submodule.subset_span fun a m => (Finset.notMem_empty a m).elim
    | insert a s _ ih =>
      intro hs
      rw [Finset.coe_insert, Set.insert_subset_iff] at hs
      obtain ⟨⟨a, rfl⟩, hs⟩ := hs
      refine (ih hs).trans (Submodule.span_le.2 fun v hWitness => ?_)
      have p : ∀ x y z e : ℂ, x - z = e * y → y = e * z → e * x = 0 → x • v + y • h a *ᵥ v + z • h a *ᵥ h a *ᵥ v ∈
          Submodule.span ℂ {v | ∀ b ∈ insert (h a) s, ∃ e : ℂ, b *ᵥ v = e • v} := fun x y z e e1 e2 hEig =>
        Submodule.subset_span ((Finset.forall_mem_insert _ _ _).2 ⟨⟨e, by
          have : h a *ᵥ h a *ᵥ h a *ᵥ v = -(h a *ᵥ v) := by
            rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', (c a).1, neg_mulVec]
          simp only [mulVec_add, mulVec_smul, this]
          linear_combination (norm := module) e1 • h a *ᵥ v + e2 • h a *ᵥ h a *ᵥ v - hEig • v⟩, fun b m => by
          obtain ⟨f, hf⟩ := hWitness b m
          obtain ⟨b, rfl⟩ := hs m
          have : ∀ u, h b *ᵥ h a *ᵥ u = h a *ᵥ h b *ᵥ u := fun u => by rw [mulVec_mulVec, (c b).2, mulVec_mulVec]
          exact ⟨f, by simp only [mulVec_add, mulVec_smul, this, hf]; module⟩⟩)
      rw [SetLike.mem_coe]
      convert add_mem (add_mem (p 1 0 1 0 (by ring) (by ring) (by ring)) (p 0 (-I / 2) (-1 / 2) I
        (by linear_combination I_sq / 2) (by ring) (by ring))) (p 0 (I / 2) (-1 / 2) (-I)
        (by linear_combination I_sq / 2) (by ring) (by ring)) using 1
      module
  refine top_le_iff.1 ((k s hs).trans (Submodule.span_mono fun v hWitness => ?_))
  obtain rfl | v0 := eq_or_ne v 0
  · exact ⟨⟨0, by simp⟩, by simp⟩
  have m : ∀ a ∈ Submodule.span ℂ (s : Set (SquareMatrix n ℂ)), ∃ e : ℂ, a *ᵥ v = e • v := fun a m => by
    induction m using Submodule.span_induction with
    | mem a m => exact hWitness a m
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ x y => exact x.elim fun e x => y.elim fun f y => ⟨e + f, by rw [add_mulVec, x, y, add_smul]⟩
    | smul r a _ x => exact x.elim fun e x => ⟨r * e, by rw [smul_mulVec, x, smul_smul]⟩
  choose ε hε using fun a => m (h a) (e ▸ Submodule.subset_span ⟨a, rfl⟩)
  refine ⟨⟨ε, fun a => smul_left_injective ℂ v0 ?_⟩, hε⟩
  have := congrArg (· *ᵥ v) (c a).1
  simp only [pow_three, ← mulVec_mulVec, hε, mulVec_smul, neg_mulVec] at this
  linear_combination (norm := module) this
theorem matrix_eq_of_eq_on_joint_eigenvectors (c : ∀ a, h a ^ 3 = -h a ∧ ∀ b, h a * h b = h b * h a) {M M' : SquareMatrix n ℂ}
    (e : ∀ (ε : LaurentPoly Y) v, (∀ a, h a *ᵥ v = ε.1 a • v) → M *ᵥ v = M' *ᵥ v) : M = M' := by
  exact toLin'.injective (LinearMap.ext_on (span_eigenvectors_eq_top c) fun v ⟨ε, hWitness⟩ => e ε v hWitness)
theorem finite_of_injective_commuting (c : ∀ a, h a ^ 3 = -h a ∧ ∀ b, h a * h b = h b * h a) (i : Function.Injective h) : Finite Y := by
  obtain ⟨s, hs, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℂ)
    {v | ∃ ε : LaurentPoly Y, ∀ a, h a *ᵥ v = ε.1 a • v}).1 (IsNoetherian.noetherian _)
  choose ε hε using fun v : s => hs v.2
  have := hwValid s
  refine Finite.of_injective (β := LaurentPoly s) (fun a => ⟨fun v => (ε v).1 a, fun v => (ε v).2 a⟩) fun a b k => i
    (toLin'.injective (LinearMap.ext_on (e.symm.trans (span_eigenvectors_eq_top c)) fun v hWitness => ?_))
  exact (hε ⟨v, hWitness⟩ a).trans ((congrArg (fun x : LaurentPoly s => x.1 ⟨v, hWitness⟩ • v) k).trans (hε ⟨v, hWitness⟩ b).symm)
theorem adjoin_eq_ev [Finite Y] (c : ∀ a, h a ^ 3 = -h a ∧ ∀ b, h a * h b = h b * h a) {A B : SquareMatrix n ℚ} {f g : LaurentPoly Y → ℂ}
    (i : ∀ ε ε', f ε = f ε' → g ε = g ε') (e : ∀ (ε : LaurentPoly Y) v, (∀ a, h a *ᵥ v = ε.1 a • v) →
      A.map (Rat.cast : ℚ → ℂ) *ᵥ v = f ε • v ∧ B.map (Rat.cast : ℚ → ℂ) *ᵥ v = g ε • v) :
    Algebra.adjoin ℚ {B} ≤ Algebra.adjoin ℚ {A} := by
  classical
  have := hwValid Y
  obtain ⟨ψ, h1⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero' ℂ)
  have r : ∀ (c : ℂ) (C : SquareMatrix n ℚ), (c • C.map (Rat.cast : ℚ → ℂ)).map ψ = ψ c • C := fun c C => Matrix.ext fun i j => by
    show ψ (c * (C i j : ℚ)) = ψ c * C i j
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  have k : ∀ q : Polynomial ℂ, ∃ M : SquareMatrix n ℂ, M.map ψ ∈ Algebra.adjoin ℚ {A} ∧
      ∀ (μ : ℂ) v, A.map (Rat.cast : ℚ → ℂ) *ᵥ v = μ • v → M *ᵥ v = q.eval μ • v := fun q => by
    induction q using Polynomial.induction_on' with
    | add p q x y =>
      obtain ⟨M, x, x'⟩ := x
      obtain ⟨N, y, y'⟩ := y
      exact ⟨M + N, Matrix.map_add ψ (map_add ψ) M N ▸ add_mem x y, fun μ v e => by
        rw [add_mulVec, x' μ v e, y' μ v e, Polynomial.eval_add, add_smul]⟩
    | monomial k c =>
      refine ⟨c • (A ^ k).map (Rat.cast : ℚ → ℂ), r c _ ▸ Subalgebra.smul_mem _ (pow_mem (Algebra.self_mem_adjoin_singleton
        ℚ A) k) _, fun μ v e => ?_⟩
      rw [smul_mulVec, Polynomial.eval_monomial, ← smul_smul]
      congr 1
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ', show (A ^ k * A).map (Rat.cast : ℚ → ℂ) = _ from
          Matrix.map_mul (f := Rat.castHom ℂ), ← mulVec_mulVec, ← smul_smul, ← ih, ← mulVec_smul, ← e]; rfl
  obtain ⟨q, hq⟩ := (Polynomial.exists_eval_eq_iff f g).2 i
  obtain ⟨M, m, m'⟩ := k q
  obtain rfl : (1 : ℂ) • B.map (Rat.cast : ℚ → ℂ) = M := matrix_eq_of_eq_on_joint_eigenvectors c fun ε v hWitness => by
    rw [one_smul, (e ε v hWitness).2, m' _ v (e ε v hWitness).1, hq]
  rw [r, h1, one_smul] at m
  exact Algebra.adjoin_le (Set.singleton_subset_iff.2 m)
end

theorem exp_mulVec_of_eigenvector2 (A : SquareMatrix n ℝ) {e : ℂ} {v : Vec2 n ℂ} (h : A.map ofReal *ᵥ v = e • v) :
    (NormedSpace.exp A).map ofReal *ᵥ v = exp e • v := by
  let φ : SquareMatrix n ℝ →ₐ[ℝ] SquareMatrix n ℂ := ofRealAm.mapMatrix
  have k : ∀ k : ℕ, φ A ^ k *ᵥ v = e ^ k • v := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, show φ A *ᵥ v = _ from h, smul_smul, pow_succ]
  have s : HasSum (fun j : ℕ => φ ((j.factorial⁻¹ : ℝ) • A ^ j) *ᵥ v) (φ (NormedSpace.exp A) *ᵥ v) :=
    (N.MatrixExponential.tensorEval A).map ((mulVec.addMonoidHomLeft v).comp φ.toRingHom.toAddMonoidHom)
      ((continuous_id.matrix_map continuous_ofReal).matrix_mulVec continuous_const)
  refine s.unique ?_
  rw [Complex.exp_eq_exp_ℂ]
  simpa only [map_smul, map_pow, smul_mulVec, k, smul_assoc] using
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) e).smul_const v

end PureShimura2.scaleFactor5.SpecialPointStructure
