/- Reading edition
Shows a filtration of a real Lie algebra compatible with a Cartan involution splits into
orthogonal graded pieces, and constructs an involution-negated element acting on each
piece by its integer degree.
-/

import P.PureShimura.C.CartanInvolutionPositiveForm

set_option autoImplicit false

noncomputable section
namespace PureShimura2.N.A
open Module Submodule
variable {G : Type} [LieRing G] [LieAlgebra ℝ G]

theorem exists_pow_eval_lower_bound {κ : Type} {g : κ → Submodule ℝ G} (i : iSupIndep g) (t : ⨆ c, g c = ⊤) (φ : κ → G →ₗ[ℝ] G) :
    ∃ Φ : G →ₗ[ℝ] G, ∀ c, ∀ x ∈ g c, Φ x = φ c x := by
  classical
  have h := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top i t
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap g) h
  refine ⟨DirectSum.toModule ℝ κ G (fun c => φ c ∘ₗ (g c).subtype) ∘ₗ e.symm.toLinearMap, fun c x hx => ?_⟩
  have : e.symm x = DirectSum.lof ℝ κ (fun c => g c) c ⟨x, hx⟩ := e.symm_apply_eq.2
    (DirectSum.coeLinearMap_of g c ⟨x, hx⟩).symm
  simp [this]

theorem linearMap_eq_of_eq_on_iSup {κ M : Type} [AddCommGroup M] [Module ℝ M] {g : κ → Submodule ℝ G} (t : ⨆ c, g c = ⊤) {A B : G →ₗ[ℝ] M}
    (h : ∀ c, ∀ x ∈ g c, A x = B x) (x : G) : A x = B x :=
  (t.ge.trans (iSup_le h : _ ≤ LinearMap.eqLocus A B)) mem_top

structure TriBits (W : ℤ → Submodule ℝ G) : Prop where
  anti : Antitone W
  extremes : ∃ B, W B = ⊥ ∧ W (-B) = ⊤
  monoElt : ∀ b c, ∀ x ∈ W b, ∀ y ∈ W c, ⁅x, y⁆ ∈ W (b + c)
def IsGradingElement (W : ℤ → Submodule ℝ G) (H : G) : Prop := ∀ b : ℤ, ∀ x ∈ W b, ⁅H, x⁆ - (b : ℝ) • x ∈ W (b + 1)

namespace TriBits
variable {W : ℤ → Submodule ℝ G} (F : TriBits W) {H X x : G}
include F
theorem exists_compatible_lift3 {P : Submodule ℝ G} (h : ∀ b, ∀ x ∈ W b, ∃ v ∈ P, x - v ∈ W (b + 1)) : P = ⊤ := by
  obtain ⟨B, h1, h2⟩ := F.extremes
  have : ∀ k : ℕ, W (B - k) ≤ P := fun k => by
    induction k with
    | zero => simp [h1]
    | succ k ih =>
      intro x hx
      obtain ⟨v, a, b⟩ := h _ x hx
      simpa using add_mem (ih (F.anti (by push_cast; omega) b)) a
  exact top_le_iff.1 (h2.ge.trans ((F.anti (by omega)).trans (this (2 * B).toNat)))

theorem indexWeight (s : IsGradingElement W H) (x0 : x ≠ 0) {c : ℝ} (h : ⁅H, x⁆ = c • x) : ∃ b : ℤ, c = b ∧ ∀ b', x ∈ W b' ↔ b' ≤ b := by
  obtain ⟨B, h1, h2⟩ := F.extremes
  obtain ⟨b, a1, a2⟩ := Int.exists_greatest_of_bdd (P := fun b => x ∈ W b)
    ⟨B, fun b hb => le_of_not_ge fun k => x0 (h1.le (F.anti k hb))⟩ ⟨-B, h2.ge trivial⟩
  refine ⟨b, by_contra fun n => ?_, fun b' => ⟨a2 b', fun k => F.anti k a1⟩⟩
  have := s b x a1
  rw [h, ← sub_smul, smul_mem_iff _ (sub_ne_zero.2 n)] at this
  have := a2 _ this
  omega

theorem mem_and_eq_zero_of_eigen (s : IsGradingElement W H) {b : ℤ} (h : ⁅H, x⁆ = (b : ℝ) • x) : x ∈ W b ∧ (x ∈ W (b + 1) → x = 0) := by
  by_cases x0 : x = 0
  · exact ⟨x0 ▸ zero_mem _, fun _ => x0⟩
  obtain ⟨b', e, k⟩ := F.indexWeight s x0 h
  obtain rfl := Int.cast_injective e
  exact ⟨(k b).2 le_rfl, fun m => absurd ((k _).1 m) (by omega)⟩

theorem degree_closure_realization {z : G} (h : z ∈ W 0) (b : ℤ) : IsAdInvariant z (W b) := fun x hx => by simpa using F.monoElt 0 b z h x hx
theorem w0 (s : IsGradingElement W H) (h : ⁅H, x⁆ = 0) : x ∈ W 0 := (F.mem_and_eq_zero_of_eigen s (by simpa using h)).1

variable [FiniteDimensional ℝ G]
theorem isDiagonalizable (s : IsGradingElement W H) : IsDiagonalizable H := F.exists_compatible_lift3 fun b x hx => by
  have st : ∀ v ∈ W (b + 1), (ad H - (b : ℝ) • 1) v ∈ W (b + 1) := fun v hWitness => s b v (F.anti (by omega) hWitness)
  obtain ⟨v, hWitness⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero ((ad H - (b : ℝ) • 1).restrict st)).2
    fun v hWitness => Subtype.ext ((F.mem_and_eq_zero_of_eigen s (sub_eq_zero.1 (congrArg Subtype.val hWitness))).2 v.2)) ⟨_, s b x hx⟩
  have e : ⁅H, v.1⁆ - (b : ℝ) • v.1 = ⁅H, x⁆ - (b : ℝ) • x := congrArg Subtype.val hWitness
  refine ⟨x - v, mem_iSup_of_mem (b : ℝ) (mem_realSpan_adjoin.2 ?_), by simp⟩
  rw [lie_sub]
  linear_combination (norm := module) -e

theorem conj (s : IsGradingElement W H) (s' : IsGradingElement W X) : ∃ u : G ≃ₗ[ℝ] G, (∀ x y, u ⁅x, y⁆ = ⁅u x, u y⁆) ∧
    (∀ x, u ⁅H, x⁆ = ⁅X, u x⁆) ∧ ∀ S, IsAdInvariant H S → IsAdInvariant X S → S.map u.toLinearMap = S := by
  classical
  choose π hπ using fun c : ℝ => exists_pow_eval_lower_bound (g := ev X) (ad X).eigenspaces_iSupIndep (F.isDiagonalizable s') fun c' => if c' = c then 1 else 0
  obtain ⟨u, hu⟩ := exists_pow_eval_lower_bound (g := ev H) (ad H).eigenspaces_iSupIndep (F.isDiagonalizable s) π
  have p1 : ∀ c S, IsAdInvariant X S → S ≤ (S ⊓ ev X c).comap (π c) := fun c S st => le_of_eigen_mem (F.isDiagonalizable s') st fun c' x a b => by
    rw [mem_comap, hπ c c' x (mem_realSpan_adjoin.2 b)]
    split_ifs with k
    exacts [⟨a, mem_realSpan_adjoin.2 (k ▸ b)⟩, zero_mem _]
  have u1 : ∀ c, ∀ x ∈ ev H c, ⁅X, u x⁆ = c • u x := fun c x h =>
    hu c x h ▸ mem_realSpan_adjoin.1 (p1 c ⊤ (fun _ _ => trivial) mem_top).2
  have hSubMemSucc : ∀ b : ℤ, ∀ x ∈ ev H b, x - u x ∈ W (b + 1) := fun b x h => by
    rw [hu _ x h]
    refine le_of_eigen_mem (P := (W (b + 1)).comap (1 - π b)) (F.isDiagonalizable s') (F.degree_closure_realization (F.w0 s' (lie_self X)) b) (fun c x a e => ?_)
      (F.mem_and_eq_zero_of_eigen s (mem_realSpan_adjoin.1 h)).1
    rw [mem_comap, LinearMap.sub_apply, hπ _ c x (mem_realSpan_adjoin.2 e)]
    split_ifs with k
    · simp
    · have := s' b x a
      rw [e, ← sub_smul, smul_mem_iff _ (sub_ne_zero.2 k)] at this
      simpa using this
  have hSupEigenspaces : ⨆ b : ℤ, ev H b = ⊤ := top_le_iff.1 (le_of_nonzero_eigen_mem (F.isDiagonalizable s) (fun _ _ => trivial) fun c x _ n e =>
    let ⟨b, k, _⟩ := F.indexWeight s n e; mem_iSup_of_mem b (mem_realSpan_adjoin.2 (k ▸ e)))
  have hBracketEq : ∀ x, u ⁅H, x⁆ = ⁅X, u x⁆ := linearMap_eq_of_eq_on_iSup (F.isDiagonalizable s) (A := u ∘ₗ ad H) (B := ad X ∘ₗ u) fun c x h => by
    simp [mem_realSpan_adjoin.1 h, u1 c x h]
  have inj : Function.Injective u := LinearMap.ker_eq_bot.1 (le_bot_iff.1 (le_of_eigen_mem (F.isDiagonalizable s)
    (fun x h => by simp [hBracketEq, LinearMap.mem_ker.1 h]) fun c x a e => by_contra fun n => by
      obtain ⟨b, rfl, -⟩ := F.indexWeight s n e
      exact n ((F.mem_and_eq_zero_of_eigen s e).2 (by simpa [LinearMap.mem_ker.1 a] using hSubMemSucc b x (mem_realSpan_adjoin.2 e)))))
  refine ⟨LinearEquiv.ofInjectiveEndo u inj, fun x y => ?_, hBracketEq, fun S a b => eq_of_le_of_finrank_eq
    (map_le_iff_le_comap.2 (le_of_eigen_mem (F.isDiagonalizable s) a fun c x m e => ?_)) (LinearEquiv.finrank_map_eq _ _)⟩
  · show u ⁅x, y⁆ = ⁅u x, u y⁆
    refine linearMap_eq_of_eq_on_iSup hSupEigenspaces (A := u ∘ₗ ad x) (B := ad (u x) ∘ₗ u) (fun c y hy => ?_) y
    show u ⁅x, y⁆ = ⁅u x, u y⁆
    rw [← lie_skew, ← lie_skew (u x), map_neg, neg_inj]
    refine linearMap_eq_of_eq_on_iSup hSupEigenspaces (A := u ∘ₗ ad y) (B := ad (u y) ∘ₗ u) (fun b x hx => ?_) x
    have k := lie_eigen_add (mem_realSpan_adjoin.1 hy) (mem_realSpan_adjoin.1 hx)
    have k' := lie_eigen_add (u1 _ y hy) (u1 _ x hx)
    rw [← Int.cast_add] at k k'
    refine (sub_eq_zero.1 ((F.mem_and_eq_zero_of_eigen s' (b := c + b) (x := ⁅u y, u x⁆ - u ⁅y, x⁆)
      (by rw [lie_sub, k', u1 _ _ (mem_realSpan_adjoin.2 k), smul_sub])).2 ?_)).symm
    have m1 := F.monoElt _ _ _ (hSubMemSucc c y hy) _ (F.mem_and_eq_zero_of_eigen s (mem_realSpan_adjoin.1 hx)).1
    have hMono := F.monoElt _ _ _ (F.mem_and_eq_zero_of_eigen s' (u1 _ y hy)).1 _ (hSubMemSucc b x hx)
    rw [add_right_comm] at m1
    rw [← add_assoc] at hMono
    convert sub_mem (sub_mem (hSubMemSucc _ _ (mem_realSpan_adjoin.2 k)) m1) hMono using 1
    rw [sub_lie, lie_sub]
    abel
  · show u x ∈ S
    rw [hu c x (mem_realSpan_adjoin.2 e)]
    exact (p1 c S b m).1
end TriBits

theorem IsLatticeClosed.map {𝓡 : Submodule ℝ G → Prop} (C : IsLatticeClosed 𝓡) (u : G ≃ₗ[ℝ] G) (h : ∀ x y, u ⁅x, y⁆ = ⁅u x, u y⁆) :
    IsLatticeClosed fun S => 𝓡 (S.map u.toLinearMap) := by
  refine ⟨fun S a => ?_, fun S a => ?_, fun S a => ?_, fun S a => ?_⟩
  · simpa only [map_equiv_eq_comap_symm, comap_iInf] using C.inf _ a
  · simpa only [Submodule.map_iSup] using C.sup _ a
  · convert C.lieCenter _ a using 1
    ext x
    obtain ⟨x, rfl⟩ := u.surjective x
    rw [mem_centralizer_iff2, u.surjective.forall]
    simp [mem_centralizer_iff2, ← h]
  · convert C.bracketImage _ a using 1
    simp only [A.bracketImage, Submodule.map_iSup]
    refine le_antisymm (iSup₂_le fun s m => le_iSup₂_of_le (u s) ⟨s, m, rfl⟩ ?_) (iSup₂_le ?_)
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨u x, (h s x).symm⟩
    · rintro _ ⟨s, m, rfl⟩
      refine le_iSup₂_of_le s m ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨_, ⟨u.symm x, rfl⟩, by simp [h]⟩

def Dual (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (W : ℤ → Submodule ℝ G) : Prop := ∀ b x, x ∈ W (-b) ↔ ∀ u ∈ W (b + 1), κ u x = 0
def inducedMap (W : ℤ → Submodule ℝ G) (θ : G →ₗ[ℝ] G) (b : ℤ) : Submodule ℝ G := W b ⊓ (W (-b)).comap θ

section
variable {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {θ : G →ₗ[ℝ] G} {W : ℤ → Submodule ℝ G} (C : IsZeroWeightSupported κ θ) (F : TriBits W) (D : Dual κ W)
include C in
theorem theta_mem_gradedPiece_neg {b : ℤ} {x : G} (h : x ∈ inducedMap W θ b) : θ x ∈ inducedMap W θ (-b) := ⟨h.2, by simpa [C.sq] using h.1⟩
include F D in
theorem form_eq_zero_of_lt_filtration {b c : ℤ} {x u : G} (h : x ∈ inducedMap W θ b) (l : b < c) (hu : u ∈ W c) : cartanInnerProduct κ θ u x = 0 :=
  neg_eq_zero.2 ((D b _).1 h.2 u (F.anti l hu))
include C F in
theorem mem_graded_of_eigen {H x : G} (s : IsGradingElement W H) (p : θ H = -H) {b : ℤ} (h : ⁅H, x⁆ = (b : ℝ) • x) : x ∈ inducedMap W θ b :=
  ⟨(F.mem_and_eq_zero_of_eigen s h).1, (F.mem_and_eq_zero_of_eigen s (by simpa using C.theta_eigen_neg p h)).1⟩
include C F D
theorem gradedPieces_orthogonal {b c : ℤ} {x u : G} (h : x ∈ inducedMap W θ b) (hu : u ∈ inducedMap W θ c) (n : c ≠ b) : cartanInnerProduct κ θ x u = 0 :=
  n.lt_or_gt.elim (fun l => form_eq_zero_of_lt_filtration F D hu l h.1) fun l => (C.cartanForm_symm _ _).trans (form_eq_zero_of_lt_filtration F D h l hu.1)
theorem gradedPieces_independent : iSupIndep (inducedMap W θ) := fun b => disjoint_def.2 fun x a m => by
  have : ⨆ c, ⨆ _ : c ≠ b, inducedMap W θ c ≤ LinearMap.ker (cartanInnerProduct κ θ x) :=
    iSup₂_le fun c n u h => LinearMap.mem_ker.2 (gradedPieces_orthogonal C F D a h n)
  exact C.eq_zero_of_self_eq_zero (LinearMap.mem_ker.1 (this m))
variable [FiniteDimensional ℝ G]
theorem exists_gradedPiece_approx (b : ℤ) : ∀ x ∈ W b, ∃ v ∈ inducedMap W θ b, x - v ∈ W (b + 1) := fun x hx =>
  let ⟨r, a, h⟩ := C.proj (W (b + 1)) x
  ⟨x - r, ⟨sub_mem hx (F.anti (by omega) a), (D b _).2 fun u m => neg_eq_zero.1 (h u m)⟩, by simpa using a⟩
theorem iSup_graded_eq_top : ⨆ b, inducedMap W θ b = ⊤ := F.exists_compatible_lift3 fun b x hx =>
  (exists_gradedPiece_approx C F D b x hx).imp fun _ h => ⟨mem_iSup_of_mem b h.1, h.2⟩

theorem shiftDerivation {R : Set ℤ} (hR : ∀ b, ∀ x ∈ inducedMap W θ b, x ≠ 0 → b ∈ R) (ψ : ℤ → ℝ)
    (add : ∀ b ∈ R, ∀ c ∈ R, b + c ∈ R → ψ (b + c) = ψ b + ψ c) (odd : ∀ b ∈ R, -b ∈ R → ψ (-b) = -ψ b) :
    ∃ H, θ H = -H ∧ ∀ b, ∀ x ∈ inducedMap W θ b, ⁅H, x⁆ = ψ b • x := by
  have t := iSup_graded_eq_top C F D
  obtain ⟨δ, hδ⟩ := exists_pow_eval_lower_bound (gradedPieces_independent C F D) t fun b => ψ b • 1
  simp only [LinearMap.smul_apply, End.one_apply] at hδ
  haveI : LieAlgebra.IsKilling ℝ G := ⟨eq_bot_iff.2 fun x hx => C.eq_zero_of_self_eq_zero (neg_eq_zero.2 ((C.symm _ _).trans
    ((C.tr _ _).trans ((LieIdeal.mem_killingCompl _ _ _).1 hx (θ x) trivial))))⟩
  obtain ⟨H, hH⟩ := LieDerivation.IsKilling.exists_eq_ad (R := ℝ) ⟨δ, fun x y => by
    rw [← lie_skew y, sub_neg_eq_add]
    refine linearMap_eq_of_eq_on_iSup t (A := δ ∘ₗ ad x) (B := ad x ∘ₗ δ + ad (δ x)) (fun c y hy => ?_) y
    show δ ⁅x, y⁆ = ⁅x, δ y⁆ + ⁅δ x, y⁆
    rw [← lie_skew, ← lie_skew x, ← lie_skew (δ x), map_neg, ← neg_add, neg_inj]
    refine linearMap_eq_of_eq_on_iSup t (A := δ ∘ₗ ad y) (B := ad (δ y) + ad y ∘ₗ δ) (fun b x hx => ?_) x
    show δ ⁅y, x⁆ = ⁅δ y, x⁆ + ⁅y, δ x⁆
    have m : ⁅y, x⁆ ∈ inducedMap W θ (c + b) := ⟨F.monoElt _ _ _ hy.1 _ hx.1, by
      simpa only [SetLike.mem_coe, mem_comap, C.lie, neg_add] using F.monoElt _ _ _ hy.2 _ hx.2⟩
    rw [hδ _ _ m, hδ _ _ hy, hδ _ _ hx, smul_lie, lie_smul, ← add_smul]
    by_cases n : ⁅y, x⁆ = 0
    · simp [n]
    · rw [add c (hR c y hy fun z => n (by simp [z])) b (hR b x hx fun z => n (by simp [z])) (hR _ _ m n)]⟩
  have e : ∀ b, ∀ x ∈ inducedMap W θ b, ⁅H, x⁆ = ψ b • x := fun b x h => by
    simpa using (congrArg (fun D => D x) hH).trans (hδ b x h)
  refine ⟨H, eq_neg_of_add_eq_zero_left (C.eq_zero_of_self_eq_zero ?_), e⟩
  have : ad (θ H + H) = 0 := LinearMap.ext (linearMap_eq_of_eq_on_iSup t fun b x h => by
    by_cases n : x = 0
    · simp [n]
    have k := congrArg θ (e _ _ (theta_mem_gradedPiece_neg C h))
    rw [C.lie, map_smul, C.sq, odd b (hR b x h n) (hR _ _ (theta_mem_gradedPiece_neg C h) fun z => n (by rw [← C.sq x, z, map_zero]))] at k
    simp [k, e b x h])
  rw [IsZeroWeightSupported.mk_eq_of_eventuallyEq, C.tr, this, zero_mul, map_zero, neg_zero]

theorem exists_grading_element3 : ∃ H, θ H = -H ∧ IsGradingElement W H ∧ ∀ b, ∀ x ∈ inducedMap W θ b, ⁅H, x⁆ = (b : ℝ) • x := by
  obtain ⟨H, a, h⟩ := shiftDerivation C F D (R := Set.univ) (fun _ _ _ _ => trivial) Int.cast (by simp) (by simp)
  have h0 : H ∈ W 0 := by
    obtain ⟨π, p1⟩ := exists_pow_eval_lower_bound (gradedPieces_independent C F D) (iSup_graded_eq_top C F D) fun b => if b = 0 then 1 else 0
    have m : ⊤ ≤ (inducedMap W θ 0).comap π ⊓ (LinearMap.range (ad H)).comap (1 - π) := (iSup_graded_eq_top C F D).ge.trans
      (iSup_le fun b x hx => by
        by_cases z : b = 0
        · exact ⟨by simpa [p1 b x hx, z] using hx, 0, by simp [p1 b x hx, z]⟩
        · exact ⟨by simp [p1 b x hx, z], (b : ℝ)⁻¹ • x, by simp [p1 b x hx, z, h b x hx]⟩)
    obtain ⟨m1, v, hWitness⟩ := m (mem_top (x := H))
    have k : ⁅H, ⁅H, v⁆⁆ = 0 := by simp [show ⁅H, v⁆ = H - π H from hWitness, h 0 _ m1]
    have : H - π H = 0 := hWitness.symm.trans (C.eq_zero_of_self_eq_zero (x := ⁅H, v⁆) (by rw [C.adjoint_lie, a, neg_lie, k]; simp))
    exact sub_eq_zero.1 this ▸ m1.1
  refine ⟨H, a, fun b x hx => ?_, h⟩
  obtain ⟨v, m, k⟩ := exists_gradedPiece_approx C F D b x hx
  convert sub_mem (F.degree_closure_realization h0 _ _ k) (smul_mem _ (b : ℝ) k) using 1
  rw [lie_sub, h b v m]
  module

theorem exists_graded_projections {s : Finset ℤ} (hR : ∀ b, ∀ x ∈ inducedMap W θ b, x ≠ 0 → b ∈ s) : ∃ π : ℤ → G →ₗ[ℝ] G,
    (∀ c b, ∀ x ∈ inducedMap W θ b, π c x = if b = c then x else 0) ∧ (∀ x, ∑ c ∈ s, π c x = x) ∧
    (∀ c x, π c x ∈ inducedMap W θ c ∧ cartanInnerProduct κ θ (π c x) (π c x) ≤ cartanInnerProduct κ θ x x) ∧
    ∀ q : G →ₗ[ℝ] G, (∀ b, ∀ x ∈ inducedMap W θ b, q x ∈ inducedMap W θ b) → ∀ c x, q (π c x) = π c (q x) := by
  have t := iSup_graded_eq_top C F D
  choose π h using fun c => exists_pow_eval_lower_bound (gradedPieces_independent C F D) t fun b => if b = c then 1 else 0
  replace h : ∀ c b, ∀ x ∈ inducedMap W θ b, π c x = if b = c then x else 0 := fun c b x m => by
    rw [h c b x m]
    split_ifs <;> rfl
  refine ⟨π, h, fun x => (LinearMap.sum_apply _ _ _).symm.trans (linearMap_eq_of_eq_on_iSup t (B := 1) (fun b x m => ?_) x), fun c x => ?_,
    fun q a c => linearMap_eq_of_eq_on_iSup t (A := q ∘ₗ π c) (B := π c ∘ₗ q) fun b x m => by
      simp [h c b x m, h c b _ (a b x m), apply_ite q]⟩
  · by_cases n : x = 0
    · simp [n]
    · simp [h _ b x m, hR b x m n]
  have m : π c x ∈ inducedMap W θ c := (t.ge.trans (iSup_le fun b x m => by
    rw [mem_comap, h c b x m]
    split_ifs with k
    exacts [k ▸ m, zero_mem _] : _ ≤ (inducedMap W θ c).comap (π c))) mem_top
  have e : cartanInnerProduct κ θ (π c x) (π c x) = cartanInnerProduct κ θ (π c x) x := linearMap_eq_of_eq_on_iSup t (A := cartanInnerProduct κ θ (π c x) ∘ₗ π c) (fun b z k => by
    rw [LinearMap.comp_apply, h c b z k]
    split_ifs with n
    exacts [rfl, (map_zero _).trans (gradedPieces_orthogonal C F D m k n).symm]) x
  have := C.nonneg8 (x - π c x)
  simp only [map_sub, LinearMap.sub_apply, C.cartanForm_symm x (π c x)] at this
  exact ⟨m, by linarith⟩
end

end PureShimura2.N.A
