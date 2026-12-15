/- Reading edition
Builds Cartan bases from Chevalley-type generators, proves Lie ideals inherit
nondegenerate Killing forms with equivariant projections, and derives simplicity from
connected Cartan matrices plus noncentral commutants.
-/

import P.PureShimura.W.WeightRelocationAndAffineLift
import P.PureShimura.G.GaloisTwistedSplitGadgets
import P.PureShimura.S.SemisimpleChevalleyGenerators

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.Top.U
open Matrix LieAlgebra LieModule LieSubalgebra PureShimura2.LT PureShimura2.LT.A PureShimura2.Lie

section
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {r : ℕ}
theorem exists_cartan_basis_of_generators {A : Matrix (Fin r) (Fin r) ℤ} (dA : A.det ≠ 0) (two : ∀ i, A i i = 2) {e f : Fin r → 𝔤} (e0 : ∀ i, e i ≠ 0)
    (he : ∀ i j, ⁅⁅e j, f j⁆, e i⁆ = A i j • e i) (hf : ∀ i j, ⁅⁅e j, f j⁆, f i⁆ = -A i j • f i)
    (hEq6 : ∀ i j, i ≠ j → ⁅e i, f j⁆ = 0) (g : lieSpan ℂ 𝔤 (Set.range e ∪ Set.range f) = ⊤) :
    ∃ (H : LieSubalgebra ℂ 𝔤) (b : Basis (Fin r) H), b.A = A ∧ b.e = e ∧ b.f = f := by
  have li : LinearIndependent ℂ fun i => ⁅e i, f i⁆ := Fintype.linearIndependent_iff.2 fun c h => congrFun
    (eq_zero_of_mulVec_eq_zero (M := A.map (Int.cast : ℤ → ℂ)) (by rw [← Int.cast_det]; exact Int.cast_ne_zero.2 dA)
      (funext fun i => (smul_eq_zero.1 (show (∑ j, (A i j : ℂ) * c j) • e i = 0 by
        have := congrArg (fun x => ⁅x, e i⁆) h
        simp only [sum_lie, smul_lie, he, zero_lie, ← Int.cast_smul_eq_zsmul ℂ, smul_smul, ← Finset.sum_smul] at this
        simpa only [mul_comm] using this)).resolve_right (e0 i)))
  refine ⟨_, ⟨A, fun i => ⁅e i, f i⁆, e, f, rfl, g, li, nondegenerate_of_det_ne_zero dA, fun i => ⟨li.ne_zero i, rfl, ?_, ?_⟩,
    fun i j => ?_, he, hf, hEq6⟩, rfl, rfl, rfl⟩
  · rw [he, two, two_smul, two_smul]
  · rw [hf, two, neg_smul, two_smul, two_smul]
  · rw [leibniz_lie, he, hf]; simp
variable [FiniteDimensional ℂ 𝔤] [IsKilling ℂ 𝔤]
theorem lieIdeal_isKilling (K : LieIdeal ℂ 𝔤) : IsKilling ℂ K := ⟨eq_bot_iff.2 fun x a => Subtype.ext
  ((LieSubmodule.mem_bot _).1 (K.isCompl_killingCompl.inf_eq_bot.le ⟨x.2, (LieIdeal.mem_killingCompl ℂ _ _).2 fun y b => by
    have := (LieIdeal.mem_killingCompl ℂ _ _).1 a ⟨y, b⟩ trivial
    rwa [LieIdeal.killingForm_eq] at this⟩))⟩
theorem exists_killing_orthogonal_projection2 (K : LieIdeal ℂ 𝔤) : ∃ p : 𝔤 →ₗ[ℂ] 𝔤, (∀ x, p x ∈ K ∧ x - p x ∈ K.killingCompl ℂ 𝔤) ∧ (∀ x ∈ K, p x = x) ∧
    ∀ x y : 𝔤, p ⁅x, y⁆ = ⁅x, p y⁆ := by
  have c := LieSubmodule.isCompl_toSubmodule.2 K.isCompl_killingCompl
  have a : ∀ x ∈ K, Submodule.projection _ _ c x = x := fun x h => Submodule.projection_apply_left c ⟨x, h⟩
  have b : ∀ x, Submodule.projection _ _ c x ∈ K ∧ x - Submodule.projection _ _ c x ∈ K.killingCompl ℂ 𝔤 := fun x =>
    ⟨Submodule.projection_apply_mem c x, (Submodule.projection_apply_eq_zero_iff c).1 (by
      rw [map_sub, a _ (Submodule.projection_apply_mem c x), sub_self])⟩
  refine ⟨_, b, a, fun x y => ?_⟩
  rw [← a _ (K.lie_mem (b y).1), ← sub_eq_zero, ← map_sub, ← lie_sub]
  exact (Submodule.projection_apply_eq_zero_iff c).2 (LieSubmodule.lie_mem _ (b y).2)
theorem isSimple_of_connected_cartan_matrix {H : LieSubalgebra ℂ 𝔤} (b : Basis (Fin r) H) (hPos37 : 0 < r) (two : ∀ i, b.A i i = 2)
    (con : ∀ S : Set (Fin r), S.Nonempty → (∀ i ∈ S, ∀ j, b.A i j ≠ 0 → j ∈ S) → S = Set.univ) : IsSimple ℂ 𝔤 := by
  have h : ∀ (K : LieIdeal ℂ 𝔤) i, b.e i ∈ K → b.h i ∈ K := fun K i a => (b.sl2 i).lie_e_f ▸ lie_mem_left ℂ 𝔤 K _ _ a
  have z : ∀ (K : LieIdeal ℂ 𝔤) (c : ℤ) x, c ≠ 0 → c • x ∈ K → x ∈ K := fun K c x a m =>
    (K.toSubmodule.smul_mem_iff (Int.cast_ne_zero (α := ℂ).2 a)).1 (by rwa [Int.cast_smul_eq_zsmul])
  have t : ∀ K : LieIdeal ℂ 𝔤, (∀ i, b.e i ∈ K) → K = ⊤ := fun K a => eq_top_iff.2 fun x _ =>
    lieSpan_le (K := K.toLieSubalgebra).2 (Set.union_subset (Set.range_subset_iff.2 a) (Set.range_subset_iff.2 fun i =>
      z K (-b.A i i) _ (by rw [two]; decide) (b.lie_h_f i i ▸ lie_mem_left ℂ 𝔤 K _ _ (h K i (a i)))))
      (b.span_ef.ge trivial)
  refine ⟨fun K => or_iff_not_imp_right.2 fun k => ?_, fun a => (b.sl2 ⟨0, hPos37⟩).h_ne_zero
    ((b.sl2 _).lie_e_f.symm.trans (trivial_lie_zero _ _ _ _))⟩
  have s := con {i | b.e i ∉ K} (not_forall.1 (mt (t K) k)) fun i a j d m =>
    a (z K _ _ d (b.lie_h_e i j ▸ lie_mem_left ℂ 𝔤 K _ _ (h K j m)))
  obtain ⟨p, p1, -, hStep16⟩ := exists_killing_orthogonal_projection2 K
  refine eq_bot_of_isCompl_top (t _ (fun i => ?_) ▸ K.isCompl_killingCompl)
  obtain ⟨c, e⟩ := rootSpace_simple_one_dim b (i := i) (y := p (b.e i)) fun x => by
    rw [← hStep16, ← map_smul, b.baseSupp_apply_smul_e]; rfl
  have c0 : c = 0 := by_contra fun c0 => (s.ge trivial : b.e i ∉ K) ((K.toSubmodule.smul_mem_iff c0).1 (e ▸ (p1 _).1))
  simpa [← e, c0] using (p1 (b.e i)).2
end

variable {n r : ℕ} {L : LieLattice2 n} {J : Vec2 n ℝ} {E : TriBits} {A : Matrix (Fin r) (Fin r) ℤ} (P : RationalSlTwoFrame L J E A ⊤) (hIndexJ : J ∈ periodPoints2 L)
theorem mem_degreeBlock_top (x : Vec2 n ℂ) : x ∈ degreeBlock ⊤ := PureShimura2.L.mem_rationalSpan_iff_forall_functional.2 fun _ => trivial
theorem det_ne_zero_of_cartan (h : eligible A) : A.det ≠ 0 := fun z => by
  obtain ⟨d, -, p⟩ := h.pos
  have := p.det_pos
  rw [det_mul, z, zero_mul] at this
  exact this.false
include P hIndexJ
theorem realization : ∃ (𝔤 : Type) (_ : LieRing 𝔤) (_ : LieAlgebra ℂ 𝔤) (_ : FiniteDimensional ℂ 𝔤) (_ : IsSimple ℂ 𝔤) (_ : IsKilling ℂ 𝔤)
    (H : LieSubalgebra ℂ 𝔤) (b : Basis (Fin r) H) (j : 𝔤 →ₗ[ℂ] Vec2 n ℂ) (p : SquareMatrix n ℂ), b.A = A ∧ Function.Injective j ∧
    (∀ x y, j ⁅x, y⁆ = B L (j x) (j y)) ∧ (∀ i, j (b.e i) = P.e i ∧ j (b.f i) = P.f i) ∧ LinearMap.range j = generatedLieSubmodule L P.e P.f ∧
    (∀ x, p *ᵥ x ∈ generatedLieSubmodule L P.e P.f ∧ p * PureShimura2.ad L ℂ x = PureShimura2.ad L ℂ x * p) ∧ ∀ x ∈ generatedLieSubmodule L P.e P.f, p *ᵥ x = x := by
  letI := hModLoc L ℂ
  letI := la L ℂ
  have := isKilling_of_period L ℂ hIndexJ
  let K : LieIdeal ℂ (Vec2 n ℂ) := { generatedLieSubmodule L P.e P.f with lie_mem := fun h => defectIdeal P (mem_degreeBlock_top _) h }
  have := lieIdeal_isKilling K
  have t := degree_blockSum_ge P
  obtain ⟨H, b, hScaledLe, hTagCapacity, hIdxCard⟩ := exists_cartan_basis_of_generators (𝔤 := K) (det_ne_zero_of_cartan P.isActiveSlot.1) P.isActiveSlot.1.two (e := fun i => ⟨P.e i, e_mem_generated i⟩)
    (f := fun i => ⟨P.f i, f_mem_generated i⟩) (fun i z => t.e0 i (congrArg Subtype.val z)) (fun i j => Subtype.ext (P.rel i j).1)
    (fun i j => Subtype.ext ((t.basisThreePointLimit i j).trans (by rw [← Int.cast_neg, Int.cast_smul_eq_zsmul]; rfl)))
    (fun i j d => Subtype.ext (t.hEq6 i j d)) (eq_top_iff.2 fun x _ => by
      obtain ⟨y, a, e⟩ := standard_le (W := (LieSubalgebra.map K.incl (lieSpan ℂ K (Set.range (fun i => ⟨P.e i, e_mem_generated i⟩) ∪
        Set.range fun i => ⟨P.f i, f_mem_generated i⟩))).toSubmodule) (fun _ a _ b => LieSubalgebra.lie_mem _ a b)
        (fun i => ⟨⟨_, subset_lieSpan (.inl ⟨i, rfl⟩), rfl⟩, _, subset_lieSpan (.inr ⟨i, rfl⟩), rfl⟩) x.2
      exact (Subtype.ext e : y = x) ▸ a)
  obtain ⟨p, p1, p2, hStep16⟩ := exists_killing_orthogonal_projection2 K
  refine ⟨K, _, _, inferInstance, isSimple_of_connected_cartan_matrix b P.isActiveSlot.2 (hScaledLe ▸ P.isActiveSlot.1.two) (hScaledLe ▸ P.isActiveSlot.1.con), this, H, b, K.incl.toLinearMap,
    LinearMap.toMatrix' p, hScaledLe, Subtype.val_injective, fun _ _ => rfl, fun i => by rw [hTagCapacity, hIdxCard]; exact ⟨rfl, rfl⟩,
    Submodule.range_subtype _, fun x => ⟨?_, ext_of_mulVec_single fun i => ?_⟩, fun x a => ?_⟩ <;>
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  exacts [(p1 x).1, hStep16 _ _, p2 x a]
theorem eq_zero_of_bracket_eq_zero {x : Vec2 n ℂ} (h : ∀ σ i, B L x (S σ (P.e i)) = 0) : x = 0 :=
  PureShimura2.L.eq_zero_of_ad_eq_zero hIndexJ (ext_of_mulVec_single fun i => (LinearMap.mem_ker.1 (LT.A.gen P (W := LinearMap.ker (B L x)) (fun u a v b => by
    rw [LinearMap.mem_ker] at a b ⊢
    exact (map_log_jacobian_det x u v).trans (by rw [a, b]; simp)) h (mem_degreeBlock_top _))).trans (zero_mulVec _).symm)
theorem hasFiniteDegreeSteps_of_frame : IsIrreducibleRational L := by
  refine ⟨Nat.pos_of_ne_zero fun z => (P.mem ⟨0, P.isActiveSlot.2⟩).1 (funext fun i => (Fin.cast z i).elim0), fun U h => ?_⟩
  obtain ⟨𝔤, _, _, _, _, _, H, b, j, -, -, -, hBox, hBoxBound, hBoxSpec, -⟩ := realization P hIndexJ
  have c : ∀ x, ∀ y ∈ degreeBlock U, B L x y ∈ degreeBlock U := fun x y a => Submodule.span_le (p := (degreeBlock U).comap ((B L).flip y)).2 (by
    rintro _ ⟨u, -, rfl⟩
    refine Submodule.span_le (p := (degreeBlock U).comap (B L (padicVal ℂ u))).2 ?_ a
    rintro _ ⟨v, w, rfl⟩
    exact Submodule.subset_span ⟨_, h u v w, ((congrArg (· *ᵥ padicVal ℂ v) (ad_ratCast_eq_ratCastMatrix_ad u)).trans (ratCastMatrix_mulVec _ v)).symm⟩) (mem_degreeBlock_top x)
  refine (IsSimple.eq_bot_or_eq_top (R := ℂ) (L := 𝔤) { (degreeBlock U).comap j with
    lie_mem := fun a => (congrArg (· ∈ degreeBlock U) (hBox _ _)).mpr (c _ _ a) }).imp (fun e => eq_bot_iff.2 fun u a => ?_)
    fun e => eq_top_iff.2 fun u _ => ?_
  · have : padicVal ℂ u = 0 := eq_zero_of_bracket_eq_zero P hIndexJ fun σ i => by
      obtain ⟨y, hy⟩ := hBoxSpec.ge (defectIdeal P (mem_degreeBlock_top (padicVal ℂ u)) (e_mem_generated i))
      have z : y = 0 := (LieSubmodule.mem_bot _).1 (e.le (show j y ∈ degreeBlock U by
        rw [hy, bracket_antisymm]; exact neg_mem (c _ _ (Submodule.subset_span ⟨u, a, rfl⟩))))
      rw [show padicVal ℂ u = S σ (padicVal ℂ u) from funext fun k => (map_ratCast σ _).symm, ← galoisMap_bracket, ← hy, z, map_zero, map_zero]
    exact funext fun k => Rat.cast_eq_zero.1 (congrFun this k)
  · obtain ⟨φ, t⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
    have := LT.A.gen P (W := degreeBlock U) (fun x _ => c x) (fun σ i => PureShimura2.L.mem_rationalSpan_iff_forall_functional.2 fun φ => PureShimura2.L.mem_rationalSpan_iff_forall_functional.1
      ((hBoxBound i).1 ▸ (e.ge trivial : j (b.e i) ∈ degreeBlock U)) (φ ∘ₗ σ.toAddMonoidHom.toRatLinearMap)) (mem_degreeBlock_top (padicVal ℂ u))
    exact (congrArg (· ∈ U) (funext fun i => LinearMap.congr_fun t _)).mp (PureShimura2.L.mem_rationalSpan_iff_forall_functional.1 this φ)
theorem exists_noncentral_commutant (cm : IsSpecialPoint E) (F : P.IsGaloisCompatible2) (h : 3 ≤ Module.finrank ℚ E) :
    ∃ ω : SquareMatrix n ℚ, (∀ z, ω * PureShimura2.ad L ℚ z = PureShimura2.ad L ℚ z * ω) ∧ ∀ q : ℚ, ω ≠ q • 1 := by
  obtain ⟨𝔤, _, _, _, _, _, H, b, j, p, -, -, -, -, -, p1, p2⟩ := realization P hIndexJ
  by_contra! a
  choose q hq using fun φ : ℂ →ₗ[ℚ] ℚ => a (p.map φ) fun z => Matrix.ext fun i k => by
    have := congrArg φ (congrFun₂ (p1 (padicVal ℂ z)).2 i k)
    simp only [ad_ratCast_eq_ratCastMatrix_ad, hqMem3, mul_apply, map_apply, map_sum, mul_comm (p _ _), ← Rat.smul_def, map_smul] at this
    simpa only [mul_apply, map_apply, mul_comm (φ _), smul_eq_mul] using this
  have i₀ : Fin r := ⟨0, P.isActiveSlot.2⟩
  have k₀ : Fin n := ⟨0, (hasFiniteDegreeSteps_of_frame P hIndexJ).1⟩
  have e : p = p k₀ k₀ • 1 := Matrix.ext fun i k => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
    have x : φ (p i k) = _ := congrFun₂ (hq φ) i k
    have y : φ (p k₀ k₀) = _ := congrFun₂ (hq φ) k₀ k₀
    rw [map_sub, x]
    by_cases d : i = k <;> simp [y, one_apply, d])
  have o : p k₀ k₀ = 1 := smul_left_injective ℂ (P.mem i₀).1 (by
    have := p2 _ (e_mem_generated i₀)
    rwa [e, smul_mulVec, one_mulVec, ← one_smul ℂ (P.e i₀), smul_smul, mul_one] at this)
  rw [o, one_smul] at e
  have := cm.1
  obtain ⟨t, t1, t2⟩ := is_galois_of_algebraic_alg_closed (fun L c => (Siegel2.F.complex_extensions_and_independence L c).1) (bot_le (a := E)) (n := 3)
    (by rwa [IntermediateField.finrank_bot, mul_one]) id
  have s : ∀ k, k = t (.refl ℂ) ∨ k = t powAct := fun k => by
    obtain ⟨σ, -, rfl : _ = k⟩ := t2 (.refl ℂ) k
    refine (Place2.eq_zero_of_zsmul_eq_zero cm (σ := .refl ℂ) (ρ := σ) fun a x y => ((F σ).resolve_right (fun z => galoisMap_ne_zero (σ := σ) (P.mem i₀).1
      (eq_zero_of_bracket_eq_zero P hIndexJ fun ρ i => ?_)) a x y).symm).imp (t1 _ _) (t1 _ _)
    have := mem_transporter_iff.1 (mem_transporter_of_generators (L := L) (W := ⊥) (x := S σ (P.e i₀)) (fun v _ w (c : w = 0) => by rw [c, map_zero]; rfl) (z i₀)) _
      (p1 (S ρ (P.e i))).1
    rwa [e, one_mulVec] at this
  revert s
  generalize t (.refl ℂ) = x, t powAct = y
  revert x y
  decide
end PureShimura2.Top.U
